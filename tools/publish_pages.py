"""Publish SML-rendered pages at their canonical assistant-relative URLs.

Renderers use logical URLs while building formulas and proof dependencies. This
last export step resolves those URLs together, including MathJax's href form.
"""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import tempfile

ONE, TWO = "MKTD1", "MKTD2"
KINDS = {"thm": "theorems", "def": "definitions", "axm": "axioms",
         "rul": "rules", "stm": "statements"}
ROLES = Path(__file__).resolve().parents[1] / "program/symbol_systems.ML"
SYMBOLS = dict(re.findall(r'\("([^"]+\.html)", \[[^\]]+\], (In\w+)\)', ROLES.read_text()))
ATTR = re.compile(r'(?P<prefix>\b(?:href|src)="|\\href\{)(?P<url>[^"{}\s<>]+)(?=["}])')
MARKDOWN = re.compile(r'(\]\()([^()\s]+)(?=\))')


class Layout:
    def __init__(self, report):
        self.aliases = {old: row["name"] for row in report.get("entries", [])
                        for old in row.get("former_names", [])}

    @cache
    def route(self, logical, assistant):
        """Return the physical URL relative to generated/."""
        folder, _, file = logical.rpartition("/")
        stem = file.removesuffix(".html")
        if not file.endswith(".html") or logical.startswith(("../", "MKTD1/", "MKTD2/")):
            return logical
        if folder == "symbols":
            if stem == "index":
                return f"{assistant}/symbols/index.html"
            for prefix, owner in (("mktd1-", ONE), ("mktd2-", TWO)):
                base = file.removeprefix(prefix)
                if base != file and SYMBOLS.get(base) == "InBoth":
                    return f"{owner}/symbols/{base}"
            owner = {"InMKTD1": ONE, "InMKTD2": TWO}.get(SYMBOLS.get(file), assistant)
            return f"{owner}/symbols/{file}"
        if folder == "proofs":
            name = self.aliases.get(stem, stem)
            kind = name.partition("_")[0]
            category = KINDS.get(kind, "proofs")
            if name.endswith("_derivation"):
                category = "proofs"
            elif name.startswith("Form"):
                category = "rules"
            elif name == "defined_symbols":
                category = "definitions"
            return f"{ONE}/{category}/{name}.html"
        if stem.startswith("mktd2_record_"):
            name = stem.removeprefix("mktd2_record_")
            return f"{TWO}/{KINDS[name.partition('_')[0]]}/{name}.html"
        for prefix, group in (("mktd2_proof_", "proofs"), ("mktd2_symbol_", "symbols"),
                              ("mktd2_postulate_", "postulates"),
                              ("mktd2_nbg-", "sections")):
            if stem.startswith(prefix):
                return f"{TWO}/{group}/{file.removeprefix(prefix)}"
        if file in {"assistant1.html", "assistant2.html", "index.html"} and not folder:
            owner = {"assistant1.html": ONE, "assistant2.html": TWO}.get(file, assistant)
            return f"{owner}/index.html"
        if logical == "symbols.html":
            return f"{assistant}/symbols/index.html"
        if logical in {"nbg_library.html", "outline_mktd2.html"}:
            return f"{TWO}/{file}"
        return f"{ONE}/{logical}"

    @cache
    def link(self, url, source, destination, assistant):
        if url.startswith(("#", "/", "?")) or re.match(r'^\w+:', url):
            return url
        path, fragment = re.match(r'^([^?#]*)(.*)$', url).groups()
        logical = posixpath.normpath(posixpath.join(posixpath.dirname(source), path))
        target = self.route(logical, assistant)
        return posixpath.relpath(target, posixpath.dirname(destination) or ".") + fragment

    def markup(self, text, source, destination, assistant):
        return ATTR.sub(lambda m: m["prefix"] + self.link(m["url"], source, destination, assistant), text)

    def report_text(self, text):
        # Re-encode only string fields containing links. Keep the report's layout
        # and all other serialized values byte-for-byte identical.
        def replace_string(match):
            original = match[0]
            if "href" not in original:
                return original
            value = json.loads(original)
            return json.dumps(self.markup(value, "theory_db.json", "theory_db.json", ONE),
                              ensure_ascii=False)
        return re.sub(r'"(?:[^"\\]|\\.)*"', replace_string, text)


def publish(owner, stage, root):
    root.mkdir(exist_ok=True, parents=True)
    report = stage / "theory_db.json"
    layout = Layout(json.loads(report.read_text()) if report.exists() else {})
    written = set()
    with tempfile.TemporaryDirectory(dir=root.parent) as temp:
        prepared = Path(temp)
        for path in sorted(stage.rglob("*")):
            if not path.is_file():
                continue
            logical = path.relative_to(stage).as_posix()
            systems = [owner]
            if path.suffix == ".html":
                if logical in {"index.html", "symbols.html"} or (
                    logical.startswith("proofs/") and path.stem in layout.aliases
                ) or (logical.startswith("symbols/") and SYMBOLS.get(path.name) == "InBoth"):
                    continue
                if logical.startswith("symbols/") and SYMBOLS.get(path.name) == "InNeither":
                    systems = [ONE, TWO]
            for system in systems:
                target = layout.route(logical, system)
                if target in written:
                    raise ValueError(f"Duplicate publication target: {target}")
                written.add(target)
                out = prepared / target
                out.parent.mkdir(parents=True, exist_ok=True)
                if path.suffix == ".html":
                    system = target.split("/")[0]
                    html = layout.markup(path.read_text(), logical, target, system)
                    if "data-theory=" not in html:
                        html = html.replace("<body", f'<body data-theory="{system}"', 1)
                    out.write_text(html)
                elif logical == "theory_db.json":
                    out.write_text(layout.report_text(path.read_text()))
                elif path.suffix in {".md", ".txt"}:
                    text = MARKDOWN.sub(lambda m: m[1] + layout.link(m[2], logical, target, owner), path.read_text())
                    out.write_text(text)
                else:
                    shutil.copyfile(path, out)
        for target in sorted(written):
            dest = root / target
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.replace(prepared / target, dest)
    if owner == ONE and report.exists():
        for former in layout.aliases:
            (root / "latex" / (former + ".tex")).unlink(missing_ok=True)
    # MKTD1 also renders the shared notation pages and the application syntax page.
    for path in root.rglob("*.html"):
        rel = path.relative_to(root).as_posix()
        if rel in written:
            continue
        tree = rel.split("/")[0]
        if tree in (ONE, TWO):
            shared_symbol = rel.startswith(TWO + "/symbols/") and (
                SYMBOLS.get(path.name) == "InNeither" or path.name == "mktd2-application.html")
            producer = ONE if tree == ONE or shared_symbol else TWO
        else:
            producer = TWO if path.name.startswith(("mktd2_", "nbg_library.", "outline_mktd2.")) else ONE
        if producer == owner:
            path.unlink()
    retired = root / TWO / "context"
    if owner == TWO and retired.is_dir() and not any(retired.iterdir()):
        retired.rmdir()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("owner", choices=(ONE, TWO))
    parser.add_argument("stage", type=Path)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    publish(args.owner, args.stage, args.root)
    shutil.rmtree(args.stage)
