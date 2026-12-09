"""Publish SML-rendered pages at their canonical assistant-relative URLs.

Renderers use logical URLs while building formulas and proof dependencies. This
last export step resolves those URLs together, including MathJax's href form.

[WHY] Operator 2026-12-09: the pages of each system live at the site root
(https://obeliskproofassistant.github.io/MKTD1/entries.html), not under generated/;
generated/ keeps the data files (JSON, text, exports). Logical names are relative to
generated/; physical paths here are relative to the site root (the parent of ROOT).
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

ONE, TWO = "MKTD1", "MKTD3"
# [WHY] #8231: the records of the strict MKTD2 are rendered by the MKTD3 generator (one shared
# kernel) and published under their own tree.
STRICT = "MKTD2"
KINDS = {"thm": "theorems", "def": "definitions", "axm": "axioms",
         "rul": "rules", "stm": "statements"}
ROLES = Path(__file__).resolve().parents[1] / "program/symbol_systems.ML"
SYMBOLS = dict(re.findall(r'\("([^"]+\.html)", \[[^\]]+\], (In\w+)\)', ROLES.read_text()))
ATTR = re.compile(r'(?P<prefix>\b(?:href|src)="|\\href\{)(?P<url>[^"{}\s<>]+)(?=["}])')
MARKDOWN = re.compile(r'(\]\()([^()\s]+)(?=\))')
DATA = "generated"
# Logical page names whose published name drops the redundant system prefix.
RENAMED = {"mktd1_entries.html": f"{ONE}/entries.html",
           "mktd1_entries_header.html": f"{ONE}/entries_header.html",
           "outline_mktd1.html": f"{ONE}/outline.html",
           "outline_mktd3.html": f"{TWO}/outline.html",
           "outline_mktd2.html": f"{STRICT}/outline.html"}


def physical(target):
    """A route result (relative to generated/) as a path relative to the site root."""
    if target.startswith("../"):
        return target[3:]
    if target.split("/")[0] in (ONE, TWO, STRICT):
        return target
    return f"{DATA}/{target}"


class Layout:
    def __init__(self, report):
        self.aliases = {old: row["name"] for row in report.get("entries", [])
                        for old in row.get("former_names", [])}

    @cache
    def route(self, logical, assistant):
        """Return the physical URL relative to generated/."""
        folder, _, file = logical.rpartition("/")
        stem = file.removesuffix(".html")
        if not file.endswith(".html") or logical.startswith(("../", "MKTD1/", "MKTD2/", "MKTD3/")):
            return logical
        if logical in RENAMED:
            return RENAMED[logical]
        if folder == "symbols":
            # [WHY] MKTD2 has no symbol pages of its own: its symbols are MKTD3's (one generator).
            if assistant == STRICT:
                assistant = TWO
            if stem == "index":
                return f"{assistant}/symbols/index.html"
            for prefix, owner in (("mktd1-", ONE), ("mktd3-", TWO)):
                base = file.removeprefix(prefix)
                if base != file and SYMBOLS.get(base) == "InBoth":
                    return f"{owner}/symbols/{base}"
            owner = {"InMKTD1": ONE, "InMKTD3": TWO}.get(SYMBOLS.get(file), assistant)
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
        for prefix, system in (("mktd3_record_", TWO), ("mktd2_record_", STRICT)):
            if stem.startswith(prefix):
                name = stem.removeprefix(prefix)
                return f"{system}/{KINDS[name.partition('_')[0]]}/{name}.html"
        if stem.startswith("mktd2_proof_"):
            return f"{STRICT}/proofs/{file.removeprefix('mktd2_proof_')}"
        if logical == "mktd2_index.html":
            return f"{STRICT}/index.html"
        if logical == "mktd2_entries.html":
            return f"{STRICT}/entries.html"
        for prefix, group in (("mktd3_proof_", "proofs"), ("mktd3_symbol_", "symbols"),
                              ("mktd3_postulate_", "postulates"),
                              ("mktd3_nbg-", "sections")):
            if stem.startswith(prefix):
                return f"{TWO}/{group}/{file.removeprefix(prefix)}"
        if file in {"assistant1.html", "assistant2.html", "index.html"} and not folder:
            owner = {"assistant1.html": ONE, "assistant2.html": TWO}.get(file, assistant)
            return f"{owner}/index.html"
        if logical == "symbols.html":
            return f"{TWO if assistant == STRICT else assistant}/symbols/index.html"
        if logical == "nbg_library.html":
            return f"{TWO}/{file}"
        return f"{ONE}/{logical}"

    @cache
    def link(self, url, source, destination, assistant):
        if url.startswith(("#", "/", "?")) or re.match(r'^\w+:', url):
            return url
        path, fragment = re.match(r'^([^?#]*)(.*)$', url).groups()
        logical = posixpath.normpath(posixpath.join(posixpath.dirname(source), path))
        target = physical(self.route(logical, assistant))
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
            return json.dumps(self.markup(value, "theory_db.json", f"{DATA}/theory_db.json", ONE),
                              ensure_ascii=False)
        return re.sub(r'"(?:[^"\\]|\\.)*"', replace_string, text)


def publish(owner, stage, root):
    root.mkdir(exist_ok=True, parents=True)
    site = root.parent
    report = stage / "theory_db.json"
    layout = Layout(json.loads(report.read_text()) if report.exists() else {})
    written = set()
    with tempfile.TemporaryDirectory(dir=site) as temp:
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
                target = physical(layout.route(logical, system))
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
            dest = site / target
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.replace(prepared / target, dest)
    # MKTD1 also renders the shared notation pages and the application syntax page.
    # [WHY] Only the three system trees and generated/ are ours: never prune hand-written pages.
    pages = [p for top in (ONE, TWO, STRICT, DATA) if (site / top).is_dir()
             for p in (site / top).rglob("*.html")]
    for path in pages:
        rel = path.relative_to(site).as_posix()
        if rel in written:
            continue
        tree = rel.split("/")[0]
        if tree == STRICT:
            producer = TWO
        elif tree in (ONE, TWO):
            shared_symbol = rel.startswith(TWO + "/symbols/") and (
                SYMBOLS.get(path.name) == "InNeither" or path.name == "mktd3-application.html")
            producer = ONE if tree == ONE or shared_symbol else TWO
        else:
            producer = TWO if path.name.startswith(("mktd2_", "mktd3_", "nbg_library.", "outline_mktd2.", "outline_mktd3.")) else ONE
        if producer == owner:
            path.unlink()
    retired = site / TWO / "context"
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
