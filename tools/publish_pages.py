"""Publish SML-rendered pages at their canonical assistant-relative URLs.

Renderers use logical URLs while building formulas and proof dependencies. This
last export step resolves those URLs together.

[WHY] The pages of each system live at the site root
(https://obeliskproofassistant.github.io/MKTD1A/entries.html), not under generated/;
generated/ keeps the data files (JSON, text, exports). Logical names are relative to
generated/; physical paths here are relative to the site root (the parent of ROOT).

[WHY] A page at the top of a system tree is stored under its full name
(MKTD1A/MKTD1A_outline.html, unambiguous for tools and agents) and published under its short
name MKTD1A/outline.html, a relative symlink to it in the same directory (so relative links work
from both). Links always use the short name. GitHub Pages dereferences symlinks inside the
repository. Each system's generator publishes its own stage (owner ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE or Metamath).
"""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import sys
import tempfile

import outline_parts
from site_sections import DECISION_SECTIONS, SECTIONS

ONE, TWO = "MKTD1A", "MKTD3"
# [WHY] #8231: the strict MKTD2 shares MKTD3's pedestal and symbols; its pages (MKTD2_html_generator.ML)
# are published under their own tree.
STRICT = "MKTD2"
# ZFCT, NBGT, MKTDS, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath write their record pages at their published addresses <system>/<kind>/<name>.html; they pass unchanged.
MINIMAL = ("ZFCT", "MKTD1B", "NBGT", "MKTDS", "BASE", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
           "ISABELLE",
           "Metamath")
SYSTEMS = (*MINIMAL, ONE, STRICT, TWO)  # the owners of a page tree
KINDS = {"thm": "theorems", "def": "definitions", "axm": "axioms",
         "rul": "rules", "stm": "statements"}
ROLES = Path(__file__).resolve().parents[1] / "program/shared/html/symbol_systems.ML"
SYMBOLS = dict(re.findall(r'\("([^"]+\.html)", \[[^\]]+\], (In\w+)\)', ROLES.read_text()))
ATTR = re.compile(r'(?P<prefix>\b(?:href|src)=")(?P<url>[^"\s<>]+)(?=")')
MARKDOWN = re.compile(r'(\]\()([^()\s]+)(?=\))')
DATA = "generated"
# [WHY] The glossary and the design decisions have one page for each part
# (mathematics, the proof assistants, ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath), glossary/<part>.html and decisions/<part>.html at the site
# root. The MKTD1A generator renders all of them (docs/reference/glossary.txt, docs/decided/decisions.txt). A link to
# the logical name glossary.html means the glossary of the system of the page with the link.
SHARED_PAGES = [f"{kind}/{part}.html" for kind, sections in (("glossary", SECTIONS), ("decisions", DECISION_SECTIONS))
                for part, _ in sections]
TOP_PAGE = re.compile(r'^(NBGT|BASE|MKTD[S23]|MKTD1[AB]|ZFCT|ROCQ|LEAN3|LEAN4|HoTT|DIHoTT|AnTT|HiObTT|CuAgda|SimplexTT|ISABELLE|Metamath)/([^/]+\.html)$')


def stored(target):
    """The file that holds a published page: a top page under its full name, MKTDn/MKTDn_x.html."""
    m = TOP_PAGE.match(target)
    if not m or m[2].startswith(m[1] + "_"):
        return target
    return f"{m[1]}/{m[1]}_{m[2]}"


def physical(target):
    """A route result (relative to generated/) as a path relative to the site root."""
    if target.startswith("../"):
        return target[3:]
    if target.split("/")[0] in SYSTEMS:
        return target
    return f"{DATA}/{target}"


class Layout:
    def __init__(self, report):
        # [WHY] #8217: MKTD1A/entries.html is an index of names. The generators write the address
        # MKTD1A_entries.html#<entry> for an entry; it leads to the page of the entry.
        self.entries = {row["name"] for row in report.get("entries", [])}

    @cache
    def route(self, logical, assistant):
        """Return the physical URL relative to generated/."""
        folder, _, file = logical.rpartition("/")
        stem = file.removesuffix(".html")
        if not file.endswith(".html") or logical.startswith(("../", *(s + "/" for s in SYSTEMS))):
            return logical
        system, _, rest = logical.partition("_")
        if not folder and system in SYSTEMS and rest:
            return f"{system}/{rest}"
        if folder == "symbols":
            # [WHY] MKTD2 has no symbol pages of its own: its symbols are MKTD3's (one pedestal).
            if assistant == STRICT:
                assistant = TWO
            if stem == "index":
                return f"{assistant}/symbols/index.html"
            for prefix, owner in (("mktd1-", ONE), ("mktd3-", TWO)):
                base = file.removeprefix(prefix)
                if base != file and SYMBOLS.get(base) == "InBoth":
                    return f"{owner}/symbols/{base}"
            owner = {"InMKTD1A": ONE, "InMKTD3": TWO}.get(SYMBOLS.get(file), assistant)
            return f"{owner}/symbols/{file}"
        if folder == "proofs":
            kind = stem.partition("_")[0]
            category = KINDS.get(kind, "proofs")
            if stem.startswith("Form"):
                category = "rules"
            elif stem == "defined_symbols":
                category = "definitions"
            return f"{ONE}/{category}/{stem}.html"
        for prefix, system in (("mktd3_record_", TWO), ("mktd2_record_", STRICT)):
            if stem.startswith(prefix):
                name = stem.removeprefix(prefix)
                return f"{system}/{KINDS[name.partition('_')[0]]}/{name}.html"
        if stem.startswith("mktd2_proof_"):
            return f"{STRICT}/proofs/{file.removeprefix('mktd2_proof_')}"
        # [WHY] #8233: MKTD2 has its own pages for the pedestal postulates it contains.
        if stem.startswith("mktd2_postulate_"):
            return f"{STRICT}/postulates/{file.removeprefix('mktd2_postulate_')}"
        for prefix, group in (("mktd3_proof_", "proofs"), ("mktd3_symbol_", "symbols"),
                              ("mktd3_postulate_", "postulates")):
            if stem.startswith(prefix):
                return f"{TWO}/{group}/{file.removeprefix(prefix)}"
        if logical in SHARED_PAGES or folder in ("words/obt", "words/mktds"):       # the words of the proofs: tools/proof_words.py
            return f"../{logical}"
        if logical in ("glossary.html", "decisions.html"):
            # MKTD1B is a second form of the class theory of MKTD1A, not a system: the glossary and decisions of MKTD1A are its own
            return f"../{stem}/{'mktd1' if assistant in ('MKTD1A', 'MKTD1B') else assistant.lower()}.html"
        if logical == "index.html":
            return f"{assistant}/index.html"
        if logical == "symbols.html":
            return f"{TWO if assistant == STRICT else assistant}/symbols/index.html"
        return f"{ONE}/{logical}"

    @cache
    def link(self, url, source, destination, assistant):
        if url.startswith(("#", "/", "?")) or re.match(r'^\w+:', url):
            return url
        path, fragment = re.match(r'^([^?#]*)(.*)$', url).groups()
        logical = posixpath.normpath(posixpath.join(posixpath.dirname(source), path))
        if logical == f"{ONE}_entries.html":
            name = fragment.removeprefix("#")
            if name in self.entries:
                logical, fragment = f"proofs/{name}.html", ""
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
    # MKTD2 and MKTD3 pages link to MKTD1A entries too; their stages use the published report.
    report = next((p for p in (stage / "theory_db.json", root / "theory_db.json") if p.exists()), None)
    layout = Layout(json.loads(report.read_text()) if report else {})
    written = set()
    links = {}  # short name -> stored file (both relative to the site root)
    with tempfile.TemporaryDirectory(dir=site) as temp:
        prepared = Path(temp)
        for path in sorted(stage.rglob("*")):
            if not path.is_file():
                continue
            logical = path.relative_to(stage).as_posix()
            systems = [owner]
            if path.suffix == ".html":
                if logical.startswith("symbols/") and SYMBOLS.get(path.name) == "InBoth":
                    continue
                if logical.startswith("symbols/") and SYMBOLS.get(path.name) == "InNeither":
                    systems = [ONE, TWO]
            for system in systems:
                target = physical(layout.route(logical, system))
                if target in written:
                    raise ValueError(f"Duplicate publication target: {target}")
                written.add(target)
                if stored(target) != target:
                    written.add(stored(target))
                    links[target] = stored(target)
                out = prepared / stored(target)
                out.parent.mkdir(parents=True, exist_ok=True)
                if path.suffix == ".html":
                    system = target.split("/")[0]
                    shared = system not in SYSTEMS  # a page outside the system trees (SHARED_PAGES)
                    html = layout.markup(path.read_text(), logical, target, owner if shared else system)
                    if "data-theory=" not in html and not shared:
                        html = html.replace("<body", f'<body data-theory="{system}"', 1)
                    if logical == f"{owner}_outline.html":
                        # [WHY] a big outline has several pages (decision mktd1/outline-parts)
                        html, *others = outline_parts.checked_split(html, owner)
                        for number, page in enumerate(others, 2):
                            part = f"{owner}/{outline_parts.file_name(owner, number)}"
                            links[part] = stored(part)
                            written |= {part, stored(part)}
                            (prepared / stored(part)).write_text(page)
                    out.write_text(html)
                elif logical == "theory_db.json":
                    out.write_text(layout.report_text(path.read_text()))
                elif path.suffix in {".md", ".txt"}:
                    text = MARKDOWN.sub(lambda m: m[1] + layout.link(m[2], logical, target, owner), path.read_text())
                    out.write_text(text)
                else:
                    shutil.copyfile(path, out)
        for target in sorted(written):
            if target in links:
                continue
            dest = site / target
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.replace(prepared / target, dest)
        for short, full in sorted(links.items()):
            dest = site / short
            want = posixpath.basename(full)
            if dest.is_symlink() and os.readlink(dest) == want:
                continue
            temp_link = dest.with_name(dest.name + ".publish-link")
            if temp_link.is_symlink() or temp_link.exists():
                temp_link.unlink()
            os.symlink(want, temp_link)
            os.replace(temp_link, dest)
    # MKTD1A also renders the shared notation pages and the application syntax page.
    # [WHY] Only the system trees and generated/ are ours: never prune hand-written pages.
    pages = [p for top in (*SYSTEMS, DATA) if (site / top).is_dir()
             for p in (site / top).rglob("*.html")]
    # the data of the derivations of MKTD1A (program/mktd1/site/derivations.ML)
    pages += (site / ONE / "proofs").glob("*.json")
    for path in pages:
        rel = path.relative_to(site).as_posix()
        if rel in written:
            continue
        tree = rel.split("/")[0]
        if tree in (*MINIMAL, STRICT):
            producer = tree
        elif tree in (ONE, TWO):
            shared_symbol = rel.startswith(TWO + "/symbols/") and (
                SYMBOLS.get(path.name) == "InNeither" or path.name == "mktd3-application.html")
            # [WHY] The generator of MKTD2 loads the pedestal and writes the other symbol pages of MKTD3; the pages of MKTD3 are
            # printed from its theory file, without the pedestal.
            producer = ONE if tree == ONE or shared_symbol else STRICT if rel.startswith(TWO + "/symbols/") else TWO
        else:
            producer = (STRICT if path.name.startswith(("mktd2_", "outline_mktd2.", STRICT + "_")) else
                        TWO if path.name.startswith(("mktd3_", "nbg_library.", "outline_mktd3.", TWO + "_")) else ONE)
        if producer == owner:
            path.unlink()
    retired = site / TWO / "context"
    if owner == TWO and retired.is_dir() and not any(retired.iterdir()):
        retired.rmdir()


if __name__ == "__main__":
    # [WHY] tools/regen_site_detached.sh commits these pages next to the system trees; the list
    # stays here (2026-12-10: they were written but not committed, so the site lost them).
    if sys.argv[1:] == ["--shared-paths"]:
        print(" ".join(SHARED_PAGES))
        sys.exit(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("owner", choices=SYSTEMS)
    parser.add_argument("stage", type=Path)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    # [WHY] A full disk while preparing the
    # pages lost a 10-minute render. The stage is kept on any failure, and the message says how
    # to publish it again without Poly/ML; the site is only changed after preparation succeeded.
    try:
        publish(args.owner, args.stage, args.root)
    except (OSError, ValueError) as exc:
        tool = Path(__file__).resolve()
        sys.stderr.write(
            f"publish_pages: publishing {args.owner} failed: {exc}\n"
            f"  retained stage: {args.stage}\n  destination: {args.root}\n"
            f"  retry: python3 {tool} {args.owner} '{args.stage}' '{args.root}'\n")
        sys.exit(1)
    shutil.rmtree(args.stage)
