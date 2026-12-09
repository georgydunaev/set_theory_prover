"""Publish the MKTD1 proof-constructor reference in an exported HTML directory."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from html import escape, unescape
from html.parser import HTMLParser
import os
from pathlib import Path
import re

import constructor_notation as notation

ROOT = Path(__file__).resolve().parents[1]
DATATYPE = Path("program/types/typetheory.ML")
TOKEN = re.compile(r"\bP[A-Za-z0-9]+_prf\b")
INDEX = "constructors.html"


def filename(name):
    return "rule_in_context.html" if name == "PInCtx_prf" else f"rule_{name}.html"


def declarations():
    source = (ROOT / DATATYPE).read_text()
    block = re.search(r"^  \) Prf_p\s*=\s*(.*?)^;", source, re.M | re.S)
    # Keep offsets intact so the source links point at the declaration.
    body = re.sub(r"\(\*.*?\*\)", lambda m: " " * len(m[0]), block[1], flags=re.S)
    result = {}
    for branch in re.finditer(r"(P\w+_prf)\b([^|]*)", body):
        name, args = branch.groups()
        line = 1 + source.count("\n", 0, block.start(1) + branch.start())
        result[name] = (line, args.count("'Prf_EXPRESSION"), " ".join(args.split()))
    return result


def descriptions():
    result = {}
    for row in (ROOT / "docs/proof_constructors.tsv").read_text().splitlines():
        if row and not row.startswith("#"):
            stem, title, schema, reading, *sample = row.split("\t")
            result[f"P{stem}_prf"] = title, schema, reading, sample
    return result


class LinkText(HTMLParser):
    """Edit only visible text, retaining the original HTML and entity spelling."""

    def __init__(self, source, prefix, names):
        super().__init__(convert_charrefs=False)
        self.prefix = prefix
        self.names = names
        self.ignore = 0
        self.edits = []
        self.line_starts = [0] + [m.end() for m in re.finditer("\n", source)]

    def handle_starttag(self, tag, attrs):
        if tag in {"a", "head", "script", "style", "textarea"}:
            self.ignore += 1

    def handle_endtag(self, tag):
        if tag in {"a", "head", "script", "style", "textarea"}:
            self.ignore -= 1

    def handle_data(self, data):
        if self.ignore or "_prf" not in data:
            return
        line, column = self.getpos()
        offset = self.line_starts[line - 1] + column
        for match in TOKEN.finditer(data):
            name = match[0]
            if name in self.names:
                link = f'<a href="{self.prefix}/{filename(name)}">{name}</a>'
                self.edits.append((offset + match.start(), offset + match.end(), link))


def link_text(path, source, proofs, names):
    parser = LinkText(source, os.path.relpath(proofs, path.parent), names)
    parser.feed(source)
    parser.close()
    if parser.edits:
        pieces = []
        start = 0
        for left, right, replacement in parser.edits:
            pieces.extend([source[start:left], replacement])
            start = right
        pieces.append(source[start:])
        path.write_text("".join(pieces))


# write_derivation emits one numbered list item per distinct kernel inference.
# Its numbered premise links can also point into another theorem's derivation.
ROW = re.compile(r'<li id="(step-\d+)"><code>(.*?)</code>(.*?)<pre>(.*?)</pre></li>', re.S)


@dataclass
class Example:
    page: str
    step: str
    conclusion: str
    premises: list


def library_examples(proofs):
    best = {}
    for page in sorted(proofs.glob("*_derivation.html")):
        for step, label, refs, conclusion in ROW.findall(page.read_text()):
            name = TOKEN.search(re.sub("<[^>]+>", "", label))
            if not name or (name[0] in best and len(conclusion) >= len(best[name[0]].conclusion)):
                continue
            premises = []
            # A premise cited by name links to the conclusion (last step) of its own page.
            for target, anchor in re.findall(r'href="([^"#]*)#(step-\d+|conclusion)"', refs):
                premises.append((target or page.name, anchor))
            best[name[0]] = Example(page.name, step, conclusion, premises)

    needed = defaultdict(set)
    for example in best.values():
        for page, step in example.premises:
            needed[page].add(step)
    statements = {}
    for page, steps in needed.items():
        rows = ROW.findall((proofs / page).read_text())
        for step, _, _, conclusion in rows:
            if step in steps:
                statements[page, step] = conclusion
        if "conclusion" in steps and rows:
            statements[page, "conclusion"] = rows[-1][3]
    return best, statements


def step_link(page, step):
    name = page.removesuffix("_derivation.html")
    label = name if step == "conclusion" else name + ", step " + step.removeprefix("step-")
    return f'<a href="{page}#{step}">{escape(label)}</a>'


def library_html(example, statements):
    body = "<h2>Example from a kernel derivation</h2>"
    for page, step in example.premises:
        premise = notation.formula(unescape(statements[page, step]), printed=True)
        body += "<p>Premise · " + step_link(page, step) + "</p><pre>" + premise + "</pre>"
    return (body + "<p>Conclusion · " + step_link(example.page, example.step) +
            "</p><pre>" + notation.formula(unescape(example.conclusion), printed=True) + "</pre>")


def link_context_examples(path):
    # This page is written by the SML exporter. Its pre blocks are sequents,
    # and its marked code spans contain the contexts appended in the examples.
    source = path.read_text()

    def linked(match):
        tag, content = match.groups()
        text = unescape(re.sub(r"</?a\b[^>]*>", "", content))
        body = notation.formula(text, "InCtx", printed="——" not in text)
        return f"<pre>{body}</pre>" if tag == "pre" else f"<mark><code>{body}</code></mark>"

    source = re.sub(r"<(pre|mark><code)>(.*?)</(?:pre|code></mark)>", linked, source, flags=re.S)
    source = source.replace("Here ++ concatenates", "Here " + notation.formula("++") + " concatenates")
    path.write_text(source)


def document(title, body):
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} — MKTD1</title><link rel="stylesheet" href="../obelisk_pages.css">
<style>main {{max-width: 64rem; margin: auto; padding: 1.5rem}} pre {{white-space: pre-wrap; overflow-wrap: anywhere}} a {{color: var(--accent-blue)}}</style>
</head><body data-theory="MKTD1"><main><nav><a href="../outline_mktd1.html">MKTD1 outline</a> · <a href="index.html">Proof pages</a></nav>
<h1>{escape(title)}</h1>{body}</main></body></html>
'''


def render(directory):
    proofs = directory / "proofs"
    notation.mktd1_symbol_files = {
        path.stem.removeprefix("mktd1-"): path.name
        for path in (directory / "symbols").glob("mktd1-*.html")
    }
    rules, notes = declarations(), descriptions()
    if rules.keys() != notes.keys():
        raise ValueError(f"Constructor descriptions and Prf_p disagree: {rules.keys() ^ notes.keys()}")
    for role, (title, reading, sample) in notation.NOTES.items():
        body = (f"<p>{notation.inline(reading, 'InCtx')}</p><h2>Example</h2>"
                f"<p>{notation.inline(sample, 'InCtx')}</p>")
        (proofs / notation.href(role)).write_text(document(title, body))
    link_context_examples(proofs / filename("PInCtx_prf"))
    examples, statements = library_examples(proofs)
    links = []
    for name, (line, arity, args) in rules.items():
        title, schema, reading, sample = notes[name]
        page = filename(name)
        links.append(f'<li><a href="{page}"><code>{name}</code> · {escape(title)}</a></li>')
        if name == "PInCtx_prf":
            continue  # Its two worked examples come directly from write_outline.
        stem = name[1:-4]
        body = f'<p><code>{name}</code> · <a href="{INDEX}">All proof constructors</a></p>'
        schema_html = escape(schema) if stem in {"KernelDef", "BinderDef", "Thm"} else notation.formula(schema, stem)
        body += f"<p>{notation.inline(reading, stem)}</p><h2>Rule</h2><pre>{schema_html}</pre>"
        if name in examples:
            example = examples[name]
            if len(example.premises) != arity:
                raise ValueError(f"{name}: published example disagrees with kernel premise count")
            body += library_html(example, statements)
        elif sample:
            body += "<h2>Worked instance</h2><p>" + notation.inline(sample[0], stem) + "</p>"
        count = "1 proof premise" if arity == 1 else f"{arity} proof premises"
        body += (f'<h2>Kernel declaration</h2><p>{count} · '
                 f'<a href="../BUILD.json" data-build-source="typetheory.ML" data-source-line="{line}">'
                 'Prf_p in typetheory.ML</a></p>'
                 f'<pre>{escape((name + " " + args).rstrip())}</pre>'
                 '<script defer src="../../js/build_sources.js"></script>')
        (proofs / page).write_text(document(title, body))
    (proofs / INDEX).write_text(document("MKTD1 proof constructors", "<ul>" + "".join(links) + "</ul>"))

    index = proofs / "index.html"
    listing = f'<p><a href="{INDEX}">MKTD1 proof constructors</a></p>'
    source = index.read_text()
    if listing not in source:
        index.write_text(source.replace("<main>", "<main>" + listing, 1))
    owned = {filename(name) for name in rules} | {INDEX}
    for path in directory.rglob("*.html"):
        if path.parent == proofs and path.name in owned:
            continue
        source = path.read_text()
        if "_prf" in source:
            link_text(path, source, proofs, rules)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    render(parser.parse_args().generated.resolve())
