"""Publish the MKTD1A proof-constructor reference in an exported HTML directory."""

import argparse
import json
from dataclasses import dataclass
from html import escape, unescape
from html.parser import HTMLParser
import os
from pathlib import Path
import re

import constructor_notation as notation

ROOT = Path(__file__).resolve().parents[1]
DATATYPE = Path("program/mktd1/pedestal/typetheory.ML")
AXIOM_TABLE = Path("program/mktd1/pedestal/axiom_table.ML")
AXIOM_ROW = re.compile(r'^ +(row\d [^\n]*\("axm_\w+", "(\w+)",[^\n]*?),?$', re.M)
TOKEN = re.compile(r"\bP[A-Za-z0-9]+_prf\b")
INDEX = "constructors.html"


def filename(name):
    return f"rule_{name}.html"


def declarations():
    """name -> (what declares it, file and line, number of proof premises, text of the declaration)

    The constructors of Prf_p; for PAxiom_prf the rows of the axiom table, which have the names P..._prf on the pages."""
    source = (ROOT / DATATYPE).read_text()
    block = re.search(r"^  \) Prf_p\s*=\s*(.*?)^;", source, re.M | re.S)
    # Keep offsets intact so the source links point at the declaration.
    body = re.sub(r"\(\*.*?\*\)", lambda m: " " * len(m[0]), block[1], flags=re.S)
    result = {}
    for branch in re.finditer(r"(P\w+_prf)\b([^|]*)", body):
        name, args = branch.groups()
        if name == "PAxiom_prf":
            table = (ROOT / AXIOM_TABLE).read_text(encoding="utf-8")
            for row in AXIOM_ROW.finditer(table):
                result[f"P{row[2]}_prf"] = ("AxiomTable.rows", f"{AXIOM_TABLE}:{1 + table.count(chr(10), 0, row.start(1))}", 0, row[1])
            continue
        line = 1 + source.count("\n", 0, block.start(1) + branch.start())
        # a rule with a list of proofs has any number of premises
        arity = None if re.search(r"'Prf_EXPRESSION\s+list", args) else args.count("'Prf_EXPRESSION")
        result[name] = ("Prf_p", f"{DATATYPE}:{line}", arity, " ".join([name, *args.split()]))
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


# [WHY] #8224: write_derivation (mktd1_outline.ML) records, per proof constructor, the
# step with the shortest sequent and its premises, and saves them as data. This step reads that
# file; it does not parse the derivation pages.
EXAMPLES = "MKTD1A_constructor_examples.json"


@dataclass
class Example:
    derivation: str
    place: str
    conclusion: str
    premises: list


def library_examples(directory):
    data = json.loads((directory / EXAMPLES).read_text())
    best, statements = {}, {}
    for rule, record in data.items():
        example = record["example"]
        premises = [(p["derivation"], p["place"]) for p in record["premises"]]
        for p in record["premises"]:
            statements[p["derivation"], p["place"]] = p["sequent"]
        best[rule] = Example(example["derivation"], example["place"], example["sequent"], premises)
    return best, statements


def step_link(name, place):
    label = name if place == "conclusion" else name + ", step " + place.removeprefix("step-")
    return f'<a href="../derivation.html?name={name}#{place}">{escape(label)}</a>'


def library_html(example, statements):
    body = "<h2>Example from a pedestal derivation</h2>"
    for name, place in example.premises:
        premise = notation.formula(statements[name, place], printed=True)
        body += "<p>Premise · " + step_link(name, place) + "</p><pre>" + premise + "</pre>"
    return (body + "<p>Conclusion · " + step_link(example.derivation, example.place) +
            "</p><pre>" + notation.formula(example.conclusion, printed=True) + "</pre>")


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
    source = source.replace("&Gamma; ++ &Delta; is the context", notation.formula("Γ ++ Δ", "InCtx") + " is the context")
    path.write_text(source)


def document(title, body):
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} — MKTD1A</title><link rel="stylesheet" href="../../css/obelisk_pages.css">
<style>main {{max-width: 64rem; margin: auto; padding: 1.5rem}} pre {{white-space: pre-wrap; overflow-wrap: anywhere}} a {{color: var(--accent-blue)}}</style>
</head><body data-theory="MKTD1A"><main>{body}</main></body></html>
'''


def render(directory):
    proofs = directory / "proofs"
    notation.mktd1_symbol_files = {
        path.stem.removeprefix("mktd1-"): path.name
        for path in (directory / "symbols").glob("mktd1-*.html")
    }
    rules, notes = declarations(), {f"P{stem}_prf": rule for stem, rule in notation.RULE.items()}
    if rules.keys() != notes.keys():
        raise ValueError(f"Constructor descriptions and the pedestal disagree: {rules.keys() ^ notes.keys()}")
    for role, (title, reading, sample) in notation.NOTES.items():
        body = (f"<p>{notation.inline(reading, 'InCtx')}</p><h2>Example</h2>"
                f"<p>{notation.inline(sample, 'InCtx')}</p>")
        (proofs / notation.href(role)).write_text(document(title, body))
    link_context_examples(proofs / filename("PInCtx_prf"))
    examples, statements = library_examples(directory)
    links = []
    for name, (datatype, place, arity, text) in rules.items():
        rule = notes[name]
        title = rule.title
        page = filename(name)
        links.append(f'<li><a href="{page}"><code>{name}</code> · {escape(title)}</a></li>')
        if name == "PInCtx_prf":
            continue  # Its two worked examples come directly from write_outline.
        stem = name[1:-4]
        body = f'<p><code>{name}</code> · <a href="{INDEX}">All proof constructors</a></p>'
        schema_html = "\n".join(notation.formula(line, stem) for line in notation.schema_lines(rule.schema))
        linked = set()
        comment = "<br>\n".join(notation.inline(line, stem, linked=linked) for line in rule.comment)
        body += f"<p>{comment}</p><h2>Rule</h2><pre>{schema_html}</pre>"
        if name in examples:
            example = examples[name]
            if arity is not None and len(example.premises) != arity:
                raise ValueError(f"{name}: published example disagrees with pedestal premise count")
            body += library_html(example, statements)
        # the shortest example of a rule with a list of premises has none: show the worked instance too
        if rule.examples and (name not in examples or arity is None):
            body += "<h2>Worked instance</h2><p>" + "<br>\n".join(notation.inline(e[0].upper() + e[1:], stem, linked=linked) for e in rule.examples) + "</p>"
        count = ("any number of proof premises" if arity is None else
                 "1 proof premise" if arity == 1 else f"{arity} proof premises")
        body += (f'<h2>Pedestal declaration</h2><p>{count} · '
                 f'<code>{datatype}</code> in <code>{place}</code></p>'
                 f'<pre>{escape(text)}</pre>')
        (proofs / page).write_text(document(title, body))
    head = ('<nav><a href="../MKTD1A_outline.html">MKTD1A outline</a> · <a href="index.html">Proof pages</a></nav>'
            "<h1>MKTD1A proof constructors</h1>")
    (proofs / INDEX).write_text(document("MKTD1A proof constructors", head + "<ul>" + "".join(links) + "</ul>"))

    index = proofs / "index.html"
    listing = f'<p><a href="{INDEX}">MKTD1A proof constructors</a></p>'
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
