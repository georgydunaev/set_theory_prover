#!/usr/bin/env python3
"""List the theorems with the longest proofs in every system, measured in the sources; nothing is checked or loaded.

  python3 tools/long_proofs.py [--rows N] [SYSTEM or FOLDER or FILE ...]     # the N longest of each system (default 15)
  python3 tools/long_proofs.py --median                                      # one line for each system

Columns: size    symbols of the proof as it is written, without comments
         again   symbols that would go if its costliest repeated subterm were written once (only for terms in parentheses)
         all     symbols that would go if every repeated subterm of 8 or more symbols were written once
         name, file:line
[WHY] The source is measured, not the proof certificate: a reader reads the source, and it is there without a run of
Poly/ML. A proof written in Standard ML is one `val` of a library file, so there the numbers also count helper values and
functions; read the place before calling it a theorem. Generated files are left out: shorten what they are made from.
"""
import argparse
import collections
import glob
import os
import re
import statistics
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SHORTEST = 8                                                    # symbols of a subterm that is worth a name
TOKEN = re.compile(r'"(?:[^"\\\n]|\\.)*"|[\w\']+|:=|->|=>|-->|<->|/\\|\\/|[^\w\s]')
SML_COMMENT = re.compile(r"\(\*.*?\*\)", re.S)
LINE_COMMENT = re.compile(r"#[^\n]*")
GENERATED = re.compile(r"GENERATED FILE|[Gg]enerated (by|from)|Written by tools/|_in_l\.obt$")

# format -> a proof: its name, and the text that is measured
# [WHY] A block of a theory file ends at its semicolon, not at the next line that begins with a keyword: `let` and `open` stand in proofs, too.
OBT = re.compile(r"^[ \t]*(?:Schema|Thm|Example|Counterexample)[ \t]+([\w']+)([^;]*)", re.M)
MKTD3 = re.compile(r"^(?:term )?theorem[ \t]+([\w']+)(.*?)(?=^(?:term|theorem|abbrev\w*|section|definition|use|lemma)\b|\Z)", re.M | re.S)
QED = re.compile(r"^(?:lemma|theorem|scheme)[ \t]+([\w']+)(.*?)^qed\b", re.M | re.S)
STEPS = re.compile(r"^lemma[ \t]+([\w']+)(.*?)(?=^(?:lemma|def|use|theorem)\b|\Z)", re.M | re.S)
# a proof is a reason after `by`, or lines between `proof` and `qed`
LINES = re.compile(r"^(?:lemma|theorem)[ \t]+([\w']+)(.*?)(?=^(?:lemma|theorem|use|axiom|define|predicate)\b|\Z)", re.M | re.S)
SML = re.compile(r"^([ \t]*)val[ \t]+([\w']+)[^=\n]*=(.*?)(?=^(?!\1[ \t])[ \t]*(?:val|fun|and|end|in|local|structure|open|type|datatype|exception)\b|\Z)", re.M | re.S)

SOURCES = [                                                     # system, files, format
    ("MKTD1A", ["program/mktd1/theories/*.mktd1"], "qed"),
    ("MKTD1A", ["program/mktd1/library/*.ML", "program/mktd1/tactics/*.ML"], "sml"),
    ("MKTD3", ["program/mktd3/theories/*.mktd3"], "mktd3"),
    ("MKTD3", ["program/mktd3/library/*.ML"], "sml"),
    ("MKTDS", ["program/mktds/*.mktds"], "qed"),
    ("MKTDS", ["program/mktds/*.ML"], "sml"),
    ("BASE", ["program/base/theories/*.base"], "lines"),
    ("BASE", ["program/base/*.ML"], "sml"),
    ("NBGT", ["program/nbgt/*.nbgt"], "lines"),
    ("NBGT", ["program/nbgt/*.ML"], "sml"),
    ("ZFCT", ["texts/continuum_hypothesis/*.steps"], "steps"),
    ("texts", ["texts/**/*.obt"], "obt"),
    ("checkers", ["program/obt/checkers/*.obt"], "obt"),
    ("theories", ["program/**/*.obt"], "obt"),
]


def symbols(text):
    return TOKEN.findall(text)


def savings(tokens):
    """(symbols saved by one name for the costliest repeated subterm, by a name for each repeated subterm)"""
    # Each subterm gets the number of its shape, so that long texts are not compared.
    shapes, size, inner, stack = {}, {}, {}, [[]]
    for t in tokens:
        if t == "(":
            stack.append([])
        elif t == ")" and len(stack) > 1:
            parts = tuple(stack.pop())
            n = shapes.setdefault(parts, len(shapes))
            if n not in size:
                size[n] = 2 + sum(size[p] if isinstance(p, int) else 1 for p in parts)
                inner[n] = [p for p in parts if isinstance(p, int)]
            stack[-1].append(n)
        else:
            stack[-1].append(t)
    top = [p for level in stack for p in level]
    count = collections.Counter(p for p in top if isinstance(p, int))
    for n in sorted(size, reverse=True):           # a subterm has a smaller number than the term around it
        for p in inner[n]:
            count[p] += count[n]
    long = [n for n in size if size[n] >= SHORTEST]

    def shared(parts):                             # a long subterm is written as its name
        return sum((1 if size[p] >= SHORTEST else size[p]) if isinstance(p, int) else 1 for p in parts)
    # a term that occurs once needs no name: it is written in its place
    named = shared(top) + sum(2 + shared(parts) - (count[n] == 1) for parts, n in shapes.items() if size[n] >= SHORTEST)
    best = max(((count[n] - 1) * (size[n] - 1) for n in long), default=0)
    return best, len(tokens) - named


def proof_of(kind, text):
    """The proof in the text of a theorem: what follows := or the word proof; all of an SML value."""
    if kind in ("obt", "mktd3"):
        return text.partition(":=")[2]
    if kind == "qed":
        return re.split(r"^proof\b", text, maxsplit=1, flags=re.M)[-1]
    if kind == "lines":
        return re.split(r"\bproof\b|\bby\b", text, maxsplit=1)[-1]
    if kind == "steps":
        return text.partition("|-")[2].partition("\n")[2]
    return text


def proofs(path, kind):
    """(size, one name, all names, name, line) for each proof of a file"""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    if GENERATED.search(text[:400]) or GENERATED.search(path):
        return
    comment = SML_COMMENT if kind == "sml" else LINE_COMMENT
    text = comment.sub(lambda m: re.sub(r"[^\n]", " ", m.group()), text)           # the lines keep their numbers
    pattern = {"obt": OBT, "mktd3": MKTD3, "qed": QED, "steps": STEPS, "lines": LINES, "sml": SML}[kind]
    for m in pattern.finditer(text):
        name, body = (m.group(2), m.group(3)) if kind == "sml" else (m.group(1), m.group(2))
        tokens = symbols(proof_of(kind, body))
        if tokens:
            yield len(tokens), tokens, name, text.count("\n", 0, m.start(0)) + 1 + (text[m.start(0)] == "\n")


def measured(wanted):
    """{system: [(size, tokens, name, place)]}, the longest first; wanted: systems, folders or files, or nothing for all"""
    found, seen = collections.OrderedDict(), set()
    for system, patterns, kind in SOURCES:
        for pattern in patterns:
            for path in sorted(glob.glob(os.path.join(REPO, pattern), recursive=True)):
                place = os.path.relpath(path, REPO)
                if place in seen or wanted and not any(w == system or place == w or place.startswith(w.rstrip("/") + "/") for w in wanted):
                    continue
                seen.add(place)
                part = place.split("/")[1] if system == "texts" else system
                for size, tokens, name, line in proofs(path, kind):
                    found.setdefault(part, []).append((size, tokens, name, f"{place}:{line}"))
    return {system: sorted(rows, key=lambda r: (-r[0], r[3])) for system, rows in found.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("where", nargs="*")
    parser.add_argument("--rows", type=int, default=15)
    parser.add_argument("--median", action="store_true")
    a = parser.parse_args()
    found = measured([os.path.relpath(w, REPO) if os.path.exists(w) else w for w in a.where])
    if not found:
        sys.exit("No proof found there.")
    for system, rows in found.items():
        sizes = [r[0] for r in rows]
        print(f"{system}: {len(rows)} proofs, median {statistics.median(sizes):g} symbols, longest {sizes[0]}, all {sum(sizes)}")
        if not a.median:
            for size, tokens, name, place in rows[:a.rows]:
                one, every = savings(tokens)
                print(f"  {size:7} {one:7} {every:7}  {name}  {place}")


if __name__ == "__main__":
    main()
