#!/usr/bin/env python3
"""Which definitions of texts/ have an example, and which have none. Reads the sources; checks no proof.

  python3 tools/definition_examples.py [FOLDER or FILE ...]             # one line for each file: how many of each kind
  python3 tools/definition_examples.py --missing [FOLDER or FILE ...]   # the definitions with no example at all
  python3 tools/definition_examples.py --prose [FOLDER or FILE ...]     # those whose examples are comments only, which no program checks

An example is a block `Example NAME of DEFINITION : A := PROOF ;` or `Counterexample ...`, in the file of the definition or in one that uses it,
or a line "# Example:" or "# Counterexample:" above the definition. A definition is a Type or Const block or an abbreviation of a type, a
formula or a term. Theorems, abbreviations of proofs and the examples themselves need no example.
[WHY] A list and no refusal: decision mktd3/examples.
"""
import argparse
import os
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools import theory_files  # noqa: E402

BLOCK = re.compile(r"^[ \t]*(Type|Const|abbrev(?:Type|Fm|Term)|Example|Counterexample)[ \t]+([^\s:();]+)(?:[ \t]+of[ \t]+([^\s:();]+))?")
PROSE = re.compile(r"#\s*(?:Example|Counterexample):")


def blocks(text):
    """[(word, name, the definition that an example is of, whether prose examples stand above, line)]"""
    found, prose = [], False
    for number, line in enumerate(text.split("\n"), 1):
        if line.lstrip().startswith("#"):
            prose = prose or bool(PROSE.match(line.lstrip()))
            continue
        m = BLOCK.match(line)
        if m:
            found.append((m[1], m[2], m[3], prose, number))
        prose = False
    return found


def examples(text):
    """[(Example or Counterexample, name, its definition)]"""
    return [(word, name, of) for word, name, of, _, _ in blocks(text) if of and word in ("Example", "Counterexample")]


def survey(paths, texts):
    """(path -> [(definition, line, its checked examples, whether it has prose)], [the examples of something that is no definition]).
    paths: the files asked about; texts: every file in which an example may stand."""
    files, checked, wrong, definitions = theory_files.Files(), {}, [], {}

    def defined(path):
        if path not in definitions:
            with open(path, encoding="utf-8") as f:
                definitions[path] = [(n, line, prose) for word, n, of, prose, line in blocks(f.read()) if word not in ("Example", "Counterexample")]
        return definitions[path]
    for path in texts:
        with open(path, encoding="utf-8") as f:
            own = examples(f.read())
        if not own:
            continue
        for word, name, of in own:
            home = [p for p in files.closure(path) if of in {n for n, _, _ in defined(p)}]
            if home:
                checked.setdefault((home[-1], of), []).append((word, name))
            else:
                wrong.append(f"{os.path.relpath(path, REPO)}: {word} {name} of {of}, which is no definition")
    return {p: [(n, line, checked.get((os.path.realpath(p), n), []), prose) for n, line, prose in defined(p)] for p in paths}, wrong


def main():
    parser = argparse.ArgumentParser(description="Which definitions of texts/ have an example.")
    parser.add_argument("places", nargs="*", help="folders of texts/, or files")
    parser.add_argument("--missing", action="store_true")
    parser.add_argument("--prose", action="store_true")
    args = parser.parse_args()
    everything = sorted((REPO / "texts").rglob("*.obt"))
    asked = [p for place in args.places for p in ([Path(place).resolve()] if place.endswith(".obt") else sorted((REPO / "texts" / place).rglob("*.obt")))]
    if args.places and not asked:
        sys.exit("definition_examples: no theory file there")
    try:
        found, wrong = survey([str(p) for p in asked or everything], [str(p) for p in everything])
    except theory_files.UseError as e:
        sys.exit(f"definition_examples: {e}")
    total = [0, 0, 0]
    for path, rows in found.items():
        shown = os.path.relpath(path, REPO)
        for name, line, checked, prose in rows:
            if args.missing and not checked and not prose or args.prose and prose and not checked:
                print(f"{shown}:{line} {name}")
        count = [sum(bool(c) for _, _, c, _ in rows), sum(p and not c for _, _, c, p in rows), sum(not c and not p for _, _, c, p in rows)]
        total = [a + b for a, b in zip(total, count)]
        if rows and not (args.missing or args.prose):
            print(f"{shown}: {count[0]} checked, {count[1]} in comments only, {count[2]} without")
    print(f"{sum(total)} definitions: {total[0]} with a checked example, {total[1]} with examples in comments only, {total[2]} without an example")
    if wrong:
        sys.exit("\n".join(wrong))


if __name__ == "__main__":
    main()
