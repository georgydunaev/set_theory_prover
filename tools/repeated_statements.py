#!/usr/bin/env python3
"""List the theorems and definitions of texts/ that have the same statement up to the names of bound variables.

  python3 tools/repeated_statements.py        # to standard output, those with the longest repeated proofs first

Each line: the characters that the copies take, then
  uses    a file with one copy already uses the file of another: remove that copy and cite the other
  apart   no file uses another: move one copy to a file that both use
and the copies. Left out: generated files (*_in_l.obt), and models, which repeat rules on purpose (*_model.obt).
"""
import collections
import glob
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import theory_files  # noqa: E402

BLOCK = re.compile(r"^(Thm|Schema|Def|abbrev\w*)\s+([\w']+)(.*?)(?=^[A-Za-z#]|\Z)", re.M | re.S)
SHORTEST = 14       # symbols: below that, statements are equal by chance


def statement(kind, body):
    """The symbols of the statement, or of a whole definition, with bound variables numbered."""
    body = re.sub(r"#.*", "", body)
    symbols = re.findall(r"[\w']+|[^\w\s]", body if kind != "Schema" and kind != "Thm" else body.split(":=")[0])
    number = {}
    for i, s in enumerate(symbols):
        if s == "(":
            j = i + 1
            while j < len(symbols) and re.fullmatch(r"[\w']+", symbols[j]):
                j += 1
            if i + 1 < j < len(symbols) and symbols[j] == ":":
                for name in symbols[i + 1:j]:
                    number.setdefault(name, f"#{len(number)}")
    return tuple(number.get(s, s) for s in symbols)


def main():
    files, copies, used = theory_files.Files(), collections.defaultdict(set), {}
    for path in sorted(glob.glob(os.path.join(REPO, "texts", "**", "*.obt"), recursive=True)):
        if path.endswith(("_in_l.obt", "_model.obt")):
            continue
        used[path] = {os.path.realpath(p) for p in files.closure(path)}
        with open(path, encoding="utf-8") as f:
            own = set(re.findall(r"^\s*(?:Thm|Schema|Example|Counterexample|Def|abbrev\w*)\s+([\w']+)", f.read(), re.M))
        # the whole text has the local notation written out, so statements of two files can be compared
        for kind, name, body in BLOCK.findall(files.whole(path)):
            if name in own:
                key = statement(kind, body)
                if len(key) >= SHORTEST:
                    copies[kind.startswith("abbrev") or kind == "Def", key].add((path, name, len(body)))
    rows = []
    for (definition, _), found in copies.items():
        if len({c[:2] for c in found}) > 1:
            paths = {c[0] for c in found}
            relation = "uses" if any(os.path.realpath(a) in used[b] for a in paths for b in paths if a != b) else "apart"
            sizes = [c[2] for c in found]
            rows.append((sum(sizes) - max(sizes), "definition" if definition else "theorem", relation,
                         ", ".join(f"{os.path.relpath(p, REPO)}: {n}" for p, n, _ in sorted(found))))
    for size, what, relation, names in sorted(rows, reverse=True):
        print(f"{size:6}  {what:10}  {relation:5}  {names}")
    print(f"{len(rows)} statements are written more than once")


if __name__ == "__main__":
    main()
