#!/usr/bin/env python3
"""The names that theory files declare, and which of them another text declares too. Seconds, without Poly/ML.

    python3 tools/theory_names.py FILE.obt ...    # exit 1 if a theorem or an axiom has the name of a symbol

- the name of a symbol for a theorem or an axiom, or the other way round: an error (decision systems/rule-and-symbol-names)
- a name that a file of texts/ declares which FILE neither uses nor is used by: allowed, but no file can use both. Rename the
  newer one if they may ever be used together.

tools/check_texts.py says the same of the files that it is given. [WHY] The type checker sees a file with those it uses, so it
finds such a name only on the day when a third file uses both; in December 2026 that was after the merge, and up to
three pull requests in a row broke `main` with it.
"""
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import theory_files  # noqa: E402

DECLARATION = re.compile(r"^(Type|Const|Axm|Thm|Schema|Example|Counterexample|abbrev\w+|Admissible\w+|axiom|definition|(?:term )?theorem)\s+([^\s:({]+)", re.M)


def theory_names(paths):
    """(names of axioms and theorems, names of symbols) of .obt and .mktd3 files, each with the file that declares it first"""
    statements, symbols = {}, {}
    for path in paths:
        source = re.sub(r"#.*", "", path.read_text(encoding="utf-8"))
        for word, name in DECLARATION.findall(source):
            to = symbols if word in ("Type", "Const", "definition", "AdmissibleConst") or (word.startswith("abbrev") and word != "abbrevPrf") else statements
            # a file X_model.obt declares the symbols of X.obt again, some as abbreviations of proofs
            if to is symbols or not path.name.endswith("_model.obt"):
                to.setdefault(name, path.name)
        for block in re.findall(r"^(?:Type|Const)\s.*?^\s*End\s*;", source, re.M | re.S):
            for name in re.findall(r"\|-\s*\(*([^\s():;]+)", block):     # the symbols that the rules are about
                symbols.setdefault(name, path.name)
    return statements, symbols


def library():
    """The files whose names are kept apart: the MKTD3 theories and the texts built on them."""
    return [*sorted((ROOT / "program/mktd3/theories").glob("*.mktd3")), *sorted((ROOT / "texts").glob("*/*.obt"))]


def report(paths, files=None):
    """(errors, warnings) on the names of the given files of texts/, one line each"""
    files = files or theory_files.Files()
    named = {path.resolve(): theory_names([path]) for path in library()}

    def used(path):
        try:
            return {Path(p) for p in files.closure(str(path))}
        except theory_files.UseError:    # reported by the check of the file
            return {path}
    errors, warnings = [], []
    for path in dict.fromkeys(Path(p).resolve() for p in paths):
        if path not in named:
            continue
        shown, (statements, symbols), together = os.path.relpath(path, ROOT), named[path], used(path)
        for other, (their_statements, their_symbols) in named.items():
            wrong = set(statements) & set(their_symbols) | set(symbols) & set(their_statements)
            errors += [f"{shown}: {name} names a symbol and a statement, see {os.path.relpath(other, ROOT)}" for name in sorted(wrong)]
            twice = (set(statements) | set(symbols)) & (set(their_statements) | set(their_symbols)) - wrong
            if twice and other not in together and path not in used(other):
                warnings.append(f"{shown}: cannot be used together with {os.path.relpath(other, ROOT)}, both declare {', '.join(sorted(twice))}")
    return errors, warnings


if __name__ == "__main__":
    if not sys.argv[1:]:
        sys.exit(__doc__)
    found, doubled = report(sys.argv[1:])
    print("\n".join([f"error: {line}" for line in found] + [f"note: {line}" for line in doubled] or ["no name is declared elsewhere"]))
    sys.exit(1 if found else 0)
