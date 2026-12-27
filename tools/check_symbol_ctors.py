#!/usr/bin/env python3
"""Gate check (#8102 item 6): every pedestal constructor or helper cited in the hand-written symbol
metadata must be defined in the pedestal sources. Check the class and truth constructors
in the reader-facing symbol descriptions as well.

[WHY] SML has no reflection, so the per-symbol constructor strings cannot be produced from the
datatypes at run time. This check reads the datatype sources instead and fails the gate when a
cited name does not exist (EFun, EIfDep, ELet, EQuote were once cited without existing).
"""
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
REGISTRY = REPO / "program" / "mktd1/site/symbol_ontology_registry.ML"
SOURCES = [
    "program/mktd1/pedestal/typetheory.ML",
    "program/mktd3/pedestal/dependent_syntax.ML",
    "program/mktd1/pedestal/01_core_ast.ML",
    "program/mktd1/pedestal/02_globvars.ML",
]
# Tokens of the citation shape that are English or notation in the prose, not SML names.
PROSE = {"CIF", "ELSE", "EXP", "PA", "FI", "FACTBOOK", "FFI", "FV", "CH"}
CITED = re.compile(r"\b(?:Cp|Tp|Ip|Ap|Op|Ty|Ctx|Lo|H|E|X|P|F|C)[A-Z][A-Za-z0-9_]*\b")
DEFINED = [
    re.compile(r"(?:\||=)\s*([A-Z][A-Za-z0-9_]*)\b"),          # datatype constructors
    re.compile(r"\b(?:val|fun)\s+([A-Z][A-Za-z0-9_]*)\b"),     # aliases (HPFFI, FFFI, ...)
    re.compile(r"\bdatatype\s+(?:\([^)]*\)\s*|'\w+\s+)?([A-Za-z][A-Za-z0-9_]*)"),
    re.compile(r"\btype\s+(?:\([^)]*\)\s*|'\w+\s+)?([A-Za-z][A-Za-z0-9_]*)"),
]


def strip_comments(text: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("*)", i) and depth:
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def main() -> int:
    defined = set()
    for rel in SOURCES:
        src = strip_comments((REPO / rel).read_text(encoding="utf-8"))
        for pat in DEFINED:
            defined.update(pat.findall(src))
    strings = re.findall(r'"((?:[^"\\]|\\.)*)"', REGISTRY.read_text(encoding="utf-8"))
    cited = {t for s in strings for t in CITED.findall(s)} - PROSE
    pages = strip_comments((REPO / "program/mktd1/site/symbol_pages.ML").read_text(encoding="utf-8"))
    literals = re.findall(r'"((?:[^"\\]|\\.)*)"', pages)
    cited.update(name for literal in literals for name in re.findall(r"\b(?:CH|Cp|Tp)[A-Z]\w*", literal))
    missing = sorted(cited - defined)
    if missing:
        print("Symbol documentation cites names absent from the pedestal sources:")
        for name in missing:
            print("  " + name)
        return 1
    print(f"OK: {len(cited)} cited pedestal names all defined")
    return 0


if __name__ == "__main__":
    sys.exit(main())
