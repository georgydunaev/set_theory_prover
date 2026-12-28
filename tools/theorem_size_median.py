#!/usr/bin/env python3
"""The median size of a theorem in each system, and the statements above FACTOR times that median.

Theorems are the rows Thm, ThmSch and Lem of an outline; theorems, definitions and axioms are compared with their median.
The size is that of tools/check_statement_sizes.py (symbols).

usage: python3 tools/theorem_size_median.py [GENERATED_DIR] [--list]     --list: also the large statements, with sizes"""
from pathlib import Path
from statistics import median
import sys

import check_statement_sizes as sizes
from site_sections import SECTIONS

THEOREMS = {"Thm", "ThmSch", "Lem"}
STATEMENTS = THEOREMS | {"Def", "Axm", "AxmSch", "Pst"}
FACTOR = 3


def by_system(measured):
    """{system: [(size, kind, name)]}, in the order of the site; behind them MKTD1B, which has data but no section of its own"""
    found = {title: [] for _, title in SECTIONS}
    for system, kind, name, n in measured:
        if kind in STATEMENTS:
            found.setdefault(system, []).append((n, kind, name))
    return {system: rows for system, rows in found.items() if rows}


def summary(rows, factor=FACTOR):
    """(number of theorems, their median, the statements above factor times the median, the largest first)"""
    theorems = [n for n, kind, _ in rows if kind in THEOREMS]
    middle = median(theorems)
    return len(theorems), middle, sorted((r for r in rows if r[0] > factor * middle), key=lambda r: (-r[0], r[2]))


def main():
    arguments = [a for a in sys.argv[1:] if a != "--list"]
    generated = Path(arguments[0]) if arguments else sizes.REPO.parent / "obeliskproofassistant.github.io/generated"
    print(f"{'system':8}{'theorems':>10}{'median':>8}{'largest':>9}   above {FACTOR} x median")
    for system, rows in by_system(sizes.statements(generated)).items():
        count, middle, large = summary(rows)
        largest = max(n for n, kind, _ in rows if kind in THEOREMS)
        few = sum(kind in THEOREMS for _, kind, _ in large)
        print(f"{system:8}{count:>10}{middle:>8g}{largest:>9}   {few} theorems, {len(large) - few} definitions and axioms")
        if "--list" in sys.argv:
            for n, kind, name in large:
                print(f"    {n:>6}  {kind:5}{name}")


if __name__ == "__main__":
    main()
