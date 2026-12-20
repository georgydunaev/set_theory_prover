#!/usr/bin/env python3
"""Write docs/generated/MKTD1_SOURCE_SIZES.txt: for each .mktd1 file of program/mktd1/theories/, its size
and the size of the SML library file it translates (program/mktd1/library/<same stem>.ML), PLAN 12.

[WHY] The budget of PLAN 12: a .mktd1 text is not longer than the SML file it replaces; a file over it is a
sign of unfolding (docs/want/plans/PLAN_12_MKTD1_SOURCE.md). Sizes come only from this generator.
Usage: python3 tools/mktd1_source_sizes.py [--check]   (--check: exit 1 if a file is over budget)"""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = os.path.join(ROOT, "program", "mktd1", "theories")
LIBRARY = os.path.join(ROOT, "program", "mktd1", "library")
OUT = os.path.join(ROOT, "docs", "generated", "MKTD1_SOURCE_SIZES.txt")


def rows():
    for name in sorted(os.listdir(THEORIES)):
        if name.endswith(".mktd1"):
            stem = name[: -len(".mktd1")]
            sml = os.path.join(LIBRARY, stem + ".ML")
            src = os.path.getsize(os.path.join(THEORIES, name))
            yield name, src, (os.path.getsize(sml) if os.path.exists(sml) else None)


def main():
    lines = ["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd1_source_sizes.py",
             "The .mktd1 files of program/mktd1/theories/ and the SML library files they translate, in bytes (PLAN 12).",
             "Budget: the .mktd1 file is not longer than the SML file.", ""]
    over = []
    total_src = total_sml = 0
    for name, src, sml in rows():
        if sml is None:
            lines.append(f"{name:40} {src:7}   no SML file")
            continue
        total_src += src
        total_sml += sml
        verdict = "within budget" if src <= sml else "OVER BUDGET"
        if src > sml:
            over.append(name)
        lines.append(f"{name:40} {src:7} of {sml:7} ({100 * src // sml:3}%)  {verdict}")
    if total_sml:
        lines += ["", f"{'total':40} {total_src:7} of {total_sml:7} ({100 * total_src // total_sml:3}%)"]
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
    if "--check" in sys.argv and over:
        sys.exit(1)


if __name__ == "__main__":
    main()
