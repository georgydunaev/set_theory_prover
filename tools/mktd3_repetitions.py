#!/usr/bin/env python3
"""List the repeated patterns of the MKTD3 library (decision mktd3/no-repetition, #8441).

  python3 tools/mktd3_repetitions.py   # writes docs/generated/MKTD3_REPETITIONS.txt

program/mktd3/theories/repetitions.ML reads program/mktd3/theories/library.nbg and the files it uses as
they are written (abbreviations not expanded) and lists every pattern of 6 or more symbols that occurs
twice or more; the goal of the decision is met when the report lists none.
"""
import os
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
import obelisk_cli as cli  # noqa: E402

MODULES = [
    "shared/libs/unicodedefs.ML",
    "shared/libs/system_names.ML",
    "shared/libs/check_selection.ML",
    "mktd3/kernel/dependent_syntax.ML",
    "mktd3/kernel/dependent_eval.ML",
    "mktd3/kernel/dependent_typechecker.ML",
    "mktd3/library/verified_theorems.ML",
    "mktd3/theories/repetitions.ML",
]


def main():
    report = os.path.join(REPO, "docs", "generated", "MKTD3_REPETITIONS.txt")
    uses = "\n".join(f"PolyML.use {cli.sml_string(os.path.join(cli.PROGRAM_DIR, m))};" for m in MODULES)
    library = cli.sml_string(os.path.join(cli.PROGRAM_DIR, "mktd3", "theories", "library.nbg"))
    rc, out, err = cli.run_polyml(f"""
    {uses}
    val _ = List.app (fn l => print ("REPETITION_LINE=" ^ l ^ "\\n")) (Repetitions.report {library});
    """, timeout=120)
    lines = [line.split("=", 1)[1] for line in out.splitlines() if line.startswith("REPETITION_LINE=")]
    if rc != 0 or not lines:
        sys.exit(f"the report was not made:\n{out[-3000:]}\n{err}")
    with open(report, "w", encoding="utf-8") as f:
        f.write("\n".join(["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd3_repetitions.py",
                           "The repeated patterns of program/mktd3/theories/*.nbg (decision mktd3/no-repetition).",
                           ""] + lines) + "\n")
    print(f"{report}: {lines[0]}")


if __name__ == "__main__":
    main()
