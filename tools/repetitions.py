#!/usr/bin/env python3
"""List the repeated patterns of a theory (decision mktd3/no-repetition).

  python3 tools/repetitions.py                  # the .nbg library of MKTD3 and its theory file
  python3 tools/repetitions.py --nbg            # docs/generated/MKTD3_REPETITIONS.txt
  python3 tools/repetitions.py --obt FILE.obt   # docs/generated/<FILE>_OBT_REPETITIONS.txt

program/shared/libs/repetitions.ML lists every pattern of 6 or more symbols that occurs twice or more,
in the terms as the files write them (an abbreviation used by its name is an instance, no repetition);
the goal of the decision is met when a report lists none. The theory file of the MKTD3 library is
build/MKTD3_THEORIES.obt, which tools/mktd3_library_to_obt.py --theories writes.
"""
import argparse
import os
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
import obelisk_cli as cli  # noqa: E402

NBG_MODULES = [
    "shared/libs/unicodedefs.ML",
    "shared/libs/system_names.ML",
    "shared/libs/check_selection.ML",
    "mktd3/kernel/dependent_syntax.ML",
    "mktd3/kernel/dependent_eval.ML",
    "mktd3/kernel/dependent_typechecker.ML",
    "mktd3/library/verified_theorems.ML",
    "shared/libs/repetitions.ML",
    "mktd3/theories/nbg_repetitions.ML",
]
OBT_MODULES = ["obt/obt_checker.ML", "shared/libs/repetitions.ML", "obt/obt_repetitions.ML"]
THEORIES_OBT = os.path.join(REPO, "build", "MKTD3_THEORIES.obt")


def run(modules, call, report, about):
    uses = "\n".join(f"PolyML.use {cli.sml_string(os.path.join(cli.PROGRAM_DIR, m))};" for m in modules)
    rc, out, err = cli.run_polyml(f"""
    {uses}
    val _ = List.app (fn l => print ("REPETITION_LINE=" ^ l ^ "\\n")) ({call});
    """, timeout=120)
    lines = [line.split("=", 1)[1] for line in out.splitlines() if line.startswith("REPETITION_LINE=")]
    if rc != 0 or not lines:
        sys.exit(f"the report was not made:\n{out[-3000:]}\n{err}")
    with open(report, "w", encoding="utf-8") as f:
        f.write("\n".join(["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/repetitions.py", about, ""]
                          + lines) + "\n")
    print(f"{report}: {lines[0]}")


def nbg():
    library = os.path.join(cli.PROGRAM_DIR, "mktd3", "theories", "library.nbg")
    run(NBG_MODULES, f"NbgRepetitions.report {cli.sml_string(library)}",
        os.path.join(REPO, "docs", "generated", "MKTD3_REPETITIONS.txt"),
        "The repeated patterns of program/mktd3/theories/*.nbg (decision mktd3/no-repetition).")


def obt(path):
    path = os.path.abspath(path)
    shown = os.path.relpath(path, REPO)
    stem = os.path.splitext(os.path.basename(path))[0].upper()
    run(OBT_MODULES,
        f"let val i = TextIO.openIn {cli.sml_string(path)} val t = TextIO.inputAll i before TextIO.closeIn i "
        f"in ObtRepetitions.report {cli.sml_string(os.path.basename(path))} t end",
        os.path.join(REPO, "docs", "generated", f"{stem}_OBT_REPETITIONS.txt"),
        f"The repeated patterns of the theory file {shown} (decision mktd3/no-repetition).")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--nbg", action="store_true", help="the .nbg library of MKTD3")
    parser.add_argument("--obt", metavar="FILE", help="a theory file")
    args = parser.parse_args()
    if args.nbg or not args.obt:
        nbg()
    if args.obt:
        obt(args.obt)
    elif not args.nbg:
        if not os.path.exists(THEORIES_OBT):
            sys.exit(f"{THEORIES_OBT} is missing: run python3 tools/mktd3_library_to_obt.py --theories")
        obt(THEORIES_OBT)


if __name__ == "__main__":
    main()
