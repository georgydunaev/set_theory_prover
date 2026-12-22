#!/usr/bin/env python3
"""List the repeated patterns of a theory (decision mktd3/no-repetition).

  python3 tools/repetitions.py                  # the .mktd3 library of MKTD3 and its theory file
  python3 tools/repetitions.py --nbg            # docs/generated/MKTD3_REPETITIONS.txt and
                                                # docs/generated/MKTD3_PROOF_REPETITIONS.txt
  python3 tools/repetitions.py --obt FILE.obt   # docs/generated/<FILE>_OBT_REPETITIONS.txt
  python3 tools/repetitions.py --sources        # docs/generated/MKTD3_FACT_SOURCES.txt: the facts of
                                                # nbg/*.ML with their .mktd3 counterparts
  python3 tools/repetitions.py --mktd1          # docs/generated/MKTD1_PROOF_REPETITIONS.txt, from the state
                                                # of tools/heap_debug.sh if current, else from the sources
                                                # (minutes: run detached)

program/shared/libs/repetitions.ML lists every pattern of 6 or more symbols that occurs twice or more,
in the terms as the files write them (an abbreviation used by its name is an instance, no repetition);
the goal of the decision is met when a report lists none. The proof report (#8450) lists the repeated
proof fragments of the written proofs (subterms that are proofs and no casts typed T e), those in two
or more declarations first, and the theorems of one statement up to the names of bound variables. The theory file of the MKTD3 library is
build/MKTD3_THEORIES.obt, which tools/mktd3_library_to_obt.py --theories writes.
"""
import argparse
import os
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

NBG_MODULES = [
    "shared/libs/unicodedefs.ML",
    "shared/libs/system_names.ML",
    "shared/libs/check_selection.ML",
    "mktd3/kernel/dependent_syntax.ML",
    "mktd3/kernel/dependent_substitution.ML",
    "mktd3/kernel/dependent_reduction.ML",
    "mktd3/kernel/dependent_definitions.ML",
    "mktd3/kernel/dependent_eval.ML",
    "mktd3/kernel/dependent_typechecker.ML",
    "mktd3/library/verified_theorems.ML",
    "shared/libs/repetitions.ML",
    "mktd3/theories/nbg_repetitions.ML",
]
SOURCES_MODULES = ["shared/libs/repetitions.ML",
                   "mktd3/theories/nbg_repetitions.ML", "mktd3/theories/fact_sources.ML"]
MKTD1_MODULES = ["shared/libs/repetitions.ML", "mktd1/site/mktd1_proof_repetitions.ML"]
OBT_MODULES = ["obt/obt_checker.ML", "shared/libs/repetitions.ML", "obt/obt_repetitions.ML"]
THEORIES_OBT = os.path.join(REPO, "build", "MKTD3_THEORIES.obt")


def run(modules, call, report, about):
    uses = "\n".join(f"PolyML.use {sml_string(os.path.join(polyml.PROGRAM_DIR, m))};" for m in modules)
    rc, out, err = polyml.run_polyml(f"""
    {uses}
    val _ = List.app (fn l => print ("REPETITION_LINE=" ^ l ^ "\\n")) ({call});
    """, timeout=120)
    write(rc, out, err, report, about)


def write(rc, out, err, report, about):
    lines = [line.split("=", 1)[1] for line in out.splitlines() if line.startswith("REPETITION_LINE=")]
    if rc != 0 or not lines:
        sys.exit(f"the report was not made:\n{out[-3000:]}\n{err}")
    with open(report, "w", encoding="utf-8") as f:
        f.write("\n".join(["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/repetitions.py", about, ""]
                          + lines) + "\n")
    print(f"{report}: {lines[0]}")


def nbg():
    library = os.path.join(polyml.PROGRAM_DIR, "mktd3", "theories", "library.mktd3")
    run(NBG_MODULES, f"NbgRepetitions.report {sml_string(library)}",
        os.path.join(REPO, "docs", "generated", "MKTD3_REPETITIONS.txt"),
        "The repeated patterns of program/mktd3/theories/*.mktd3 (decision mktd3/no-repetition).")
    run(NBG_MODULES, f"NbgRepetitions.proofReport {sml_string(library)}",
        os.path.join(REPO, "docs", "generated", "MKTD3_PROOF_REPETITIONS.txt"),
        "The repeated proof fragments of program/mktd3/theories/*.mktd3 (#8450).")


def obt(path):
    path = os.path.abspath(path)
    shown = os.path.relpath(path, REPO)
    stem = os.path.splitext(os.path.basename(path))[0].upper()
    run(OBT_MODULES,
        f"let val i = TextIO.openIn {sml_string(path)} val t = TextIO.inputAll i before TextIO.closeIn i "
        f"in ObtRepetitions.report {sml_string(os.path.basename(path))} t end",
        os.path.join(REPO, "docs", "generated", f"{stem}_OBT_REPETITIONS.txt"),
        f"The repeated patterns of the theory file {shown} (decision mktd3/no-repetition).")


def mktd1():
    # [WHY] the MKTD1 library takes minutes to load: from the state saved by tools/heap_debug.sh when it
    # is current, else from the sources as heap_debug.sh save loads them
    state = subprocess.run(["bash", os.path.join(REPO, "tools", "heap_debug.sh"), "status"],
                           capture_output=True, text=True).stdout.strip()
    if state.startswith("current: "):
        load = ["--eval", f"val () = PolyML.SaveState.loadState {sml_string(state.split(': ', 1)[1])};"]
    else:
        load = ["--eval", 'val () = (use "shared/html/html_common.ML"; use "mktd1/main/newchecker.ML");']
    uses = " ".join(f"PolyML.use {sml_string(m)};" for m in MKTD1_MODULES)
    proc = subprocess.run(
        [polyml.find_poly_binary(), "-q", "--maxheap", "3300"] + load +
        ["--eval", f"val () = ({uses} ());",
         "--eval", f"""val () = (List.app (fn l => print ("REPETITION_LINE=" ^ l ^ "\\n"))
                         (Mktd1ProofRepetitions.report ()); OS.Process.exit OS.Process.success)
                   handle e => (print ("failed: " ^ exnMessage e ^ "\\n"); OS.Process.exit OS.Process.failure);"""],
        cwd=polyml.PROGRAM_DIR, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=1800)
    write(proc.returncode, proc.stdout, proc.stderr,
          os.path.join(REPO, "docs", "generated", "MKTD1_PROOF_REPETITIONS.txt"),
          "The repeated proof fragments of the named theorems of the MKTD1 library (#8450).")


def sources():
    import re
    folder = os.path.join(polyml.PROGRAM_DIR, "mktd3", "nbg")
    rows, seen = [], set()
    for name in sorted(os.listdir(folder)):
        if name.startswith("nbg_") and name.endswith(".ML"):
            text = open(os.path.join(folder, name), encoding="utf-8").read()
            structure = re.search(r"^structure (\w+)", text, re.M)
            for value in re.findall(r"^  val (proof\w+)\s*:\s*(?:NBGCompiler\.)?Expr\b", text, re.M):
                if value not in seen:      # a value that another library opens is listed once
                    seen.add(value)
                    rows.append(f'("{name}", "{value}", fn () => {structure.group(1)}.{value})')
    library = os.path.join(polyml.PROGRAM_DIR, "mktd3", "theories", "library.mktd3")
    uses = "\n".join(f"PolyML.use {sml_string(os.path.join(polyml.PROGRAM_DIR, m))};" for m in SOURCES_MODULES)
    rc, out, err = polyml.run_polyml(f"""
    {polyml.build_nbg_load_preamble()}
    {uses}
    val _ = List.app (fn l => print ("REPETITION_LINE=" ^ l ^ "\\n"))
              (FactSources.report {sml_string(library)} [{", ".join(rows)}]);
    """, timeout=300)
    write(rc, out, err, os.path.join(REPO, "docs", "generated", "MKTD3_FACT_SOURCES.txt"),
          "The facts that MKTD3 proves outside program/mktd3/theories/*.mktd3, with their counterparts there (#8449).")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--nbg", action="store_true", help="the .mktd3 library of MKTD3")
    parser.add_argument("--obt", metavar="FILE", help="a theory file")
    parser.add_argument("--sources", action="store_true", help="the facts MKTD3 proves outside its .mktd3 library")
    parser.add_argument("--mktd1", action="store_true", help="the named theorems of the MKTD1 library")
    args = parser.parse_args()
    if args.mktd1:
        mktd1()
        return
    if args.sources:
        sources()
        return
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
