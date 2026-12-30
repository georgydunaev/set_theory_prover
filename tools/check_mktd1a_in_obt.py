#!/usr/bin/env python3
"""Check the theorems of MKTD1A with the proof checker that is written as a theory file. Takes about two minutes, and first up to
six minutes to load the library, unless tools/libraries.py has kept its state.

    python3 tools/check_mktd1a_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked and what has to be trusted: program/obt/checkers/mktd1a_checker.obt.dev.md.
The library is checked in parts, four at a time. A part may assume theorems, which its output shows as axioms; each of them has to be
proved in the output of an earlier part, with the same statement."""
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_checkers  # noqa: E402

NAME = "mktd1a_checker"
PARTS = 16
WORKERS = 4      # [WHY] each takes about 1.5 GB


def save_library(folder):
    """The state of Poly/ML with the whole library and the export."""
    state, code = os.path.join(folder, "library.state"), os.path.join(folder, "save.ML")
    with open(code, "w") as f:
        f.write('use "obt/checkers/proof_words.ML";\nuse "mktd1/mktd1a_proof_words.ML";\nval () = PolyML.SaveState.saveState "%s";\n' % state)
    r = subprocess.run([sys.executable, os.path.join(obt_checkers.ROOT, "tools", "libraries.py"), "run", "mktd1", code], capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])
    return state


def check_part(program, state, folder, k):
    """The lines that the checker has to print for the part k, if it prints them."""
    code = 'PolyML.SaveState.loadState "%s";\nval _ = Mktd1aProofWords.exportPart "%s" %d %d;\n' % (state, folder, PARTS, k)
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3000"], input=code, capture_output=True, text=True, timeout=600,
                       cwd=os.path.join(obt_checkers.ROOT, "program"))
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])
    with open(os.path.join(folder, "proofs%d.txt" % k)) as f, open(os.path.join(folder, "theorems%d.txt" % k)) as g:
        obt_checkers.compare(obt_checkers.check(program, f.read()), g.read())
    with open(os.path.join(folder, "theorems%d.txt" % k)) as g:
        return g.read().splitlines()


def assembled(parts):
    """The number of theorems and the number of axioms of the whole, from the lines of the parts in their order: each part has the same
    definitions, and what it assumes is an axiom of MKTD1A or a theorem of an earlier part."""
    def given(line):
        return not line.startswith("theorem ") and (not line.startswith("axiom ") or line.startswith(("axiom axm_", "axiom def_omega ")))
    signature = [line for line in parts[0] if given(line)]
    proved = set()
    for lines in parts:
        if [line for line in lines if given(line)] != signature:
            raise obt_checkers.Rejected("the parts have different definitions or axioms")
        for line in lines:
            if not given(line) and line.startswith("axiom ") and line[len("axiom "):] not in proved:
                raise obt_checkers.Rejected("assumed and not proved before: " + line[:500])
        proved |= {line[len("theorem "):] for line in lines if line.startswith("theorem ")}
    return len(proved), sum(line.startswith("axiom ") for line in signature)


def main():
    folder = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else tempfile.mkdtemp(prefix=NAME + "_")
    os.makedirs(folder, exist_ok=True)
    try:
        with ThreadPoolExecutor(WORKERS) as pool:
            program, state = pool.submit(obt_checkers.compile_checker, NAME, folder), pool.submit(save_library, folder)
            program, state = program.result(), state.result()
            parts = list(pool.map(lambda k: check_part(program, state, folder, k), range(PARTS)))
        count, axioms = assembled(parts)
        print("accepted, %d theorems from %d axioms" % (count, axioms))
        return 0
    except obt_checkers.Rejected as fault:
        print("%s\nREJECTED" % fault)
        return 1
    finally:
        if len(sys.argv) < 2:
            shutil.rmtree(folder)
        elif os.path.exists(os.path.join(folder, "library.state")):
            os.remove(os.path.join(folder, "library.state"))


if __name__ == "__main__":
    sys.exit(main())
