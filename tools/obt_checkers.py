"""The proof checkers that are written as theory files (program/obt/checkers/): compile one, run it on a text of proofs, and compare
what it prints with what the prover proves. Used by tools/check_base_in_obt.py, tools/check_mktd3_in_obt.py, tools/check_mktd2_in_obt.py,
tools/check_mktd1a_in_obt.py, tools/check_nbgt_in_obt.py, tools/check_mktds_in_obt.py and the tests."""
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def compile_checker(name, folder):
    """The path of the executable that `obelisk compile` makes of the checker."""
    program = os.path.join(os.path.abspath(folder), name)
    r = subprocess.run([os.path.join(ROOT, "obelisk"), "compile", os.path.join(ROOT, "program", "obt", "checkers", name + ".obt"), "-o", program],
                       capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])
    return program


def check(program, proofs):
    """What the checker prints for the text of the proofs."""
    # [WHY] Poly/ML goes through all cells at each small collection, and a program of a theory file has one for every argument: with a large heap
    # from the start (MB) it collects less often (docs/want/plans/PLAN_19_FASTER_PROGRAMS.md). Not for short proofs: `each` runs 16 at once.
    heap = ["--minheap", "500"] if len(proofs) > 100000 else []
    r = subprocess.run([program, *heap], input=proofs, capture_output=True, text=True, timeout=300)
    return r.stdout if r.returncode == 0 else r.stdout + "error: " + r.stderr


def each(program, proofs):
    """What is printed for each proof. [WHY] Threads: a program made by Poly/ML waits 0.4 seconds before it ends."""
    with ThreadPoolExecutor(16) as pool:
        return list(pool.map(lambda text: check(program, text), proofs))


class Rejected(Exception):
    """The checker prints something else than it has to."""


def compare(printed, expected):
    if printed != expected:
        lines = zip(printed.splitlines() + ["(nothing)"], expected.splitlines())
        raise Rejected("printed:  %s\nexpected: %s" % tuple(line[:500] for line in next(p for p in lines if p[0] != p[1])))


def main(name, export):
    """Compile the checker, let export(folder) write proofs.txt and theorems.txt, and compare. The folder is the argument, if any."""
    folder = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix=name + "_")
    os.makedirs(folder, exist_ok=True)
    try:
        with ThreadPoolExecutor(2) as pool:
            program, exported = pool.submit(compile_checker, name, folder), pool.submit(export, folder)
            program, _ = program.result(), exported.result()
        with open(os.path.join(folder, "proofs.txt")) as f, open(os.path.join(folder, "theorems.txt")) as g:
            printed, expected = check(program, f.read()), g.read()
        compare(printed, expected)
        print("accepted, %d lines" % (len(expected.splitlines()) - 1))
        return 0
    except Rejected as fault:
        print("%s\nREJECTED" % fault)
        return 1
    finally:
        if len(sys.argv) < 2:
            shutil.rmtree(folder)
