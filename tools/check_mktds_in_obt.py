#!/usr/bin/env python3
"""Check the axioms, theorem schemes and theorems of the system MKTDS with the proof checker that is written as a theory file. Takes about a minute.

    python3 tools/check_mktds_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked, what is left out and what has to be trusted: program/obt/checkers/mktds_checker.obt.dev.md."""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_checkers  # noqa: E402

NAME = "mktds_checker"
# [WHY] The recorder takes the place of the pedestal, for the libraries that are loaded after it.
LOAD = """val _ = PolyML.use "shared/libs/000_use_all_libs.ML";
val use = Libraries.load;
val _ = use "mktds/mktds_pedestal.ML";
val _ = PolyML.use "mktds/mktds_recorder.ML";
val _ = use "mktds/mktds_system_theorems.ML";
val _ = PolyML.use "obt/checkers/proof_words.ML";
val _ = PolyML.use "mktds/mktds_proof_words.ML";
"""


def export(folder, code=""):
    """Write proofs.txt, the definitions, axioms and proofs, and theorems.txt, what the checker has to print for them; then run the SML code."""
    theorems = """(List.map (fn s : MKTDSSystemTheorems.scheme => (#name s, #theorem s)) MKTDSSystemTheorems.schemes
      @ List.map (fn e : MKTDSSystemTheorems.entry => (#name e, #theorem e)) MKTDSSystemTheorems.system_entries)"""
    code = LOAD + 'val _ = MKTDSProofWords.export "%s" %s;\n' % (os.path.abspath(folder), theorems) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3000"], input=code,
                       cwd=os.path.join(obt_checkers.ROOT, "program"), capture_output=True, text=True, timeout=500)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])


if __name__ == "__main__":
    sys.exit(obt_checkers.main(NAME, export))
