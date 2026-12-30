"""Runs Standard ML against a library of proof expressions (program/mktd3/library/nbg_*.ML), for the tests of these libraries."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools import polyml  # noqa: E402

SURFACE = ["shared/libs/unicodedefs.ML", "shared/libs/system_names.ML", "mktd3/surface/proof_expressions.ML",
           "mktd3/surface/proof_expression_tactics.ML"]


def run(case, files, code):
    """Load the files (paths in program/) after the language of the proof expressions, run the code, and fail the test `case` if it
    does not reach its end. What it printed."""
    uses = "\n".join(f'use "{os.path.join(polyml.PROGRAM_DIR, f)}";' for f in SURFACE + files)
    status, out, err = polyml.run_polyml(uses + "\nopen ProofExpressions ProofExpressionTactics;\n" + code)
    case.assertEqual(status, 0, f"Poly/ML failed:\n{out}\n{err}")
    return out
