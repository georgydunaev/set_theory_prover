#!/usr/bin/env python3
"""
Unit test suite verifying NBGSetAlgebra (program/mktd3/library/nbg_set_algebra.ML).
Implements Ticket TKT-025.
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, REPO_DIR)
from tests.nbg_pedestal_check import pedestal_verdicts  # noqa: E402
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGSetAlgebra(unittest.TestCase):
    def test_nbg_set_algebra_lemmas_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_set_algebra.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGSetAlgebra;

        val ty1 = typeCheck [] proofInterIdemp;
        val ty2 = typeCheck [] proofUnionIdemp;
        val ty3 = typeCheck [] proofInterSubLeft;
        val ty4 = typeCheck [] proofInterSubRight;
        val ty5 = typeCheck [] proofUnionSubLeft;
        val ty6 = typeCheck [] proofUnionSubRight;
        val ty7 = typeCheck [] proofInterEmptyRight;
        val ty8 = typeCheck [] proofUnionEmptyRight;
        val ty9 = typeCheck [] proofInterComm;
        val ty10 = typeCheck [] proofUnionComm;
        val ty11 = typeCheck [] proofInterEmptyLeft;
        val ty12 = typeCheck [] proofUnionEmptyLeft;
        val ty13 = typeCheck [] proofSubRefl;
        val ty14 = typeCheck [] proofSubTrans;
        val ty15 = typeCheck [] proofInterSubBoth;
        val ty16 = typeCheck [] proofUnionSubBoth;
        val ty17 = typeCheck [] proofInterUnionAbsorb;
        val ty18 = typeCheck [] proofUnionInterAbsorb;

        val _ = print ("INTER_IDEMP=" ^ typeToString ty1 ^ "\\n");
        val _ = print ("UNION_IDEMP=" ^ typeToString ty2 ^ "\\n");
        val _ = print ("INTER_SUB_LEFT=" ^ typeToString ty3 ^ "\\n");
        val _ = print ("INTER_SUB_RIGHT=" ^ typeToString ty4 ^ "\\n");
        val _ = print ("UNION_SUB_LEFT=" ^ typeToString ty5 ^ "\\n");
        val _ = print ("UNION_SUB_RIGHT=" ^ typeToString ty6 ^ "\\n");
        val _ = print ("INTER_COMM=" ^ typeToString ty9 ^ "\\n");
        val _ = print ("UNION_COMM=" ^ typeToString ty10 ^ "\\n");
        val _ = print ("SUB_REFL=" ^ typeToString ty13 ^ "\\n");
        val _ = print ("SUB_TRANS=" ^ typeToString ty14 ^ "\\n");
        val _ = print ("INTER_UNION_ABSORB=" ^ typeToString ty17 ^ "\\n");
        val _ = print ("UNION_INTER_ABSORB=" ^ typeToString ty18 ^ "\\n");
        val _ = print "NBG_SET_ALGEBRA_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_SET_ALGEBRA_VERIFIED_OK", res.stdout)
        self.assertIn("INTER_IDEMP=", res.stdout)
        self.assertIn("UNION_IDEMP=", res.stdout)
        self.assertIn("INTER_SUB_LEFT=", res.stdout)
        self.assertIn("UNION_SUB_LEFT=", res.stdout)
        self.assertIn("INTER_COMM=", res.stdout)
        self.assertIn("UNION_COMM=", res.stdout)
        self.assertIn("SUB_REFL=", res.stdout)
        self.assertIn("SUB_TRANS=", res.stdout)
        self.assertIn("INTER_UNION_ABSORB=", res.stdout)
        self.assertIn("UNION_INTER_ABSORB=", res.stdout)

    def test_the_pedestal_accepts_each_proof(self):
        verdicts = pedestal_verdicts("MK_Impredicative", [
            "NBGSetAlgebra.proofInterIdemp",
            "NBGSetAlgebra.proofUnionIdemp",
            "NBGSetAlgebra.proofInterSubLeft",
            "NBGSetAlgebra.proofInterSubRight",
            "NBGSetAlgebra.proofUnionSubLeft",
            "NBGSetAlgebra.proofUnionSubRight",
            "NBGSetAlgebra.proofInterEmptyRight",
            "NBGSetAlgebra.proofUnionEmptyRight",
            "NBGSetAlgebra.proofInterComm",
            "NBGSetAlgebra.proofUnionComm",
            "NBGSetAlgebra.proofInterEmptyLeft",
            "NBGSetAlgebra.proofUnionEmptyLeft",
            "NBGSetAlgebra.proofSubRefl",
            "NBGSetAlgebra.proofSubTrans",
            "NBGSetAlgebra.proofInterSubBoth",
            "NBGSetAlgebra.proofUnionSubBoth",
            "NBGSetAlgebra.proofInterUnionAbsorb",
            "NBGSetAlgebra.proofUnionInterAbsorb",
        ])
        self.assertEqual({proof: v for proof, v in verdicts.items() if v}, {})


if __name__ == "__main__":
    unittest.main()
