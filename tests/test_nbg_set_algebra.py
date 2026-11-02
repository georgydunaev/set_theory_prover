#!/usr/bin/env python3
"""
Unit test suite verifying NBGSetAlgebra (program/nbg_set_algebra.ML).
Implements Ticket TKT-025.
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGSetAlgebra(unittest.TestCase):
    def test_nbg_set_algebra_lemmas_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_set_algebra.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGSetAlgebra;

        val ty1 = typeCheck [] proofInterIdemp;
        val ty2 = typeCheck [] proofUnionIdemp;
        val ty3 = typeCheck [] proofInterSubLeft;
        val ty4 = typeCheck [] proofInterSubRight;
        val ty5 = typeCheck [] proofUnionSubLeft;
        val ty6 = typeCheck [] proofUnionSubRight;

        val _ = print ("INTER_IDEMP=" ^ typeToString ty1 ^ "\\n");
        val _ = print ("UNION_IDEMP=" ^ typeToString ty2 ^ "\\n");
        val _ = print ("INTER_SUB_LEFT=" ^ typeToString ty3 ^ "\\n");
        val _ = print ("INTER_SUB_RIGHT=" ^ typeToString ty4 ^ "\\n");
        val _ = print ("UNION_SUB_LEFT=" ^ typeToString ty5 ^ "\\n");
        val _ = print ("UNION_SUB_RIGHT=" ^ typeToString ty6 ^ "\\n");
        val _ = print "NBG_SET_ALGEBRA_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=15,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_SET_ALGEBRA_VERIFIED_OK", res.stdout)
        self.assertIn("INTER_IDEMP=", res.stdout)
        self.assertIn("UNION_IDEMP=", res.stdout)
        self.assertIn("INTER_SUB_LEFT=", res.stdout)
        self.assertIn("UNION_SUB_LEFT=", res.stdout)


if __name__ == "__main__":
    unittest.main()
