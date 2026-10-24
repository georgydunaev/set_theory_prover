#!/usr/bin/env python3
"""
tests/test_comprehension_reduction.py
Unit tests verifying Definitional Class Comprehension Reduction in Obelisk Dependent Evaluator (TKT-027).
"""

import unittest
import subprocess
import os

class TestComprehensionReduction(unittest.TestCase):
    def test_polyml_comprehension_reduction(self):
        """Verifies that membership in comprehension terms definitionally reduces in Poly/ML."""
        sml_test_script = """
open DependentSyntax;
open DependentEval;

(* Define element x and class comprehension { z : Set | IsZero z } *)
val tx = Var "x";
val compr_even = Refine ("z", TSet, App (Const "IsZero", Var "z"));
val in_expr = App (App (Const "In", tx), compr_even);

(* Normalization must definitionally reduce to: isSet(x) /\\ IsZero(x) *)
val norm_in = normalize [] in_expr;
val expected = App (App (Const "And", App (Const "isSet", tx)), App (Const "IsZero", tx));

val _ = if alphaEq norm_in expected then ()
        else (print "FAILED: Comprehension reduction mismatch\\n"; OS.Process.exit OS.Process.failure);

(* Membership in EmptySet reduces to False *)
val in_empty = normalize [] (App (App (Const "In", tx), Const "EmptySet"));
val _ = if in_empty = Const "False" then ()
        else (print "FAILED: EmptySet reduction mismatch\\n"; OS.Process.exit OS.Process.failure);

(* Membership in V reduces to isSet(x) *)
val in_v = normalize [] (App (App (Const "In", tx), Const "V"));
val _ = if in_v = App (Const "isSet", tx) then ()
        else (print "FAILED: V reduction mismatch\\n"; OS.Process.exit OS.Process.failure);

val _ = print "[PASS] Definitional Comprehension Reduction Verified!\\n";
"""
        dist_file = os.path.join(os.path.dirname(os.path.dirname(__file__)), "dist", "obelisk_unfolded.ML")
        full_script = f'use "{dist_file}";\n{sml_test_script}\n'
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=full_script,
            capture_output=True,
            text=True,
            timeout=15
        )
        self.assertEqual(res.returncode, 0, f"PolyML execution failed:\n{res.stderr}\n{res.stdout}")
        self.assertIn("[PASS] Definitional Comprehension Reduction Verified!", res.stdout)

if __name__ == "__main__":
    unittest.main()
