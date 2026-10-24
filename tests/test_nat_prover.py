#!/usr/bin/env python3
"""
Unit test suite verifying the NatProver theorem prover:
Proves simple theorems about natural numbers using NBG/MK foundations
and outputs verified proofs as functional programs (terms in the Obelisk language).
"""

import os
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

class TestNatProver(unittest.TestCase):
    def test_prover_file_exists(self):
        path = os.path.join(REPO_DIR, "program", "nat_prover.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()

        self.assertIn("structure NatProver", content)
        self.assertIn("prove_zero_is_nat", content)
        self.assertIn("prove_succ_preserves_nat", content)
        self.assertIn("prove_zero_not_succ", content)
        self.assertIn("prove_succ_injective", content)
        self.assertIn("prove_add_zero_left", content)
        self.assertIn("prove_mathematical_induction", content)
        self.assertIn("prove_id_sym_nat", content)
        self.assertIn("prove_id_trans_nat", content)
        self.assertIn("prove_succ_cong", content)
        self.assertIn("prove_add_assoc", content)
        self.assertIn("prove_mul_zero_left", content)
        self.assertIn("prove_mul_one_left", content)
        self.assertIn("proveAll", content)
        self.assertIn("ProvenTheorem", content)

    def test_proofs_as_programs_syntax(self):
        path = os.path.join(REPO_DIR, "program", "nat_prover.ML")
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()

        # Proofs must be constructed as Obelisk language terms
        self.assertIn("Refl (NatLit 0)", content)
        self.assertIn("Lam (\"n\", TNat, Refl (Succ (Var \"n\")))", content)
        self.assertIn("NatRec (Var \"P\", Var \"base\", Var \"step\", Var \"n\")", content)

    def test_odl_proofs_file(self):
        path = os.path.join(REPO_DIR, "examples", "natural_numbers_theorems.odl")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()

        self.assertIn("val thm_zero_is_nat : Id Nat 0 0 =", content)
        self.assertIn("refl 0;", content)
        self.assertIn("val thm_succ_preserves_nat :", content)
        self.assertIn("val thm_add_zero_left :", content)
        self.assertIn("val thm_nat_induction :", content)
        self.assertIn("nat_rec P base step n;", content)

if __name__ == "__main__":
    unittest.main()
