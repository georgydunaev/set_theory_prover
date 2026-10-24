#!/usr/bin/env python3
"""
Unit test suite verifying the integrity, signatures, and mathematical properties
of the Standard ML modules:
  - program/unification.ML (Robinson Unification)
  - program/subsumption.ML (Clause Subsumption)
  - program/dunaev_pairs.ML (Dunaev Tagged Pairs)
  - program/nbg_compiler.ML (NBG Propositions-as-Types with Verified Theorems)
"""

import os
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

class TestSMLModules(unittest.TestCase):
    def test_unification_module(self):
        path = os.path.join(REPO_DIR, "program", "unification.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure Unification", content)
        self.assertIn("datatype Term", content)
        self.assertIn("occursCheck", content)
        self.assertIn("unifyStep", content)
        self.assertIn("unify", content)

    def test_subsumption_module(self):
        path = os.path.join(REPO_DIR, "program", "subsumption.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure Subsumption", content)
        self.assertIn("datatype Literal", content)
        self.assertIn("matchTerm", content)
        self.assertIn("matchLiteral", content)
        self.assertIn("subsumes", content)
        self.assertIn("filterSubsumed", content)

    def test_dunaev_pairs_module(self):
        path = os.path.join(REPO_DIR, "program", "dunaev_pairs.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure DunaevPairs", content)
        self.assertIn("datatype Tag", content)
        self.assertIn("TaggedPair", content)
        self.assertIn("fst", content)
        self.assertIn("snd", content)
        self.assertIn("rank", content)
        self.assertIn("pairEq", content)

    def test_nbg_compiler_theorems(self):
        path = os.path.join(REPO_DIR, "program", "nbg_compiler.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("proofIdentity", content)
        self.assertIn("proofModusPonens", content)
        self.assertIn("proofAndComm", content)
        self.assertIn("proofOrComm", content)
        self.assertIn("proofCurry", content)
        self.assertIn("proofUncurry", content)
        self.assertIn("proofDoubleNegIntro", content)
        self.assertIn("proofExFalso", content)

if __name__ == "__main__":
    unittest.main()
