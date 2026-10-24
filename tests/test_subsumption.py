#!/usr/bin/env python3
"""
Unit tests for first-order clause subsumption algorithm.
"""

import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
from first_order_unification import Var, Const, Fn
from clause_subsumption import Literal, Clause, subsumes, filter_subsumed

class TestClauseSubsumption(unittest.TestCase):
    def setUp(self):
        self.x = Var("x")
        self.y = Var("y")
        self.a = Const("a")
        self.b = Const("b")

    def test_identical_clause(self):
        p_x = Literal("P", [self.x])
        c1 = Clause([p_x])
        c2 = Clause([p_x])
        self.assertTrue(subsumes(c1, c2))

    def test_general_subsumes_instance(self):
        # P(?x) subsumes P(a)
        p_x = Literal("P", [self.x])
        p_a = Literal("P", [self.a])
        c1 = Clause([p_x])
        c2 = Clause([p_a])
        self.assertTrue(subsumes(c1, c2))
        self.assertFalse(subsumes(c2, c1))  # P(a) does not subsume P(?x)

    def test_subset_subsumption(self):
        # P(?x) subsumes P(?x) | Q(?y)
        p_x = Literal("P", [self.x])
        q_y = Literal("Q", [self.y])
        c1 = Clause([p_x])
        c2 = Clause([p_x, q_y])
        self.assertTrue(subsumes(c1, c2))
        self.assertFalse(subsumes(c2, c1))

    def test_incompatible_predicates(self):
        p_x = Literal("P", [self.x])
        q_x = Literal("Q", [self.x])
        self.assertFalse(subsumes(Clause([p_x]), Clause([q_x])))

    def test_polarity_mismatch(self):
        p_x = Literal("P", [self.x], positive=True)
        not_p_x = Literal("P", [self.x], positive=False)
        self.assertFalse(subsumes(Clause([p_x]), Clause([not_p_x])))

    def test_filter_subsumed_pruning(self):
        # Set of clauses: P(?x), P(a), P(?x) | Q(?y), Q(b)
        p_x = Literal("P", [self.x])
        p_a = Literal("P", [self.a])
        q_y = Literal("Q", [self.y])
        q_b = Literal("Q", [self.b])

        clauses = [
            Clause([p_x]),
            Clause([p_a]),
            Clause([p_x, q_y]),
            Clause([q_b])
        ]
        retained = filter_subsumed(clauses)
        # P(?x) subsumes P(a) and P(?x) | Q(?y).
        # Retained should be [P(?x), Q(b)].
        self.assertEqual(len(retained), 2)
        self.assertTrue(any(Clause([p_x]) == r for r in retained))
        self.assertTrue(any(Clause([q_b]) == r for r in retained))

if __name__ == "__main__":
    unittest.main()
