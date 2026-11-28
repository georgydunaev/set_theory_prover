#!/usr/bin/env python3
"""
set_theory_prover/tests/test_interactive_tactic_engine.py
Regression tests for Obelisk Interactive Tactic Engine with Backtracking and Undo.

Tests Ticket TKT-029 / TKT-609:
- Interactive goal initialization
- intro, split, exact tactics
- snapshotting and undo backtracking
- restart to initial theorem
- admit stubbing
"""

import sys
import os
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(__file__)))
from obelisk_tactics import ProofState, Var, FreeVar, Const, Imp, And, Or, Not, Eq

class TestInteractiveTacticEngine(unittest.TestCase):

    def test_identity_tactic_and_undo(self):
        # Goal: P -> P
        p = FreeVar("P")
        goal = Imp(p, p)
        ps = ProofState("thm_identity", goal)

        self.assertFalse(ps.is_solved())
        self.assertEqual(len(ps.goals), 1)

        # Apply intro
        ps.intro("h")
        self.assertEqual(len(ps.goals), 1)
        self.assertIn("h", ps.current_goal().hypotheses)

        # Test Undo
        ps.undo()
        self.assertEqual(len(ps.goals), 1)
        self.assertNotIn("h", ps.current_goal().hypotheses)

        # Re-apply intro and exact
        ps.intro("h")
        ps.exact("h")
        self.assertTrue(ps.is_solved())

    def test_split_and_restart(self):
        # Goal: A -> B -> (A /\ B)
        a = FreeVar("A")
        b = FreeVar("B")
        goal = Imp(a, Imp(b, And(a, b)))
        ps = ProofState("thm_and_intro", goal)

        ps.intro("hA")
        ps.intro("hB")
        ps.split()
        self.assertEqual(len(ps.goals), 2)

        # Backtrack with undo
        ps.undo()
        self.assertEqual(len(ps.goals), 1)

        # Restart from scratch
        ps.restart()
        self.assertEqual(len(ps.goals), 1)
        self.assertEqual(ps.current_goal().conclusion, goal)

    def test_admit_tactic(self):
        # Goal: False -> True
        goal = Imp(FreeVar("P"), FreeVar("Q"))
        ps = ProofState("thm_admitted", goal)

        ps.admit()
        self.assertTrue(ps.is_solved())

if __name__ == "__main__":
    unittest.main()
