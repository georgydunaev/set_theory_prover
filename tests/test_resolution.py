#!/usr/bin/env python3
"""
set_theory_prover/tests/test_resolution.py — Unit test suite for resolution engine
Verifies correctness, refutation soundness, and contradiction detection.
"""

import sys
import os
from pathlib import Path

# Add tools to sys.path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
from resolution_prover import prove_by_resolution

def test_modus_ponens():
    # (P -> Q) & P => Q
    # Negated: (~P | Q) & P & ~Q
    clauses = [{"~P", "Q"}, {"P"}, {"~Q"}]
    proved, _ = prove_by_resolution(clauses)
    assert proved, "Modus Ponens refutation failed"

def test_transitivity():
    # (A -> B) & (B -> C) & A & ~C => Contradiction
    clauses = [{"~A", "B"}, {"~B", "C"}, {"A"}, {"~C"}]
    proved, _ = prove_by_resolution(clauses)
    assert proved, "Transitivity refutation failed"

def test_satisfiable_no_refutation():
    # P & Q (satisfiable, cannot derive empty clause)
    clauses = [{"P"}, {"Q"}]
    proved, _ = prove_by_resolution(clauses)
    assert not proved, "Satisfiable formula incorrectly refuted"

def run_all():
    test_modus_ponens()
    test_transitivity()
    test_satisfiable_no_refutation()
    print("✓ All resolution engine unit tests passed (3/3 PASS).")

if __name__ == "__main__":
    run_all()
