#!/usr/bin/env python3
"""
set_theory_prover/tests/test_obelisk_engine.py
Unit tests verifying Obelisk LCF Kernel, Tactic Engine, and De Bruijn Substitution.
"""

import sys
from pathlib import Path

# Add set_theory_prover root to sys.path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from obelisk_kernel import Var, FreeVar, Const, In, Eq, Not, And, Or, Imp, Forall, Exists, Kernel, subst, shift
from obelisk_tactics import ProofState

def test_debruijn_shifting():
    # Shifting Var(0) by 1 above cutoff 0 gives Var(1)
    v0 = Var(0)
    assert shift(v0, 1, 0) == Var(1)
    # Shifting Var(0) above cutoff 1 leaves it Var(0)
    assert shift(v0, 1, 1) == Var(0)
    print("✓ De Bruijn variable shifting passed.")

def test_debruijn_substitution():
    # forall. (0 in 1) with replacement FreeVar("c")
    term = Forall(In(Var(0), Var(1)))
    instantiated = subst(term.body, FreeVar("c"), 0)
    assert instantiated == In(FreeVar("c"), Var(0))
    print("✓ De Bruijn variable substitution passed.")

def test_interactive_tactics_and_comm():
    A = FreeVar("A")
    B = FreeVar("B")
    formula = Imp(And(A, B), And(B, A))
    ps = ProofState("and_comm", formula)
    assert ps.intro("H")
    assert ps.destruct("H", "HA", "HB")
    assert ps.split()
    assert ps.exact("HB")
    assert ps.exact("HA")
    ok, msg = ps.qed()
    assert ok, f"Proof failed: {msg}"
    print("✓ Interactive tactics (intro, destruct, split, exact) passed.")

def test_auto_solver():
    A = FreeVar("A")
    formula = Imp(A, A)
    ps = ProofState("identity", formula)
    assert ps.auto()
    ok, _ = ps.qed()
    assert ok
    print("✓ Auto solver passed.")

def run_all():
    print("=" * 60)
    print("        OBELISK CORE ENGINE UNIT TEST SUITE                  ")
    print("=" * 60)
    test_debruijn_shifting()
    test_debruijn_substitution()
    test_interactive_tactics_and_comm()
    test_auto_solver()
    print("=" * 60)
    print("🎉 ALL OBELISK ENGINE TESTS PASSED (4/4 PASS)")
    print("=" * 60)

if __name__ == "__main__":
    run_all()
