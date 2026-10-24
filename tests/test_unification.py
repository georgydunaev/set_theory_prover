#!/usr/bin/env python3
"""
set_theory_prover/tests/test_unification.py — Unit test suite for Robinson's unification
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
from first_order_unification import Var, Const, Fn, unify, apply_subst

def test_identical():
    x = Var("x")
    assert unify(x, x) == {}

def test_constants():
    a = Const("a")
    b = Const("b")
    assert unify(a, a) == {}
    assert unify(a, b) is None

def test_variable_assignment():
    x = Var("x")
    a = Const("a")
    sub = unify(x, a)
    assert sub == {x: a}

def test_compound_unification():
    x, y, z = Var("x"), Var("y"), Var("z")
    a, b = Const("a"), Const("b")
    # p(x, f(y)) and p(a, f(b))
    t1 = Fn("p", [x, Fn("f", [y])])
    t2 = Fn("p", [a, Fn("f", [b])])
    sub = unify(t1, t2)
    assert sub == {x: a, y: b}
    assert apply_subst(t1, sub) == apply_subst(t2, sub)

def test_occurs_check_failure():
    x = Var("x")
    t = Fn("f", [x])
    assert unify(x, t) is None

def run_all():
    test_identical()
    test_constants()
    test_variable_assignment()
    test_compound_unification()
    test_occurs_check_failure()
    print("✓ All 5 Robinson's unification tests passed (5/5 PASS).")

if __name__ == "__main__":
    run_all()
