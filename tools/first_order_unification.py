#!/usr/bin/env python3
"""
set_theory_prover/tools/first_order_unification.py
Robinson's First-Order Unification Algorithm with Occurs Check.
Computes the Most General Unifier (MGU) for first-order terms.
Essential for automated theorem proving tactics and resolution.
"""

from typing import Dict, Any, Optional, Tuple, List

class Term:
    pass

class Var(Term):
    def __init__(self, name: str):
        self.name = name

    def __repr__(self):
        return f"?{self.name}"

    def __eq__(self, other):
        return isinstance(other, Var) and self.name == other.name

    def __hash__(self):
        return hash(("Var", self.name))

class Const(Term):
    def __init__(self, name: str):
        self.name = name

    def __repr__(self):
        return self.name

    def __eq__(self, other):
        return isinstance(other, Const) and self.name == other.name

    def __hash__(self):
        return hash(("Const", self.name))

class Fn(Term):
    def __init__(self, name: str, args: List[Term]):
        self.name = name
        self.args = list(args)

    def __repr__(self):
        args_str = ", ".join(str(a) for a in self.args)
        return f"{self.name}({args_str})"

    def __eq__(self, other):
        return isinstance(other, Fn) and self.name == other.name and self.args == other.args

    def __hash__(self):
        return hash(("Fn", self.name, tuple(self.args)))

def occurs_check(var: Var, term: Term, subst: Dict[Var, Term]) -> bool:
    """Returns True if var occurs inside term under current substitution."""
    if var == term:
        return True
    elif isinstance(term, Var) and term in subst:
        return occurs_check(var, subst[term], subst)
    elif isinstance(term, Fn):
        return any(occurs_check(var, arg, subst) for arg in term.args)
    return False

def apply_subst(term: Term, subst: Dict[Var, Term]) -> Term:
    """Applies substitution recursively to a term."""
    if isinstance(term, Var):
        if term in subst:
            return apply_subst(subst[term], subst)
        return term
    elif isinstance(term, Fn):
        return Fn(term.name, [apply_subst(arg, subst) for arg in term.args])
    return term

def unify(t1: Term, t2: Term, subst: Optional[Dict[Var, Term]] = None) -> Optional[Dict[Var, Term]]:
    """
    Computes Most General Unifier (MGU) of t1 and t2.
    Returns dictionary mapping Var -> Term if unifiable, else None.
    """
    if subst is None:
        subst = {}

    # Follow bindings
    if isinstance(t1, Var) and t1 in subst:
        return unify(subst[t1], t2, subst)
    if isinstance(t2, Var) and t2 in subst:
        return unify(t1, subst[t2], subst)

    # Identity
    if t1 == t2:
        return subst

    # Variable cases
    if isinstance(t1, Var):
        if occurs_check(t1, t2, subst):
            return None  # Occurs check failure: prevents infinite cyclic terms
        subst[t1] = t2
        return subst

    if isinstance(t2, Var):
        if occurs_check(t2, t1, subst):
            return None
        subst[t2] = t1
        return subst

    # Function / Compound cases
    if isinstance(t1, Fn) and isinstance(t2, Fn):
        if t1.name != t2.name or len(t1.args) != len(t2.args):
            return None
        for a1, a2 in zip(t1.args, t2.args):
            subst = unify(a1, a2, subst)
            if subst is None:
                return None
        return subst

    return None

def demo():
    print("=" * 65)
    print("    FIRST-ORDER UNIFICATION WITH OCCURS CHECK: MGU TEST      ")
    print("=" * 65)
    
    # Test 1: f(x, g(y)) and f(a, g(b))
    x, y = Var("x"), Var("y")
    a, b = Const("a"), Const("b")
    t1 = Fn("f", [x, Fn("g", [y])])
    t2 = Fn("f", [a, Fn("g", [b])])
    
    mgu = unify(t1, t2)
    assert mgu is not None
    print(f"Test 1: Unify {t1} and {t2}")
    print(f"  MGU: {mgu}")
    print(f"  Unified result: {apply_subst(t1, mgu)}")
    assert apply_subst(t1, mgu) == apply_subst(t2, mgu)

    # Test 2: Occurs check failure: x and f(x)
    t3 = x
    t4 = Fn("f", [x])
    mgu_fail = unify(t3, t4)
    assert mgu_fail is None
    print(f"\nTest 2: Occurs Check on {t3} and {t4}")
    print("  Result: None (Correctly prevented cyclic infinite term x = f(x))")
    print("=" * 65)
    print("✓ All unification tests passed.")

if __name__ == "__main__":
    demo()
