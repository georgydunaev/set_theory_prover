#!/usr/bin/env python3
"""
set_theory_prover/tools/test_kernel_semantics.py — Mathematical Semantics Verifier
for Sequent Calculus and Morse-Kelley Class Theory Core.
"""

import sys
import unittest

class Term:
    pass

class Var(Term):
    def __init__(self, index: int, name: str = ""):
        self.index = index
        self.name = name
    def __repr__(self):
        return self.name or f"v{self.index}"
    def shift(self, d: int, c: int = 0):
        if self.index >= c:
            return Var(self.index + d, self.name)
        return self

class App(Term):
    def __init__(self, f: Term, arg: Term):
        self.f = f
        self.arg = arg
    def __repr__(self):
        return f"({self.f} {self.arg})"
    def shift(self, d: int, c: int = 0):
        return App(self.f.shift(d, c), self.arg.shift(d, c))

class Formula:
    pass

class Atom(Formula):
    def __init__(self, pred: str, terms):
        self.pred = pred
        self.terms = terms
    def __repr__(self):
        return f"{self.pred}({', '.join(str(t) for t in self.terms)})"

class In(Formula):
    """Membership: x in X"""
    def __init__(self, elem: Term, container: Term):
        self.elem = elem
        self.container = container
    def __repr__(self):
        return f"({self.elem} ∈ {self.container})"

class Eq(Formula):
    """Equality: X = Y"""
    def __init__(self, left: Term, right: Term):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} = {self.right})"

class And(Formula):
    def __init__(self, left: Formula, right: Formula):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} ∧ {self.right})"

class Or(Formula):
    def __init__(self, left: Formula, right: Formula):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} ∨ {self.right})"

class Impl(Formula):
    def __init__(self, left: Formula, right: Formula):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} → {self.right})"

class Not(Formula):
    def __init__(self, sub: Formula):
        self.sub = sub
    def __repr__(self):
        return f"¬({self.sub})"

class Sequent:
    """A sequent: Gamma |- Delta"""
    def __init__(self, gamma, delta):
        self.gamma = list(gamma)
        self.delta = list(delta)
    def __repr__(self):
        g = ", ".join(str(f) for f in self.gamma) or "∅"
        d = ", ".join(str(f) for f in self.delta) or "∅"
        return f"{g} ⊢ {d}"

class SequentRules:
    @staticmethod
    def identity(formula: Formula) -> Sequent:
        """Axiom: A |- A"""
        return Sequent([formula], [formula])

    @staticmethod
    def left_and(seq: Sequent, which: int = 1, extra: Formula = None) -> Sequent:
        """Gamma, A |- Delta => Gamma, A and B |- Delta"""
        new_gamma = []
        for f in seq.gamma:
            new_gamma.append(And(f, extra) if which == 1 else And(extra, f))
        return Sequent(new_gamma, seq.delta)

    @staticmethod
    def right_or(seq: Sequent, which: int = 1, extra: Formula = None) -> Sequent:
        """Gamma |- Delta, A => Gamma |- Delta, A or B"""
        new_delta = []
        for f in seq.delta:
            new_delta.append(Or(f, extra) if which == 1 else Or(extra, f))
        return Sequent(seq.gamma, new_delta)

    @staticmethod
    def right_impl(seq: Sequent) -> Sequent:
        """Gamma, A |- Delta, B => Gamma |- Delta, A -> B"""
        if not seq.gamma or not seq.delta:
            raise ValueError("Requires non-empty antecedent and succedent")
        a = seq.gamma[-1]
        b = seq.delta[-1]
        return Sequent(seq.gamma[:-1], seq.delta[:-1] + [Impl(a, b)])

class TestKernelSemantics(unittest.TestCase):
    def test_identity_axiom(self):
        x = Var(0, "x")
        y = Var(1, "y")
        f = In(x, y)
        seq = SequentRules.identity(f)
        self.assertEqual(len(seq.gamma), 1)
        self.assertEqual(len(seq.delta), 1)
        self.assertEqual(str(seq.gamma[0]), str(seq.delta[0]))

    def test_debruijn_shifting(self):
        v0 = Var(0, "x")
        v1 = Var(1, "y")
        shifted = v1.shift(2, c=1)
        self.assertEqual(shifted.index, 3)
        unshifted = v0.shift(2, c=1)
        self.assertEqual(unshifted.index, 0)

    def test_deduction_theorem(self):
        x = Var(0, "x")
        y = Var(1, "y")
        hyp = In(x, y)
        concl = In(x, y)
        seq_init = Sequent([hyp], [concl])
        seq_impl = SequentRules.right_impl(seq_init)
        self.assertEqual(len(seq_impl.gamma), 0)
        self.assertEqual(len(seq_impl.delta), 1)
        self.assertIsInstance(seq_impl.delta[0], Impl)

    def test_extensionality_axiom_shape(self):
        x = Var(0, "X")
        y = Var(1, "Y")
        z = Var(2, "z")
        premise = Impl(In(z, x), In(z, y))
        concl = Eq(x, y)
        seq = Sequent([premise], [concl])
        self.assertTrue(len(seq.gamma) > 0)
        self.assertTrue(len(seq.delta) > 0)

if __name__ == "__main__":
    unittest.main()
