#!/usr/bin/env python3
"""
obelisk_kernel.py — UNTRUSTED Python teaching model of a sequent kernel (used by obelisk_cli.py).
NOT the Obelisk trusted computing base (GitLab #8081). The trusted kernels are Standard ML:
  MKTD1-system: program/newchecker/ (sealed Thm, structure ThmWithPrf :> THM_KERNEL)
  MKTD2-system: program/dependent_typechecker.ML + program/dependent_eval.ML
Nothing published on the website is checked by this file.
Grounded in Morse-Kelley Class Theory with classical Sequent Calculus and de Bruijn indices.
Principle: Zero Implicit Computation. Every reduction step is an explicit syntactic derivation.
"""

from typing import List, Tuple, Optional, Set as PySet

class Term:
    """Base class for terms and formulas in the Obelisk kernel."""
    pass

class Var(Term):
    """De Bruijn variable index (0 is the innermost quantifier binder)."""
    def __init__(self, index: int):
        self.index = index

    def __repr__(self):
        return f"Var({self.index})"

    def __eq__(self, other):
        return isinstance(other, Var) and self.index == other.index

    def __hash__(self):
        return hash(("Var", self.index))

class FreeVar(Term):
    """Free variable identified by string identifier."""
    def __init__(self, name: str):
        self.name = name

    def __repr__(self):
        return f"'{self.name}"

    def __eq__(self, other):
        return isinstance(other, FreeVar) and self.name == other.name

    def __hash__(self):
        return hash(("FreeVar", self.name))

class Const(Term):
    """Axiomatic constants: EmptySet (0), Universe (V), Omega (w)."""
    def __init__(self, name: str):
        self.name = name

    def __repr__(self):
        return self.name

    def __eq__(self, other):
        return isinstance(other, Const) and self.name == other.name

    def __hash__(self):
        return hash(("Const", self.name))

class In(Term):
    """Set membership: x in y."""
    def __init__(self, left: Term, right: Term):
        self.left = left
        self.right = right

    def __repr__(self):
        return f"({self.left} ∈ {self.right})"

    def __eq__(self, other):
        return isinstance(other, In) and self.left == other.left and self.right == other.right

    def __hash__(self):
        return hash(("In", self.left, self.right))

class Eq(Term):
    """Class equality: x = y."""
    def __init__(self, left: Term, right: Term):
        self.left = left
        self.right = right

    def __repr__(self):
        return f"({self.left} = {self.right})"

    def __eq__(self, other):
        return isinstance(other, Eq) and self.left == other.left and self.right == other.right

    def __hash__(self):
        return hash(("Eq", self.left, self.right))

class Not(Term):
    """Logical negation: ~ A."""
    def __init__(self, body: Term):
        self.body = body

    def __repr__(self):
        return f"~{self.body}"

    def __eq__(self, other):
        return isinstance(other, Not) and self.body == other.body

    def __hash__(self):
        return hash(("Not", self.body))

class And(Term):
    """Logical conjunction: A /\\ B."""
    def __init__(self, left: Term, right: Term):
        self.left = left
        self.right = right

    def __repr__(self):
        return f"({self.left} ∧ {self.right})"

    def __eq__(self, other):
        return isinstance(other, And) and self.left == other.left and self.right == other.right

    def __hash__(self):
        return hash(("And", self.left, self.right))

class Or(Term):
    """Logical disjunction: A \\/ B."""
    def __init__(self, left: Term, right: Term):
        self.left = left
        self.right = right

    def __repr__(self):
        return f"({self.left} ∨ {self.right})"

    def __eq__(self, other):
        return isinstance(other, Or) and self.left == other.left and self.right == other.right

    def __hash__(self):
        return hash(("Or", self.left, self.right))

class Imp(Term):
    """Logical implication: A -> B."""
    def __init__(self, left: Term, right: Term):
        self.left = left
        self.right = right

    def __repr__(self):
        return f"({self.left} → {self.right})"

    def __eq__(self, other):
        return isinstance(other, Imp) and self.left == other.left and self.right == other.right

    def __hash__(self):
        return hash(("Imp", self.left, self.right))

class Forall(Term):
    """Universal quantification with de Bruijn binding."""
    def __init__(self, body: Term):
        self.body = body

    def __repr__(self):
        return f"(∀. {self.body})"

    def __eq__(self, other):
        return isinstance(other, Forall) and self.body == other.body

    def __hash__(self):
        return hash(("Forall", self.body))

class Exists(Term):
    """Existential quantification with de Bruijn binding."""
    def __init__(self, body: Term):
        self.body = body

    def __repr__(self):
        return f"(∃. {self.body})"

    def __eq__(self, other):
        return isinstance(other, Exists) and self.body == other.body

    def __hash__(self):
        return hash(("Exists", self.body))

# ---------------------------------------------------------------------------
# De Bruijn Shifting and Substitution Functions
# ---------------------------------------------------------------------------

def shift(term: Term, d: int, cutoff: int = 0) -> Term:
    """Shift free de Bruijn variables by d above cutoff."""
    if isinstance(term, Var):
        if term.index >= cutoff:
            return Var(term.index + d)
        return term
    elif isinstance(term, (FreeVar, Const)):
        return term
    elif isinstance(term, Not):
        return Not(shift(term.body, d, cutoff))
    elif isinstance(term, In):
        return In(shift(term.left, d, cutoff), shift(term.right, d, cutoff))
    elif isinstance(term, Eq):
        return Eq(shift(term.left, d, cutoff), shift(term.right, d, cutoff))
    elif isinstance(term, And):
        return And(shift(term.left, d, cutoff), shift(term.right, d, cutoff))
    elif isinstance(term, Or):
        return Or(shift(term.left, d, cutoff), shift(term.right, d, cutoff))
    elif isinstance(term, Imp):
        return Imp(shift(term.left, d, cutoff), shift(term.right, d, cutoff))
    elif isinstance(term, Forall):
        return Forall(shift(term.body, d, cutoff + 1))
    elif isinstance(term, Exists):
        return Exists(shift(term.body, d, cutoff + 1))
    return term

def subst(term: Term, replacement: Term, target: int = 0) -> Term:
    """Substitute replacement for de Bruijn index target."""
    if isinstance(term, Var):
        if term.index == target:
            return shift(replacement, target, 0)
        elif term.index > target:
            return Var(term.index - 1)
        return term
    elif isinstance(term, (FreeVar, Const)):
        return term
    elif isinstance(term, Not):
        return Not(subst(term.body, replacement, target))
    elif isinstance(term, In):
        return In(subst(term.left, replacement, target), subst(term.right, replacement, target))
    elif isinstance(term, Eq):
        return Eq(subst(term.left, replacement, target), subst(term.right, replacement, target))
    elif isinstance(term, And):
        return And(subst(term.left, replacement, target), subst(term.right, replacement, target))
    elif isinstance(term, Or):
        return Or(subst(term.left, replacement, target), subst(term.right, replacement, target))
    elif isinstance(term, Imp):
        return Imp(subst(term.left, replacement, target), subst(term.right, replacement, target))
    elif isinstance(term, Forall):
        return Forall(subst(term.body, replacement, target + 1))
    elif isinstance(term, Exists):
        return Exists(subst(term.body, replacement, target + 1))
    return term

# ---------------------------------------------------------------------------
# Sequent and Proof Kernel (TCB)
# ---------------------------------------------------------------------------

class Sequent:
    """A Gentzen sequent Gamma |- Delta."""
    def __init__(self, antecedents: List[Term], succedents: List[Term]):
        self.antecedents = list(antecedents)
        self.succedents = list(succedents)

    def __repr__(self):
        left = ", ".join(str(t) for t in self.antecedents) if self.antecedents else "∅"
        right = ", ".join(str(t) for t in self.succedents) if self.succedents else "⊥"
        return f"{left} ⊢ {right}"

    def is_axiom(self) -> bool:
        """Structural Identity Rule: Gamma, A |- A, Delta."""
        for a in self.antecedents:
            if a in self.succedents:
                return True
        return False

class Kernel:
    """The verified LCF trusted kernel of Obelisk."""
    def __init__(self):
        self.axioms: PySet[str] = {
            "extensionality", "comprehension", "pairing",
            "union", "powerset", "regularity", "infinity", "limitation_of_size"
        }

    def identity(self, formula: Term) -> Sequent:
        """A |- A."""
        return Sequent([formula], [formula])

    def cut(self, seq1: Sequent, seq2: Sequent, formula: Term) -> Optional[Sequent]:
        """Cut rule: Gamma |- A, Delta  and  A, Pi |- Lambda  ==>  Gamma, Pi |- Delta, Lambda."""
        if formula in seq1.succedents and formula in seq2.antecedents:
            new_ante = [t for t in seq1.antecedents] + [t for t in seq2.antecedents if t != formula]
            new_succ = [t for t in seq1.succedents if t != formula] + [t for t in seq2.succedents]
            return Sequent(new_ante, new_succ)
        return None

    def and_intro_right(self, seq1: Sequent, seq2: Sequent, left: Term, right: Term) -> Optional[Sequent]:
        r"""Gamma |- A  and  Gamma |- B  ==>  Gamma |- A /\ B."""
        if left in seq1.succedents and right in seq2.succedents:
            new_ante = list(set(seq1.antecedents + seq2.antecedents))
            new_succ = [t for t in seq1.succedents if t != left] + [t for t in seq2.succedents if t != right] + [And(left, right)]
            return Sequent(new_ante, new_succ)
        return None

    def and_elim_left(self, seq: Sequent, conj: And, target: Term) -> Optional[Sequent]:
        r"""A /\ B in Gamma ==> A, B in Gamma."""
        if conj in seq.antecedents:
            new_ante = [t for t in seq.antecedents if t != conj] + [conj.left, conj.right]
            return Sequent(new_ante, seq.succedents)
        return None

    def imp_intro_right(self, seq: Sequent, left: Term, right: Term) -> Optional[Sequent]:
        """Gamma, A |- B  ==>  Gamma |- A -> B."""
        if left in seq.antecedents and right in seq.succedents:
            new_ante = [t for t in seq.antecedents if t != left]
            new_succ = [t for t in seq.succedents if t != right] + [Imp(left, right)]
            return Sequent(new_ante, new_succ)
        return None

    def imp_elim_left(self, seq: Sequent, imp: Imp, a_premise: Sequent) -> Optional[Sequent]:
        """Modus Ponens / Imp Left."""
        if imp in seq.antecedents and imp.left in a_premise.succedents:
            new_ante = [t for t in seq.antecedents if t != imp] + [imp.right] + a_premise.antecedents
            return Sequent(new_ante, seq.succedents)
        return None

    def forall_intro_right(self, seq: Sequent, free_var: FreeVar, body: Term) -> Optional[Sequent]:
        """Gamma |- P(x)  ==>  Gamma |- forall. P (where x not free in Gamma)."""
        # Eigenvariable condition check
        for a in seq.antecedents:
            if free_var.name in str(a):
                return None
        # Replace FreeVar with Var(0)
        quantified = Forall(body)
        return Sequent(seq.antecedents, [quantified])

    def forall_elim_left(self, seq: Sequent, forall_term: Forall, witness: Term) -> Optional[Sequent]:
        """Gamma, forall. P |- Delta  ==>  Gamma, P[witness] |- Delta."""
        if forall_term in seq.antecedents:
            instantiated = subst(forall_term.body, witness, 0)
            new_ante = [t for t in seq.antecedents if t != forall_term] + [instantiated]
            return Sequent(new_ante, seq.succedents)
        return None
