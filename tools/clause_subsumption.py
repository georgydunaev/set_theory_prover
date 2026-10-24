#!/usr/bin/env python3
"""
set_theory_prover/tools/clause_subsumption.py
First-Order Clause Subsumption Algorithm.

A clause C subsumes a clause D (written C ⊑ D) if there exists a substitution θ
such that Cθ ⊆ D.
Subsumption is an essential pruning optimization in modern automated theorem
provers (e.g., Vampire, E, Prover9) that discards redundant clauses to control
exponential search space growth.
"""

from typing import List, Dict, Optional, Set, Tuple
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from first_order_unification import Term, Var, Const, Fn, apply_subst

class Literal:
    def __init__(self, predicate: str, args: List[Term], positive: bool = True):
        self.predicate = predicate
        self.args = list(args)
        self.positive = positive

    def __repr__(self):
        prefix = "" if self.positive else "~"
        args_str = ", ".join(str(a) for a in self.args)
        return f"{prefix}{self.predicate}({args_str})"

    def __eq__(self, other):
        return (isinstance(other, Literal) and 
                self.predicate == other.predicate and 
                self.positive == other.positive and 
                self.args == other.args)

    def __hash__(self):
        return hash(("Literal", self.predicate, self.positive, tuple(self.args)))

    def apply_subst(self, subst: Dict[Var, Term]) -> 'Literal':
        return Literal(self.predicate, [apply_subst(a, subst) for a in self.args], self.positive)

class Clause:
    def __init__(self, literals: List[Literal], cid: Optional[int] = None):
        # Sort and deduplicate literals
        self.literals: List[Literal] = list(dict.fromkeys(literals))
        self.cid = cid

    def __repr__(self):
        if not self.literals:
            return "□ (empty clause)"
        return " | ".join(str(lit) for lit in self.literals)

    def __len__(self):
        return len(self.literals)

    def __eq__(self, other):
        return isinstance(other, Clause) and set(self.literals) == set(other.literals)

    def __hash__(self):
        return hash(frozenset(self.literals))

def match_term(pattern: Term, target: Term, subst: Dict[Var, Term]) -> Optional[Dict[Var, Term]]:
    """
    One-way matching: finds substitution for variables in pattern such that pattern θ = target.
    Target variables are treated as rigid (constants).
    """
    if isinstance(pattern, Var):
        if pattern in subst:
            if subst[pattern] == target:
                return subst
            return None
        else:
            new_subst = dict(subst)
            new_subst[pattern] = target
            return new_subst
    elif isinstance(pattern, Const):
        if isinstance(target, Const) and pattern.name == target.name:
            return subst
        return None
    elif isinstance(pattern, Fn):
        if isinstance(target, Fn) and pattern.name == target.name and len(pattern.args) == len(target.args):
            curr_subst = subst
            for p_arg, t_arg in zip(pattern.args, target.args):
                res = match_term(p_arg, t_arg, curr_subst)
                if res is None:
                    return None
                curr_subst = res
            return curr_subst
        return None
    return None

def match_literal(lit_c: Literal, lit_d: Literal, subst: Dict[Var, Term]) -> Optional[Dict[Var, Term]]:
    """Matches lit_c onto lit_d under substitution θ."""
    if lit_c.predicate != lit_d.predicate or lit_c.positive != lit_d.positive:
        return None
    if len(lit_c.args) != len(lit_d.args):
        return None

    curr_subst = subst
    for a_c, a_d in zip(lit_c.args, lit_d.args):
        res = match_term(a_c, a_d, curr_subst)
        if res is None:
            return None
        curr_subst = res
    return curr_subst

def subsumes(c: Clause, d: Clause) -> bool:
    """
    Checks if clause C subsumes clause D (C ⊑ D).
    Returns True if there exists a substitution θ such that Cθ ⊆ D.
    """
    # A longer clause cannot subsume a strictly shorter clause
    if len(c.literals) > len(d.literals):
        return False
    if len(c.literals) == 0:
        return True  # Empty clause subsumes everything

    def backtrack(lit_idx: int, curr_subst: Dict[Var, Term]) -> bool:
        if lit_idx == len(c.literals):
            return True
        c_lit = c.literals[lit_idx]
        for d_lit in d.literals:
            next_subst = match_literal(c_lit, d_lit, curr_subst)
            if next_subst is not None:
                if backtrack(lit_idx + 1, next_subst):
                    return True
        return False

    return backtrack(0, {})

def filter_subsumed(clauses: List[Clause]) -> List[Clause]:
    """
    Forward and backward subsumption filtering:
    Removes all clauses in the list that are subsumed by another strictly stronger clause.
    """
    # Sort by length ascending (shorter clauses subsume longer ones)
    sorted_clauses = sorted(clauses, key=lambda cl: len(cl.literals))
    retained: List[Clause] = []

    for cl in sorted_clauses:
        # Forward subsumption: check if cl is subsumed by any already retained clause
        if any(subsumes(r, cl) for r in retained):
            continue
        # Backward subsumption: remove any retained clauses subsumed by cl
        retained = [r for r in retained if not subsumes(cl, r)]
        retained.append(cl)

    return retained
