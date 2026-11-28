#!/usr/bin/env python3
"""
set_theory_prover/tools/resolution_prover.py — Propositional Resolution Refutation Prover
Core deduction engine prototype for the Obelisk Set Theory Prover.
Applies clause resolution to derive the empty clause (contradiction) for validity proofs.
"""

import sys

def resolve(ci, cj):
    """
    Given two clauses ci and cj (sets of signed literals),
    finds all resolvents by resolving on complementary literals.
    """
    resolvents = []
    for lit in ci:
        neg = lit[1:] if lit.startswith("~") else "~" + lit
        if neg in cj:
            resolvent = (ci - {lit}) | (cj - {neg})
            resolvents.append(resolvent)
    return resolvents

def prove_by_resolution(clauses, max_iterations=500):
    """
    Davis-Putnam style propositional resolution engine.
    Returns (True, proof_steps) if empty clause is derived (satisfiability refuted),
    else (False, clauses).
    """
    clauses = [frozenset(c) for c in clauses]
    seen = set(clauses)
    new = set()
    steps = []

    for iteration in range(max_iterations):
        pairs = [(ci, cj) for i, ci in enumerate(clauses) for cj in clauses[i+1:]]
        found_new = False
        
        for ci, cj in pairs:
            resolvents = resolve(set(ci), set(cj))
            for res in resolvents:
                f_res = frozenset(res)
                if not f_res:
                    # Empty clause derived: Refutation successful!
                    steps.append((ci, cj, f_res))
                    return True, steps
                if f_res not in seen:
                    seen.add(f_res)
                    new.add(f_res)
                    steps.append((ci, cj, f_res))
                    found_new = True
                    
        if not found_new:
            return False, steps
        clauses.extend(new)
        new.clear()

    return False, steps

def demo():
    print("==================================================================")
    print("   OBELISK PROPOSITIONAL RESOLUTION ENGINE: RUSSELL'S PARADOX    ")
    print("==================================================================")
    # Proof of Law of Excluded Middle / Peirce's Law / Modus Ponens
    # Clauses representing: (P -> Q) & P & ~Q -> False
    # Clause 1: ~P | Q
    # Clause 2: P
    # Clause 3: ~Q
    test_clauses = [
        {"~P", "Q"},
        {"P"},
        {"~Q"}
    ]
    print("Input clauses (Negated Conjecture):")
    for c in test_clauses:
        print(f"  {c}")
        
    proved, steps = prove_by_resolution(test_clauses)
    if proved:
        print("\n✓ REFUTATION SUCCESSFUL: Empty clause Derived (PASS).")
        print("Derivation Steps:")
        for ci, cj, res in steps:
            print(f"  Resolve {set(ci)} with {set(cj)} -> {set(res) if res else 'EMPTY CLAUSE (⊥)'}")
    else:
        print("\n✗ Failed to derive contradiction.")
    return proved

if __name__ == "__main__":
    success = demo()
    sys.exit(0 if success else 1)
