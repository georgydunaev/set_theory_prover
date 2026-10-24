#!/usr/bin/env python3
"""
set_theory_prover/tools/tptp_cnf_translator.py
TPTP (Thousands of Problems for Theorem Provers) CNF / Clause Translator.

Enables interoperability between Obelisk / Set Theory Prover clauses and external
automated theorem provers (Vampire, E-prover, Prover9, Z3) using the standard
TPTP CNF format:
    cnf(name, role, [~]p(args) | [~]q(args)).
"""

import re
import sys
import os
from typing import List, Tuple, Optional

sys.path.insert(0, os.path.dirname(__file__))
from first_order_unification import Term, Var, Const, Fn
from clause_subsumption import Literal, Clause

def term_to_tptp(t: Term) -> str:
    """Converts a first-order term to TPTP format."""
    if isinstance(t, Var):
        # In TPTP, variables must start with an uppercase letter
        name = t.name.upper()
        return name if name[0].isupper() else f"V_{name}"
    elif isinstance(t, Const):
        # In TPTP, constants must start with a lowercase letter
        name = t.name.lower()
        return name if name[0].islower() else f"c_{name}"
    elif isinstance(t, Fn):
        fname = t.name.lower()
        args = ", ".join(term_to_tptp(a) for a in t.args)
        return f"{fname}({args})"
    return str(t)

def literal_to_tptp(lit: Literal) -> str:
    """Converts a Literal to TPTP format."""
    prefix = "" if lit.positive else "~"
    pname = lit.predicate.lower()
    if lit.args:
        args = ", ".join(term_to_tptp(a) for a in lit.args)
        return f"{prefix}{pname}({args})"
    return f"{prefix}{pname}"

def clause_to_tptp(clause: Clause, name: str = "clause", role: str = "axiom") -> str:
    """Converts a Clause to a TPTP CNF record."""
    if not clause.literals:
        body = "$false"
    else:
        body = " | ".join(literal_to_tptp(lit) for lit in clause.literals)
    return f"cnf({name}, {role}, ({body}))."

def parse_tptp_cnf_line(line: str) -> Optional[Tuple[str, str, Clause]]:
    """
    Parses a single TPTP CNF line into (name, role, Clause).
    Format: cnf(name, role, (literals)).
    """
    line = line.strip()
    if not line or line.startswith("%"):
        return None  # Comment or blank line

    match = re.match(r"^cnf\s*\(\s*([a-zA-Z0-9_]+)\s*,\s*([a-zA-Z0-9_]+)\s*,\s*\((.*)\)\s*\)\s*\.$", line)
    if not match:
        match = re.match(r"^cnf\s*\(\s*([a-zA-Z0-9_]+)\s*,\s*([a-zA-Z0-9_]+)\s*,\s*(.*)\s*\)\s*\.$", line)
        if not match:
            return None

    name = match.group(1)
    role = match.group(2)
    body = match.group(3).strip()

    if body == "$false":
        return name, role, Clause([])

    # Split by '|' taking care of nested parentheses
    raw_lits = []
    curr = []
    depth = 0
    for char in body:
        if char == "(":
            depth += 1
            curr.append(char)
        elif char == ")":
            depth -= 1
            curr.append(char)
        elif char == "|" and depth == 0:
            raw_lits.append("".join(curr).strip())
            curr = []
        else:
            curr.append(char)
    if curr:
        raw_lits.append("".join(curr).strip())

    literals = []
    for rlit in raw_lits:
        positive = not rlit.startswith("~")
        if not positive:
            rlit = rlit[1:].strip()
        
        # Parse predicate and args: pred(a, b) or just pred
        p_match = re.match(r"^([a-zA-Z0-9_]+)(?:\((.*)\))?$", rlit)
        if not p_match:
            continue
        pname = p_match.group(1)
        raw_args = p_match.group(2)

        args: List[Term] = []
        if raw_args:
            # Parse simple terms (variables uppercase, constants lowercase)
            for raw_arg in [a.strip() for a in raw_args.split(",")]:
                if raw_arg[0].isupper():
                    args.append(Var(raw_arg))
                else:
                    args.append(Const(raw_arg))
        literals.append(Literal(pname, args, positive))

    return name, role, Clause(literals)
