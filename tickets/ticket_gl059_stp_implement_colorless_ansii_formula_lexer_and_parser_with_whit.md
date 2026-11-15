# Ticket 59 - STP: Implement Colorless ANSII Formula Lexer and Parser with Whitespace-Delimited Membership Tokens

**Project:** set_theory_prover
**Importance:** 8/10
**State:** closed
**Resolution:** Completed in commit bba92f3 (`program/ansii_parser.ML` and `tests/test_ansii_parser.py`).
**Labels:** set_theory_prover, parser, ansii, mktd1, cakeml-polyml
**Label Justification:** Implements the colorless ANSII parser and whitespace-delimited membership token rule specified in catalog/rules/set_theory_rules.html.

## Context and Audit Finding
Per `catalog/rules/set_theory_rules.html`, a dedicated parser of colorless ANSII formulas and terms must operate without relying on terminal ANSI color escape sequences (which are for web/terminal visuals only). In ANSII mode, the membership relations `in` and `notin` must always be emitted with surrounding whitespace (`" in "`, `" notin "`) so lexical tokenisation is completely unambiguous against identifier characters.

## Deliverables
1. Audit `program/newchecker/03_printers.ML` and `program/types/ast_formatter.ML` to verify that colorless ANSII formatting always emits surrounding whitespace around `" in "` and `" notin "`.
2. Implement a portable SML'97 colorless ANSII lexer and parser module (`program/ansii_parser.ML`) compatible with both CakeML v2000+ and Poly/ML v5.7.1+ (zero raw non-ASCII UTF-8 bytes, isolated compiler pragmas).
3. Respect the Off-by-One invariant (`Class_Expre` and `Fm_Expre` AST construction, default variable sort `Class`, fierce avoidance of `Set` sort in class comprehension `{x | phi(x)}`).
4. Add unit and round-trip tests in `tests/test_ansii_parser.py` checking that printed colorless ANSII formulas for `MKTD1-theory` axioms, definitions, and binders parse back to alpha-equivalent AST expressions.
