# Ticket 62 - STP: Extend Bidirectional Variant Bridge for Opaque Kernel Definitions and Grothendieck Universe Theorems

**Project:** set_theory_prover
**Importance:** 8/10
**State:** closed
**Resolution:** Completed in commit bba92f3 (`program/variant_bridge.ML` and `tests/test_two_variants_and_bridge.py`).
**Labels:** set_theory_prover, variant-bridge, mktd1, mktd2, universes
**Label Justification:** Connects Fact 9 and Fact 10 universe definitions and PKernelDef_prf across MKTD1-system and MKTD2-system via program/variant_bridge.ML.

## Context and Audit Finding
Per Fact 9 and Fact 10 (`FACTBOOK.md`), Grothendieck Universe definitions (`3.68 #DefGrothendieckUniverse`) and Theorem `3.69 #ThmUniversalClassIsUniverse` (`V universe`) are registered through the opaque `KernelDefinitions` store using `PKernelDef_prf` in `program/types/universe_definitions.ML`. Meanwhile, `program/variant_bridge.ML` translates statements and proof obligations between `MKTD1-system` (classical sequent calculus `Stmt = Ctx |- Fm`) and `MKTD2-system` (constructive dependent type theory `p : A`).

## Deliverables
1. Extend `program/variant_bridge.ML` to support `PKernelDef_prf` definition unfolding and bidirectional translation of the universe predicates (`transitive`, `Hereditary`, `Powerful`, `Tight`, `Pairful`, `universe`) between `MKTD1-theory` and `MKTD2-theory`.
2. Enforce Dunaev Tagged Ordered Pairs (never Kuratowski pairs for proper classes) and default `Class` variable sort across all translated terms.
3. Ensure strict CakeML v2000+ and Poly/ML v5.7.1+ SML'97 compatibility.
4. Expand `tests/test_two_variants_and_bridge.py` with bidirectional verification tests for `#DefGrothendieckUniverse` and `#ThmUniversalClassIsUniverse`.
