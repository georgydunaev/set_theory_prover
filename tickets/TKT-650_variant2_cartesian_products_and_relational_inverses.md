# TKT-650: Cartesian Products and Relational Inverses with Dunaev Tagged Ordered Pairs in Variant 2 (MKTD2 Formulas-as-Types)

- **Ticket ID**: TKT-650
- **Status**: OPEN
- **Priority**: HIGH
- **Repositories**: `set_theory_prover`
- **Proof Assistant Variant**: Variant 2 (Higher-Order Formulas-as-Types / MKTD2)
- **CakeML / Poly/ML Portability**: Enforce pure SML'97 core compatibility, zero raw non-ASCII string bytes

## Problem Identification & Mathematical Goals

Following the successful formalization of relational composition and bijection predicates in TKT-649, Proof Assistant Variant 2 (`MKTD2`, higher-order formulas-as-types kernel in `program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML`, `program/nbg_functions.ML`, and `program/nbg_tactics.ML`) requires rigorous foundations for Cartesian products and relational inverses:

1. **Cartesian Product of Classes (`cartesianProd (A, B)`)**:
   - Define the binary operation `A * B` using Morse-Kelley class comprehension over Dunaev Tagged Ordered Pairs:
     `{ p : Class | exists (x : Class). exists (y : Class). x in A /\ y in B /\ p = [x, y]_D }`
   - Strictly forbid Kuratowski pairs for proper classes per FACTBOOK.
2. **Relational Inverse (`relationalInverse (R)`)**:
   - Define `R^(-1)` as:
     `{ p : Class | exists (x : Class). exists (y : Class). [x, y]_D in R /\ p = [y, x]_D }`
3. **Constructive Proof Programs in SML**:
   - Constructive lambda term witnessing the involutive property of relational inverse:
     `proofInverseInvolutive`: for any relation `R`, `(R^(-1))^(-1) = R`.
   - Constructive lambda term witnessing that the inverse of a bijective relation is bijective:
     `proofBijectiveInverse`: for any relation `f` and class `b`, if `isBijectiveRel (f, b)`, then `isBijectiveRel (relationalInverse(f), domain(f))`.
4. **Surface Language Theorems in `examples/cognitive_synthesis_theorems.nbg`**:
   - `prod_intro`: `forall (A : Class). forall (B : Class). forall (x : Class). forall (y : Class). x in A implies (y in B implies [x, y]_D in (A * B))`
   - `prod_elim_left`: `forall (A : Class). forall (B : Class). forall (x : Class). forall (y : Class). [x, y]_D in (A * B) implies x in A`
   - `prod_elim_right`: `forall (A : Class). forall (B : Class). forall (x : Class). forall (y : Class). [x, y]_D in (A * B) implies y in B`
5. **CakeML & Poly/ML Portability**:
   - Update `dist/obelisk_unfolded.ML` via `unfold_obelisk_to_polyml.py --compile`.
   - Verify syntax and typechecking in Poly/ML and CakeML test suites.

## Acceptance Criteria
- All definitions and proofs implemented in `program/nbg_functions.ML`.
- Poly/ML and CakeML unit test suites pass cleanly.
- Pure ASCII formatting with zero emojis and zero directional arrows.
