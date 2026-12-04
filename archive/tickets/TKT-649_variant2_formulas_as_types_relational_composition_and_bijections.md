# TKT-649: Constructive Theorem Proofs for Relational Composition and Bijections in Proof Assistant Variant 2 (MKTD2 Formulas-as-Types)

- **Ticket ID**: TKT-649
- **Status**: VERIFIED / COMPLETED
- **Date**: 2026-11-13
- **Repositories**: `set_theory_prover`
- **Proof Assistant Variant**: Variant 2 (Higher-Order Formulas-as-Types / MKTD2)
- **CakeML / Poly/ML Portability**: Verified pure SML'97 core compatibility, zero raw non-ASCII string bytes

## Problem Identification & Mathematical Goals

In Proof Assistant Variant 2 (`MKTD2`, higher-order formulas-as-types kernel implemented across `program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML`, `program/nbg_tactics.ML`, and `.nbg` surface programs), relational and functional algebra lacked:
1. Formal definitions for surjective relations (`isSurjectiveRel`) and bijective relations (`isBijectiveRel`) over arbitrary classes using Morse-Kelley class theory with Dunaev Tagged Ordered Pairs (`[A, B]_D`).
2. Constructive proof programs verifying the preservation of single-valuedness under relational composition (`proofSingleValuedComp`).
3. Constructive proof programs verifying the preservation of injectivity under relational composition (`proofInjectiveComp`).
4. Constructive projection proof programs for extracting component single-valuedness, injectivity, and surjectivity from bijective relations (`proofBijectiveElimSV`, `proofBijectiveElimInj`, `proofBijectiveElimSurj`).
5. Surface-level constructive theorem proofs in `examples/cognitive_synthesis_theorems.nbg` for relational inclusion chaining (`rel_chain_trans`), intersection elimination (`inter_subclass_left`, `inter_subclass_right`), union introduction (`union_intro_left`, `union_intro_right`), and union distributivity over intersection (`union_distrib_inter`).

## Resolution & Implementation

1. **Relational and Bijective Predicates (`program/nbg_functions.ML`)**:
   - Implemented `isSurjectiveRel (f, b)` as:
     `forall (y : Class). y in b -> exists (x : Class). [x, y]_D in f`
   - Implemented `isBijectiveRel (f, b)` as:
     `isSingleValued(f) /\ (isInjectiveRel(f) /\ isSurjectiveRel(f, b))`
   - Adhered strictly to Dunaev Tagged Ordered Pairs (`CDunaevPair`), avoiding Kuratowski pairs for classes per FACTBOOK.

2. **Constructive Proof Programs (`program/nbg_functions.ML`)**:
   - `proofSingleValuedComp`: Constructs an explicit lambda term witnessing that if relation `R` is single-valued and relation `S` is single-valued, then for witnesses `[x, y1]_D in R`, `[y1, z1]_D in S`, `[x, y2]_D in R`, `[y2, z2]_D in S`, equality `y1 = y2` holds by single-valuedness of `R`, Leibniz rewrite substitutes `y1` with `y2` in `[y1, z1]_D in S`, and `z1 = z2` follows by single-valuedness of `S`.
   - `proofInjectiveComp`: Constructs an explicit lambda term witnessing that if `R` and `S` are injective relations, then for witnesses `[x1, y1]_D in R`, `[y1, z]_D in S`, `[x2, y2]_D in R`, `[y2, z]_D in S`, equality `y1 = y2` holds by injectivity of `S`, Leibniz rewrite substitutes `y1` with `y2` in `[x1, y1]_D in R`, and `x1 = x2` follows by injectivity of `R`.
   - `proofBijectiveElimSV`, `proofBijectiveElimInj`, `proofBijectiveElimSurj`: Explicit lambda terms extracting the respective components from `isBijectiveRel`.

3. **Surface Language Theorem Proofs (`examples/cognitive_synthesis_theorems.nbg`)**:
   - Added 6 new constructive theorem programs:
     - `inter_subclass_left`: `forall (A : Class). forall (B : Class). forall (x : Class). (x in A /\ x in B) -> x in A`
     - `inter_subclass_right`: `forall (A : Class). forall (B : Class). forall (x : Class). (x in A /\ x in B) -> x in B`
     - `union_intro_left`: `forall (A : Class). forall (B : Class). forall (x : Class). x in A -> (x in A \/ x in B)`
     - `union_intro_right`: `forall (A : Class). forall (B : Class). forall (x : Class). x in B -> (x in A \/ x in B)`
     - `union_distrib_inter`: `forall (A : Class). forall (B : Class). forall (C : Class). forall (x : Class). (x in A \/ (x in B /\ x in C)) -> ((x in A \/ x in B) /\ (x in A \/ x in C))`
     - `rel_chain_trans`: `forall (A : Class). forall (B : Class). forall (C : Class). forall (x : Class). (x in A -> x in B) -> (x in B -> x in C) -> (x in A -> x in C)`
   - Brought total verified theorems in `cognitive_synthesis_theorems.nbg` from 6 to 12.

4. **Testing and Monolithic CakeML Unfolding**:
   - Expanded `tests/test_nbg_functions.py` to typecheck all newly added proofs and predicates in Poly/ML.
   - Added test `test_cognitive_synthesis_theorems_in_polyml` asserting all 12 theorems compile and verify cleanly.
   - Regenerated `dist/obelisk_unfolded.ML` via `unfold_obelisk_to_polyml.py --compile`.
   - Verified pure SML'97 portability through CakeML test suite (`test_cakeml_compatibility.py`).
