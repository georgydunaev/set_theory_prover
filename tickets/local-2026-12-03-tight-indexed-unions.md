# Formalize the diagonal indexed-union theorem

**State:** open local implementation ticket; not submitted to GitLab
**Date:** 2026-12-03
**Depends on:** [pure-function-graphs](local-2026-12-03-pure-function-graphs.md), [set-image-replacement](local-2026-12-03-set-image-replacement.md)

Port foundations/130_classes_as_types.tex lem:tight_universe_indexed_union. State sethood and wellorderability of U, transitivity, omega in U, pairing, and the exact Tight equivalence. Establish the strict cardinal bound for the union; instantiating Tight at the union alone is insufficient.

Use ordinary Kuratowski function graphs in the diagonal argument: their individual pairs lie in U by pairing alone. Do not use tagged-encoding closure proved from indexed-union closure, which would be circular here. Select least preimages in the fixed wellordering; treat the empty index family first.

Acceptance: the guarded IndexedUnionClosed(U) conclusion, proof objects and explicit choice/ordering footprint; no extension to arbitrary proper-class universes from set-cardinal comparability.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** the guarded IndexedUnionClosed(U) conclusion, proof objects and explicit choice/ordering footprint; no extension to arbitrary proper-class universes from set-cardinal comparability.
