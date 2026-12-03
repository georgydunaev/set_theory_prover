# Normalize computational terms beneath every binder

**State:** implemented locally; not synchronized remotely
**Date:** 2026-12-03

Depends on computation-contract. Replace normalize = eval with a bounded full beta/iota/zeta normalizer, safe environment handling, and function eta reduction. Cover all AST forms, neutral eliminators, symbolic overflow successors, capture, idempotence and type preservation fixtures. Distinguish finite evaluation from a normalization theorem.

Jech is excluded. Record implementation evidence and remaining obligations separately.

## Implementation evidence

DependentEval.normalizeFuel now uses normal-order head reduction followed by full normalization beneath binders, proof constructors, neutral eliminators, Nat and List. Environment insertion avoids capture. Function eta is included; Sigma eta is not added. Shared fuel and the slice ag tests cover idempotence, selected subject-reduction instances, capture and exhaustion. This is not a general strong-normalization theorem.

Targeted suites: slice ag 27/27 and slice ah 25/25. The final gate certificate records validation of the committed source revision.

**Done when:** All current constructors normalize under binders without capture, budgets remain shared, and idempotence, reduction-strategy and exhaustion regressions pass.
