# Reject negative natural literals and universe levels

**State:** resolved locally; targeted regressions pass; not submitted to GitLab
**Date:** 2026-12-03

Before the fix, direct inference returned Nat for NatLit(~1) and Type 0 for
Universe(~1). This contradicted the model grammar n,i in the natural numbers.
dependent_typechecker.ML now rejects both with TypeError, including nested
uses; universe successor overflow is reported as TypeError. Slice e includes
seven exact positive/negative AST assertions and passes 29/29. Syntax comments,
the checker sidecar and the MKTD2 model describe the same boundary. This does
not assert completeness of normalization or semantic soundness of all rules.

Scope excludes Jech.

Validation: the full kernel gate passed after updating its expected slice-e
count from 22 to 29. The first run's only failure was the obsolete success
count, not a failing assertion (all 29 assertions passed). The gate now checks
the expanded count explicitly. Foundations: 313 tests passed, one skipped.

**Done when:** Negative indices reject, universe overflow is explicit, ordinary numerals still check, and formation regressions pass.
