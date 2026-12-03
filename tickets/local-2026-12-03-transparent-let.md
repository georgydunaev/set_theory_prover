# Local let definitions must participate in conversion

**State:** implemented; final gate tracked by revision certificate; local, not synchronized remotely
**Date:** 2026-12-03

The compiler invariant exposed a completeness mismatch: evaluation reduces
`let x:A=t in u`, but checking u treated x as an opaque assumption. Thus even
`let n:Nat=0 in let p:Id Nat n 0=refl 0 in p` was rejected. Make the checked
binding transparent while preserving its declared dependent type. Validate the
binding even if unused. Use capture-avoiding substitution and a typed identity
application as an ascription; never inline an unannotated dependent pair.

Acceptance: infer/check agree on transparent locals, dependent ascriptions are
preserved, shadowing and malformed unused definitions remain rejected, compiler
induction can use readable local names, existing kernel tests pass. No new axiom
or conversion equality is introduced; this implements existing zeta reduction.

## Implementation evidence

Implemented typed-identity ascription during capture-avoiding local substitution
in both inference and checking. Slice al: 12 checks, including dependent Sigma
annotations, transparent type/value aliases, shadowing, and malformed unused
bindings. The model rule and checker sidecar now describe this same behavior.
The generic compiler proof uses these local defining equalities successfully.

**Done when:** infer/check agree on transparent locals, dependent ascriptions are preserved, shadowing and malformed unused definitions remain rejected, compiler induction can use readable local names, existing kernel tests pass. No new axiom or conversion equality is introduced; this implements existing zeta reduction.
