# Typed proof data and executable checker boundary

**State:** in progress; local, not synchronized remotely
**Date:** 2026-12-03

Replace the propositional pilot's Church proof encoding with fixed positive data,
so its syntax is an ordinary finite tree. Add Sum and Tree with dependent
structural recursion to MKTD2; validate carrier universes, constructor fields,
recursor motives and branches, computation, substitution and normalization.
Use typed success/error alternatives for the new ODL K/S/MP checker. Its input
contains only K/S axiom instances and MP nodes. Formula syntax uses trees, so
malformed prefix strings cannot inhabit Formula.

Add a strict external JSON decoder that constructs data and invokes the ODL
checker. Reject invalid proofs, mismatched goals, malformed input and resource
exhaustion. The external decoder must not implement inference rules. Record
comparison with MKTD1's corresponding rules and the trust boundary.

Acceptance: positive/negative kernel and end-to-end tests, gate, updated models
and bootstrap documents, regenerated report with matching provenance. This
milestone does not claim full MKTD1/MKTD2 hosting, arbitrary inductive schemas,
or a machine-checked general soundness theorem. Jech is excluded.
