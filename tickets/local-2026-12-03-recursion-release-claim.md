# Qualify the generated release claim about transfinite recursion

**State:** open local ticket; no remote synchronization
**Date:** 2026-12-03
**Priority:** high
**Affected repositories:** set_theory_prover, foundations, obeliskproofassistant.github.io

## Confirmed inconsistency

program/html_generator.ML contains the v1.4.0 release text:
“Formalized and verified the NBG/MK Transfinite Recursion Theorem” on On,
claiming both MKTD1 entries 3.91–3.98 and MKTD2 records 226–230.
This describes the full theorem without its remaining proof obligations.

foundations/150_ordinals.tex, paragraph “Exact scope of the kernel-checked
entries 3.95--3.98”, explicitly retains graph-agreement and approximation
premises. The generated catalogue itself retains the graph-agreement implication
in 3.95 and 3.97. Global approximation existence remains open in
[recursion-existence](local-2026-12-03-recursion-existence.md).
Verified status means the displayed conditional statement was checked; it does
not certify the unconditional existence-and-uniqueness theorem.

## Work and acceptance

Correct the producer's release prose to describe the checked conditional
coherence/equation/uniqueness statements and identify the remaining existence
and graph-agreement obligations. Audit the cited MKTD2 records individually,
including assumptions, before making a claim covering both systems. Regenerate
consumer pages through the exporter. Add a focused presentation regression
preventing the old unconditional wording from returning. Preserve actual proof
status and catalogue identifiers. Link the manuscript's exact scope discussion.

This is a presentation correction, separate from implementing the existing
recursion proof tickets. Jech is excluded.
