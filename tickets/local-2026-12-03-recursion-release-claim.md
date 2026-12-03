# Qualify the generated release claim about transfinite recursion

**State:** resolved locally; no remote synchronization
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

## Resolution (2026-12-03)

The producer and regenerated changelog now describe conditional recursion
results. The release text states the MKTD1 approximation/graph-agreement
premises and audits MKTD2 records separately: 226 unfolds membership, 227/229
assume restriction equality and local equations, 228 transfers the local
equation under agreement, and 230 composes assumed equalities. It explicitly
states that a global recursion witness is not constructed. A focused regression
rejects the old unconditional wording and requires the scope qualification.
The kernel gate, presentation regressions, and post-export reference check
passed for source commit `0c3c2401715ad2aee778d7590b9bbdcc075637ce`.
The existing mathematical formalization tickets remain open.

**Done when:** Generated release wording and hand-written explanations preserve the exact conditional recursion hypotheses and identify remaining existence work.
