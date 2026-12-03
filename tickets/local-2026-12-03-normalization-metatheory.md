# Establish normalization and canonicity for a precisely delimited core

**State:** partial: unrestricted claim refuted; pure-core proof remains open; not synchronized remotely
**Date:** 2026-12-03

Depends on computation-contract. Define the reduction relation and scope of the theorem, prove subject reduction and termination/canonicity or give an explicit reduction-preserving embedding into a calculus with these results. Account for impredicative Prop, Sigma formation, Prop-only transport, opaque signatures and reflective set-theoretic definitions. A test suite or runtime fuel bound is not this proof. Link existing MKTD2 semantic-postulate validation rather than assuming it completed.

Jech is excluded. Record implementation evidence and remaining obligations separately.

## Implementation evidence

The comprehension example in docs/COMPUTATION_CONTRACT.md establishes an infinite unrestricted delta-expansion without choice or LEM. A general proof for a precisely delimited pure core, plus correspondence to this implementation, has not been supplied. Runtime fuel, output rechecking and tests are not substitutes. Existing local-2026-12-03-mktd2-semantic-postulate-validation.md remains relevant. No model-wide soundness or canonicity claim is made.

Targeted suites: slice ag 27/27 and slice ah 25/25. The final gate certificate records validation of the committed source revision.

**Done when:** A precisely delimited core has a full normalization/canonicity proof and implementation correspondence, or a counterexample with an explicit corrected claim; fuel bounds do not count as a proof.
