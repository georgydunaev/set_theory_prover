# Specify the executable fragment and computational outcomes

**State:** implemented locally; GitLab #8148 (closed)
**Date:** 2026-12-03

No choice/LEM blacklist proves computability. Specify transparent definitions, closed data, opaque heads, strong Sigma versus Prop existentials, and explicit resource failure. Expose result inspection without calling a neutral term a value. Include checked witness projection and negative extraction tests.

Jech is excluded. Record implementation evidence and remaining obligations separately.

## Implementation evidence

docs/reference/bootstrap/COMPUTATION_CONTRACT.md specifies the pure computational reduction relation, separate mathematical definition exposure, result categories, and resource boundaries. It includes the comprehension counterexample to the no-choice/no-LEM criterion. The ODL witness example and slice ag distinguish strong Sigma projection from a Prop existential.

Targeted suites: slice ag 27/27 and slice ah 25/25. The final gate certificate records validation of the committed source revision.

**Done when:** The contract distinguishes data, proofs, neutral results and resource failure, with checked witness extraction and negative extraction regressions.
