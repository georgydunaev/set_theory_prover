# Normalize class functions and derive graph-agreement laws

**State:** open local implementation ticket; not submitted to GitLab
**Date:** 2026-12-03
**Depends on:** None

ClassFunc currently constrains represented fibres but does not prohibit irrelevant non-pair elements. The manuscript's ordinary function graphs are pure. Recursion exports 3.95 and 3.97 retain an explicit graph-agreement implication.

Implement a conservative PureGraph predicate (every member is a tagged pair of sets), normalization preserving domain and values, and graph extensionality under purity. Derive the exact Agr(g,h) premise used by those exports for pure set-valued graphs, including disjoint domains and off-domain V defaults. Reuse thm_projections_of_pair and thm_eval_unique_pair in type_former_models.ML.

Acceptance: checked derivations, no purity silently inferred from ClassFunc, rejection of the counterexample obtained by adjoining a non-pair object. Do not equate equal total values with equal arbitrary graph classes.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** checked derivations, no purity silently inferred from ClassFunc, rejection of the counterexample obtained by adjoining a non-pair object. Do not equate equal total values with equal arbitrary graph classes.
