# Discharge stage and rank membership for set universes

**State:** open local implementation ticket; GitLab #8168 (open)
**Date:** 2026-12-03
**Depends on:** [canonical-graph-realization](local-2026-12-03-canonical-graph-realization.md), [tight-indexed-unions](local-2026-12-03-tight-indexed-unions.md)

Parent: foundations/tickets/local-2026-12-03-hierarchy-premises.md.

For wellorderable set universes in the exact six-clause def_class_universe sense, derive unary union closure with the pure identity graph, then stage membership for B in U intersect On by transfinite induction, and rank membership for x in U by membership induction. Supply every function/domain/setness guard in indexed-union applications. Combine these proofs with the canonical graph laws and specialize thm_universe_eq_von_neumann_stage_inter_on.

Acceptance: a checked theorem U = VStageGraph(U intersect On) with only the stated set-universe/wellorderability hypotheses; no canonical-law or closure premise left undisclosed. Review the proof's axiom footprint and source-generated formula; do not hand-edit generated files or publish an old PDF.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** a checked theorem U = VStageGraph(U intersect On) with only the stated set-universe/wellorderability hypotheses; no canonical-law or closure premise left undisclosed. Review the proof's axiom footprint and source-generated formula; do not hand-edit generated files or publish an old PDF.
