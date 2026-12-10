# Derive the laws of the corrected canonical graph constants

**State:** open local implementation ticket; GitLab #8143 (open)
**Date:** 2026-12-03
**Depends on:** [recursion-existence](local-2026-12-03-recursion-existence.md), [set-rank-construction](local-2026-12-03-set-rank-construction.md)

The size defect of def_von_neumann_stage_graph and def_set_rank_graph has been fixed with universal class quantifiers inside membership comprehensions. Checked sub-witness lemmas exist, but these do not supply witnesses or prove the laws.

Turn foundations/150_ordinals.tex prop:canonical_hierarchy_graph_scope into kernel derivations: the constructed pure hierarchy and rank graphs are witnesses, all witnesses agree on represented set arguments, and their common graphs equal the intended graphs. Check Ord as ordinal class: a proper ordinal class is On; total H(On)=V, Succ(On)=On, Power(V)=V, and union of all set stages is V. Prove these instances instead of narrowing VStageLaws silently.

Acceptance: unconditional VStageLaws(VStageGraph) and SetRankLaws(SetRankGraph,VStageGraph), with no Set(graph) assumption and no inference-rule changes. Existing thm_universe_eq_von_neumann_stage_inter_on retains its exact statement.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** unconditional VStageLaws(VStageGraph) and SetRankLaws(SetRankGraph,VStageGraph), with no Set(graph) assumption and no inference-rule changes. Existing thm_universe_eq_von_neumann_stage_inter_on retains its exact statement.
