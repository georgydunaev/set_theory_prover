# Normalize class functions and derive graph-agreement laws

**State:** open local implementation ticket; GitLab #8158 (open)
**Date:** 2026-12-03
**Depends on:** None

MKTD1 now defines ClassFunc as Family together with SetValued. PureGraph is
an explicit conjunct of Family. Membership in a graph therefore supplies a
pair of sets, and a represented fibre has a set value. Evaluation outside
the domain returns V. Since V is proper, an equal set value in another class
function forces the corresponding fibre to exist there.

Implemented in program/types/type_former_models.ML. The kernel checks that
PurePart is pure, preserves every represented pair of sets, and fixes a pure
graph. The latter equality preserves both the domain and every evaluation of
an MKTD1 class function. The nonpair rejection regression remains in place.
Entry thm_class_function_agreement derives the precise membership agreement used in thm_transfinite_approx_coherence and thm_transfinite_recursion_uniqueness.
Entries thm_approx_coherence_on_overlap and thm_recursion_graph_unique apply it to approximation coherence and graph uniqueness.

Local implementation complete for MKTD1. The claim about normalization concerns
pure graphs and represented pairs of sets. MKTD2 has its own function predicate.
External tracker status has not been verified here.
