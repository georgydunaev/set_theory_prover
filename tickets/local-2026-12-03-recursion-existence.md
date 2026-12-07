# Construct all ordinal approximations and the global recursion graph

**State:** open local implementation ticket; GitLab #8159 (open)
**Date:** 2026-12-03
**Depends on:** [pure-function-graphs](local-2026-12-03-pure-function-graphs.md), [set-image-replacement](local-2026-12-03-set-image-replacement.md)

Parent: foundations/tickets/local-2026-12-03-recursion-export-scope.md. Conditional entries 3.95–3.98 do not prove global approximation existence.

Formalize coherence for pure approximation graphs, least-counterexample induction on set ordinals, Replacement collecting unique earlier approximations, and successor extension by a set value. Construct the union graph and prove purity, ClassFunc, domain On, and the exact Cover(G,F) premise. Apply the existing conditional equation and uniqueness theorems only after deriving their premises. Keep ordinary set-ordinal indices separate from proper-class evaluation.

Acceptance: total set-valued pure G on V yields a unique pure F on On with the recursion equation; empty and successor approximations checked; no assumed pst_transfinite_recursion and no graph existence hidden in a helper premise.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** total set-valued pure G on V yields a unique pure F on On with the recursion equation; empty and successor approximations checked; no assumed pst_transfinite_recursion and no graph existence hidden in a helper premise.

Implementation evidence, 2026-12-05
Entries 3.124 and 3.125 discharge graph agreement and prove coherence on the
overlap and graph uniqueness for any two solutions with domain On. The open
existence proof must construct a set approximation on each ordinal domain,
collect earlier stages at limits, and prove that the union graph has domain On.

Entry 3.132 constructs the zero approximation for an arbitrary generator.
Entries 3.127–3.129 provide the set-image, restriction and domain lemmas needed
for collection. Successor extension, limit coherence of the union, and the
construction of the global solution still require kernel derivations.

Entry 3.140 (thm_successor_recursion_approximation) constructs the successor
extension and specializes it to the empty approximation from 3.132. Limit
approximations and the global union graph remain open.
