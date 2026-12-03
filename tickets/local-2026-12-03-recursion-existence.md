# Construct all ordinal approximations and the global recursion graph

**State:** open local implementation ticket; not submitted to GitLab
**Date:** 2026-12-03
**Depends on:** [pure-function-graphs](local-2026-12-03-pure-function-graphs.md), [set-image-replacement](local-2026-12-03-set-image-replacement.md)

Parent: foundations/tickets/local-2026-12-03-recursion-export-scope.md. Conditional entries 3.95–3.98 do not prove global approximation existence.

Formalize coherence for pure approximation graphs, least-counterexample induction on set ordinals, Replacement collecting unique earlier approximations, and successor extension by a set value. Construct the union graph and prove purity, ClassFunc, domain On, and the exact Cover(G,F) premise. Apply the existing conditional equation and uniqueness theorems only after deriving their premises. Keep ordinary set-ordinal indices separate from proper-class evaluation.

Acceptance: total set-valued pure G on V yields a unique pure F on On with the recursion equation; empty and successor approximations checked; no assumed ax_transfinite_recursion and no graph existence hidden in a helper premise.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** total set-valued pure G on V yields a unique pure F on On with the recursion equation; empty and successor approximations checked; no assumed ax_transfinite_recursion and no graph existence hidden in a helper premise.
