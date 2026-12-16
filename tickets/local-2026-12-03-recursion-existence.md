# Construct all ordinal approximations and the global recursion graph

**Local implementation:** MKTD1 existence and uniqueness proved. GitLab #8159 tracks the ticket.
**Date:** 2026-12-03
**Depends on:** [pure-function-graphs](local-2026-12-03-pure-function-graphs.md), [set-image-replacement](local-2026-12-03-set-image-replacement.md)

Parent: foundations/tickets/local-2026-12-03-recursion-export-scope.md. The conditional recursion theorems alone do not prove global approximation existence.

Formalize coherence for pure approximation graphs, least-counterexample induction on set ordinals, Replacement collecting unique earlier approximations, and successor extension by a set value. Construct the union graph and prove purity, ClassFunc, domain On, and the exact Cover(G,F) premise. Apply the existing conditional equation and uniqueness theorems only after deriving their premises. Keep ordinary set-ordinal indices separate from proper-class evaluation.

Acceptance: total set-valued pure G on V yields a unique pure F on On with the recursion equation; empty and successor approximations checked; no assumed pst_transfinite_recursion and no graph existence hidden in a helper premise.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** total set-valued pure G on V yields a unique pure F on On with the recursion equation; empty and successor approximations checked; no assumed pst_transfinite_recursion and no graph existence hidden in a helper premise.

## MKTD1 proof

The checked construction in `program/mktd1/library/limit_recursion_approximation.ML` glues compatible set approximations. At an index x it chooses an approximation on Succ(x), then uses coherence to prove that its value agrees with the earlier approximations. The resulting limit approximation is unique (thm_limit_recursion_approximation). Ordinal induction gives a unique set approximation on every set ordinal (thm_ordinal_recursion_approximation).

For a class function G with domain V, the same choice at each ordinal defines a class graph on On. The proof establishes the domain and recursion law for this graph and applies thm_recursion_graph_unique. The result is a unique F satisfying RecSolution(G,F) (thm_transfinite_recursion).
