# Construct set rank from the ordinary hierarchy

**State:** open local implementation ticket; not submitted to GitLab
**Date:** 2026-12-03
**Depends on:** [recursion-existence](local-2026-12-03-recursion-existence.md)

Build the hierarchy from the specified powerset-union step. Prove stage transitivity, monotonicity and continuity only at nonzero limits. Membership induction plus Replacement shows every set lies in some stage. Define rank by the least set ordinal rho with x subset V_rho, and prove the rank recursion and x in V_(rho+1).

Acceptance: a pure class graph Q with domain V, set ordinal values, all three SetRankLaws clauses relative to the constructed hierarchy, and ranks of emptyset, {emptyset}, {{emptyset}}. Do not introduce a general founded-recursion theorem if the least-stage construction suffices.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** a pure class graph Q with domain V, set ordinal values, all three SetRankLaws clauses relative to the constructed hierarchy, and ranks of emptyset, {emptyset}, {{emptyset}}. Do not introduce a general founded-recursion theorem if the least-stage construction suffices.
