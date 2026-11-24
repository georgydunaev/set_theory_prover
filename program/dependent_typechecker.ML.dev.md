# dependent_typechecker.ML: local invariants

TCB for MKTD2-system (with `dependent_eval.ML`). See GitLab #8079 and
`docs/AUDIT_2026-11-24_CROSS_REPO_TOP_PROBLEMS.md` (P1).

## Formation rules (never weaken)
- `sortOf ctx a` is the only way to accept `a` as a type: its type must normalize to
  `Universe i` or `TProp`; anything else raises `TypeError`. Pi, Sigma, Lam, Let, Id, Refine,
  ValDecl, FunDecl and TypeDecl all go through it. Never reintroduce a `| _ => Universe 0` fallback.
- `Pi` into `TProp` is `TProp` (impredicative Prop, proof-irrelevant model). All other Pi are
  predicative: `Universe (max i j)`, with `TProp` counting as level 0 (`TProp : Universe 0`).
- `Sigma` is `TProp` only if both components are `TProp`. A strong Sigma over a large carrier
  (e.g. `Exists x : TClass`) must stay in `Universe i`: an impredicative strong sum is
  inconsistent (Coquand).
- `Refine (x : A | p)` lives in the sort of `A`. Before #8079 it was always `Universe 0`, so
  `Refine (x : Universe 0 | p) : Universe 0` (Type:Type pattern). Do not add Refine
  introduction/elimination rules without re-checking universe levels.
- `TypeDecl` declares `name : Pi params. <actual sort of body>`, not a hard-coded `Universe 0`.
- `illFormedContextEntries ctx` must return `[]` for `VerifiedTheorems.globalTheoremContext`;
  `verifyTheorem` checks `sortOf` of every statement before checking the proof.

## Tests
`poly -q --use tests/sml_slices/slice_e_mktd2_formation_rules.ML </dev/null` (run from repo root):
14 exact assertions; 10 of them fail on the pre-#8079 checker.
