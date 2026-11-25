# dependent_typechecker.ML: local invariants

TCB for MKTD2-system (with `dependent_eval.ML`). See GitLab #8079 and
the cross-repo audit of 2026-11-24, P1 (removed document; see `docs/REMOVED_DOCUMENTS.md`).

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
- `illFormedContextEntries ctx` reads the context as a telescope (head declared first): each
  type is checked against the earlier entries only, and a repeated name is an error. It must
  return `[]` for `VerifiedTheorems.globalTheoremContext`;
  `verifyTheorem` checks `sortOf` of every statement before checking the proof.

- `let x : A = t in u` types `u` under `x : A` (an ascription the library relies on) and
  returns `B[t/x]`, never `B`: the bound `x` must not escape. In checking mode the binder is
  renamed if the expected type mentions an outer `x`.
- Checking `fn x : A => b` against `Pi (y : A) B` renames `x` first if `x` is free in `B`
  (otherwise an outer `x` of `B` is captured; this proved `forall x y : Class, x = y`).
  `NatRec` builds its step type with `fresh` names over the motive's free variables.
- `Const c` resolves to the LAST declaration of `c` in the context (the global signature is the
  suffix; local binders are prepended). A local binder must never shadow a constant: typing
  would use the binder's type while substitution and `unfoldDefs` treat `c` as the constant.
- Encodings that introduce a binder (`VerifiedTheorems.Or`) take a `fresh` name over the
  operands' free variables; a fixed name captured the class variable `C` in three bridged
  statements.

## Tests
`poly -q --use tests/sml_slices/slice_e_mktd2_formation_rules.ML </dev/null` (run from repo root):
22 exact assertions (10 fail on the pre-#8079 checker; 8 cover let, the telescope, constant lookup
and binder capture in checking mode).
`variants/variant2_higher_order/higher_order_assistant.ML` (gate step 3b) cross-checks all bridged
statements.
