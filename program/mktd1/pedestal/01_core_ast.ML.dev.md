# 01_core_ast.ML: invariants

## Quote/antiquote normal form (PLAN_9 §1.3, #8235)

Expressions are kept in normal form: no `⟦‹e›⟧` (it is `e`) and no `‹⟦c⟧›` (it is `c`).
The pedestal compares statements structurally, so one formula must have one representation.

- Build antiquotations with `mk_anti` and quotations with `mk_quote`. The constructors `EAnti`
  and `HQuote` appear directly only in patterns and in the two functions themselves.
- `Fm_EQuote`/`Fm_Unquote` (`05_rules.ML`) are `mk_quote`/`mk_anti`. A statement or context slot
  that holds `⟦φ⟧` is therefore the variable `φ`; a rule that needs the formula reads it with
  `Fm_Unquote`, never by matching `EInject (HQuote _)`.
- The capturing splices in `04_subst.ML` (`⟦φ⟧[‹ψ›/φ] = ψ`, `⟦κ⟧[‹t›/κ] = t`) return normal forms.
- Check: `tests/pedestal_fm_code_splice.ML`, item 6. Codes as arguments of `IFV`, `CtxIFV`, `FFI`:
  `tests/pedestal_refl_dec.ML`.
