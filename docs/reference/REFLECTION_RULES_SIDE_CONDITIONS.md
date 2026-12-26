# Side conditions of the reflection rules `Omnis` and `Credo`

What the MKTD1 pedestal (`program/mktd1/pedestal/`) checks when it applies the reflection rules, and why
each check is there. The rules themselves, and what they mean, are in
`docs/reference/rules/mktd1_rules.tex` (section "Reflection, theory transfer, and unchecked postulates"); the stratification is in FACTBOOK section 3.
A soundness argument on paper, not machine-checked, is in `docs/reference/models/mktd1_model.tex` (lemma
"Instances of a plain derivation" and the induction after it); this note records only the
implementation.

## 1. The rules (`05_rules.ML`, exposed by `ThmWithPrf :> THM_PEDESTAL` in `07_theorems.ML`)

### `Omnis` (`Omnis_Stmt_Expression`, proof constructor `POmnis_prf`)

From a derived statement `(W, C ⊢ φ)`, for any theory `W`, it derives `(ℱ, [] ⊢ Holds(W, C ⊢ φ))`.
`Thm` is abstract outside `ThmWithPrf`, so `Omnis` can only be applied to a statement that the pedestal
has derived. `Omnis_guard` (`07_theorems.ML`) also requires that `PedestalDefinitions.free_codes_stmt`
(`06_definitions.ML`) accepts the statement: it refuses a free variable of sort Variable or Type, one
name used at two sorts, and every node whose variables it cannot see (#8239). Such a statement may be
derivable while one of its instances is not.

### `Credo` (`Credo_Stmt_Expression`, proof constructor `PCredo_prf`, entry `rul_soundness_of_full_theory`)

From a derived statement `(th, l ⊢ ψ)` it derives `S` only if

1. the theory is `ℱ` (otherwise: `"Credo: the rule works only for a complete theory F."`);
2. the context is empty, `l = []` (otherwise: `"Credo: the context is not empty."`);
3. the conclusion is `Holds(S)` (otherwise: `"Credo: the rule is not applicable for this formula."`);
4. the theory of `S` is `ℱ`, or `free_codes_stmt` accepts `S` and finds no free code variable in it
   (otherwise: `"Credo: a statement of a theory other than F may not have free code variables
   (#8239)"`).

Why the context must be empty: the identity rule always gives `(ℱ, [Holds(S)] ⊢ Holds(S))`. If
`Credo` accepted a non-empty context, it would turn this into a derivation of `S` under the
hypothesis `Holds(S)`, and `ImplR` would then give `Holds(S) ⟶ S` for every statement `S`. That is
the reflection principle, from which Löb's theorem derives every `S`. With `l = []`, `Credo` applies
only when `Holds(S)` has been derived in `ℱ` without hypotheses. The context inside `S` itself is
kept as it is.

## 2. Stratification: object-level and reflective formulas

`PedestalDefinitions.is_object_level_fm0` and `is_object_level_class0` (`06_definitions.ML`) decide
whether a formula or class term is object-level. They reject `TpHolds`, `TpFFI`, `TpIFV`,
`TpCtxIFV`, `EEval`, `EAnti`, `CpFV`, `CpCtxFV` and `CpEnc`, at any depth. The check is applied by

- every object-level definition (`PedestalDefinitions.new_pred_definition`, `new_class_definition`,
  `new_membership_class_definition`);
- the quantifier rules `ForaL` and `ExisR`, which instantiate an object-level body only with an
  object-level class term.

Class comprehension and the two choice axioms are closed statements `∀(𝛗 : Fm). …` (#8239). Their
instances are made by `ForaL`, whose guard (`quant_inst_guard`, `07_theorems.ML`) accepts for `𝛗`
only a variable or a quotation of a formula accepted by `is_schematic_level_fm0`. That check rejects
the same nodes, except `⟦v⟧` for a variable `v`, which stands for an object-level formula
(`docs/reference/models/mktd1_model.tex`, item "Comprehension").

So no class `{x | φ(x)}` can be formed when `φ` contains `Holds`, and the diagonal constructions of
Tarski's liar sentence and of a Löb fixed point over `(ℱ, [] ⊢ ·)` cannot be carried out.

## 3. Quantifier rules and statements inside `Holds`

- Free variables (`04_subst.ML`): `Holds(stm)` asks the statement `stm` (its theory, context and
  conclusion). On an antiquotation `EAnti` or an evaluation `EEval` the check conservatively says
  that every variable may occur. So the eigenvariable checks of `ForaR` and `ExisL` refuse a
  variable that occurs in a statement inside `Holds`, and refuse any variable when an
  antiquotation or evaluation is present.
- Substitution (`04_subst.ML`): a substitution that would have to pass through an antiquotation or
  an evaluation in which the variable may occur returns `NONE` and the rule fails, instead of
  silently dropping the substitution (#8111).

## 4. Tests

`tests/sml_slices/slice_f_reflection_rules.ML` (positive and negative cases for `Omnis`, `Credo`,
comprehension over `Holds`, and quantifier rules over `Holds`) and
`tests/sml_slices/slice_h_adversarial.ML`, both run by `bash tools/verify_pedestals.sh`.
