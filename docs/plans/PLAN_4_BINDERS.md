# Plan 4: one binder form (D4) and defined binders (option 2 of D11)

Operator, 2026-12-03: "do option 2 together with D4". Model: `docs/models/mktd1_model.tex`,
appendix, D4 and D11.

## Goal

1. **One binder form.** Every binder carries the same payload, a typed variable and a body:
   `(x : A). e` (SML: `Fm_TyBound_t`, built from `TyVariable_id (x, A)`). Comprehension, ε and ι,
   which once carried an untyped `LBound`, use it too; an untyped binder is the case `A = Class`.
2. **Defined binders.** A binder other than the primitive ones (quantifiers ∀ ∃, comprehension,
   ε) is a *binder symbol* with a name, defined once in the definition registry, like the defined
   predicates and operators of D3. ∃≤1, ∃! and ι become binder symbols; their kernel
   constructors (`TpUniq`, `TpExisUniq`, `CpIota`) and defining-axiom rules (`UniqDef`,
   `ExisUniqDef`, `IotaDef`) are replaced by one rule for all binder definitions.

How to tell it is reached: `Class_p` and `Truth_p` have no `LBound` payload; `Prf_p` has no
`PUniqDef_prf`, `PExisUniqDef_prf`, `PIotaDef_prf`; entries `axm_meta_class_comprehension`, `def_reduced_var_subst` and `def_description_binder` are proved by the
general binder-definition rule; the gate passes; the model article lists D4 and D11 as fixed.

## Design of defined binders

A binder definition (certificate in `KernelDefinitions`, checked once when it is registered):

- a name `B`, and whether it builds a formula (`TpBinder`) or a class term (`CpBinder`);
- the bound variable `x : A` and a *body variable* `P`, a formula variable standing for the body;
- the defining right-hand side `δ`: an object-level formula (formula binder:
  `B x.P ⟺ δ`) or class term (class binder: `B x.P = δ`) built from the primitive and already
  defined symbols, in which `P` occurs only as `P` itself or as an explicit substitution
  instance `P⦇t/x⦈` (ESubst, entry about the four let/substitution constructs);
- the list of auxiliary bound variables of `δ` (as for ordinary definitions, the caller supplies
  their names when the definition is used).

Kernel check at registration: `δ` is object-level apart from `P`; its free variables are among
`x` (only through `P`) and none other; `B` is a new name and does not occur in `δ` (no recursion).

Use (the one kernel rule `BinderDef`): given a body `φ` (object-level), produce
`(ℱ, [] ⊢ B x.φ ⟺ δ[φ/P])`, where `P⦇t/x⦈` becomes the capture-avoiding substitution `φ[t/x]`.
The rule refuses when an auxiliary bound variable of `δ` occurs free in `φ` (no silent capture;
the caller renames), exactly as `UniqDef` does today.

Why it is conservative: every occurrence of `B x.φ` can be replaced by `δ[φ/P]`; the result is a
formula of the language without `B`, so a definition in the core (`docs/extensions.txt`, section 1).

Examples: `∃≤1 x.P ⟺ ∀x ∀y ((P ∧ P⦇y/x⦈) → x = y)`; `∃! x.P ⟺ ∃x.P ∧ ∃≤1 x.P`;
`ι x.P = {z | ∃! x.P ∧ ∃x (P ∧ z ∈ x)}`. Later: bounded quantifiers, `{f(x) | x ∈ A}`,
`⋃_{i ∈ I} A_i`, Σ and Π, λ-abstraction of class functions.

## Stages (one commit each, gate after each)

- **A. Binder payload (D4).** `CpKappa`, `CpEps`, `CpIota` take `Fm_TyBound_t`. The kernel accepts
  only `A = Class` for them (a typed comprehension can be added later as a binder definition).
  Builders `KappaB x φ`, `EpsB x φ` and destructors replace the hand-written nested patterns, so
  that the next change of the payload is again one change in one place.
- **B. Binder symbols.** Constructors `TpBinder of string * 'K_Truth_FUNEX * 'VALUE list` and
  `CpBinder` likewise; notation rows in `libs/notation.ML`; printers, substitution and freeness
  handle them once, generically.
- **C. Binder definitions.** Registry certificates and the rule `BinderDef` as above.
- **D. Migration.** ∃≤1, ∃!, ι become binder symbols defined in the registry; the old constructors
  and rules are retired (commented, per AGENTS.md principle 5); entries `axm_meta_class_comprehension`, `def_reduced_var_subst`, `def_description_binder` point to
  the new definitions (former names kept).
- **E. Variable wrappers.** `LVariable` is removed (done 2026-12-15, see Progress); the model article
  and FACTBOOK are updated; D4 and D11 move to "fixed".

## Progress

- A done 2026-12-03 (ca2dc1e): one payload `Fm_TyBound_t` for every binder.
- B and C done 2026-12-03 (52d102b): `TpBinder`, `CpBinder`, binder definitions with a definition
  name and a symbol (as for predicates: `def_description` defines `Description`), rule `BinderDef`,
  test slice y.
- D done 2026-12-03: `def_at_most_one`, `def_exists_unique`, `def_description` registered in
  `06_definitions.ML`; `TpUniq`, `TpExisUniq`, `CpIota` and `PUniqDef_prf`, `PExisUniqDef_prf`,
  `PIotaDef_prf` retired (commented in `typetheory.ML`); `eq_subst.ML` unfolds every defined
  formula binder generically. Entry `def_description_binder` keeps its name (a rule entry whose
  witness is `BinderDef "def_description"`); the reflective schemata `axm_meta_class_comprehension` and `def_reduced_var_subst` are unchanged.
- E done 2026-12-03: `FmClassBound`/`LBoundOfFm` removed; `ComprAx`, `EpsChoiceAx` and their
  proof terms take the binder payload `Fm_TyBound_t` (built with `ClassBound x phi`) and refuse a
  bound variable not of type Class. `LVariable` remained only for definition parameters
  (`extra_bound`, `def_vars`) and the legacy `LPredicate` code (D4 rest).
- D4 rest done 2026-12-15: the wrapper `LVariable` is gone; the parameters and auxiliary bound
  variables of registered definitions (`params`, `extra_bound`, `PKernelDef_prf`) are plain
  `Variable`s. The unused untyped binder `LBound`, the predicates `LPredicate` and `Fm_LBound` with
  their printers and substitution functions, and the phantom last type parameter of `Prf_p` are
  deleted. D4 is fixed.
- Later: binder definitions with class parameters (bounded quantifiers, `{f(x) | x ∈ A}`,
  indexed unions); an index entry per binder definition.
