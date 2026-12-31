# PLAN 9: MKTD1A without metavariables

Operator decision, 2026-12-11: MKTD1A has no metavariables. Every letter of a schema becomes an
ordinary variable of the object language, of a syntax sort (`Fm`, `Class.Expression`, `Ctx`,
`Variable`, `Theory`, `Type`). It is bound by a quantifier and instantiated by the ordinary
quantifier rules. Its use as a formula, class or theory is written with antiquotation `⟦𝛂⟧`.
MKTD3 already works this way ("in MKTD3 the parameters are ordinary bound variables",
FACTBOOK §1). This plan brings MKTD1A to the same shape.

Status: finished 2026-12-31. How the points that were open until then ended:

- **Steps 7 and 10.** `IfDef`, `BinderDef`, `SigmaAx`, `SigmaClassAx` and `ZetaClassAx` stay schemata with a formula or term argument. They are
  definitions, and the rules paper proves that they are conservative (`docs/reference/rules/mktd1_rules.tex`, theorems on definitions and on
  explicit substitution and let). `def_class_conditional` is a theorem from `IfDef`, closed over a Boolean variable and two class variables.
  `axm_meta_conecessitation` became `stm_meta_conecessitation`, a true statement about ℱ without a pedestal rule. The mechanism for unchecked definitions is deleted.
- **Step 3.** No separate `subst_code`: the splice of step 2 does its work.
- **Steps 4 and 5.** `¬IFV` hypotheses from the context, and a literal name for a variable of sort `Variable`, are not built: no axiom needs them.
- **Step 8.** The laws that need a rule with a formula argument stay functions and tactics.
- **§2.9.1.** `ForaR` still refuses a substitution inside a compound quotation. This is sound, and no entry needs more.
- **Step 12.** Lemma S5 is in the model paper ("Normal form of quotations"). The section "Code sorts" of the categorical article is not written:
  the paragraph "Boundary at reflection" there refers to the model paper instead.

Begun 2026-12-11. Q1: no (operator). Q5: closed by the operator, MKTD2 is not
changed. Q2, Q3, Q4, Q6: the recommended options (agent, on the operator's instruction).

## 0. Where we start (measured on 6b8a3f1, 2026-12-11)

MKTD1A now has **four** mechanisms that do the work of metavariables:

| # | Mechanism | Where | Instantiated by |
|---|---|---|---|
| M1 | SML arguments of axiom proof constructors: `PA1_prf of Ctx * Truth * Truth`, … `PA12_prf`, `PIffFwd/Bwd/Intro_prf`, `PComprAx_prf`, `PEpsIndAx_prf`, `PPowSetAx_prf`, `PSigmaAx_prf`, `PSigmaClassAx_prf`, `PZetaAx_prf`, `PZetaClassAx_prf`, `PIfDef_prf`, `PBinderDef_prf`, `PEpsChoiceAx_prf`, `PEpsClassAx_prf`, `PPedestalDef_prf of string * Variable list`, `PLeftInSoundAx_prf`, … | `mktd1/pedestal/typetheory.ML` (`Prf_p`), `mktd1/pedestal/05_rules.ML`, `07_theorems.ML` | the SML caller, unchecked as a schema: every instance is rebuilt |
| M2 | SML library functions that take formulas and return a `Thm` (32 functions with a `: Truth.Expression)` parameter) | `mktd1/library/eq_subst.ML`, `let_subst.ML`, `def_generators.ML`, `definition_formulas.ML`, `entry_proofs.ML` | the SML caller; the proof is re-run for each instance (the cause of #8220: 13.9 million nodes) |
| M3 | Free letters `⟦𝛂⟧ = EAnti (EVar valpha)` in entry statements, displayed with a "Judgements" row `(𝛂 : Fm)` | `mktd1/library/propositional_formulas.ML` (15 sites), `definition_formulas.ML` (13), `entry_proofs.ML` (3), `06_definitions.ML`, `02_globvars.ML` (`CF`) | nothing checked: `PThm_prf nm` concludes exactly its statement (`07_theorems.ML:377`), `ForaL` refuses formula variables (no `E_Obj` constructor has sort `Fm`), so the only way is the unchecked postulate `axm_meta_instantiation` |
| M4 | The theory constant `𝒲` (`IpWau`), "an arbitrary theory (a parameter)", and the unused `ℰ` (`IpEau`) | `05_rules.ML:674`, FACTBOOK §2 | nothing: a constant cannot be instantiated |

There are also side conditions written in the metalanguage: `CondFm` in `08_tactics.ML:671`, and
the remarks "v, w are metavariables" in `mktd1/library/entries.ML:1933` and `universe_projections.ML`.

The goal is to replace M1 to M4 with one mechanism, the object-level quantifier over a syntax sort.

## 1. Target shape

### 1.1 Statements

Every schema becomes one closed statement. Its letters are bound at the front:

    now:     (ℱ, [] ⊢ ‹⟦𝛂⟧ ⟶ (⟦𝛃⟧ ⟶ ⟦𝛂⟧)›)                 with a row "(𝛂 : Fm), (𝛃 : Fm)"
    target:  (ℱ, [] ⊢ ‹∀(𝛂 : Fm). ∀(𝛃 : Fm). ⟦𝛂⟧ ⟶ (⟦𝛃⟧ ⟶ ⟦𝛂⟧)›)

An instance is obtained by `ForaL` with the object `‹φ›`. Substitution splices: `⟦‹φ›⟧`
becomes `φ` (§1.3). For example, two `ForaL` steps followed by `Ident` and `Cut` give
`(ℱ, [] ⊢ ‹(x ∈ y) ⟶ ((y ∈ x) ⟶ (x ∈ y))›)`.

A side condition becomes a hypothesis inside the formula, not a remark next to it:

    target:  ∀(𝛗 : Fm). ∀(x : Variable). ¬Fm.IFV(x, 𝛗) ⟶ (⟦𝛗⟧ ⟷ ∀⦃x⦄. ⟦𝛗⟧)

It is discharged on an instance by the decision rules of §2.6.

### 1.2 Sorts that letters may have

| Letter | Annotation (`E_Ty`) | Ranges over (restriction R, model §2) | `ForaL` instance |
|---|---|---|---|
| `𝛗 : Fm` | `TTruth_Expression` (exists) | object-level formula trees `Fm₀` | a variable of that sort, or a literal `‹φ›` with `φ ∈ Fm₀⁺` (§1.4) |
| `X : Class.Expression` | `TClass_Expression` | `Class₀` trees | a variable, or `‹t›` with `t ∈ Class₀` (already guarded, `07_theorems.ML:259`) |
| `Γ : Ctx` | `TCtx_Expression` (exists) | lists of `Fm₀` codes | already guarded (`07_theorems.ML:272`) |
| `v : Variable` | `TVariable` (exists) | user variable names (§2.4) | a literal name `⦃x⦄` |
| `W : Theory` | new `TTheory` | `{𝒯, ℱ}` | `𝒯`, `ℱ`, or a variable |
| `A : Type` | `TType` (exists; no entry quantifies over it since 2026-12-29) | the annotations of `E_Ty` | a literal annotation |

Recommended first phase: quantifiers over syntax sorts range over object-level trees only (`Fm₀`,
`Class₀`), as the model already assumes (model §2, "quantifiers over syntax sorts range over
object-level trees"). Quantifying over reflective codes is postponed; it is not needed for any
current entry.

### 1.3 Antiquotation, quotation and substitution

- Antiquotation `⟦u⟧` stays and becomes the only way down one metalevel. **`eval` is deleted.**
  Outside a quotation, `⟦u⟧` and `eval(u)` have the same meaning (model §1, item 3). Two
  constructors for one meaning go against principle 5. `EEval`, every match on it and the
  `eval` symbol page go away. Entries `def_natural_number_models`, `def_inductive_class`, `def_class_lists`, `thm_von_neumann_stage_successor` that use `eval(𝛗)` are rewritten
  with `⟦𝛗⟧`.
- **Normal form.** Smart constructors in `01_core_ast.ML` keep every expression in normal form:
  `⟦‹e›⟧ ↦ e` and `‹⟦v⟧› ↦ v`. These are the only two rewrites. They do not overlap except on
  `⟦‹⟦v⟧›⟧`, where both give `⟦v⟧`, so the normal form is unique. Structural equality in
  `Ctx_eq`, `Ident` and citation then compares normal forms. This also fixes the "two shapes of
  one slot" problem (`𝛗` versus `‹⟦𝛗⟧›`), because `‹⟦𝛗⟧›` is never built.
- **Hereditary substitution of a code variable.** `e[‹φ›/𝛗]` replaces `⟦𝛗⟧` by `φ` and a bare
  `𝛗` by `‹φ›`, including inside quotation templates. The splice **captures** deliberately: an
  object variable `x` in `φ` becomes bound by a binder `∀x` of `e` that surrounds `⟦𝛗⟧`. That is
  what makes `∀x. ⟦𝛗⟧ ⟶ ⟦𝛗⟧⦇t/x⦈` mean "for every formula φ in x". It is also what the model
  says ("assigning trees via ρ rather than rewriting inside quotations"). Capture is avoided only
  for binders of code variables (`∀(𝛃 : Fm)`), in the usual way.
- Substitution of an **object** variable `x` does not enter `⟦𝛗⟧`. It stays refused
  (`04_subst.ML:946`, #8111) when `x` may occur there. Schemata that need it use explicit
  substitution `⟦𝛗⟧⦇t/x⦈`.

### 1.4 Strata

Today `⟦·⟧` is a reflective constructor, so every schema counts as reflective. Define
**`Fm₀⁺`**: the formulas whose only reflective nodes are `⟦v⟧` for a variable `v` of sort
`Fm` or `Class.Expression` that no binder inside the formula binds (compared by name, any sort).
Every R-instance of an `Fm₀⁺` formula lies in `Fm₀`; for `∀(𝛙 : Fm). ⟦𝛙⟧` this would be false.

- Comprehension, definitions and quantifier instances accept `Fm₀⁺` bodies, for example
  `{z | ⟦𝛗⟧}` under `∀(𝛗 : Fm)`. Valid in `M_κ`: for each R-assignment the body is an
  object-level formula, so the class is a subset of `V_κ`.
- Recommended for the first phase: a `⟦v⟧` in a comprehension body must refer to a parameter
  bound **outside** the comprehension. A body that quantifies over codes inside, such as
  `{z | ∀(𝛗 : Fm). …⟦𝛗⟧…}`, defines a truth predicate for `Fm₀`. That is consistent in `M_κ`
  but has to be argued separately, so it is postponed (open question Q3).
- Predicates: `is_object_level_fm0` and `is_object_level_class0` stay. A new predicate
  `is_schematic_level_fm0` (`Fm₀⁺`) goes in `06_definitions.ML` next to them, with a `[WHY]`
  comment.

## 2. Pedestal work (`program/mktd1/pedestal/`)

Every step keeps the pedestal loadable. Each one is committed and pushed on its own
(AGENTS §2.6), checked with `tools/check_selected.sh --mktd1` on the names it touches.

### 2.1 AST (`mktd1/pedestal/typetheory.ML`, `01_core_ast.ML`)
1. Add `VTruth_Expression of 'Truth_Expression_EXPRESSION` to `Large_Obj_p`, the formula-code
   object that `ForaL`/`ExisR` take. It is the counterpart of `VClass_Expression`.
   (`VTruth` carries a formula as a `Bool` value and is not the same thing.)
2. Add `VTheory` (an object of sort `Theory`) and the annotation `TTheory`.
3. Delete `EEval` and every match on it (`03_printers.ML`, `04_subst.ML`, `06_definitions.ML`,
   site generators). Delete `VDec`: no guard accepts it (#8109).
4. Smart constructors `mk_anti` and `mk_quote` that normalise (§1.3). Grep for every raw
   `EAnti`/`HQuote` construction outside them; the 33 `EAnti` sites in `program/mktd1/pedestal/` are the
   list. Record the invariant "expressions are in quote/antiquote normal form" in
   `01_core_ast.ML.dev.md`.

### 2.2 Substitution (`04_subst.ML`)
1. `subst_code : Variable * Large_Obj -> 'a expression -> 'a expression option`: hereditary,
   capturing splice (§1.3). Defined for a code variable and an object that is a variable of the
   same sort or a literal quotation.
2. Free variables, two kinds:
   - code variables: `FV_code(⟦v⟧) = {v}`, exact;
   - object variables: `FV_obj(⟦v⟧)` = "any user name". It stays an over-approximation, but
     eigenvariables are excluded (§2.4), so the over-approximation no longer blocks `ForaR`.
3. Replace the `EAnti => true` branch (`04_subst.ML:92`) by these two functions, and keep the
   refusal comment of #8111.

### 2.3 Quantifier rules (`05_rules.ML`, `07_theorems.ML`)
1. `ForaL`/`ExisR`: accept `VTruth_Expression ‹φ›`, `VTheory`, `Variable` and `Type` objects.
   Extend `quant_inst_guard` (`07_theorems.ML:238`): a formula-code instance must be a variable
   or `‹φ›` with `φ ∈ Fm₀⁺` and no eigenvariable name as an object variable in it. The splice is
   refused under a binder of a code variable of `φ`. A class-code instance stays in `Class₀`.
2. `ForaR`/`ExisL` over a code variable: the eigenvariable is a fresh code variable; no change
   beyond accepting the annotation.
3. After every instantiation, normalise the result (§2.1.4).

### 2.4 Eigenvariables that no code can mention
`ForaR` with eigenvariable `y` needs `y ∉ FV(C)`. If `C` contains `⟦𝛗⟧`, the instance
`𝛗 := ‹y ∈ y›` would break this. Recommended fix: **two disjoint name spaces.** User names may
appear in literal codes. Eigenvariable names (a reserved prefix, decided in `shared/libs/notation.ML`)
never may: the instance guard (§2.3.1) refuses a code that contains one. Then `y ∉ FV_obj(⟦𝛗⟧)`
holds for every instance, and `ForaR` checks only the visible part of `C`.

A schema that needs "the **user** variable `x` is not free in `𝛗`" states it as a hypothesis
`¬Fm.IFV(x, 𝛗)` (§1.1). The eigenvariable check reads such a hypothesis from the context. This
is a structural lookup with no proof search, and it goes in `07_theorems.ML` with a `[WHY]`.

### 2.5 Axioms become closed statements (removes M1)
For each axiom constructor with formula, class or variable arguments:
1. Restate its statement closed, with `∀` over syntax sorts (`foundations.ML`,
   `05_rules.ML` `…_Stmt_Expression`).
2. Make the constructor nullary (`PA1_prf`, `PEpsIndAx_prf`, …; `PComprAx_prf`, `PEpsChoiceAx_prf`
   and `PEpsClassAx_prf` keep the bound name, section 8 step 7). `PPedestalDef_prf`
   keeps the definition's name and the names of its bound variables: its statement is closed.
   `PLeftInSoundAx_prf of Variable * …` and similar ones lose their variable arguments in the
   same way.
3. The rule constructors (`PMP_prf`, `PAnd1L_prf of Truth * Prf`, `PForaL_prf`, `PIdent_prf`, …)
   **keep** their formula arguments. These are not metavariables: they are data of a proof term
   (which instance, which side formula). The theory's statements contain no letters for them.
4. Instance helpers: `fun A1 c a b = cite A1 + ForaL ‹a› + ForaL ‹b› + Weak c`. They go in
   `08_tactics.ML` as ordinary tactics that produce checked proofs, so call sites need not
   change in this step. They are derived procedures, not aliases. The old constructor forms
   are deleted in the same commit.
5. `PIfDef_prf` and `PBinderDef_prf` stay definition schemata with a formula argument (operator,
   2026-12-13). `PSigma*_prf` and `PZetaClassAx_prf` are open: section 8 step 7.

### 2.6 Decision rules for side conditions
`FV`, `IFV`, `FFI`, `CtxFV`, `CtxIFV` have no pedestal rule today: they occur only in side
conditions. Add one rule:

    ───────────────────────────────── ReflDec(p)      p ∈ {IFV, FFI, FV, CtxIFV, CtxFV}, arguments literal
    (ℱ, [] ⊢ ‹p(args)›)  or  (ℱ, [] ⊢ ‹¬p(args)›)

It computes the predicate on literal codes with the functions that already exist in
`04_subst.ML`. Its soundness follows from the model's clause that these constructors "inspect
finite denoted trees syntactically". Plain derivations may use it, so it belongs to `𝒯`.
`CondFm` in `08_tactics.ML` is deleted: its conditions become hypotheses that `ReflDec`
discharges.

### 2.7 Theorem citation with instantiation (removes M2; closes #8220)
1. Each SML library function with formula parameters (the 32 functions) becomes one closed
   theorem: prove it once with `ForaR` over code variables, name it with `name_theorem`, and use
   it through `PThm_prf nm` followed by `ForaL`. A proof then grows by one `ForaL` per letter
   instead of by a full copy of the proof.
2. Order: start with `eq_subst.ML` and `let_subst.ML`, which are used the most. Measure proof size
   before and after with the existing `size` field of `named_entry`.
3. A function that combines a few rules stays a function. It has no schema of its own: its result
   is a proof by pedestal rules. A citation costs one `ForaL` and one `Cut` for each letter, so it is
   shorter only for long proofs. Measured 2026-12-13 in rule applications beyond the premises:
   `DefGen.impl_trans` 7, the same step by citation of a closed theorem 13.
4. `EqSubst.fcong` and `tcong` recurse over the formula, so they remain tactics.
5. Closed theorems are for laws about an arbitrary formula. Found on 2026-12-13:
   - The two laws of the set epsilon (`thm_exists_via_epsilon`, `thm_forall_via_epsilon`) are closed
     over `𝛗` in the `let` form, by `ZetaAx`. The proof uses the class instance `ε x. ⟦𝛗⟧` in an
     object-level formula, so `quant_inst_guard` admits class terms of Class₀⁺ there (model paper,
     lemma "Splicing a code" (a)).
   - `if_true`, `if_false`: need `IfDef` at a formula variable (section 8, step 7).
   - `where_iff_subst`, `let_iff_subst`, the laws of the class epsilon: need `SigmaAx` at a formula
     variable (section 8, step 7).

### 2.8 Theories (removes M4)
1. `𝒲` becomes a variable of sort `Theory` (§1.2). Statements "for any theory" become
   `∀(W : Theory). …`. The constant `IpWau` is deleted.
2. Delete `ℰ` (`IpEau`): no entry uses it, and the model has no clause for it.
3. `Holds(W, S)` with a variable `W`: valuation reads `ρ(W) ∈ {𝒯, ℱ}`. This replaces the model's
   sentence "Parameters 𝒲 and ℰ are read by specializing them".

### 2.9 Reflection rules
1. **`Omnis` on open premises.** `(W, C ⊢ u)` with free code variables gives
   `(ℱ, [] ⊢ Holds(W, C ⊢ u))` with the same free variables; `ForaR` then closes them. Soundness
   needs lemma S4 (§4). Done 2026-12-13, with S4 written, so no marking is needed. S4 is false
   for free variables of the sorts `Variable` and `Type`, so `Omnis` refuses them, and it refuses
   every node whose variables it cannot see (`free_codes_stmt`, `06_definitions.ML`). `Credo` on a
   statement that is not in ℱ needs a statement without free code variables: otherwise
   `(𝒯, C ⊢ u)` could be derived without a plain derivation, and S4 could not be applied.
   `ForaR` closes `𝛗` when it is a whole slot of `Holds` (`Holds(W, [𝛗] ⊢ 𝛗)`). **Open:** inside a
   compound quotation (`Holds(W, [] ⊢ ‹⟦𝛗⟧ ⟶ ⟦𝛗⟧›)`) the substitution is still refused.
2. **Instantiation and generalisation, done 2026-12-29 (GitHub #3):** the postulates
   `axm_meta_instantiation` and `axm_meta_generalisation` are deleted, also from the allow-list.
   No proof cited them. The plan was to prove them with `Omnis` and `ForaR`. This is given up, not
   done: both have `v : Variable` and `A : Type` free in the inner sequent, which S4 does not cover,
   and `ForaR` does not enter a compound quotation. So no entry states them for `Holds(W, ·)` with a
   quantified variable name, type, context or theory. What replaces them at object level:
   - instantiation: the theorem `thm_forall_at_class`,
     `∀(𝛗 : Fm) ∀(k : Class). (∀x. ⟦𝛗⟧) ⟶ let x = k in ⟦𝛗⟧`, with the fixed bound name `x`;
   - generalisation: the rule `ForaR` (`rul_generalisation`). There is no theorem: the implication
     `⟦𝛗⟧ ⟶ ∀x. ⟦𝛗⟧` is false when `x` is free in `𝛗`.
   **Class comprehension, done 2026-12-13 (#8241):** the postulate `axm_meta_class_comprehension` is
   deleted, also from `general_definition_allowlist` (`06_definitions.ML`). It quantified over the
   bound name (`v : Variable`), which no rule can derive from `ComprAx` (the name is an argument).
   Its content is now the object-level theorem `thm_class_comprehension_at_class`,
   `∀(𝛗 : Fm) ∀(k : Class). k ∈ {x | ⟦𝛗⟧} ⟷ ((k set) ∧ let x = k in ⟦𝛗⟧)`, proved from `ComprAx`
   and `ZetaAx`. It is not a statement about `Holds(𝒯, ·)`, and it has the fixed bound name `x`.
   `def_class_conditional` stays a postulate: `IfDef` stays a rule with a formula argument
   (section 8, step 7). Which of `axm_meta_conecessitation`, `thm_loeb`,
   `thm_second_incompleteness` stay postulates is decided per entry. Expected: the last two stay
   (decisions.txt, line 49).
3. `InT`/`plain`: `ReflDec` is plain. Citation footprints do not change.

## 3. Library and entries (removes M3)

1. `mktd1/library/propositional_formulas.ML`: restate A01–A13 and the other propositional entries closed
   (`∀(𝛂 : Fm). …`). Their proofs become `ForaR` × n over the closed axioms of §2.5.
2. `mktd1/library/definition_formulas.ML`, `entry_proofs.ML`, `06_definitions.ML`: the same for the 13
   + 3 + 2 sites. Rewrite the "metavariables" comments (`entries.ML:1933`,
   `universe_projections.ML`) as statements with `¬Fm.IFV` hypotheses.
3. `02_globvars.ML`: delete `CF` and `AA…ZZ` as formula letters. Demonstrations use
   `∀(𝛂 : Fm)`. Delete the "STRANGE / GOOD" `boxedA` remnants.
4. Every entry that cites a converted schema is re-checked with
   `check_selected.sh --mktd1 NAME…`. A failure becomes a ticket (tests never block).
5. Display: the "Judgements" row `(𝛂 : Fm)` and the "Schema of Types" row of MKTD1A pages disappear
   for converted entries, because the letters are now bound. The binder is displayed
   `∀(𝛂 : Fm)` (`shared/libs/notation.ML` names the glyph; one change in one file).

## 4. Soundness obligations (model paper `docs/reference/models/mktd1_model.tex`)

| | Lemma | Where it is used |
|---|---|---|
| S1 | Substitution lemma for code variables with capturing splice: `V(e[‹φ›/𝛗], ρ) = V(e, ρ[𝛗 := t])` for `φ ∈ Fm₀⁺` with value `t` at `ρ`, no code variable of `φ` captured. Written: model paper, lemma "Splicing a code". | `ForaL` with a code instance |
| S2 | `ForaR`/`ExisL` over a syntax sort: the quantifier ranges over R-values (`Fm₀`, `Class₀`, `{𝒯, ℱ}`, user names, annotations). | `ForaR` over codes |
| S3 | Name spaces: no R-value contains an eigenvariable name, so `y ∉ FV(ρ(𝛗))`. | eigenvariable condition with `⟦𝛗⟧` in the context |
| S4 | Instantiation closure of plain derivations: if `D` derives `S` with free code variables, then `D[σ]` derives `S[σ]` for every R-substitution `σ` of the variables of sorts `Fm`, `Class.Expression`, `Ctx` and `Theory` (false for `Variable` and `Type`). Written: model paper, lemma "Instances of a plain derivation". | `Omnis` on open premises; the clause `Holds(𝒯, ·)` |
| S5 | Normal form: the two rewrites of §1.3 terminate, the normal form is unique, and valuation does not change. | structural equality |
| S6 | `Fm₀⁺` comprehension holds in `M_κ`. Written: model paper, item "Comprehension". | `ComprAx` with `⟦𝛗⟧` |
| S7 | The measure `(m(e), |e|)` still decreases: `⟦v⟧` with an R-variable splices a tree with `m = 0`; a quantifier over a syntax sort recurses on its body. | well-definedness of `V` |
| S8 | `ReflDec` is sound: the predicates are decided on the denoted finite trees. | §2.6 |

Each lemma gets a short proof in the model paper. Until a lemma is written, the paper says that
it is open; nothing is called "proved" before then (principle 4).

## 5. Documents

| Document | Change |
|---|---|
| `docs/reference/syntaxes/mktd1_syntax.tex` | Add `E_Obj` formula-code and theory objects. Delete `eval`, `Dec`, `ℰ`, the constant `𝒲`. Add a section on normal form and the capturing splice. Define `Fm₀⁺`. Reflective constructors: nine become eight (`eval` is deleted; recount from `is_object_level_fm0` after step 11). Fix `'a\_expre sion`. |
| `docs/reference/rules/mktd1_rules.tex` | Axioms as closed statements; `ForaL` instances of syntax sorts; name spaces; `ReflDec`; `Omnis` on open premises; the shorter allow-list. Remove "formula variables are never instantiated by these rules". |
| `docs/reference/models/mktd1_model.tex` | S1–S8; quasi-quotation stays (decisions.txt `quasi-quotation`, #8194): a syntax letter inside a quotation denotes its value, so code substitution acts inside quotations too; semantics of `TTheory`; delete the `ℰ`/`𝒲` sentence; the derived meta-schemata leave the "postulated" list. |
| `docs/reference/models/mktd1_categorical_semantics.tex` | Add a section "Code sorts". An object `Code_Fm₀` (a countable discrete object). `⟦𝛗⟧` is the generic predicate `Tr ⊆ Code_Fm₀ × C^X`, `{(c, ρ) | M ⊨ c[ρ]}`. Instantiation by `‹φ›` is pullback along the point `1 → Code_Fm₀` named by `φ`; S1 is its functoriality. `∀(𝛗 : Fm)` is the right adjoint to reindexing along `Code_Fm₀ × X → X`. Replace "Boundary at reflection" by this for the `Fm₀⁺` fragment. |
| `FACTBOOK.md` §6 | "A letter has two sorts" stays, but a letter is now always bound. Delete the metavariable wording and the `ℰ` row; `𝒲` becomes a variable of sort `Theory`. |
| `docs/explain/QUOTATION_AND_ANTIQUOTATION_IN_OBELISK.md` | Delete `eval` and `Dec`. The summary table's "⟨u⟩" for antiquotation and its type `A.Expression → A.Expression` are wrong; correct them. Better: replace the whole file with a short section in the syntax paper. |
| `docs/reference/glossary.txt`, `docs/decided/decisions.txt`, `NOTATION.txt`, `docs/want/PRESENTATION_RULES.md` | Glossary: "metavariable" for MKTD1A is deleted (it stays only for MKTD2 "Thm Schema", §7). decisions.txt: record this decision. Rows "Judgements" and "Schema of Types" for letters. |
| `docs/reference/extensions.txt` | Status of the reflective schemata that become theorems. |

## 6. Site and generators

1. `program/mktd1/site/MKTD1A_html_generator.ML`: the outline loses the row "Metavar
   formula-metavariables" and the row "Param theory-wau". It gains the sorts `Fm` (codes) and
   `Theory` as binder annotations. Correct the signatures at their source, the symbol
   registry `mktd1/site/symbol_ontology_registry.ML`, not in the page:
   - `quotation : A.Expression → A.Expression.Expression` (coding is `Enc`, a different row);
   - `antiquotation : A.Expression.Expression → A.Expression`;
   - `In : Class.Expression × Class.Expression → Fm`, and `class_comprehension : Variable × Fm
     → Class.Expression`;
   - the `eval` row is deleted; implicit and explicit substitution are written with `e`, not `𝛂`.
2. Symbol pages `eval.html`, `dec.html`, `mu-interpretation.html`: delete them. Old links break
   (no redirects, principle 5).
3. Regenerate through `tools/regen_site_detached.sh` after the push. Never edit generated files.

## 7. Outside MKTD1A (decide later)

- MKTD2 labels records with metavariables "Thm Schema" (`mktd2/mktd2_classification.ML`).
  The same decision would make them closed Π-statements, as in MKTD3. That is a separate plan;
  ask the operator before starting it (open question Q5).
- MKTD3 needs no change.

## 8. Order of commits

Each line is one commit and push. After each one, start `regen_site_detached.sh` only when the
display changes (steps 7, 10, 11).

1. decisions.txt entry and this plan; tickets #8235–#8242 for steps 2–12 (done 2026-12-11).
2. AST: `VTruth_Expression`, `VTheory`, `TTheory`, normalising smart constructors (§2.1.1, .2, .4).
   Done 2026-12-11 (e57743c), with parts of steps 3–4: `VTruth_Expression`; the splice
   `⟦α⟧[‹ψ›/α] = ψ` (capturing, ψ ∈ Fm₀) and `⟦α⟧[β/α] = ⟦β⟧` in `Truth_Expression_simSubst`
   instead of a separate `subst_code`; `sion_isFree` at rank 0 counts only α among code
   variables of `⟦α⟧`; Fm/ClassTerm eigenvariables in `mk_tyvar_large_obj`; the guard for
   formula variables; `tests/pedestal_fm_code_splice.ML`. Smart constructors `mk_anti`/`mk_quote`
   (`01_core_ast.ML`) done 2026-12-12: `Fm_EQuote`/`Fm_Unquote` are these two, so a statement slot
   holding `⟦φ⟧` is the variable `φ`, and the rules (`ForaL`, `ExisR`, `ForaR`, `ExisL`, `And1L`,
   `And2L`, the `lift*Term` helpers) unquote through `Fm_Unquote`; patterns that look for a
   connective are unchanged. Open: `VTheory`/`TTheory` (moved to step 9, where `𝒲` becomes a
   variable), the eigenvariable name space (step 4). Class-term codes splice the same way (`Class_Expression_simSubst`).
3. Substitution: `subst_code`, two FV functions (§2.2).
4. Quantifier rules and the instance guard for code sorts, eigenvariable name space (§2.3, §2.4).
   Eigenvariable name space done 2026-12-12: prefix `s_eigen_prefix = "_"` (`shared/libs/notation.ML`),
   `eigen_name`/`is_eigen_name` (`01_core_ast.ML`); `sion_isFree` says an eigen-named object
   variable is not free in `⟦v⟧` at rank 0; `quant_inst_guard` refuses formula, class-term and
   context codes with a free eigen name (`PedestalDefinitions.free_vars_fm/_cl`). Rules paper
   updated. Model obligation: `Fm` and `ClassTerm` range over codes with no free reserved name
   (§4). Not done: `¬IFV(x, 𝛗)` hypotheses read from the context for user names. Only `IfDef` and
   `BinderDef` would use them, and these stay rules (step 7).
5. `ReflDec` (§2.6). Written 2026-12-12 (#8238): `PReflDec_prf p` (`ReflDec_Stmt_Expression`,
   `06_definitions.ML`) for `IFV`, `CtxIFV`, `FFI`; `tests/pedestal_refl_dec.ML`. `FV` and `CtxFV` are
   class terms, not formulas, so the rule does not apply to them: "v ∈ FV(𝛗)" is written
   `IFV(v, 𝛗)` (FACTBOOK §6). The arguments of these judgements now take part in `isFree` and
   `simSubst` (`04_subst.ML`); before, both ignored them. Open:
   a variable of sort `Variable` cannot yet be instantiated by a literal name.
6. Propositional axioms closed (`PA0`–`PA13`, `PIff*`) with tactics A1… (§2.5); `propositional_formulas.ML`.
   Written 2026-12-12 (#8239): the pedestal theorems are `Thm.A0_closed` … `Thm.IffIntro_closed`; the
   tactics `A1 c f g`, … (`08_tactics.ML`) make the instances with `ForaL` and `Cut`, and first
   rename the bound letters when an argument contains one of them. The guard of §1.2 accepts `‹φ›`
   with `φ ∈ Fm₀⁺` (§1.4; S1 is `lem:splice` in `docs/reference/models/mktd1_model.tex`). `PA0` has the one
   bound name `K`. The entry formulas are read from the pedestal theorems. Tests:
   `tests/pedestal_closed_axioms.ML`, `tests/pedestal_fm_code_splice.ML`.
7. Class axioms and definitions closed (`ComprAx`, `EpsInd`, `PowSet`, `Sigma*`, `Zeta*`, `IfDef`,
   `BinderDef`, `PedestalDef`, `Eps*`, `LeftIn/RightIn`, `Heredity`, `SizeLim`,
   `PairSet`) and `Fm₀⁺` (§1.4).
   Batch A written 2026-12-13 (#8239): the axioms whose only parameters are classes
   (`EpsIndAx`, `PowSetAx`, `LeftInSoundAx`, `RightInSoundAx`, `HeredityAx`, `SizeLimAx`,
   `PairSetAx`) are the pedestal theorems `Thm.EpsIndAx_closed`, …, with nullary constructors. The
   tactics with the old names and arguments (`08_tactics.ML`) make the instances and rename the
   bound variables.
   Batch B done 2026-12-13 (#8239): `Thm.ComprAx_closed x`, `Thm.EpsChoiceAx_closed x` and
   `Thm.EpsClassAx_closed x` are closed over the formula, `∀(𝛗 : Fm)`. The constructors keep one
   argument, the bound name `x`: the pedestal has no rule that renames bound variables, so a
   statement about `{x | ⟦𝛗⟧}` does not give one about `{y | ⟦𝛗⟧}`. `∀(v : Variable)` would not
   remove it, because a binder has a literal name; an α-rule would. A bound name is data of the
   proof term (§2.5.3), not a metavariable, so it may stay. `Fm₀⁺` is sound here (S6, model paper).
   `PedestalDef` needs no change: the statement of every registered definition is closed
   (registration refuses a free variable), and the arguments are only names of bound variables.
   Batch C done 2026-12-13 (#8239): `Thm.ZetaAx_closed x t` is closed over `𝛗` and the value `t`.
   `IfDef` and `BinderDef` stay rules with a formula argument, as definition schemata (operator,
   2026-12-13); D11, D12 and the core classification are unchanged. The reasons:
   - `IfDef`: the member variable `z` must not be free in `𝛗`. As a hypothesis `¬Fm.IFV(z, 𝛗)`
     this is discharged by `ReflDec`, which is an extension, and the conditional would leave the
     core. The two laws `⟦𝛗⟧ ⟶ CIF = A` and `¬⟦𝛗⟧ ⟶ CIF = B` need no `z`.
   - `BinderDef`: the same condition for auxiliary variables (`def_description_binder`), and
     `def_at_most_one_binder` contains `P⦇y/x⦈`, which the rule computes. In a closed statement it stays
     an explicit substitution, whose rule `SigmaAx` is an extension. The form `∃y ∀x (P ⟶ x = y)`
     needs no substitution, but still needs `y` not free in `P`.
   Open:
   - `ZetaClassAx`: its member variable `z` must not be free in the class body, as for `IfDef`.
   - `SigmaAx`, `SigmaClassAx`: the right-hand side is a computed substitution, which has no
     closed form over `𝛗`.
8. Library functions to closed theorems (§2.7). Several commits: first the direct rules for `⟷`
   (`iff_elim_right_I`, `iff_elim_left_I`, `DefGen.iff_intro`) and the removal of their copies;
   then the class instances of Class₀⁺ and the two epsilon laws. Done 2026-12-13. Two pedestal
   changes were needed: the eigenvariable condition looks at the formulas of the sequent, not at
   their codes (a repair), and `⟦𝛗⟧[x/x]` is `⟦𝛗⟧`. Open: the laws that wait for step 7 (§2.7.5).
9. `VTheory`/`TTheory` (§2.1.2), `𝒲` as a variable, delete `ℰ`, `Omnis` on open premises (§2.8, §2.9.1).
   Done 2026-12-13. Also repaired: a body of Fm₀⁺ took a reflective class term in `ForaL`.
10. Meta-schemata as theorems; shorter allow-list (§2.9.2). Comprehension done 2026-12-13.
    `axm_meta_instantiation` and `axm_meta_generalisation` deleted 2026-12-29; their statements about
    `Holds` are given up, not proved (§2.9.2). Open: `axm_meta_conecessitation` and
    `def_class_conditional` are still postulates.
11. Delete `EEval`, `VDec`, `CF`, `CondFm` and the remaining letters (§2.1.3, §3.3).
    Done: `VDec` 2026-12-13 (#8242), `EEval`, `CF` and `CondFm` 2026-12-29 (GitHub #4). The two statements about ℱ
    that used `eval(𝛗)` are written with `⟦𝛗⟧`, and the condition `¬Ctx.IFV(x, Γ)` of the two quantifier
    rules, which are stated for the empty context, is in their comments.
12. Documents and generators (§5, §6), with the lemmas S1–S8 written in the model paper.

Full MKTD1A loads (about 9 minutes) run only detached: `nohup timeout 900 …`, one at a time,
`poly -q --maxheap 3300`.

## 9. Checks (sources of tickets, not gates)

- Positive: an instance of A1 by `ForaL ‹(x ∈ y)›` gives exactly `‹(x ∈ y) ⟶ (… ⟶ (x ∈ y))›`.
  The capture example `∀x.⟦𝛗⟧` with `𝛗 := ‹x ∈ y›` gives `∀x.(x ∈ y)`.
- Negative: a reflective code instance (`‹Holds(…)›`) is refused. A code that contains an
  eigenvariable name is refused. `ForaR` on user `x` with `⟦𝛗⟧` in the context and without
  `¬IFV(x, 𝛗)` is refused.
- Normal form: no stored statement contains `⟦‹…›⟧` or `‹⟦v⟧›`. This is a quick-gate test over
  `theory_db.json`.
- Size: the total size of proofs (`named_entry.size`) before and after step 8, recorded in the
  ticket for #8220.
- Footprints: `docs/MKTD1A_*`/`verify_pedestals.sh` reports. Every entry whose footprint loses an
  unchecked postulate is listed in the commit message.

## 10. Open questions (each with a recommendation)

- **Q1.** Do free code variables stay allowed in stored statements, read as implicitly universal?
  Recommended: **no.** Statements are closed, and only proofs in progress have free variables.
- **Q2.** Quantifiers over reflective codes (`Fm` beyond `Fm₀`)? Recommended: not now. A later
  stratified sort `Fm_n` follows proposal #8104.
- **Q3.** `⟦𝛗⟧` with `𝛗` bound inside a comprehension body (a truth predicate for `Fm₀`)?
  Recommended: refuse in the first phase.
- **Q4.** Eigenvariables: a separate name space (recommended), or `¬IFV` hypotheses everywhere?
- **Q5.** Apply the same decision to MKTD2 "Thm Schema"? Recommended: yes, as a separate plan
  after step 12.
- **Q6.** `eval` deleted, or kept as a defined abbreviation? Recommended: deleted (one meaning,
  one constructor).
