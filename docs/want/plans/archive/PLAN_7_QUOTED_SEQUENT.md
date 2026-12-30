# PLAN 7: every slot of a sequent holds a formula object (D1 reconsidered)

Operator decision, 2026-12-05 (`docs/decided/decisions.txt` @ mktd1/model-differences, D1 revised; ticket #8115).
MKTD1A only: MKTD3 states typing judgements `t : A`, not sequents.

## The principle

FACTBOOK section 6, "a letter has two sorts, one metalevel apart": `:` says what an expression
stands for, `@` says how it is stored, one `.Expression` layer higher. A thing stored as
`Bool.Expression.Expression` is displayed as having type `: Bool.Expression` (= `Fm`) and stored
type `@ Bool.Expression.Expression`. A sequent is a judgement about formulas (section 6: judgements
speak about expressions of metalevel 1). So every slot of `(T, C ⊢ φ)`, each hypothesis and the
conclusion, holds an object of type `: Fm`, stored `@ Fm.Expression`.

Letters follow from this. `b : Bool` stands for a truth value, and `(x ∈ y)` with `x, y : Class`
has type `: Bool`. `ψ : Fm` stands for a formula. A slot takes `ψ` bare and `b` only quoted:

    F, [‹(x ∈ y)›] ⊢ ‹(x ∈ y)›          F, [ψ] ⊢ ψ

## Why the present shape (62f32b9, "all plain") is not right

62f32b9 removed the old asymmetry (the conclusion quoted, the hypotheses plain) by lowering the
conclusion. Since then a slot is stored `@ Bool.Expression`, which by the principle displays
as `: Bool`. A formula letter `𝛗 : Fm` put into such a slot changes its stored sort, because
`EVar` is polymorphic. The generated report shows this in five entries, where the same
letter is stored at two sorts within one statement (`theory_db.json`, `schema_of_types_unicode`):

    3.73  eval([𝛗@Fm.Expression]) ⟶ (ℱ,[]⊢[𝛗@Fm])
    3.72, 3.75, 3.120 (𝒯 / ℱ, … ⊢ [𝛗@Fm]),  3.101 Omnis  ⟦[𝛂@Fm.Expression]⟧ ─── (ℱ,[]⊢[𝛂@Fm])

9100c43 repaired three other entries by writing `⟦𝛗⟧` in the slot. That keeps the sorts
right, but it is the symptom: the slot has the wrong sort. Raising the context instead of lowering
the conclusion removes both the asymmetry and the mismatch.

## The new shape, on examples

| entry | now (all plain) | new (all quoted) |
|---|---|---|
| concrete | `ℱ,[(x∈y)] ⊢ (x∈y)` | `ℱ,[‹(x∈y)›] ⊢ ‹(x∈y)›` |
| 3.73 | `eval(𝛗) ⟶ (ℱ,[]⊢𝛗)`, slot `[𝛗@Fm]` | the same text, slot `[𝛗@Fm.Expression]` |
| 3.101 Omnis | `⟦𝛂⟧ ─── (ℱ,[]⊢𝛂)`, slot `[𝛂@Fm]` | slot `[𝛂@Fm.Expression]` |
| 5.01 Löb | `ℰ,[]⊢((𝒯,[]⊢((𝒯,[]⊢⟦𝛗⟧)⟶⟦𝛗⟧))⟶(𝒯,[]⊢⟦𝛗⟧))` | `ℰ,[]⊢‹(𝒯,[]⊢‹(𝒯,[]⊢𝛗)⟶⟦𝛗⟧›)⟶(𝒯,[]⊢𝛗)›` |

The 5.01 row is the shape it had before D1. Inside a quotation, a formula letter is antiquoted
(`⟦𝛗⟧`); in a slot it stands bare. A02 and the other axioms are SML-level schemata instantiated
with concrete formulas, so they show `‹…›` on every slot and change in nothing else.

## Pedestal changes

1. `mktd1/pedestal/typetheory.ML`: `HA` holds `Truth_Expre sion expre sion` as its conclusion again, and
   `XCtx` becomes `Truth_Expre sion expre sion list`. The `[WHY]` notes say why (this plan).
2. Rules (`mktd1/pedestal/05_rules.ML`, `06_definitions.ML`): a rule reads a slot by unquoting it
   (`EInject (HQuote f)`) and builds one by quoting. A slot that is a variable (`EVar`) is
   refused by every rule that must see the formula's shape, as before D1. Proof-term formula
   arguments are already quotations, so `Fm_Unquote` at the rule boundary goes: the argument
   *is* the slot.
3. `04_subst.ML`: substitution into a statement treats every slot like the conclusion now: it is
   refused when a substituted variable is free in it, and is the identity otherwise. The special
   case added by 62f32b9 for the conclusion becomes the general rule. **Check first:** a
   derivation that substituted into a *hypothesis* of a statement nested in a formula (a Holds
   code) would now be refused. Slice f test 6 and the full load show whether any exists. If
   one does, ask the operator before going on.
4. Tactics (08), entries (09), `mktd1/library/foundations.ML`, `def_generators.ML`, `entry_proofs.ML`,
   `let_subst.ML`: build quoted slots. 9100c43 is reversed: in 3.73, 4.02 and 4.03 the slot
   holds `𝛗` again, not `⟦𝛗⟧`.
5. Printers (`03_printers.ML`, `MKTD1A_html_generator.ML`): a slot prints as the quotation it is. The
   glyphs `‹ ›` come from `shared/libs/notation.ML`; nothing new is spelled.
6. FACTBOOK section 6 gets one sentence (the slots of a sequent are of type `Fm`). The MKTD1A model
   article states the calculus on `Fm`-objects and moves D1 to "fixed" with this reason.

## Checks

- After each step: `tools/verify_pedestals.sh` fast. At the end: `--full`, run detached.
- No entry may lose its proof (`theory_db.json`: `status`, `prf_constructor`).
- No `⊢`-slot letter may be stored `@Fm` afterwards: the five entries above show
  `@Fm.Expression`. `tools/check_references.py` (check 5) asserts this on the generated report;
  it runs after the export in `tools/regen_site_detached.sh`, since `verify_pedestals.sh` runs
  before the report exists. Its unit test is in `tests/test_report_consistency.py`.
