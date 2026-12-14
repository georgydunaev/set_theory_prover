# program/base/: BASE, Morse-Kelley class theory with Tarski's axiom, minimal

## FROZEN (operator, 2026-12-13)

The operator asked for Morse-Kelley class theory with Tarski's axiom with a minimal number of axiom
schemes, metavariables allowed, no antiquotation, and "don't develop more". So: no new features,
axioms or theorems here unless the operator asks for them. Defects may be repaired. Exception
(operator, 2026-12-14): the export to Rocq, `base_rocq.ML.dev.md`.

## Files

| File | Content | Trusted |
|---|---|---|
| `base_kernel.ML` | language, abbreviations, axioms (`BaseLanguage`), the abstract type `thm` and the four rules (`BaseKernel`) | yes, all of it; it loads nothing |
| `base_deduction.ML` | natural deduction derived from the kernel | no |
| `base_theorems.ML` | a few theorems | no |
| `base_recorder.ML`, `base_rocq.ML`, `base_rules.v` | export of `base_theorems.ML` to the proof checker Rocq (`base_rocq.ML.dev.md`) | no |
| `base_print.ML` | formulas as text | no, but a wrong display would mislead a reader |
| `../site/BASE_html_generator.ML`, `../site/export_BASE.ML` | the BASE pages; layout shared with NBGT in `../site/minimal_system_pages.ML` | no |

Test: `python3 tests/test_base_kernel.py` (runs `tests/base_kernel.ML`). Papers:
`docs/syntaxes/base_syntax.tex`, `docs/rules/base_rules.tex`, `docs/models/base_model.tex`.

## Principles

Axioms of logic (7), axioms of the theory (9) and rules (4) are listed in `BaseLanguage.logic_axioms`,
`BaseLanguage.axioms` and the signature `BASE_KERNEL`. No axiom schema.

- `[WHY]` Metavariables. `Meta (F, [t1, ..., tn])` stands for a formula about t1, ..., tn. A schema
  over formulas becomes one axiom, and the rule `inst_meta` puts any formula for F. Comprehension
  (`comprehension_elim`, `comprehension_intro`) is the only principle of the theory that has one.
- `[WHY]` No side conditions. A formula put for F reaches the binders around F only through the
  arguments of F. So "x is not free in P" in `quantified_implication` is expressed by P having no argument.
- `[WHY]` Locally nameless: formulas that differ in bound names are equal SML values, and neither
  instantiation can capture. A class term binds like a quantifier; therefore `term` and `form` are
  mutually recursive, and `inst_meta` shifts the bound variables of the arguments of F.
- `[WHY]` Class terms and choice are the only term formers (operator, 2026-12-13). Pair, union,
  power, omega and the rest are SML values that expand to class terms. A definition is an
  abbreviation, eliminated by expansion; the kernel has no rule of definition. An earlier draft had
  one, with existence axioms, and it was dropped.
- `[WHY]` No metatheorem about BASE is formalised (operator, 2026-12-13). The theorem
  `class_term_unique` says inside BASE that {y | F(y)} is the only class with its elements.
- `[WHY]` `SingleValued` and `OneToOne` quantify over sets. {x, y} = {x} for a proper class y, so
  (x, y) = (x, x); over all classes no f with some (x, x) in it would be single-valued.

## Not claimed

Separation, pairing, power set and infinity are not axioms. Pairs, subclasses and power classes of
sets are proved to be sets (`base_pairs.ML`, from `tarski` and `replacement`).

**Several short axioms, not one long one** (operator, 2026-12-14; `docs/decisions.txt`, small-axioms). An
axiom that is a finite conjunction, also under universal quantifiers, is split; a test checks it. The
conjunction in `tarski` stays: it is under an existential quantifier, and separate axioms would lose the
common witness. `BaseTheorems.comprehension` is the derived equivalence.

**Some set exists** (`set_exists`, operator, 2026-12-14, ticket 8248). Without it every axiom that speaks
about sets starts with a set that is already there, and a structure whose only class is empty satisfies
all of them (argument on paper). With it `tarski` puts the set in a universe, so the empty class and
omega are sets (`empty_is_set`, `omega_is_set`).

The independence of the
axioms is not examined: the number is small, not proved minimal. No equivalence with MKTD1 is
proved. The model argument is on paper.
