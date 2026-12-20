# mktd1_reader.ML: the .mktd1 files (PLAN 12)

The MKTD1 library as source text, as `.mktd3` is for MKTD3 (decision of 2026-12-20, #8480,
`docs/want/plans/PLAN_12_MKTD1_SOURCE.md`). Example: `type_conditionals.mktd1`, the same four theorems
as `program/mktd1/library/type_conditionals.ML`.

## Invariants

- The reader is not trusted. Every theorem it returns is built by the forward kit
  (`mktd1/library/seq_kit_base.ML`) and the kernel (`Thm`); a `have` or `show` whose justification
  proves another formula, and a lemma whose steps prove another statement, are refused.
- A lemma is checked as written: `take` closes with `allI`, `assume` is discharged with `impI` in
  reverse order, and the last step is `show`. A fact made before an `assume` is lifted into the new
  context.
- A name in a justification is, in this order: a fact or hypothesis of the lemma, a procedure of
  the table in `word` (`top`, `not_bot`, `use`, `fwd`, `bwd`, `if_true`, `if_false`, `rewrite`), or a
  theorem named in the kernel (`Thm.named_theorems`), cited by `PThm_prf` and instantiated with
  `[t1, ..., tn]`. A procedure is an SML function of the library that proves a schema; it is
  named, never expanded in the text.
- Formulas are read by `mktd1/ansii_parser.ML` after two expansions: abbreviations
  (`abbrevFm`, `abbrevTerm`, replaced by their bodies in parentheses) and `forall x y.` into
  `forall x. forall y.`. The parser takes one variable per quantifier and `IF ... FI` without
  parentheses around it.
- Budget (PLAN 12): a `.mktd1` file is not longer than the SML file it replaces.

## Not yet

`definition` and `rule` (a proof alias written in the file) come with the first library file that
needs them; until then the reader refuses them as unknown declarations.

Test: `tests/test_mktd1_reader.py` (saves the MKTD1 heap with `tools/heap_debug.sh` if it is stale).
