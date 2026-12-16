# ASTRA-05: MKTD1, symmetric sequents (D1) and sorts for strata (D2)

Status: open: proposal must be reconciled with later D1/D2 decisions; no new formula sorts are authorized

## Background

`docs/reference/models/mktd1_model.tex`, "Suggested order of work": D1 and D2 change the shape of every
statement and should be decided first.

- **D1.** The conclusion of a sequent is a quoted formula, the hypotheses are not, so every rule
  unwraps `HQuote` on the right only. Reference sequent: both sides at the same metalevel.
- **D2.** Object-level vs reflective is checked afterwards by `is_object_level_fm0`. Reference syntax: two
  sorts `Fm₀ ⊂ Fm₁` so that the check is a typing fact. Numbered strata were **not** adopted
  (operator, 2026-11-28); do not propose them again.

Read: `docs/reference/models/mktd1_model.tex` (whole file), FACTBOOK §3–§6,
`program/mktd1/kernel/typetheory.ML` (`Stmt_p`, `Ctx`, `Truth_p`), `program/mktd1/kernel/05_rules.ML`.

## Task

1. Write the proposed definitions for D1 and D2 together (they interact: what metalevel does a
   hypothesis of a reflective sequent have?).
2. Show the new form of each rule in FACTBOOK §3 under D1+D2. Point out any rule whose meaning
   changes, not only its shape.
3. Migration plan: which datatypes and functions change, in which order, and how existing
   proofs in `program/mktd1/library/` are carried over (mechanical rewrite or re-proof). Estimate the
   number of affected functions with `git grep` counts, and give the commands you used.
4. Say what can be done in small steps that each keep `bash tools/verify_kernels.sh` passing.

## Output

A subsection "Proposal: symmetric sequents and two formula sorts (D1, D2)" in
`docs/reference/models/mktd1_model.tex`, marked "for review". Build with `bash tools/build_models.sh`.
No kernel change: this is an architecture decision for the operator.

## Done when

The proposal covers all rules and gives a stepwise migration plan with measured counts.
