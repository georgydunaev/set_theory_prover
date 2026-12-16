# ASTRA-07: consistency review of FACTBOOK, model articles and kernel source

Status: done (2026-11-30, 120355c; historical review of f3e349f, not a current soundness certificate)

## Background

AGENTS.md §1: if two documents disagree, the one listed as the single source wins and the other
is fixed. The FACTBOOK must agree with the code (its maintenance rule). The model articles
describe the reference calculi and list where the code departs (D1–D9, M1–M7). Nobody has read all of
these side by side. This task uses a long context window and changes no code.

Read in full: `FACTBOOK.md`, `docs/reference/models/mktd1_model.tex`, `docs/reference/models/mktd2_model.tex`,
`docs/reference/glossary.txt`, `docs/decided/decisions.txt`, `program/mktd1/kernel/05_rules.ML`,
`program/mktd1/kernel/06_definitions.ML`, `program/mktd1/kernel/typetheory.ML`,
`program/mktd3/kernel/dependent_typechecker.ML`, `program/mktd3/kernel/dependent_eval.ML`.

## Task

For each item below, give file:line on both sides and a one-line verdict.

1. Every name the FACTBOOK cites (rules, axioms, constructors, functions): does it exist in the
   code with that meaning? (`git grep` each one.)
2. Every primitive rule and axiom in the code: is it in FACTBOOK §3 and in the model article?
3. Every "departs from the model" item D1–D9 and M1–M7: is it still true of the current code,
   already fixed, or wrongly described?
4. Any statement in the articles or the FACTBOOK that contradicts another one, or a decision in
   `docs/decided/decisions.txt`.
5. Any "verified", "proved", "complete" claim without a cited generated report.

## Output

`AstraTasks/reports/ASTRA-07_report.md`: a table (item, sources, verdict, suggested fix),
sorted with real contradictions first. Do not fix the documents in this task; the fixes are
done afterwards in separate commits.

## Done when

All five checks are covered and every finding has file:line references.
