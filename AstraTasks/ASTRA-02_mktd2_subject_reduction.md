# ASTRA-02: MKTD2, subject reduction for the reference calculus

Status: open: complete subject-reduction proof for the reference calculus or counterexample still required

## Background

`docs/QUARANTINED_CLAIMS.md`, claim 6: "Subject Reduction: if Γ ⊢ e : T and e →βδ e', then
Γ ⊢ e' : T" was removed from the website because nobody proved it. It may return only with a
proof in `docs/models/mktd2_model.tex`.

Read: `docs/models/mktd2_model.tex` (sorts, typing, conversion, signature),
`program/mktd3/dependent_eval.ML` (what δ-reduction actually unfolds: `definitionTable`),
`program/mktd3/dependent_typechecker.ML.dev.md`.

## Task

1. State subject reduction exactly for the **reference calculus** of the article: which reductions
   (β, δ for table definitions, Σ projections, the `Pair` to `DOPair` rewrite), which
   contexts, which sorts.
2. Prove it on paper. Expected lemmas: weakening, substitution lemma, inversion
   (generation) lemmas for Π, λ, Σ, `Id` (refinement types were removed on 2026-12-03, M3); δ-preservation follows from the
   load-time check that each definition body has the declared type.
3. Mark every place where the proof needs an assumption the implementation does not meet
   (fuel bound, no reduction under λ, M1 table in trusted source, M3 refinement types without
   rules). Do not hide them: list them as conditions.
4. If the statement is false for the reference calculus as written, give the counterexample term
   and the smallest change to the rules that restores it.

## Output

A section "Subject reduction" in `docs/models/mktd2_model.tex` with the statement, the lemmas
and the paper proof. Build with `bash tools/build_models.sh`. Do **not** edit
`QUARANTINED_CLAIMS.md` or the website; the operator decides whether claim 6 returns.

## Done when

The article builds and the section contains a full paper proof or a counterexample with a fix.
