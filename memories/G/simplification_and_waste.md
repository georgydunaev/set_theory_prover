# Simplifying proofs, and saving time and space

## Done
- Repeated steps and unused premises in MKTD3 and `texts/` (PRs 118, 122, 123, 135, 151 to 153): `IsProjection`,
  `BoundedInverse`, the record `Chart` (one chart; a family is `c(a : A) : (Chart M E)`), `SpaceOver Z`, and named laws of
  forms, inner products and groups that proofs cite.
- Shared proof steps in MKTD1A and MKTDS (PRs 256, 258, 259).
- Images, unused files and `theory_db.json` (prover PR 120, site PRs 4 and 6, foundations PR 9); less repeated work in the
  gate and the site run (PRs 120, 133, 157, 168).

## Tried or judged, do not propose again
- A record for `RegularInverse`: its 24 statements would lose 2.2 KB and the proofs would grow by as much.
- `MKTD2/proofs` pages, compiling the theory-file checker for each file (0.55 s), PDFs with a new date, the size of outline
  pages, the tutorial PDFs, `docs/want/plans/`, `tools/derivation_reuse.py`, unused definitions in the MKTD3 library, the
  printers in `proof_expressions.ML`.

## Needs a decision of G
- `theory_db.json` repeats fields (`formula_unicode_html` 3 MB, `id` = `name`, `status` = `verification`). It is not known who
  reads it outside.
- Running numbers in the ids of formulas change unrelated pages at each export, about 500 of 1400 files in one commit.
- Statements of texts are type-checked again in each file that uses them. Skipping that changes what a verdict means.

## Measured
- Without the derivations the MKTD1A pages took about 63 s, 34 s of them the walks over the proofs, which only a change of
  the pedestal would shorten (2026-12-28).
- Longest proofs left in `texts/` on 2026-12-28: `cmul_assoc`, `cross_square`, `num_cross_assoc`, `residual_square`,
  `parts_product`, 9 to 14 KB each.
