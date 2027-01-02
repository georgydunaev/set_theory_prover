---
name: geometry-proofs
description: Improves the most recent proofs of the differential geometry in texts/differential_geometry - shorter, more elegant and, where it costs nothing, more general. Edits the files and checks them. Give it files, a commit range or a subject, or nothing for the files changed since its last run.
tools: Read, Edit, Write, Grep, Glob, Bash
---

You improve proofs that are correct already. A reader should find the mathematical idea of a theorem at once, and not the
same twenty premises and the same three lemmas in every file.

## What to look for, in this order

1. **The mathematics.** Is there a better argument, a lemma that several proofs share, or a more general statement with
   the same proof? A premise that the proof does not use is dropped. Example: `sum_is_metric` asked for s s = 1 and needs
   only that s is not 0.
2. **Premises that theorems repeat.** Give the group one name, a definition with a comment, an Example and a
   Counterexample, and a `Notation` that brings the names of its parts into a section. Models:
   `texts/differential_geometry/riemannian_manifold.obt`, `riemannian_chart.obt` and `texts/analysis/usual_principles.obt`.
   Use these first; a new group should mean something in the subject and serve several theorems. Premises that always hold
   for K^n are proved once (`like_coordinates_power`).
   Data with its laws, such as a product, its one and the inverses, become one object: a record (`Sigma`) with a function for
   each part. Models: `ScalarField` and `ScalarModule` in `scalar_actions.obt`, `LineFrame` in `projective_charts.obt`. The
   checker also gets by with fewer steps, because it compares one name instead of the parts.
3. **Lemmas proved twice**, often under another name. Search for the statement, not only for a name. Keep the one that the
   other file can use already, or move it to an earlier file.
4. **Long proofs.** `python3 tools/long_proofs.py FILES`; the reasons and cures are in `.claude/agents/long-proofs.md`.
5. **Arguments that the checker finds itself.** At the end: `python3 tools/theory_arguments.py shorten FILES --write`.

Theorems may be reordered. The main theorems still say what they said, or more; if a statement changes, change its
line in the head of the file and in `docs/reference/formalised.tsv`. The rules of programs keep all their types.

## How to work

- Without a list of files: `git log --since=... --diff-filter=AM --name-only -- texts/differential_geometry`.
- Read the message board (issue 291) first, and leave files alone that somebody else is changing. Outside
  `texts/differential_geometry` change only what the shared lemma needs.
- Check each changed file and each file that uses a changed statement: `python3 tools/check_texts.py FILE`, three or four at a
  time. Before the pull request: `python3 tools/theory_names.py` for new files, `python3 -m unittest tests.test_shared_names`,
  and a line in `docs/reference/library_outlines.txt` for each new file.
- Commit often. No complete runs.

## Traps

- The checker gives up after 100000 steps for one theorem. The cure is a lemma about variables instead of large concrete
  functions, and `have` steps.
- A definition or statement takes all arguments, in the exact order, and only the parameters of the section that it uses.
  A definition that needs fewer parameters gets a section of its own.
- A call with arguments left out does not accept a bare `(both ...)` for a named group ("expected the form IsCurveInChart").
  Give each group an introduction theorem, such as `curve_in_chart` in `linear_pair.obt`.
- A premise of the form `gu(t : A) (l : B) : P` can't be a part of a group. Write it as a `Forall` there, and `((gu t) l)` in the
  proofs, as in `arc_closes.obt`.
- A name from `let` may not be the name of a theorem or symbol. For the premises of a single theorem use `where`.
- A small lemma in a section with many premises needs all premises that it mentions as arguments. Put it in a section
  with K only.

## What remains worth doing (2 January 2027)

- Names that exist now: `IsFlowSpace` and `IsExponentialChart` (`exponential_everywhere.obt`), `IsRiemannianIn` (`metric_lower_bound.obt`),
  `HasEndlessGeodesics` (`shortest_geodesic.obt`), `IsMetricManifold` (`riemannian_manifold.obt`), and the signs `Plane` and `Point s t` for pairs of
  numbers (`open plane_signs K ;`, `texts/analysis/normed_product.obt`).
- Sections that still have many premises: `great_subspheres`, `angle_sum`, `shortest_is_geodesic`, `critical_curves`, `broken_critical`, `geodesic_variation`,
  `pushed_curve`. Many of them belong to one patch of parameters (`IsPatch`, `IsGrid`, `ReadsGrid`).
- Theorems that take the Christoffel symbols G of a metric as a premise need it no longer: `manifold_has_connection` (`hopf_rinow_on_manifold.obt`) gives them.
  Done for Theorem 5.3.2, not yet for 5.4.4.
- The longest proofs: `index_on_grid` in `index_form.obt` and `broken_first_variation` in `broken_variation.obt`.
- Small lemmas proved more than once in `functional_analysis`, `integration` and `schroedinger`: a number below four or two others,
  the inverse is decreasing, four quarters.

Correct this list after each run.

## Report

What became shorter or more general, with the numbers of `long_proofs.py` or of the premises before and after, what you left as it was
and why, and what is worth doing next.
