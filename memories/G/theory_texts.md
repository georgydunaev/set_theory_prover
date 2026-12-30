# Theory files in texts/

The lecture notes are Bär, Differential Geometry (#15), and Beckus and Rosenberger, Functional Analysis (#18). Do not commit
them. Numbers below are theirs. Differences from the notes stand in the heads of the files and in
`docs/reference/formalised.tsv`.

## Proved
- **Functional analysis**: 3.4.11, 4.1.1, 4.1.10, 4.1.11, 4.2.1, 4.2.2, 4.2.5, 4.3.7, 4.3.8, 4.4.9, 5.1.6, 5.1.8, 5.1.10,
  5.2.1, 5.2.2, 5.2.4, 5.2.5, 6.1.6 for bounded operators, 6.1.8 "not empty", 6.2.3 to 6.2.6, 7.4.13, 7.4.15 for normal
  operators. Choice principles are premises (`dependent_choice.obt` and `zorn.obt` in `texts/common/`).
- **Geometry, on K^n or in charts**: 1.4.8 and 1.4.9 (an integral is replaced by the flow of a field at time 1), parallel
  transport and 2.5.4 to 2.5.6 also along curves over several charts, 2.5.8, 2.6.13, uniqueness of geodesics on a manifold
  (2.6.15), smooth Christoffel symbols of each metric and their law under a change of charts, the Lie bracket, curvature
  (3.1.2, 3.1.4, 3.1.7, 3.1.8, 3.1.11, all of 3.3), Jacobi fields 3.4.1 to 3.4.15 and 3.4.18. For chapters 4 and 5 see
  [geometry_chapters_4_5.md](geometry_chapters_4_5.md).
- **Open in geometry**: derivations (1.4) on a manifold, 3.1.12, the examples 3.4.17 and 3.4.19, the dimension 2n of the
  space of Jacobi fields as a number.
- **G's thesis** (#19): `texts/schroedinger/`. The folder is in no library outline and has no rows in
  `docs/reference/formalised.tsv`, because the thesis is no document of the site.

## Tricks
- "Gave up after 100000 steps": state the lemma for variable charts, sets, maps or numbers and instantiate it, with small
  `refl` lemmas for each unfolding. When it gives up on two forms of one map, state their equality as a lemma with `refl`
  and use transport.
- Proofs by `ringN` get long: split an identity into lemmas with few variables.
- Two files that declare the same name cannot be loaded together. Known: `resolvent_set.obt` (normed spaces) with
  `linear_relation.obt`, `bounded_form.obt` and `adjoint_operator.obt` (inner product spaces) on `BoundedBy`, `IsLinear`,
  `KeepsMultiples` and `Within`. So the spectrum of `selfadjoint_spectrum.obt` is not linked to `InSpectrum`. `normal.obt`
  and `hilbert_is_banach.obt` can be loaded with the spectrum files.
- The laws of `complex_field.obt` do not say that the real 1 is the 1 of the scalars, nor |c d| = |c| |d|. The second
  follows from a vector different from 0 (`square_of_product` in `spectral_radius_theorem.obt`).
- `texts/` has no cos, sin or pi: `trigonometry.obt` takes them as premises (`AngleFunctions`).
- G's project writes theory files with an elaborator that fills in implicit arguments; its sources are about five times
  shorter and are not in the repository. The files were put into local notation (PRs 243, 249, 251, 253) and split
  (PR 283) afterwards, so regenerating an older file from its source would undo that.
