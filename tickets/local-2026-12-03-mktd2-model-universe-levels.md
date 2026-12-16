# Correct the universe sizes and retired rules in the MKTD2 model article

**State:** resolved locally (article correction); GitLab #8153 (closed)
**Date:** 2026-12-03

## Problems and resolution

The article interpreted Type_i by internal universes V_mu below kappa while
assigning Set the carrier V_kappa. This fails Set : Type_0: V_kappa is not an
element of any such V_mu. The full class carrier P(V_kappa) is larger still.

The revised article separates internal class-model universes from an external
sequence V_lambda_i, with kappa < lambda_0 < lambda_1 < ... strongly inaccessible.
It checks the three required carrier memberships and explicitly acknowledges the
stronger sufficient size assumption. This does not prove soundness or truth of
the postulates; the relative-consistency claim is now explicitly conditional on
those unfinished proofs. It also distinguishes truth values from their decoded
empty/singleton proof sets.

The refinement formation rule contradicted the raw syntax and the retired
constructor in program/mktd3/kernel/dependent_syntax.ML. It is removed. M4 and the work-order
paragraph now acknowledge verified_theorems.ML's Exists helper already calling
DependentEval.existsP; explicit strong sums remain data.

## Research and validation

Primary background: N. H. Williams, *On Grothendieck universes*, Compositio
Mathematica 21 (1969), 1–3, Theorems 1–2:
https://www.numdam.org/article/CM_1969__21_1_1_0.pdf
The hierarchy proposed here is a sufficient size arrangement, not a result
attributed to Williams about MKTD2. Check ranks kappa, kappa+1, and lambda_i
against the larger inaccessible indices. Compare syntax and Exists directly
with the current SML sources.

## Remaining work

Construct the actual dependent interpretation, including proof-irrelevant
products, substitution and conversion, then check every signature postulate.
Do not infer a full model from the carrier assignments alone.
PDF rebuild was unavailable: neither pdflatex nor tectonic is on PATH.
The article PDFs are built by tools/build_models.sh, not export_theory_db.ML.

**Done when:** The article distinguishes internal from external universes, removes retired-rule descriptions and builds without errors.
