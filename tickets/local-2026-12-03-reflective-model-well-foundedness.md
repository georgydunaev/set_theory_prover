# Construct the reflective semantics and prove its dependency is well founded

**State:** open semantic proof obligation; GitLab #8161 (open)
**Date:** 2026-12-03

docs/models/mktd1_model.tex previously claimed structural recursion justified
truth/evaluation and that no binder ranges over expressions. The code has
Fora binders over TTruth_Expression (for example foundations.ML's reflective
schemata). Moreover the tree denoted by an expression need not be a strict
subtree of that expression. The article now states these as obligations rather
than an established construction; quotation is distinguished from syntax-sort
variables receiving AST assignments.

Acceptance: specify admissible assignments and every admitted syntax sort,
construct a well-founded semantic dependency relation or another sound
interpretation, check every reflective and unchecked schema, and prove
soundness plus existence under the stated cardinal assumptions. Coordinate
with ASTRA-03; do not infer this from object-level comprehension restrictions,
a finite gate, or the bare carrier P(V_kappa). Any restriction needed must be
implemented and regression-tested, not imposed only in the model prose.

Scope excludes Jech.

**Done when:** specify admissible assignments and every admitted syntax sort, construct a well-founded semantic dependency relation or another sound interpretation, check every reflective and unchecked schema, and prove soundness plus existence under the stated cardinal assumptions. Coordinate with ASTRA-03; do not infer this from object-level comprehension restrictions, a finite gate, or the bare carrier P(V_kappa). Any restriction needed must be implemented and regression-tested, not imposed only in the model prose.

## Requirements review, 2026-12-05

R03/R05 release closure requires a checked mapping from every accepted reflective syntax/binding case into the admissible fragment, plus joint soundness for its actual schemata. A paper restriction alone is not closure of this ticket. Full reflection may remain experimental while a separately enforced core profile ships.

See `../docs/REQUIREMENTS.txt` and `../docs/GOAL_ASSESSMENT.txt`. This adds acceptance detail; it does not change remote status or claim the proof is complete.
