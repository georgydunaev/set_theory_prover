# Prove semantic fidelity of elaboration and cross-system displays

**State:** open proof obligation; GitLab #8141 (open)
**Date:** 2026-12-03

The MKTD2 model claimed a front-end fault cannot admit a wrong proof without
qualifying which statement is checked. The kernel checks the elaborated target
statement and proof; this alone does not establish that it expresses the
source statement the user supplied. The article now states the distinction.

Acceptance: specify supported source constructs and their target semantics,
prove or check preservation of binding, guards, theory level and declared
statement under elaboration, and reject unsupported cases. Regression tests
must compare the full expected target AST, not merely successful checking.
MKTD1/MKTD2 statement translation is not automatic transfer of proof objects.

Scope excludes Jech.

**Done when:** Every supported source construct has a semantics-preserving elaboration argument and unsupported constructs are rejected; target checking alone is insufficient.

## Requirements review, 2026-12-05

R04/R06 require comparison of full formulas, binding, guards and theory/sort meanings. A table row or a successful target type check is not translation correctness. Require malformed-source rejection and exact-AST tests plus a preservation argument; proof transfer remains out of scope.

See `../docs/REQUIREMENTS.txt` and `../docs/GOAL_ASSESSMENT.txt`. This adds acceptance detail; it does not change remote status or claim the proof is complete.
