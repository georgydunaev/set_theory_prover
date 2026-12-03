# Distinguish the pointwise product predicate from the function-graph product

**State:** documentation scope corrected; carrier bridge implementation open; not submitted to GitLab
**Date:** 2026-12-03

Confirmed definitions: dependent_eval.ML's PiModel membership is Set(f) plus
pointwise values in B over Dom(B). MKTD1 DefDependentProduct in
type_former_models.ML additionally requires f subset Sigma(B), totality on
Dom(B), and single-valuedness. If Dom(B) is empty, the first admits every set;
the genuine empty-domain product has only the empty graph. These are not
interchangeable carriers, and record 232 proves only pointwise elimination.
The MKTD2 model and FACTBOOK now state the distinction explicitly.

Implementation: retain the historical pointwise predicate under a clearly
identified compatibility name, define a genuine pure function-graph product
in MKTD2, prove introduction/application/extensionality and the relation to
that predicate, and compare it with the MKTD1 defining formula. Do not silently
strengthen a definition while keeping old proof terms that used its weaker
meaning. Include the empty-domain counterexample as a regression. No proof
transfer follows from a shared displayed Pi symbol. Jech is excluded.

The record-232 source comment now explicitly calls this a pointwise section
predicate bridge. This corrects the interpretation of the existing checked
proof without claiming that the genuine carrier bridge has been implemented.

**Done when:** A proved carrier bridge supplies all graph, totality and single-valuedness conditions; pointwise values alone are not presented as that bridge.
