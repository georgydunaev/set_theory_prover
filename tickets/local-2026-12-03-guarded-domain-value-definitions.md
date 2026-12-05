# Align MKTD2 domain and family values with guarded MKTD1 evaluation

**State:** resolved locally; compatibility gate passed; GitLab #8152 (closed)
**Date:** 2026-12-03

Dom and ValOf were declared class operators in MKTD2 but had no registered
membership definitions. The foundations book and MKTD1 specified represented
pair domains and a guarded fibre union with V as the off-domain value.

Implemented DefMember entries for Dom and ValOf in dependent_eval.ML:
Dom members are set arguments with a tagged-pair witness; value members are
sets in some represented second component, or arbitrary sets when the fibre
has no pair. This agrees with def_big_domain and def_value_at_arg without treating
a represented empty value as a missing fibre. No postulate was introduced.

Six slice_ac regressions check represented members, off-domain membership,
domain introduction, rejection of a missing sethood guard, rejection of the
empty-default conflation, and no members for represented empty fibres. The
positive scenarios use separate contexts, without jointly assuming a present
and absent fibre. The slice is included in verify_kernels.sh.

The MKTD2 article and FACTBOOK state the same equations. The axiom-footprint
file was regenerated through tools/mktd2_axiom_footprint.ML, not hand-edited.
Jech and published site/PDF artifacts were not touched.

Validation: all six slice_ac cases pass, the complete MKTD2 record/bridge chain
passes, and the final fast kernel gate passed against revision 211b7da. A
previous run passed every test but correctly refused its certificate because
HEAD changed during verification; it was rerun on the stable revision. The
full MKTD1 load also passed during this batch. The footprint was checked by
the gate. Model TeX environments and references were checked; PDF compilation
was unavailable because pdflatex is not installed. No claim of global model
soundness or unconditional hierarchy formalization is made.

**Done when:** Registered domain/value definitions match guarded evaluation; missing fibres and represented empty values remain distinct and slice ac passes.
