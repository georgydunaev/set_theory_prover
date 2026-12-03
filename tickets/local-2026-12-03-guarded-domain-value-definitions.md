# Align MKTD2 domain and family values with guarded MKTD1 evaluation

**State:** implemented locally; compatibility gate in progress; not submitted to GitLab
**Date:** 2026-12-03

Dom and ValOf were declared class operators in MKTD2 but had no registered
membership definitions. The foundations book and MKTD1 specified represented
pair domains and a guarded fibre union with V as the off-domain value.

Implemented DefMember entries for Dom and ValOf in dependent_eval.ML:
Dom members are set arguments with a tagged-pair witness; value members are
sets in some represented second component, or arbitrary sets when the fibre
has no pair. This agrees with DefBigDomain and DefValueAtArg without treating
a represented empty value as a missing fibre. No postulate was introduced.

Six slice_ac regressions check represented members, off-domain membership,
domain introduction, rejection of a missing sethood guard, rejection of the
empty-default conflation, and no members for represented empty fibres. The
positive scenarios use separate contexts, without jointly assuming a present
and absent fibre. The slice is included in verify_kernels.sh.

The MKTD2 article and FACTBOOK state the same equations. The axiom-footprint
file was regenerated through tools/mktd2_axiom_footprint.ML, not hand-edited.
Jech and published site/PDF artifacts were not touched.
