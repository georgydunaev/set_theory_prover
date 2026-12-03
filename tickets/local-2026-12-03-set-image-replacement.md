# Derive Replacement and set images in MKTD1

**State:** open local implementation ticket; not submitted to GitLab
**Date:** 2026-12-03
**Depends on:** [pure-function-graphs](local-2026-12-03-pure-function-graphs.md)

The library explicitly records the missing Replacement theorem in ThmDependentProductLambda's catalogue comment and type_former_models.ML's header. Recursion existence and rank bounding cannot be justified by calling it an axiom that the proof API does not provide.

Target: Set(I), ClassFunc(F), I subset Dom(F) imply Set(Image(F,I)); also derive the pure restriction graph on I is a set. Use SizeLimAx plus CardLessOrderAx with their actual footprints. One route selects least/epsilon preimages, injects the image into I, and excludes an injection of V into it. Prove injection composition and every graph/function guard used by that argument. Global choice is available through EpsChoiceAx; label its use explicitly.

Avoid circularity: first bound components of an existing set of tagged pairs using finite iterated unions and powersets, rather than invoking Replacement to prove the preliminary domain-set lemma. No new trusted Replacement axiom or unchecked definition.

Acceptance: arbitrary set domain and class function, empty domain, represented empty values, proper-class graph; exact formula and axiom footprint checked by the kernel and ready for the source exporter.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** arbitrary set domain and class function, empty domain, represented empty values, proper-class graph; exact formula and axiom footprint checked by the kernel and ready for the source exporter.
