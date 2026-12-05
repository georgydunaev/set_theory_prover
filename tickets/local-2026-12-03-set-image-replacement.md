# Derive Replacement and set images in MKTD1

**State:** open local implementation ticket; GitLab #8162 (open)
**Date:** 2026-12-03
**Depends on:** [pure-function-graphs](local-2026-12-03-pure-function-graphs.md)

The library explicitly records the missing Replacement theorem in thm_dependent_product_lambda's catalogue comment and type_former_models.ML's header. Recursion existence and rank bounding cannot be justified by calling it an axiom that the proof API does not provide.

Target: Set(I), ClassFunc(F), I subset Dom(F) imply Set(Image(F,I)); also derive the pure restriction graph on I is a set. Use SizeLimAx plus CardLessOrderAx with their actual footprints. One route selects least/epsilon preimages, injects the image into I, and excludes an injection of V into it. Prove injection composition and every graph/function guard used by that argument. Global choice is available through EpsChoiceAx; label its use explicitly.

Avoid circularity: first bound components of an existing set of tagged pairs using finite iterated unions and powersets, rather than invoking Replacement to prove the preliminary domain-set lemma. No new trusted Replacement axiom or unchecked definition.

Acceptance: arbitrary set domain and class function, empty domain, represented empty values, proper-class graph; exact formula and axiom footprint checked by the kernel and ready for the source exporter.

Scope: set_theory_prover and the corresponding foundations passages. Jech is excluded.

**Done when:** arbitrary set domain and class function, empty domain, represented empty values, proper-class graph; exact formula and axiom footprint checked by the kernel and ready for the source exporter.

Core-only route, 2026-12-05
Entry 3.126 proves that X is a set if I is a set and X injects into every
set ordinal into which I injects. The intersection defining |X| is then
contained in the intersection defining |I|. Widening the codomain of an
injection from |V| to |X| would produce an injection into |I|, contradicting
SizeLimAx for I. This argument also covers an empty family of ordinal bounds.

Entry 3.127 implements the preimage construction. The ordinal injection is
applied to one epsilon-selected preimage of each value. The proof constructs
its graph, derives its domain, range and functionality, and applies 3.126.
The image formula also covers empty domains, empty values and proper class
graphs. Entry 3.128 proves that restriction of a class function to any set
is a set graph. Entry 3.129 applies the same size bound to the first projections
of the members of any set graph, proving its domain is a set. No graph
existence, cardinal-order extension or primitive Replacement rule is required.
Local mathematical implementation complete. Remote tracker state unverified.
