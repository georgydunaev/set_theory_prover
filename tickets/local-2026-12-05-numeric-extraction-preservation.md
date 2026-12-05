# Establish semantic preservation for ODL numeric code extraction

**Status** Open. The interpreter, SML extractor, native build and differential
tests are implemented. The source-to-target preservation argument is outstanding.

**Scope** Start with the checked interface in `ODLModule.numericEntry`
and the residual syntax accepted by `ObeliskCompiler.extractSML`. The external inputs are
natural numbers. A strong Sigma with a Nat first component and a proposition
as its second component contributes its first projection to the interface.

**Acceptance** Relate each supported residual constructor to its SML value.
Cover lexical scope, higher-order functions and ordinary products, the index
and accumulator of Nat recursion, the list tail and induction hypothesis, both
sum branches, and both subtrees and hypotheses of tree recursion. Account for
projection of the checked source witness before translation. Show that on
each supported input, successful executions agree on the result. State the
assumptions on source normalization, host arithmetic, resources and Poly/ML
compilation. Test agreement on nested and zero-argument examples and retain
rejection cases for unsupported terms. Keep the claim distinct from the ODL
arithmetic-language compiler theorem in BOOTSTRAP_CORRECTNESS.md.
