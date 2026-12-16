# Establish semantic preservation for ODL numeric code extraction

**Status** Open. The interpreter, SML extractor, native build and differential
tests are implemented. The [computation contract](../docs/reference/bootstrap/COMPUTATION_CONTRACT.md#agreement-for-the-simply-typed-residual-fragment)
gives a conditional constructor-by-constructor argument for simply typed residuals.
End-to-end source-to-target preservation remains open.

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

**Remaining work** Connect successful symbolic normalization and the ascribed
witness projection to concrete source evaluation under every input substitution.
Show that all reachable accepted emitter branches have the required residual
typing derivation, or restrict acceptance accordingly. Review the correspondence
to the concrete printer and its runtime. The regressions include a zero-argument
certified value, a function-valued recursion accumulator and direct SML input
validation.
