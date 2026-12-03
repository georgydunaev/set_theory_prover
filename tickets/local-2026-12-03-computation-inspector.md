# Expose normal forms, types, dependencies and result kind

**State:** implemented locally; not synchronized remotely
**Date:** 2026-12-03

Depends on computation-contract and full-normalization. Add a checked ODL inspection mode, configurable normalization fuel, explicit canonical/neutral/proof/function distinctions and no blanket termination claims. Preserve the existing run command. Add user examples exercising Sigma witness extraction and reduction under lambdas.

Jech is excluded. Record implementation evidence and remaining obligations separately.

## Implementation evidence

DependentComputation validates inputs and rechecks output types. ODLModule.inspect preserves dependent declaration annotations, and module inlining now carries checked let-ascriptions rather than losing Sigma dependencies. run_odl.sh supports --inspect and --emit-nats, with explicit inspection fuel. The witness/function/proof/opaque-constant tests are in slice ag.

Targeted suites: slice ag 27/27 and slice ah 25/25. The final gate certificate records validation of the committed source revision.

**Done when:** Inspection rechecks inputs and outputs, retains dependent annotations and distinguishes canonical from neutral results; slice ag and the gate pass.
