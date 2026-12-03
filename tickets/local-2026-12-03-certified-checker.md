# Proof-producing ODL propositional checker

**State:** implemented; final gate tracked by revision certificate; local, not synchronized remotely
**Date:** 2026-12-03

The boolean pilot is tested but its general implementation soundness is not
machine checked. Build an ODL checker whose successful result carries a proof
of the derived formula's interpretation under an arbitrary atom valuation.
Use equality comparisons that carry identity evidence on success, then
Prop-only transport for modus ponens. Keep errors ordinary typed data.

Acceptance: MKTD2 checks the generic definitions with no added postulates;
positive and negative computation examples and external boundary tests pass.
State the exact theorem supplied by the return type and its limitations:
relative to MKTD2, implicational fragment only, no completeness or full
MKTD1/MKTD2 hosting claim. Jech is excluded.

## Implementation evidence

Implemented certified_equality.odl and certified_propositional_checker.odl.
The generic return type is Sum Nat (Pi valuation. meaning valuation goal), so
successful evidence covers every valuation inside the returned proof. No added
postulates or runtime valuation parametricity assumption. JSON proof checking
uses this path and can print the certificate. Slice ak: 17 checks, including
independent checking of the computed identity proof and forged-evidence rejection.
Exact relative soundness contract and limits are in BOOTSTRAP_CORRECTNESS.md.

**Done when:** Every successful checker result carries checked evidence of validity under each valuation; malformed proofs reject and the kernel gate passes.
