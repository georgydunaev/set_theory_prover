# Checked computation inspection

`DependentComputation` reports one bounded computation. It delegates acceptance
to `DependentTypeChecker`; it does not add axioms or establish normalization.

- `inspectAs fuel ctx term ty` first validates the signature telescope, the
  declared type and the input term. After normalization it checks the returned
  term against the original type, not merely the normalized display type.
- [WHY] A shared counter covers normalization of the term and its type. Input
  and output checking have their own conversion budgets; `fuel` is not a wall
  clock bound on the entire operation. Resource errors propagate.
- [WHY] An explicit type preserves dependent Sigma annotations. `inspect`
  infers a type for callers that do not have one; module callers use `inspectAs`.
- Result kinds describe observed syntax. Constructor lists/trees can contain
  neutral payloads; a proof is not an extracted data witness. `Neutral` is a
  normal-form classification, not a successful value extraction.
- Free variables and constants are reported separately and deduplicated.
  Namespace separation and substitution belong to the pedestal modules.

Regression coverage: normalization/inspection slice ag, list slice ah and
sum/tree slice ai, all included in `tools/verify_pedestals.sh`. The observable
contract is in `docs/reference/bootstrap/COMPUTATION_CONTRACT.md`.
