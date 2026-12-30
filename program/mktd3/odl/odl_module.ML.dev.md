# ODL module boundary

`ODLModule` is untrusted elaboration behind the opaque `ODL_MODULE` signature.
Its implementation stores sequential `(name, type, body)` entries; clients
cannot construct a module by supplying unchecked entries.

- [WHY] Each declaration is closed by substituting earlier checked definitions
  before checking against an empty external signature. Forward references,
  recursion and postulate declarations are unsupported.
- Duplicate names reject. Both the resulting type and body must have no free
  variables; type declarations must infer a telescope ending in a sort.
- [WHY] Substituted bodies carry a checked let-ascription. Substituting only a
  raw pair would lose its dependent Sigma type; making every earlier name
  opaque would lose defining equalities needed by conversion.
- `ascribedEntry` returns the closed term with its checked type for application and witness projection.
- `entryType` returns the stored type. `run` performs bounded eager execution;
  `inspect` requests normal-order inspection with the stored annotation and
  output rechecking. These interfaces intentionally have different result forms.
- `declarations` returns the ordered names and types for both reporting interfaces.
  `numericEntry` prepares the common typed interface for interpretation and extraction.
  `interpretNats` applies it to concrete inputs. The SML backend consumes the same
  interface with symbolic arguments.
- Unknown entry points, parsing, typing and resource errors are failures. The
  module does not silently install axioms, infer unsupported source constructs
  or certify source/target semantic fidelity.

Regression coverage: module slice af, transparent-let slice al, facade slice an
and the serialized bytecode/proof boundary tests. Commands are owned by
`docs/reference/COMMANDS.md`; the user walkthrough is `docs/reference/bootstrap/BOOTSTRAP.md`.
