# 06_definitions.ML: the store of definitions

- **`[WHY:OPAQUE_KERNEL_DEFINITIONS]`**:
  - `KernelDefinitions :> KERNEL_DEFINITIONS` validates that definitions have no unbound RHS variables, no direct self-reference, and exact parameter matching before emitting `PKernelDef_prf`. Avoid bypassing this store with raw axiom injections for definitions (`[SEE: FACTBOOK.md#fact-10]`).

## Definition identity and origin

- Predicate-head identity includes `TpEq` independently of its parameter names. Equality's
  existing definition must not be replaced by a second definition with renamed parameters.
- Definition certificates retain `unchecked_assumption : string option` inside the opaque
  store. Ordinary certificates have `NONE`; GeneralDef certificates have their original name.
  Aliases copy the origin, and `Thm.unchecked_assumptions` reports canonical, deduplicated
  origins while `Thm.defs_used` retains the aliases used in the proof.
- `tests/sml_slices/slice_o_definition_identity.ML` exercises redefinition, direct and nested
  aliases, proof composition, and checked aliases through the public API.

## Immutable ordinary definitions

- PredDef, ClassDef, and MembershipClassDef store the validated lhs/rhs syntax, never caller
  callbacks. Callbacks run once at registration; name/head freshness is rechecked afterward
  because a callback can re-enter the store. Aliases share the same immutable syntax.
- Instantiation applies an injective simultaneous renaming to occurrences and binders. It
  rejects collision with unlisted internal names. Noncanonical renaming supports the admitted
  object-level syntax with Class-sorted quantifiers and fails closed for unsupported syntax.
- This does not prove conservativity of arbitrary membership definitions or change the
  allowlisted reflective GeneralDef postulates. Those semantic obligations remain distinct.
- `tests/sml_slices/slice_q_frozen_definitions.ML` covers mutable and name-sensitive callbacks,
  aliases, parameter permutations, comprehension binders, capture, and reentrant registration.

Membership-definition guard: `new_membership_class_definition` requires the
right-hand side to have `isSet(element)` as a direct conjunct (either order).
An unrelated sethood fact or a disjunction is insufficient. The only exception
is the exact predefined `def_omega` statement, checked by name, head, arity,
binders and body; this is not an exception for arbitrary user code with that name.
Reject before adding the certificate to the registry. Slice u covers this boundary.
