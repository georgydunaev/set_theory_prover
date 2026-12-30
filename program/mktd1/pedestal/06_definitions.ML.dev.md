# 06_definitions.ML: the store of definitions

- **`[WHY:OPAQUE_PEDESTAL_DEFINITIONS]`**:
  - `PedestalDefinitions :> PEDESTAL_DEFINITIONS` validates that definitions have no unbound RHS variables, only symbols that have a definition already, and exact parameter matching before emitting `PPedestalDef_prf`. Avoid bypassing this store with raw axiom injections for definitions (`[SEE: FACTBOOK.md#fact-10]`).

- `enter` is the only writer of the list of definitions and of its three indexes (by name, by predicate symbol, by class symbol); the comment there says why an index cannot
  admit a wrong definition. It tests that the name and the symbol are new and enters them in one step, for one thread at a time (GitHub #317;
  slice q). Binder definitions and named theorems (`Thm.name_theorem`) do the same in their own tables. A new function that registers something must, too.

## Definition identity and origin

- Predicate-head identity includes `TpSymbol "Eq"` independently of its parameter names. Equality's
  existing definition must not be replaced by a second definition with renamed parameters.
- Definition certificates retain `unchecked_assumption : string option` inside the opaque
  store. Ordinary certificates have `NONE`; GeneralDef certificates have their original name.
  Aliases copy the origin, and `Thm.unchecked_assumptions` reports canonical, deduplicated
  origins while `Thm.defs_used` retains the aliases used in the proof.
- `tests/sml_slices/slice_o_definition_identity.ML` exercises redefinition, direct and nested
  aliases, proof composition, and checked aliases through the public API.

## Immutable ordinary definitions

- PredDef, ClassDef, and MembershipClassDef store the validated lhs/rhs syntax, never caller
  callbacks. Callbacks run once at registration; `enter` tests name and head afterward,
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

## Free variables have a sort

`free_vars_*` return names with sorts. The place of an occurrence says its sort, and a binder binds the occurrences of its own sort
only, as in substitution (`clean_rl`, `04_subst.ML`): in `all x : Class. x` the formula variable `x` is free. The type of a code variable may be computed,
so every binder of its name binds it, except one of sort Class or Truth (`free_code`). A parameter is a
variable of sort Class, the body variable of a binder definition one of sort Truth. A comparison of names alone made two proofs
of `False` possible (#8567, #8568; `tests/sml_slices/slice_c_definitions.ML`). `free_vars_fm` and `free_vars_cl` give the names;
`free_objects_fm` gives the variables of the sorts Class and Truth, for the test of reserved eigenvariable names (`07_theorems.ML`).

`free_vars_*` walk every form that the fragment L_R admits: compound codes, the value of a let or substitution, and the arguments of
`FFI`, `IFV`, `Enc` and `FV`. The check that an explicit substitution does not cross a quotation (`no_cross`) sees only what they return
(#8574; `tests/sml_slices/slice_h_refusals.ML`).
