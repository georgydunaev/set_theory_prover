# Local Development Context for `program/newchecker.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md` and `PROJECT.dev.md` first.

## Kernel Soundness & Structural Rationale
- **`[WHY:OPAQUE_KERNEL_DEFINITIONS]`**:
  - `KernelDefinitions :> KERNEL_DEFINITIONS` validates that definitions have no unbound RHS variables, no circularity, and exact parameter matching before emitting `PKernelDef_prf`. Avoid bypassing this store with raw axiom injections for definitions (`[SEE: FACTBOOK.md#fact-10]`).
- **`[WHY:PRESERVE_COMMENTED_HISTORICAL_BLOCKS]`**:
  - Historical commented-out SML blocks record earlier kernel iterations and alternative `CpFV` / `P*Def_prf` encodings; keep them intact rather than deleting them during cleanup (`[SEE: FACTBOOK.md#fact-8]`).
- **`[WHY:NO_PARTIAL_STUBS]`**:
  - Every `YThm` entry in `MKTD1-system` must be verified by `Thm.checkPipeline` and `Thm.slow_check`. Avoid partial stubs or unverified shortcuts (`[SEE: tools/kernel_integrity_gate.py]`).

## LCF seal and axiom base (GitLab #8080, 2026-11-24)
- `newchecker/07_theorems.ML`: `structure ThmWithPrf :> THM_KERNEL`. `Thm` is abstract; a tuple
  `(stmt, prf)` no longer type-checks as `Thm`. New rules must be added to `signature THM_KERNEL`
  (defined just above the structure), never by making `Thm` transparent again.
- The 11 V closure lemmas (`v_from_ax_*_thm`, `universe_definitions.ML` 7b) use the proved
  `v_universe_thm_proof ()`; their footprint (`Thm.axioms_used`) contains no
  `AxmUniversalClassIsUniverseBackup`. `PVUniverseAx_prf` is still accepted by `derive` but is not
  used by any proof (removal pending operator decision).

## Definition identity and provenance (2026-11-29)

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
