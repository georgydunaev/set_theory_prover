# Local Development Context for `program/mktd3/nbg/nbg_compiler.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md` and `PROJECT.dev.md` first.

## NBG front-end boundary
- **`[WHY:CLOSED_INFERENCE_CONSTRUCTORS]`**:
  - `NBGCompiler.Type` and its proof terms are an untrusted source representation. `typeCheckWithTheory` guides elaboration; acceptance requires translating the statement and proof through `NBGKernelBridge` and checking them with `DependentTypeChecker`. Front-end checking alone is not a kernel certificate.
  - `TOr (a,b)` denotes formula disjunction. It was named `TSum` before the ASTRA-12 cleanup. Update SML callers to `NBGCompiler.TOr`; textual `.mktd3` syntax and displayed formulas are unchanged. `DependentSyntax.TSum` remains the distinct MKTD3 data-sum constructor.
- **`[WHY:CONVERSION_WITHIN_THE_KERNEL]`**:
  - `convType` holds only where the conversion of the MKTD3 kernel holds: `unfoldTerm`, `memberFormula` and `predicateDefinition` state the definitions of the kernel and the theory files, with their order of conjuncts and quantifiers. `tests/sml_slices/slice_ar_mktd3_unfolding.ML` compares every one of them with the kernel; a new formula or class former belongs in its lists.
  - Membership in `{x | phi}` does not unfold by conversion (Russell's class would not terminate); `EAxCompr` proves it.
- **`[WHY:ZERO_PLAN_PLACEHOLDERS]`**:
  - Unproven placeholder constants (such as `Const "plan_..."`) are rejected by `tools/kernel_integrity_gate.py` and `model_capability_guard.py`.
