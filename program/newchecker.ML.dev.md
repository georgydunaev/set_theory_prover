# Local Development Context for `program/newchecker.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md` and `PROJECT.dev.md` first.

## Kernel Soundness & Structural Rationale
- **`[WHY:OPAQUE_KERNEL_DEFINITIONS]`**:
  - `KernelDefinitions :> KERNEL_DEFINITIONS` validates that definitions have no unbound RHS variables, no circularity, and exact parameter matching before emitting `PKernelDef_prf`. Avoid bypassing this store with raw axiom injections for definitions (`[SEE: FACTBOOK.md#fact-10]`).
- **`[WHY:PRESERVE_COMMENTED_HISTORICAL_BLOCKS]`**:
  - Historical commented-out SML blocks record earlier kernel iterations and alternative `CpFV` / `P*Def_prf` encodings; keep them intact rather than deleting them during cleanup (`[SEE: FACTBOOK.md#fact-8]`).
- **`[WHY:NO_PARTIAL_STUBS]`**:
  - Every `YThm` entry in `MKTD1-system` must be verified by `Thm.checkPipeline` and `Thm.slow_check`. Avoid partial stubs or unverified shortcuts (`[SEE: tools/kernel_integrity_gate.py]`).
