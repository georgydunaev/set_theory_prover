# Local Development Context for `program/nbg_compiler.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md` and `PROJECT.dev.md` first.

## `MKTD2-system` Formulas-as-Types Kernel Rationale
- **`[WHY:CLOSED_INFERENCE_CONSTRUCTORS]`**:
  - In `MKTD2-system`, formulas are types and proofs are constructive terms built from the kernel's closed set of inference constructors. Defining a formula (`NBGCompiler.Type`) never proves a theorem; only typechecking a constructive proof term via `NBGCompiler.typeCheckWithTheory` verifies a theorem (`[SEE: docs/WORKSPACE_CLARITY_GUIDE.md]`).
- **`[WHY:ZERO_PLAN_PLACEHOLDERS]`**:
  - Unproven placeholder constants (such as `Const "plan_..."`) are rejected by `tools/kernel_integrity_gate.py` and `model_capability_guard.py`.
