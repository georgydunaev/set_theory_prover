# Local Development Context for `program/mktd3/nbg/nbg_compiler.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md` and `PROJECT.dev.md` first.

## NBG front-end boundary
- **`[WHY:CLOSED_INFERENCE_CONSTRUCTORS]`**:
  - `NBGCompiler.Type` and its proof terms are an untrusted source representation. `typeCheckWithTheory` guides elaboration; acceptance requires translating the statement and proof through `NBGKernelBridge` and checking them with `DependentTypeChecker`. Front-end checking alone is not a kernel certificate.
  - `TOr (a,b)` denotes formula disjunction. It was named `TSum` before the ASTRA-12 cleanup. Update SML callers to `NBGCompiler.TOr`; textual `.mktd3` syntax and displayed formulas are unchanged. `DependentSyntax.TSum` remains the distinct MKTD3 data-sum constructor.
- **`[WHY:ZERO_PLAN_PLACEHOLDERS]`**:
  - Unproven placeholder constants (such as `Const "plan_..."`) are rejected by `tools/kernel_integrity_gate.py` and `model_capability_guard.py`.
