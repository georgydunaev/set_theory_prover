# Ticket 61 - STP: Add Standalone polyc Test Harness for Modular NewChecker Slices

**Project:** set_theory_prover
**Importance:** 7/10
**State:** closed
**Resolution:** Completed in commit bba92f3 (`tests/sml_slices/` and `scripts/run_polyc_slice_tests.sh`).
**Labels:** set_theory_prover, testing, polyml, newchecker, mktd1
**Label Justification:** Implements Section 4.6 of WORKSPACE_CLARITY_GUIDE.md to eliminate interactive poly REPL hangs and test modular newchecker slices rapidly.

## Context and Audit Finding
`program/newchecker/` is decomposed into 12 modular SML units (`00_preamble.ML` through `11_meta_and_main.ML`). As noted in `docs/WORKSPACE_CLARITY_GUIDE.md` Section 4.6, invoking `poly -q --use <file.ML>` without stdin redirection can hang interactively on REPL errors, whereas `polyc` builds standalone test executables that run deterministically in sub-second time and return non-zero exit codes on assertion failure.

## Deliverables
1. Create modular SML test entrypoints (`main : unit -> unit`) under `tests/sml_slices/` covering:
   - Slice A (`00..02`): Core AST and metavariable/binder sort invariants (Facts 1-3)
   - Slice B (`00..04`): Capture-avoiding substitution and type-qualified `Fm.IFV`, `Ctx.IFV`, `Fm.FFI` (Fact 8)
   - Slice C (`00..06`): `KernelDefinitions :> KERNEL_DEFINITIONS` conservative definition store validation (Fact 10)
   - Slice D (`00..08`): Core `MKTD1-system` sequent rules and tactics
2. Provide a runner script `scripts/run_polyc_slice_tests.sh` that compiles ephemeral binaries into a temporary directory (`/tmp` or gitignored scratch dir — never commit compiled binaries to git per Fact 11), executes them, and cleans up.
3. Integrate the runner into Python `unittest` (`tests/test_sml_modules.py`).
