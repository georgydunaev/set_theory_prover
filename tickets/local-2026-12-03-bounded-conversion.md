# Bound definition unfolding and integrate full conversion

**State:** implemented locally; not synchronized remotely
**Date:** 2026-12-03

Depends on full-normalization. Eliminate unbounded unfolding from conversion; account for recursive definition exposure and beta-created redexes. Preserve successful comparisons that need only limited unfolding, including self-instantiating comprehension predicates. Fuel exhaustion is not false equality or success. Run all kernel/library checks.

Jech is excluded. Record implementation evidence and remaining obligations separately.

## Implementation evidence

convFuel uses a shared budget for both operands and recursive comparison. It compares common structure before exposing definitions and exposes neutral spines to find membership rules after arguments unfold. unfoldDefs is bounded as well. Slice ag checks self-exposing comprehension against one expansion without saturation, and budget exhaustion is a distinct exception. The mathematical library loads successfully and its footprint was regenerated.

Targeted suites: slice ag 27/27 and slice ah 25/25. The final gate certificate records validation of the committed source revision.

**Done when:** Conversion either returns the checked comparison or reports fuel exhaustion; cyclic and beta-created unfolding regressions and the kernel gate pass.
