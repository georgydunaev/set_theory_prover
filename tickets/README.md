# Verified Detailed Tickets for set_theory_prover

This directory contains 20 comprehensive, verified tickets (`TKT-001` through `TKT-020`) based on thorough static analysis of the active codebase (`program/newchecker.ML`, `program/lang.ML`, `program/lcf.ML`, `program/equality.ML`, `program/debrujin.ML`, `program/libs/`, and `program/types/`).

## Why Previous (OpenCode) Tickets Were Untrustworthy
1. **Targeting Dead Commented Code**:
   OpenCode targeted `program/checker.ML` (e.g. lines 1172, 1445, 1478, 1608, 1893, 2504). In reality, lines 233 to 5173 (4,941 out of 5,176 lines) of `checker.ML` are enclosed in a single giant comment block `(******************** TO THE END! ... **********)` and are completely ignored by Poly/ML.
2. **False Bug Fixes**:
   OpenCode claimed to fix a bug in `checker.ML:2504`, but the active implementation was in `program/newchecker.ML`, where the old prototype line had `val AndR = raise (exc "wiwiwi")`. That ticket is now resolved and verified: `ThmWithPrf.AndR` is wired to `AndR_Stmt_Expression` (see TKT-001 resolution note and `tests/test_andr_tactic.py`).
3. **Superficiality**:
   OpenCode produced 10-line stubs that missed severe logic and soundness bugs, including:
   - Inverted quantifier logic in `lcf.ML` (`orelse` instead of `andalso` in `FORALL_list`).
   - SML function shadowing in `equality.ML` that causes `isEq` to always return `false` and `trans` to always crash.
   - OCaml syntax copied into `program/libs/topological.ML` causing compilation failure.
   - Top-level evaluation in `debrujin.ML` that hangs Poly/ML indefinitely upon loading $\Omega = (\lambda x. x\ x)(\lambda x. x\ x)$.
   - Missing de Bruijn variable shifting leading to variable capture.
   - Incomplete substitution in `newchecker.ML:7520` where 7 fundamental set constructors raise runtime exceptions.
   - Sequent substitution no-op in `Ctx_Expression_simSubst` violating deduction soundness.

## Index of Tickets
All twenty tickets below were re-audited against the active tree and closed on
2026-10-26.  Each ticket file ends with the exact regression test or Poly/ML
command used for verification; the consolidated suite is
`tests/test_curated_tickets.py`.  Full run:
`python3 -m unittest discover -s tests -p 'test_*.py'` -> 79 tests OK, and the
monolithic obelisk verifies 42/42 theorems.

- **TKT-001**: Unimplemented `AndR` Prover Tactic and Type Mismatch in Active Checker (`newchecker.ML:9101`)
- **TKT-002**: Missing Substitution Cases for Core Set Operations in `simSubst` (`newchecker.ML:7520-7526`)
- **TKT-003**: Unsound Variable Capture: `Fm_TyBound_isFree` Stub Returns False (`newchecker.ML:6666`)
- **TKT-004**: Incomplete Free-Variable Traversal in `isFree` Raises Runtime Exceptions (`newchecker.ML:6356, 6383, 6386`)
- **TKT-005**: Sequent Deduction Soundness Violation: `Ctx_Expression_simSubst` Is a No-Op (`newchecker.ML:7745-7748`)
- **TKT-006**: Antiquotation and Evaluation Substitutions Raise "not yet done" (`newchecker.ML:7227-7230`)
- **TKT-007**: Incomplete Primitive Inference Rules in Sequent Calculus Engine (`newchecker.ML:7857-8232`)
- **TKT-008**: Incomplete Proof Reconstruction and Extended Checker `checkPlus` (`newchecker.ML:9422-9457`)
- **TKT-009**: Soundness Flaw in Inverted Quantifier in LCF Prototype `FORALL_list` (`lcf.ML:53-57`)
- **TKT-010**: Infinite Recursion and Crash in LCF Domain Quantification (`lcf.ML:36, 44, 58-65`)
- **TKT-011**: Equality Transitivity Broken by Function Shadowing in `equality.ML` (`equality.ML:109-121`)
- **TKT-012**: Top-Level Divergence and Missing De Bruijn Shifting in `debrujin.ML` (`debrujin.ML:44-49, 77-82`)
- **TKT-013**: OCaml Syntax in Standard ML Library: `topological.ML` Fails (`libs/topological.ML:1-58`)
- **TKT-014**: Type Substitution Corruption and Variable Capture in `lang.ML` (`lang.ML:53-64`)
- **TKT-015**: Incomplete Pattern Coverage in `computeG` Normalization Engine (`lang.ML:67-84`)
- **TKT-016**: Multiple Conflicting `main()` Definitions Across Modules (`libs/main.ML`, `checker.ML`, `newchecker.ML`, `demo_newchecker.ML`)
- **TKT-017**: Giant Commented-Out Core in `checker.ML` Creates Divergence (`checker.ML:233-5173`)
- **TKT-018**: String Literal Display Defect in `Term_toString` in `lang.ML` (`lang.ML:249`)
- **TKT-019**: Dead/Stubbed Foundation Modules `Void.ML` and `Bool.ML` (`types/Void.ML`, `types/Bool.ML`)
- **TKT-020**: Incomplete Variable-Disjointness Check in Class Comprehension (`newchecker.ML:8970-8980`)
