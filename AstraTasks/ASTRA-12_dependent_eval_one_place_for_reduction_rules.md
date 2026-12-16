# ASTRA-12: One place for each reduction rule; clean up names and new documents

Status: done (2026-12-03, 9f30261, 1d57d5c, 496fe26; preservation replaces document removal)
Reviewer: operator's local agent, 2026-12-03

## Evidence

1. `program/mktd3/kernel/dependent_eval.ML` has three evaluators (`step` near line 240, the head reducer `h`
   near line 355, the normaliser `n` near line 410). Each new recursor was copied into all three:
   `ListRec`, `SumRec`, `TreeRec`, `Transport` (and `NatRec` before). A change to one reduction
   rule now needs three edits, which breaks AGENTS.md principle 7 ("one change in one file")
   and invites the three copies to drift apart. The typing rules for `ListRec`, `SumRec`,
   `TreeRec` in `dependent_typechecker.ML` also repeat the same motive check three times.
2. Name clash: MKTD2 `DependentSyntax.TSum` is a data sum type in `Type`, while
   `NBGCompiler.TSum` (used in `nbg_kernel_bridge.ML`, `nbg_regularity.ML`,
   `nbg_dedukti_exporter.ML`) is a disjunction of formulas. Same name, different entities
   (principle 3: distinguish what differs).
3. New files without the required `.dev.md`: `program/mktd3/odl/dependent_computation.ML`,
   `program/mktd3/odl/odl_module.ML`.
4. Four new documents outside the single-source table of AGENTS.md section 1:
   `docs/bootstrap/BOOTSTRAP.md`, `docs/bootstrap/BOOTSTRAP_CORRECTNESS.md`, `docs/bootstrap/COMPUTATION_CONTRACT.md`,
   `docs/bootstrap/SELF_HOSTING_PLAN.md`. FACTBOOK.md section 11 (added in 211b7da) is written as a
   change log ("MKTD2 now defines ...") and uses internal labels a reader cannot resolve
   ("Record 232", "slice ac").

## Task

1. Factor the iota rules into one function `iotaStep : Term -> Term option` (one case per
   recursor/eliminator) used by all three evaluators; factor the recursor motive check into one
   helper in the type checker. No behaviour change: `bash tools/verify_kernels.sh` must give the
   same PASS lines before and after.
2. Rename the MKTD2 sum constructor (e.g. `TCoprod`, `CoprodRec`) or the NBG one, in one commit.
3. Write the two `.dev.md` files (invariants, `[WHY]` for each design choice).
4. Fold the four documents into existing homes (model article for mathematics, `PROJECT.dev.md`
   for commands, `.dev.md` for invariants) or, if the operator keeps the bootstrap, into one
   file; list removed documents in `docs/REMOVED_DOCUMENTS.md`. Rewrite FACTBOOK section 11 in
   the present tense, as definitions, without internal record/slice numbers.

## Done when

The reduction rule of each recursor or eliminator is written once in `dependent_eval.ML`, the gate passes unchanged, no two kernel datatypes share a constructor name for
different entities, and the docs table in AGENTS.md section 1 covers every document under `docs/`.

## Completion evidence (2026-12-03)

- `9f30261`: `iotaStep` owns projection, Nat/List/Sum/Tree and
  reflexivity-transport contraction. Callers retain traversal order and fuel
  accounting. `checkRecursorMotive` shares list/sum/tree motive validation.
- `1d57d5c`: user-selected NBG `TSum` to `TOr` migration;
  all active SML/Python callers and source documentation updated. MKTD2's
  data sum and textual .nbg syntax retain their names and meanings.
- `496fe26`: both requested sidecars exist; FACTBOOK uses
  current definitions rather than internal record/slice labels; documentation
  ownership is explicit. Meaningful documents are retained per user instruction.
- Baseline and post-change `bash tools/verify_kernels.sh` each passed the same
  51 checks. Seven NBG compiler tests passed. A temporary differential harness
  compared old and new eager evaluation and full normalization over constructor,
  neutral, binder and environment cases across 123 fuel budgets: 35,424 outcomes
  matched, including exhaustion.
- Both model articles build. No generated report or published PDF was changed.

The gate ran before committing the exact source changes. Its development stamp
is not a publication certificate for later commits; publication requires a new
clean revision-bound gate/export through the configured workflow.
