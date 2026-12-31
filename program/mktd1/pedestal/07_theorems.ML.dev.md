# 07_theorems.ML: the abstract type of theorems

- **`[WHY:NO_PARTIAL_STUBS]`**:
  - Every `YThm` entry in `MKTD1A-system` must be verified by `Thm.checkPipeline` and `Thm.slow_check`. Avoid partial stubs or unverified shortcuts.

## LCF seal and axiom base (#8080)
- `mktd1/pedestal/07_theorems.ML`: `structure ThmWithPrf :> THM_PEDESTAL`. `Thm` is abstract; a tuple
  `(stmt, prf)` no longer type-checks as `Thm`. New rules must be added to `signature THM_PEDESTAL`
  (defined just above the structure), never by making `Thm` transparent again. A new axiom is no new rule: it is a row of
  `axiom_table.ML` with a row in `tests/sml_slices/slice_at_axiom_table.ML`.
