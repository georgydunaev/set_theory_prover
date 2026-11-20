# Local Development Context for `program/types/typetheory.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md` and `PROJECT.dev.md` first.

## Epistemic & Type-Level Rationale
- **`[WHY:OFF_BY_ONE_EXPRESSION_STORAGE]`**:
  - Semantic classes and sets are too large to be stored as SML values (`type Class = Nonstored.t`). SML stores only syntactic expressions of classes (`Class_Expre`), formulas (`Fm_Expre`), and theories (`Theory_Expre`) (`[SEE: CAKEML_POLYML_GUIDE.md]`).
- **`[WHY:DECIDABLE_SIDE_CONDITIONS_ARE_EXECUTABLE_FUNCTIONS]`**:
  - Side conditions (`Truth.Expression.isFree`, `Truth.Expression.isFreeFor`, `SideCondNFV`, `TpIFV`, `TpCtxIFV`) are executable boolean functions in SML'97 compatible with both Poly/ML and CakeML.
