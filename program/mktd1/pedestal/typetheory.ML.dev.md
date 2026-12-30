# Local Development Context for `program/mktd1/pedestal/typetheory.ML`

> **Parent Ruleset**: Read `/botworkspace/AGENTS.md`, `/botworkspace/FACTBOOK.md`, and `PROJECT.dev.md` first.

## Epistemic & Type-Level Rationale
- **`[WHY:OFF_BY_ONE_EXPRESSION_STORAGE]`**:
  - Semantic classes and sets are too large to be stored as SML values (`type Class = Nonstored.t`). SML stores only syntactic expressions of classes (`Class_Expre`), formulas (`Fm_Expre`), and theories (`Theory_Expre`).
- **`[WHY:DECIDABLE_SIDE_CONDITIONS_ARE_EXECUTABLE_FUNCTIONS]`**:
  - Side conditions (`Truth.Expression.isFree`, `Truth.Expression.isFreeFor`, `SideCondNFV`, `TpIFV`, `TpCtxIFV`) are executable boolean functions in SML'97 compatible with both Poly/ML and CakeML.
- **`[WHY:NO_OPEN_REFERENCE_DECIDES]`** (GitHub #334):
  - `isFree`, `simSubst`, `typeof` and the splice tests are used before they are defined. They sit behind `PedestalLoading.later`
    (`X.setIsFree`, `X.setSimSubst`, `setTypeof`, `set_fm_code_splice_ok`, `set_class_code_splice_ok`), and the last line of `07_theorems.ML`
    ends the assignments. As open references, `isFree`, `simSubst` and `typeof` each gave a proof of ⊥ to a program that replaced them.
  - A new function that a rule needs before its definition goes the same way, never into an open `ref`. `tests/test_open_references.py`
    lists every reference that a loaded pedestal leaves open, for all provers, and fails for one without a reason.

## Mandatory Pre-Implementation SML Design Checklist (Anti-Sloppiness Gate)
Before writing or modifying any SML datatype, function signature, or test in `program/`, verify all 5 invariants below:
1. **Polymorphic `'Type` Constructors (Never Hardcode Specific Types into Constructor Names)**:
   - Follow `('Col, 'Huge_Col_EXPRESSION) Constructors`, `'Type signa` and `('VALUE, 'Type) struc` in `typetheory.ML`.
   - Never create separate hardcoded constructors per type (`VarSort_Class | VarSort_Formula`, `Essence_ClassConstant | Essence_LogicalConnective`, `Qual_Fm | Qual_Ctx`). Parameterize constructors by `'Type`.
2. **A Binder of a Variable Is Not an Occurrence (`VarStatus` vs `IsBinder`, Fact 3)**:
   - Keep variable occurrences (`BoundVarOccurrence | FreeVarOccurrence`) strictly separate from a variable binder at a binding site (`VarPos_Binder`). A binder is not an occurrence; it introduces the scope and admits meaning-preserving capture-avoiding $\alpha$-renaming together with its bound occurrences.
3. **Explicit 3-Argument Substitution & Hygiene (`{ with_what, instead_of, where_in }` / `TpFFI`, Fact 8)**:
   - Every substitution, $\alpha$-renaming, and free-for-instantiation function must explicitly take all 3 arguments: (1) *what* is being substituted (`with_what`), (2) *instead of which variable* (`instead_of`), and (3) *in which expression* (`where_in`). Never write under-specified 2-argument substitution helpers.
4. **Strict Decoupling of `MKTD1A` and `MKTD3` (Fact 14)**:
   - Only `MKTD1A` (`MKTD1A-framework`, `MKTD1A-system` / `MKTD1A-prover`, `MKTD1A-theory`) and `MKTD3` (`MKTD3-framework`, `MKTD3-system` / `MKTD3-prover`, `MKTD3-theory`) exist. Never invent merged tags like `SharedMKTD`.
5. **Exact Structural Equality in Tests (Never Shallow `Option.isSome` Checks)**:
   - In SML unit tests, always assert exact value equality against the expected AST (`result = SOME expected_ast` and `blocked = NONE`), never weak existence checks like `Option.isSome result`.
