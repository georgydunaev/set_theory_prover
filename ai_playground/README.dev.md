# AI Playground: Polymorphic Datatype Ontology & Instance Code Generation (`ai_playground/`)

See `/botworkspace/AGENTS.md`, `/botworkspace/FACTBOOK.md`, and `/botworkspace/set_theory_prover/PROJECT.dev.md`.

## Core Design Principles (`[WHY]`)

1. **Datatypes State What Something Actually Is (Instead of Positional String Tuples)**:
   - Rather than storing symbols or pages as anonymous 4-tuples or 10-tuples of strings (`string * string * ...`), we define algebraic SML datatypes so the structure of each entity is explicit and compiler-checked.
2. **Constructors Are Polymorphic in `'Type` (Never Hardcoding Specific Types)**:
   - Rather than creating separate hardcoded constructors for every type (`VarSort_Class` vs `VarSort_Formula`, `Essence_ClassConstant` vs `Essence_LogicalConnective` vs `Essence_PredicateSymbol`, or `Qual_Fm` vs `Qual_Ctx`), all core constructors (`'Type TypedVariablePosition`, `'Type ScopedTerm`, `'Type SymbolRole`, `'Type SymbolDef`, `'Type TypeIndexedFamily`) are parameterized by `'Type`.
   - When `'Type` is instantiated with the compositional type algebra `TypeExpr` (`TE_Prim`, `TE_Expression`, `TE_Product`, `TE_Arrow`, `TE_DependentPi`, `TE_DependentSigma`, `TE_PolyParam`):
     - `Fm` is not a separate primitive enum: `ty_Fm = TE_Expression (TE_Prim PT_Bool)` (`Bool.Expression`), and `ty_ClassTerm = TE_Expression (TE_Prim PT_Class)` (`Class.Expression`).
     - A variable's sort description (`class variable`, `formula variable`, `class expression variable`, `variable-name variable`, `context variable`) is derived compositionally from its `'Type` via `variable_noun_for_type`.
     - An operator's role (`0-ary Constant`, `Logical Connective`, `Predicate Symbol`, or `Functional Operator`) and its signature string are derived automatically from `{ arg_types : 'Type list, result_type : 'Type }` in `Role_Operator`.
3. **A Binder of a Variable Is Not an Occurrence (`Fact 3`) & Explicit 3-Argument Substitution / $\alpha$-Renaming**:
   - `datatype VariableOccurrence = BoundVarOccurrence | FreeVarOccurrence` represents actual usage occurrences of a variable inside an expression.
   - `datatype VariablePositionKind = VarPos_Binder | VarPos_Occurrence of VariableOccurrence` keeps the binder at a binding site (`VarPos_Binder`) distinct from usage occurrences.
   - Every substitution and $\alpha$-renaming function takes **3 explicit named arguments** (`{ with_what, instead_of, where_in }`), matching `Fm.FFI(with_what, instead_of, where_in)` (`Fact 8`):
     - `is_free_for_in { with_what, instead_of, where_in }`
     - `substitute_free { with_what, instead_of, where_in }`
     - `alpha_rename_bound { with_what, instead_of, where_in }` (implemented by validating freshness and delegating the scope body replacement to `substitute_free`).
4. **Strict Decoupling of `MKTD1` and `MKTD2` (`Fact 14`)**:
   - `datatype MKTDVariant = MKTD1 | MKTD2` has only the two foundational variants—never a synthetic `"SharedMKTD"` constructor—because `MKTD1` (`MKTD1-framework`, `MKTD1-system` / `MKTD1-prover`, `MKTD1-theory`: axiomatic sequent calculus where `∈` returns `Bool`/`Fm`) and `MKTD2` (`MKTD2-framework`, `MKTD2-system` / `MKTD2-prover`, `MKTD2-theory`: constructive dependent type theory where `∈` is a `Type` former `Class * Class -> Type`) are fundamentally different in their nature and keep separate symbol catalogs (`mktd1_symbols` and `mktd2_core_symbols`).
5. **Code & Symbol Generation for Types Actually in Use**:
   - Type-indexed operator families (`IFV`, `FFI`, `FV`, `Enc`, `Dec`) are defined once as `'Type TypeIndexedFamily` and instantiated over `used_hygiene_types = [ty_Fm, ty_Ctx, ty_ClassTerm]` via `instantiate_family_for_used_types` and `generate_sml_code_for_used_types`.

## Verification Command

```bash
poly -q --use /botworkspace/set_theory_prover/ai_playground/test_symbol_ontology.ML </dev/null
```
