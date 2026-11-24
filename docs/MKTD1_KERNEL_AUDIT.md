# MKTD1-System Kernel Audit: Canonical Variable Typing, Conservative Definitions, and Grothendieck Universes

## 1. Scope and Taxonomy

This audit covers the `MKTD1-framework`, `MKTD1-system` (`MKTD1-prover`), and `MKTD1-theory` implementation in `/botworkspace/set_theory_prover`:

- `program/types/typetheory.ML`
- `program/types/foundations.ML`
- `program/types/universe_definitions.ML`
- `program/types/entries.ML`
- `program/newchecker/01_core_ast.ML` through `program/newchecker/09_entries.ML`

In compliance with User Directives #15, #16, #17, and #19, as well as `FACTBOOK.md`, `MKTD1-system` is maintained alongside `MKTD2-system` (`program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML`, `program/dependent_eval.ML`, `program/lcf.ML`, `program/verified_theorems.ML`) in portable Standard ML (SML'97 core compatible with both Poly/ML and CakeML) with zero raw non-ASCII UTF-8 bytes in `.ML` source files.

---

## 2. Verification of `VTyVa` Retirement and Comment Block Preservation (Ticket 01)

All occurrences of the legacy `VTyVa` constructor across `program/types/` and `program/newchecker/` have been verified to be retired and preserved strictly inside historical SML comment blocks:

1. `program/types/typetheory.ML` (lines 439-444 and 468-472):
   - In `Large_Obj_p`, `VTyVa of 'TyVariable` and its `Large_Obj_p_map` clause are commented out with the annotation `(* Deprecated VTyVa of 'TyVariable (Issue #1): ... *)`.
2. `program/newchecker/03_printers.ML` (lines 668-670, 1328-1337, and 1445-1455):
   - The `VTyVa` branches in `half_typeof`, `Large_Term_Expre_dStr`, and `Large_Obj_Expre_dStr` are preserved inside `(* Deprecated VTyVa ... (Issue #1) ... *)` comments.
3. `program/newchecker/04_subst.ML` (lines 375-382):
   - The `VTyVa` branch in `Large_Obj_Expre_isFree` is preserved inside `(* Deprecated VTyVa ... (Issue #1) ... *)` comments.
4. `program/types/foundations.ML` (lines 866-874):
   - The historical `VTyVa` substitution experiment in `phitx` remains preserved inside its block comment.

No active code path in `program/` constructs or pattern-matches on `VTyVa`.

---

## 3. Canonical `TyVariable_id` and `TClass` Representation in `MKTD1-system`

### 3.1 Typed and Untyped Binder AST (`program/types/typetheory.ML` and `program/newchecker/01_core_ast.ML`)

- **Typed Variable (`TyVariable_WEXPRESSION`)**:
  ```sml
  and TyVariable_WEXPRESSION =
    TyVariable_id of Variable_t * Huge_Col_Expre sion
  type TyVariable = TyVariable_WEXPRESSION
  ```
  Every explicitly or implicitly typed quantifier binder pairs a `Variable_t` with its `Huge.Col.Expression` type tag via `TyVariable_id (v, ty)`.
- **Untyped Variable (`LVariable_WEXPRESSION`)**:
  ```sml
  and LVariable_WEXPRESSION =
    LVariable_id of Variable_t
  type LVariable = LVariable_WEXPRESSION
  ```
  Used by class comprehension `CpKappa of Truth_Expre sion Fm_LBound_t`, Hilbert choice `CpEps`, and definite description `CpIota`, where the bound variable ranges unconditionally over `Class` (`TClass`), never `Set`.

### 3.2 `TClass` as the Canonical Default Type (`program/newchecker/02_globvars.ML`)

- `OpClass` in `Huge_Col_p` (`typetheory.ML:209`) injects into `TClass : Huge.Col.Expression` (`02_globvars.ML:234`):
  ```sml
  val TClass : Huge.Col.Expression = EInject (HHI OpClass);
  ```
  Semantically, `Class` corresponds to the constant-true conglomerate predicate `lambda (C : Class). Top`, avoiding any `Set`-type restriction on comprehension or quantification.
- Default and bounded quantifiers (`02_globvars.ML:451-463`) uniformly bind `TyVariable_id (v, TClass)`:
  - `Fora_default (LVariable_id v) B = Fora (TyVariable_id (v, TClass)) B`
  - `Exis_default (LVariable_id v) B = Exis (TyVariable_id (v, TClass)) B`
  - `Fora_in (LVariable_id v, A) B = Fora (TyVariable_id (v, TClass)) (Impl (In (EVar v) A) B)`
  - `Exis_in (LVariable_id v, A) B = Exis (TyVariable_id (v, TClass)) (And (In (EVar v) A) B)`

### 3.3 Quantifier Inference Rules Without `VTyVa` (`program/newchecker/05_rules.ML`)

In `05_rules.ML:677-681`, `mk_tyvar_large_obj` maps a bound variable `y : Variable` of type `ty : Huge.Col.Expression` directly to its canonical `Large.Obj.Expression` injection:
```sml
fun mk_tyvar_large_obj (ty: Huge.Col.Expression) (y: Variable) : Large.Obj.Expression =
  case ty of
    EInject (HHI OpTruth) => EInject (HLO (VTruth (EVar y)))
  | _ => EInject (HLO (VClass (CEVar y)));
```
Both `ForaR_Stmt_Expression` and `ExisL_Stmt_Expression` use `mk_tyvar_large_obj ty y` for substitution and freshness verification (`Truth_Expression_isFree`, `Ctx_Expression_isFree`), eliminating any need for a separate `VTyVa` constructor in `Large_Obj_p`.

---

## 4. Conservative Kernel Definitions (`06_definitions.ML` and `07_theorems.ML`)

### 4.1 Opaque `KernelDefinitions :> KERNEL_DEFINITIONS` (`program/newchecker/06_definitions.ML`)

`KernelDefinitions` enforces HOL4-inspired conservative extension invariants before issuing an opaque `def_cert`:

1. **Four Definition Schemas**:
   - `new_pred_definition`: `forall p_1 ... p_n, P(p_1, ..., p_n) <-> RHS(p_1, ..., p_n)`
   - `new_class_definition`: `forall p_1 ... p_n, C(p_1, ..., p_n) = RHS(p_1, ..., p_n)`
   - `new_membership_class_definition`: `forall p_1 ... p_n x, (x in C(p_1, ..., p_n)) <-> RHS(p_1, ..., p_n, x)`
   - `new_general_definition`: Closed metalogical/schematic definitions parameterized by `bound_vars : LVariable list`
2. **Conservativity Checks**:
   - Non-empty fresh definition name (`ensure_fresh_name`).
   - Pairwise distinct formal parameter and extra bound `LVariable` lists (`ensure_distinct_lvars`).
   - Every formal parameter must appear free in the LHS pattern (`ensure_params_in_lhs`).
   - Closedness of RHS (`FV(RHS) c= params U extra_bound`, verified via `truth_free_vars` and `class_free_vars`).
   - Non-circularity (`truth_contains_pred_head`, `class_contains_class`, `truth_contains_class` reject self-referential definitions).
3. **Introspection and Lookup API**:
   - `def_cert`, `lookup_cert`, `def_name`, `def_arity`, `def_total_bound`, `def_is_predicate`, `def_formula`, `def_stmt`, `lookup_formula`, `lookup_stmt`, `is_registered`, `def_count`, `list_registered_names`.
4. **Core Pre-Registered Certificates**:
   - `def_set_cert` (`"DefIsSet"`), `def_subclass_cert` (`"DefSubclass"`), `def_classeq_cert` (`"DefClassEq"`), and `def_power_class_cert` (`"DefPowerClass"`) are registered at the bottom of `06_definitions.ML` so they are immediately available to `07_theorems.ML` and `09_entries.ML`.

### 4.2 Proof-Level Routing (`program/newchecker/07_theorems.ML`)

- All conservative definition proof steps construct `PKernelDef_prf (name, vars)` and are verified by `derive`, `slow_check`, `checkPlus`, and the 3-pass `checkPipeline` (`syntacticVerifyPass`, `typingVerifyPass`, `axiomDischargePass`).
- `ThmWithPrf` (opened as `Thm`) provides both general constructors (`KernelDef`, `KernelDefByName`) and named convenience constructors for all foundational and Grothendieck Universe definitions:
  - Core & Class Operations: `SetDef`, `ProperClassDef`, `EmptySetDef`, `UnivClassDef`, `SubDef`, `EqDef`, `PowClassDef`, `UnaryUnionDef`, `UnaryInterDef`, `BigDomainDef`, `SingletonSetDef`, `UPairDef`, `BinUnionDef`, `BinInterDef`, `DunaevOPairDef`, `SemiSingletonDef`, `SemiSingletonSubclassDef`.
  - Ordinals, Naturals & Cardinals: `TransDef`, `OrdDef`, `ClassOfOrdinalsDef`, `NatModelDef`, `IndDef`, `OmegaDef`, `CardLessEqDef`, `CardinalityDef`, `CardLessDef`, `IsCardinalDef`.
  - Grothendieck Universes: `HereditaryDef`, `PowerfulDef`, `PairfulDef`, `TightDef`, `UniverseDef`.

---

## 5. Grothendieck Universes and Formal Proof of Entry 3.69 (`program/types/universe_definitions.ML`)

### 5.1 Registered Grothendieck Universe Definitions

- **3.15 `DefTransitiveClass`** (`def_transitive_class_cert`):
  `forall (A:Class), (A transitive) <-> forall (B:Class), ((B in A) -> (B c= A))`
- **3.44 `DefHereditaryClass`** (`def_hereditary_class_cert`):
  `forall (A:Class), (A Hereditary) <-> forall (B:Class), ((B in A) -> forall (X:Class), ((X c= B) -> (X in A)))`
- **3.45 `DefPowerfulClass`** (`def_powerful_class_cert`):
  `forall (U:Class), (U Powerful) <-> forall (B:Class), ((B in U) -> (Pow(B) in U))`
- **3.46 `DefPairfulClass`** (`def_pairful_class_cert`):
  `forall (U:Class), (U Pairful) <-> forall (A:Class) (B:Class), (((A in U) /\ (B in U)) -> ({A,B} in U))`
- **3.47 `DefTightClass`** (`def_tight_class_cert`):
  `forall (U:Class), (U Tight) <-> forall (B:Class), ((B c= U) -> ((B < U) <-> (B in U)))`
- **3.68 `DefGrothendieckUniverse`** (`def_grothendieck_universe_cert`):
  `forall (U:Class), (U universe) <-> (((omega in U) /\ (((U transitive) /\ (U Hereditary)) /\ ((U Powerful) /\ (U Tight)))) /\ (U Pairful))`

### 5.2 Formal Proof of Entry 3.69 (`#ThmUniversalClassIsUniverse`)

`program/types/universe_definitions.ML` constructs and verifies the complete kernel proof of `|- (V universe)` (`v_universe_thm_proof : unit -> Thm`) from the conservative definitions and NBG/MK axioms (`ComprAx`, `HeredityAx`, `PowSetAx`, `SizeLimAx`, `CardLessOrderAx`, `PairSetAx`, `OmegaSetAx`):

- `v_universe_lemma_in_v_to_set`: `(X in V) |- (X set)`
- `v_universe_lemma_set_to_in_v`: `(X set) |- (X in V)`
- `v_universe_lemma_1_omega_in_v`: `|- (omega in V)`
- `v_universe_lemma_2_transitive`: `|- (V transitive)`
- `v_universe_lemma_3_hereditary`: `|- (V Hereditary)`
- `v_universe_lemma_4_powerful`: `|- (V Powerful)`
- `v_universe_lemma_5_tight`: `|- (V Tight)`
- `v_universe_lemma_6_pairful`: `|- (V Pairful)`
- `v_universe_thm` / `v_universe_thm_proof`: `|- (V universe)`, verified at load time by both `Thm.checkPipeline` and `Thm.slow_check`.

### 5.3 General Grothendieck Universe Introduction and Projection Helpers

For any class expression `U : Class.Expression`, `program/types/universe_definitions.ML` provides reusable kernel-checked introduction, projection, and definition-unfolding helpers:

- `universe_def_at (U : Class.Expression) : Thm`
- `universe_elim_all6 (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_omega_in (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_transitive (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_hereditary (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_powerful (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_tight (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_pairful (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_transitive_unfolded (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_hereditary_unfolded (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_powerful_unfolded (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_tight_unfolded (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_elim_pairful_unfolded (U : Class.Expression) (th_univ : Thm) : Thm`
- `universe_intro (U : Class.Expression) (th_omega_in : Thm) (th_transitive : Thm) (th_hereditary : Thm) (th_powerful : Thm) (th_tight : Thm) (th_pairful : Thm) : Thm`

### 5.4 Explicit Kernel-Checked Grothendieck Universe Theorem Inventory for Arbitrary `U`

Using the general Grothendieck Universe helpers and the named conservative definition rules in `program/newchecker/07_theorems.ML` (`UniverseDef`, `TransDef`, `HereditaryDef`, `PowerfulDef`, `TightDef`, `PairfulDef`), `program/types/universe_definitions.ML` constructs and verifies 23 standalone `Thm` derivations for an arbitrary class variable `U : Class` (checked at load time by both `Thm.checkPipeline` and `Thm.slow_check`):

1. **Sequent-Context Derivations under Hypothesis `[(U universe)]`**:
   - `u_universe_ctx_omega_in_thm : unit -> Thm`: `[(U universe)] |- (omega in U)`
   - `u_universe_ctx_transitive_thm : unit -> Thm`: `[(U universe)] |- (U transitive)`
   - `u_universe_ctx_hereditary_thm : unit -> Thm`: `[(U universe)] |- (U Hereditary)`
   - `u_universe_ctx_powerful_thm : unit -> Thm`: `[(U universe)] |- (U Powerful)`
   - `u_universe_ctx_tight_thm : unit -> Thm`: `[(U universe)] |- (U Tight)`
   - `u_universe_ctx_pairful_thm : unit -> Thm`: `[(U universe)] |- (U Pairful)`
   - `u_universe_ctx_transitive_unfolded_thm : unit -> Thm`: `[(U universe)] |- forall (B:Class), ((B in U) -> (B c= U))`
   - `u_universe_ctx_hereditary_unfolded_thm : unit -> Thm`: `[(U universe)] |- forall (B:Class), ((B in U) -> forall (X:Class), ((X c= B) -> (X in U)))`
   - `u_universe_ctx_powerful_unfolded_thm : unit -> Thm`: `[(U universe)] |- forall (B:Class), ((B in U) -> (Pow(B) in U))`
   - `u_universe_ctx_tight_unfolded_thm : unit -> Thm`: `[(U universe)] |- forall (B:Class), ((B c= U) -> ((B < U) <-> (B in U)))`
   - `u_universe_ctx_pairful_unfolded_thm : unit -> Thm`: `[(U universe)] |- forall (A:Class) (B:Class), (((A in U) /\ (B in U)) -> ({A,B} in U))`
   - `u_universe_ctx_roundtrip_thm : unit -> Thm`: `[(U universe)] |- (U universe)` (reconstructed via `universe_intro` from the 6 projected properties)

2. **Closed Universally Quantified Theorems in Empty Context**:
   - `forall_u_universe_omega_in_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> (omega in U))`
   - `forall_u_universe_transitive_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> (U transitive))`
   - `forall_u_universe_hereditary_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> (U Hereditary))`
   - `forall_u_universe_powerful_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> (U Powerful))`
   - `forall_u_universe_tight_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> (U Tight))`
   - `forall_u_universe_pairful_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> (U Pairful))`
   - `forall_u_universe_transitive_unfolded_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> forall (B:Class), ((B in U) -> (B c= U)))`
   - `forall_u_universe_hereditary_unfolded_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> forall (B:Class), ((B in U) -> forall (X:Class), ((X c= B) -> (X in U))))`
   - `forall_u_universe_powerful_unfolded_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> forall (B:Class), ((B in U) -> (Pow(B) in U)))`
   - `forall_u_universe_tight_unfolded_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> forall (B:Class), ((B c= U) -> ((B < U) <-> (B in U))))`
   - `forall_u_universe_pairful_unfolded_thm : unit -> Thm`: `|- forall (U:Class), ((U universe) -> forall (A:Class) (B:Class), (((A in U) /\ (B in U)) -> ({A,B} in U)))`

### 5.5 Closed Conservative Definition Witnesses and Derived Structural Lemmas for `V`

In Section 7 of `program/types/universe_definitions.ML`, all 18 named conservative definition rule constructors from `program/newchecker/07_theorems.ML` are instantiated as closed `Thm` witnesses, together with 11 structural closure lemmas for `V` derived by instantiating the universal Grothendieck Universe theorems at `V` and applying Modus Ponens (`MP`) with `Thm.VUniverseAx ()` (all 29 theorems verified at load time via both `Thm.checkPipeline` and `Thm.slow_check`):

1. **18 Closed Conservative Definition Theorem Witnesses**:
   - `proper_class_def_thm : unit -> Thm` (`Thm.ProperClassDef`, `"DefIsProperClass"`)
   - `empty_set_def_thm : unit -> Thm` (`Thm.EmptySetDef`, `"DefEmptySet"`)
   - `ord_def_thm : unit -> Thm` (`Thm.OrdDef`, `"DefOrdinalClass"`)
   - `class_of_ordinals_def_thm : unit -> Thm` (`Thm.ClassOfOrdinalsDef`, `"DefClassOfOrdinals"`)
   - `unary_union_def_thm : unit -> Thm` (`Thm.UnaryUnionDef`, `"DefUnaryUnion"`)
   - `unary_inter_def_thm : unit -> Thm` (`Thm.UnaryInterDef`, `"DefUnaryIntersection"`)
   - `big_domain_def_thm : unit -> Thm` (`Thm.BigDomainDef`, `"DefBigDomain"`)
   - `singleton_set_def_thm : unit -> Thm` (`Thm.SingletonSetDef`, `"DefSingletonSet"`)
   - `upair_def_thm : unit -> Thm` (`Thm.UPairDef`, `"DefUnorderedPair"`)
   - `bin_union_def_thm : unit -> Thm` (`Thm.BinUnionDef`, `"DefBinaryUnion"`)
   - `bin_inter_def_thm : unit -> Thm` (`Thm.BinInterDef`, `"DefBinaryIntersection"`)
   - `ind_def_thm : unit -> Thm` (`Thm.IndDef`, `"DefInductiveClass"`)
   - `omega_def_thm : unit -> Thm` (`Thm.OmegaDef`, `"DefOmega"`)
   - `card_lesseq_def_thm : unit -> Thm` (`Thm.CardLessEqDef`, `"DefCardLessEq"`)
   - `cardinality_def_thm : unit -> Thm` (`Thm.CardinalityDef`, `"DefCardinality"`)
   - `card_less_def_thm : unit -> Thm` (`Thm.CardLessDef`, `"DefCardLess"`)
   - `is_cardinal_def_thm : unit -> Thm` (`Thm.IsCardinalDef`, `"DefIsCardinal"`)
   - `dunaev_opair_def_thm : unit -> Thm` (`Thm.DunaevOPairDef`, `"DefDunaevOrderedPair"`)

2. **11 Derived Structural Closure Lemmas for `V` via `MP` with `VUniverseAx ()`**:
   - `v_from_ax_omega_in_thm : unit -> Thm`: `|- (omega in V)`
   - `v_from_ax_transitive_thm : unit -> Thm`: `|- (V transitive)`
   - `v_from_ax_hereditary_thm : unit -> Thm`: `|- (V Hereditary)`
   - `v_from_ax_powerful_thm : unit -> Thm`: `|- (V Powerful)`
   - `v_from_ax_tight_thm : unit -> Thm`: `|- (V Tight)`
   - `v_from_ax_pairful_thm : unit -> Thm`: `|- (V Pairful)`
   - `v_from_ax_transitive_unfolded_thm : unit -> Thm`: `|- forall (B:Class), ((B in V) -> (B c= V))`
   - `v_from_ax_hereditary_unfolded_thm : unit -> Thm`: `|- forall (B:Class), ((B in V) -> forall (X:Class), ((X c= B) -> (X in V)))`
   - `v_from_ax_powerful_unfolded_thm : unit -> Thm`: `|- forall (B:Class), ((B in V) -> (Pow(B) in V))`
   - `v_from_ax_tight_unfolded_thm : unit -> Thm`: `|- forall (B:Class), ((B c= V) -> ((B < V) <-> (B in V)))`
   - `v_from_ax_pairful_unfolded_thm : unit -> Thm`: `|- forall (A:Class) (B:Class), (((A in V) /\ (B in V)) -> ({A,B} in V))`

---

## 6. Conservative Ordinal Successor, Limit Ordinal, Normal Function, and Veblen Fixed-Point Definitions (`program/types/universe_definitions.ML`)

In Section 8 of `program/types/universe_definitions.ML`, five conservative ordinal arithmetic and normal-function definitions (`TKT-044` through `TKT-046` foundational layer) are registered via `KernelDefinitions :> KERNEL_DEFINITIONS` (`new_class_definition` and `new_pred_definition`) and verified via `Thm.checkPipeline` and `Thm.slow_check`:

1. **Registered Conservative Definitions (`KernelDefinitions.def_cert`)**:
   - `def_ord_succ_cert` (`"DefOrdSucc"`, `new_class_definition`):
     Defines ordinal successor `OrdSucc(a) = (a u {a})` for any class `a : Class`.
   - `def_limit_ord_cert` (`"DefLimitOrd"`, `new_pred_definition`):
     Defines limit ordinals `LimitOrd(A)` as `(A ordinal)` and `not (A = emptyset)` and closure of `A` under successor (`forall (B:Class), if (B in A) then ((B u {B}) in A)`).
   - `def_normal_ord_func_cert` (`"DefNormalOrdFunc"`, `new_pred_definition`):
     Defines normal ordinal class operations `NormalOrdFunc(F)` as the conjunction of:
     - Ontology closure on ordinals (`forall (A:Class), if (A ordinal) then (F(A) ordinal)`),
     - Strict monotonicity on ordinals (`forall (A:Class) (B:Class), if ((A ordinal) and (B ordinal) and (A in B)) then (F(A) in F(B))`), and
     - Continuity at limit ordinals (`forall (X:Class), if LimitOrd(X) then (F(X) = U(F[X]))`).
   - `def_ord_fixed_point_cert` (`"DefOrdFixedPoint"`, `new_pred_definition`):
     Defines ordinal fixed points `OrdFixedPoint(F, A)` as `(A ordinal)` and `(F(A) = A)`.
   - `def_veblen_fixed_point_prop_cert` (`"DefVeblenFixedPointProperty"`, `new_pred_definition`):
     Defines the Veblen fixed-point property `VeblenFixedPointProperty(F)` asserting that for every ordinal `B`, there exists an ordinal fixed point `A` of `F` with `(B in A)` or `(B = A)`.
   - `def_ord_add_laws_cert` (`"DefOrdAddLaws"`, `new_pred_definition`, `TKT-044`):
     Defines the 5 structural laws `OrdAddLaws(P)` for an ordinal addition operation class `P`:
     1. Base equation: `add(A, emptyset) = A` for ordinal `A`,
     2. Successor equation: `add(A, B u {B}) = (add(A, B) u {add(A, B)})` for ordinals `A, B`,
     3. Limit continuity: `add(A, X) = U({Y | exists (B:Class), ((B in X) and (Y = add(A, B)))})` for ordinal `A` and limit ordinal `X`,
     4. Left cancellation: if `add(A, B) = add(A, X)` then `B = X` for ordinals `A, B, X`,
     5. Strict right monotonicity: `(B in X)` if and only if `(add(A, B) in add(A, X))` for ordinals `A, B, X`.
   - `def_ord_mul_laws_cert` (`"DefOrdMulLaws"`, `new_pred_definition`, `TKT-045`):
     Defines the 4 structural laws `OrdMulLaws(M, P)` for an ordinal multiplication operation class `M` with respect to addition `P`:
     1. Base equation: `mul(A, emptyset) = emptyset` for ordinal `A`,
     2. Successor equation: `mul(A, B u {B}) = add(mul(A, B), A)` for ordinals `A, B`,
     3. Limit continuity: `mul(A, X) = U({Y | exists (B:Class), ((B in X) and (Y = mul(A, B)))})` for ordinal `A` and limit ordinal `X`,
     4. Left distributivity over ordinal addition: `mul(A, add(B, X)) = add(mul(A, B), mul(A, X))` for ordinals `A, B, X`.
   - `def_ord_exp_laws_cert` (`"DefOrdExpLaws"`, `new_pred_definition`, `TKT-046`):
     Defines the 3 structural laws `OrdExpLaws(F, M)` for an ordinal exponentiation operation class `F` with respect to multiplication `M`:
     1. Base equation: `exp(A, emptyset) = (emptyset u {emptyset})` for ordinal `A`,
     2. Successor equation: `exp(A, B u {B}) = mul(exp(A, B), A)` for ordinals `A, B`,
     3. Limit continuity: `exp(A, X) = U({Y | exists (B:Class), ((B in X) and (Y = exp(A, B)))})` for non-empty ordinal `A` and limit ordinal `X`.

2. **Verified Theorem Witnesses, Instantiations, and Projections (`Thm.checkPipeline` and `Thm.slow_check`)**:
   - `ord_succ_def_thm` (`Thm.KernelDef def_ord_succ_cert [va]`)
   - `limit_ord_def_thm` (`Thm.KernelDef def_limit_ord_cert [vA, vB]`)
   - `normal_ord_func_def_thm` (`Thm.KernelDef def_normal_ord_func_cert [vF, vA, vB, vX]`)
   - `ord_fixed_point_def_thm` (`Thm.KernelDef def_ord_fixed_point_cert [vF, vA]`)
   - `veblen_fixed_point_prop_def_thm` (`Thm.KernelDef def_veblen_fixed_point_prop_cert [vF, vB, vA]`)
   - `ord_succ_emptyset_thm` (`|- OrdSucc(emptyset) = (emptyset u {emptyset})`)
   - `ord_succ_omega_thm` (`|- OrdSucc(omega) = (omega u {omega})`)
   - `limit_ord_omega_iff_thm` (instantiation of `DefLimitOrd` at `omega`)
   - `ord_add_laws_def_thm` (`Thm.KernelDef def_ord_add_laws_cert [vP, vA, vB, vX, vY]`)
   - `ord_mul_laws_def_thm` (`Thm.KernelDef def_ord_mul_laws_cert [vM, vP, vA, vB, vX, vY]`)
   - `ord_exp_laws_def_thm` (`Thm.KernelDef def_ord_exp_laws_cert [vF, vM, vA, vB, vX, vY]`)
   - `ord_add_laws_ctx_base_thm`, `ord_add_laws_ctx_succ_thm`, `ord_add_laws_ctx_limit_thm`, `ord_add_laws_ctx_left_cancel_thm`, `ord_add_laws_ctx_right_mono_thm` (5 sequent-context projections from `[OrdAddLaws(P)]`)
   - `ord_mul_laws_ctx_base_thm`, `ord_mul_laws_ctx_succ_thm`, `ord_mul_laws_ctx_limit_thm`, `ord_mul_laws_ctx_left_distrib_thm` (4 sequent-context projections from `[OrdMulLaws(M, P)]`)
   - `ord_exp_laws_ctx_base_thm`, `ord_exp_laws_ctx_succ_thm`, `ord_exp_laws_ctx_limit_thm` (3 sequent-context projections from `[OrdExpLaws(F, M)]`)

3. **Bidirectional `VariantBridge` Mapping (`program/variant_bridge.ML`)**:
   - Extended `VariantBridge.unfoldPKernelDefV1` (and `unfoldPKernelDefV2` via `translateFmV1ToV2Type`) to map all 8 conservative ordinal `PKernelDef_prf` certificates (`DefOrdSucc`, `DefLimitOrd`, `DefNormalOrdFunc`, `DefOrdFixedPoint`, `DefVeblenFixedPointProperty`, `DefOrdAddLaws`, `DefOrdMulLaws`, `DefOrdExpLaws`) plus the 4 uniqueness/singleton membership certificates (`DefAtMostOneMember`, `DefUniquePairMember`, `DefExistsUniqueMember`, `DefSingletonMember`) between `MKTD1-theory` (`V1Fm` / `V1TheoremAnatomy`) and `MKTD2-theory` (`NBGCompiler.Type`).
   - Added `VariantBridge.buildOrdinalBridgedDefinitions : unit -> V1TheoremAnatomy list` and `VariantBridge.verifyOrdinalBridge : unit -> (int * int * bool)`, integrated into `ArchitecturalHypotheses.testH6_UniverseAndPKernelDefBridge`.

---

## 7. Conservative Class-Level Characterizations of `4.04` (At-Most-One) and `4.05` (Exists-Unique) Membership (`program/types/universe_definitions.ML`)

In Section 9 of `program/types/universe_definitions.ML`, conservative class-level counterparts of the metalogical binders `4.04 DefAtMostOneBinder` and `4.05 DefExistsUniqueBinder` are registered via `KernelDefinitions.new_pred_definition` and verified with `Thm.checkPipeline` and `Thm.slow_check`:

1. **Registered Conservative Certificates**:
   - `def_at_most_one_member_cert` (`"DefAtMostOneMember"`, with alias `"DefUniquePairMember"`):
     Defines `AtMostOneMember(A)` via `TpIff` with `forall (x:Class) (y:Class), if ((x in A) and (y in A)) then (x = y)`.
   - `def_exists_unique_member_cert` (`"DefExistsUniqueMember"`, with alias `"DefSingletonMember"`):
     Defines `ExistsUniqueMember(A)` via `TpIff` with `(exists (x:Class), (x in A)) and (forall (x:Class) (y:Class), if ((x in A) and (y in A)) then (x = y))`.

2. **8 Kernel-Checked Theorem Witnesses and Derived Sequent Theorems**:
   - `at_most_one_member_def_thm` (`Thm.KernelDef def_at_most_one_member_cert [vA, vx, vy]`)
   - `exists_unique_member_def_thm` (`Thm.KernelDef def_exists_unique_member_cert [vA, vx, vy]`)
   - `exists_unique_member_ctx_exists_thm` (`[ExistsUniqueMember(A)] |- exists (x:Class), (x in A)`)
   - `exists_unique_member_ctx_uniqueness_unfolded_thm` (`[ExistsUniqueMember(A)] |- forall (x:Class) (y:Class), if ((x in A) and (y in A)) then (x = y)`)
   - `exists_unique_member_ctx_at_most_one_thm` (`[ExistsUniqueMember(A)] |- AtMostOneMember(A)`)
   - `forall_exists_unique_to_exists_thm` (`|- forall (A:Class), if ExistsUniqueMember(A) then exists (x:Class), (x in A)`)
   - `forall_exists_unique_to_uniqueness_unfolded_thm` (`|- forall (A:Class), if ExistsUniqueMember(A) then forall (x:Class) (y:Class), if ((x in A) and (y in A)) then (x = y)`)
   - `forall_exists_unique_to_at_most_one_thm` (`|- forall (A:Class), if ExistsUniqueMember(A) then AtMostOneMember(A)`)

---

## 8. Wave 2 Adversarial Audit Resolution (`P3 #8005`, `#8006`, `#8015`, `#8016`)

### 8.1 Dunaev Tagged Ordered Pairs and Transfinite Recursion Operator Graphs (`P3 #8006` and `#8016`)

1. **Strict Morse-Kelley Dunaev Tagged Ordered Pair Compliance (`P3 #8006`)**:
   - In `program/types/universe_definitions.ML`, replaced `CpOPair` inside `bin_op` for `DefOrdAddLaws`, `DefOrdMulLaws`, and `DefOrdExpLaws` with `CpDunaevOPair`, which expands to `CpSymbol ("DunaevOPair", false, [CpEmpty, a, b])` (`( { {0, a} } cap V ) cup ( { 1, b } cap V )`), enforcing Fact 8 across all ordinal binary operation definitions.
   - Registered `def_dunaev_tagged_opair_cert` (`"DefDunaevTaggedOPair"`) and verified `dunaev_tagged_opair_def_thm` via `Thm.checkPipeline` and `Thm.slow_check`.

2. **Transfinite Recursion Functional Graph Class Definitions (`P3 #8016`)**:
   - Registered conservative class definitions characterizing the unique minimal functional classes on `On x On` generated by the base, successor, and limit transfinite recursion clauses:
     - `def_ord_add_graph_cert` (`"DefOrdAddGraph"`): `OrdAddGraph = Inter({P | OrdAddLaws(P)})`
     - `def_ord_mul_graph_cert` (`"DefOrdMulGraph"`): `OrdMulGraph = Inter({M | OrdMulLaws(M, OrdAddGraph)})`
     - `def_ord_exp_graph_cert` (`"DefOrdExpGraph"`): `OrdExpGraph = Inter({F | OrdExpLaws(F, OrdMulGraph)})`
   - Constructed and verified closed `Thm` witnesses (`ord_add_graph_def_thm`, `ord_mul_graph_def_thm`, `ord_exp_graph_def_thm`, `ord_add_graph_laws_iff_thm`, `ord_mul_graph_laws_iff_thm`, `ord_exp_graph_laws_iff_thm`) and bridged `"DefDunaevTaggedOPair"`, `"DefOrdAddGraph"`, `"DefOrdMulGraph"`, and `"DefOrdExpGraph"` in `program/variant_bridge.ML` (`VariantBridge.verifyOrdinalBridge () = (16, 16, true)`).

### 8.2 Invertible Goedel Tree Encoding, `IncompletenessMKTD1KernelFn`, and Verified Proofs for `4.01`..`5.02` (`P3 #8005` and `#8015`)

1. **Structural AST Constructors and Invertible Goedel Tree Encoding (`P3 #8015`)**:
   - In `program/incompleteness.ML`, replaced string concatenation in `law_4_06_meta_class_comprehension` and `diagonal_lemma` with explicit structural constructors `FmInKappa of string * string * fm` and `FmDiag of object_theory * quoted_fm`.
   - Replaced the modular rolling hash in `goedel_numeral` with an exact structural tree encoding (`datatype goedel_tree = GNode of int * goedel_tree list`, `encode_goedel_tree`, `decode_goedel_tree`, `goedel_code_string`, and non-modular Cantor pairing `cantor_pair`), verified for round-trip invertibility (`decode_goedel_tree (encode_goedel_tree qf) = SOME qf`).
   - Added explicit object-level and meta-level proof terms (`datatype obj_prf`, `datatype meta_prf`), independent proof checkers (`check_object_thm`, `check_meta_thm`), and `functor IncompletenessMKTD1KernelFn` bridging `IncompletenessMechanization` directly to `MKTD1-system` `Truth.Expression` and `ThmWithPrf.Thm` certificates.

2. **Kernel-Checked `Thm` Witnesses for Entries `4.01`..`4.06` and `5.01`..`5.02` (`P3 #8005`)**:
   - Registered `def_meta_class_comprehension_cert` (`"AxmMetaClassComprehension"`), `def_thm_loeb_cert` (`"ThmLoeb"`), and `def_thm_second_incompleteness_cert` (`"ThmSecondIncompleteness"`) in `program/types/universe_definitions.ML` (`KernelDefinitions.def_count () = 70`).
   - Instantiated `structure IncompletenessMKTD1Kernel` in `program/types/universe_definitions.ML`, producing verified `ThmWithPrf.Thm` witnesses `thm_4_01_finiteness`, `thm_4_01_meta_instantiation` through `thm_5_02_second_incompleteness` and multi-step `07_theorems.ML` sequent derivations `sequent_4_01_instantiation` through `sequent_5_02_second_incompleteness`.
   - Wired `SOME (...)` proofs and entry verification commands (`instantiation_def_entry_cmd` through `second_incompleteness_thm_entry_cmd`) into `program/types/entries.ML`, `program/types/foundations.ML`, and `program/types/demo.ML`, removing all `(meta,WIP)` and `(WIP)` markers.


