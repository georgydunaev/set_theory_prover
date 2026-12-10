# MKTD1-System Metalogical Laws (Section 4) and Incompleteness Statements (Section 5) Specification

## 1. Overview and Architectural Role in `MKTD1-system`

This specification documents the `MKTD1-framework`, `MKTD1-system` (`MKTD1-prover`), and `MKTD1-theory` formalization of:

- **Executable Syntactic Side-Condition Evaluators**: `Fm.IFV`, `Ctx.IFV`, and `Fm.FFI` in `program/newchecker/04_subst.ML`, `program/newchecker/05_rules.ML`, and `program/newchecker/08_tactics.ML`.
- **Section 4 Metalogical Laws (`4.01` `axm_meta_instantiation` through `4.06` `axm_meta_class_comprehension`)**: Registered via `KernelDefinitions.new_general_definition` in `program/types/universe_definitions.ML` (`4.01` `axm_meta_instantiation` through `4.05` `def_exists_unique_binder`) and `program/types/foundations.ML` (`4.06` `axm_meta_class_comprehension`).
- **Section 5 Incompleteness-Related Statements (`5.01` `thm_loeb` and `5.02` `thm_second_incompleteness`)**: Formalized in `program/types/foundations.ML` and `program/types/entries.ML`.

### 1.1 Hierarchy of Theories (`Theory.Expression`)

In `program/types/typetheory.ML` (`Small_Ind_p`) and `program/newchecker/02_globvars.ML`, object and metatheories are represented as first-class `Theory.Expression` terms:

1. **`Wau` (`EVar vW`)**: An arbitrary theory variable of type `TTheory` (`OpTheory`).
2. **`Tau` (`EInject (HI IpTau)`)**: The recursively enumerable (`r.e.`) base theory of classes of `MKTD1-system`.
3. **`Fau` (`EInject (HI IpFau)`)**: The non-r.e. theory of the intended model (a complete extension of `Tau`; its witness constants denote classes of the model), admitting reflection and negation completeness (`3.74` `rul_soundness_of_full_theory` through `3.77` `stm_base_subtheory_of_full`).
4. **`Eau` (`EInject (HI IpEau)`)**: An unspecified elementary metatheory selected from `{I Sigma_1, PA, Tau, NBG, MK}` capable of proving the Hilbert-Bernays-Loeb derivability conditions `D1`, `D2`, and `D3` (specifically `Sigma_1`-completeness `D3`, which requires `Sigma_1`-induction and fails in Robinson's arithmetic `Q`). Since 2026-12-05 no entry uses it: 5.01 `thm_loeb` and 5.02 `thm_second_incompleteness` are stated in `Fau` (#8194, docs/decisions.txt "loeb-in-f").

### 1.2 Statement Reflection (`ApStmt` and `TpHolds`)

- A sequent statement `Stmt.Expression` is constructed by `Stmt_Expression th ctx fm`, which expands to:
  ```sml
  EInject (HA (ApStmt (th, ctx, fm)))
  ```
  where `th : Theory.Expression`, `ctx : Ctx.Expression`, and `fm : Truth.Expression expression`.
- Internalized derivability (provability reflection) is represented by `Holds stmt`, which expands to:
  ```sml
  EInject (HP (TpHolds stmt))
  ```
- Under the "Off-by-One" level invariant (Fact 1 and Fact 2 of `FACTBOOK.md`), `MKTD1-system` stores *expressions* (`Truth.Expression`, `Class.Expression`, `Ctx.Expression`, `Theory.Expression`), using `EInject (HQuote ...)` (`Fm_EQuote`, `Ctx_EQuote`) and `EAnti (...)` (`FAntiquote`) to mediate between metalevels without explicit Goedel numbering.

---

## 2. Executable Syntactic Side-Condition Evaluators (`04_subst.ML`, `05_rules.ML`, `08_tactics.ML`)

### 2.1 AST Constructors in `Truth_p` (`program/types/typetheory.ML`)

The formula functor `Truth_p` provides three decidable syntactic side-condition predicates:

1. **`TpIFV of 'Variable_Expre * 'Large_Term_Expre`** (`Fm.IFV(v, e)`):
   Asserts that variable `v` occurs free in expression `e` (`Large.Term.Expression`).
2. **`TpCtxIFV of 'Variable_Expre * 'Large_Obj_Expre`** (`Ctx.IFV(v, Gamma)`):
   Asserts that variable `v` occurs free in context object `Gamma` (`Large.Obj.Expression`).
3. **`TpFFI of 'Large_Term_Expre * 'Large_Term_Expre * 'Variable_Expre`** (`Fm.FFI(phi, t, x)`):
   Asserts that term `t` is free for substitution for all free occurrences of variable `x` in formula `phi`.

### 2.2 Kernel Free-Variable and Capture-Avoiding Substitution Engine (`program/newchecker/04_subst.ML`)

- `isFree_cons (acc : Variable list) (qvar : TyVariable) (depth : Nat.t)` tracks bound variables and binder depth.
- `Truth_Expression_isFree`, `Class_Expression_isFree`, `Ctx_Expression_isFree`, `Large_Obj_Expre_isFree`, and `Large_Term_Expre_isFree` compute exact free-variable membership across all mutually recursive AST sorts.
- `Truth_Expression_subst (va : Large.Obj.Expression) (depth : Nat.t) (x : Variable) (B : Truth.Expression) : Truth.Expression option` returns `SOME B_subst` if and only if substituting `va` for `x` in `B` is type-correct and capture-free, and returns `NONE` whenever variable capture would occur under a binder (`Fora`, `Exis`, `Uniq`, `ExisUniq`, `CpKappa`, `CpEps`, `CpIota`).

### 2.3 Sequent Rule Side-Condition Enforcement (`program/newchecker/05_rules.ML`)

1. **`ForaL_Stmt_Expression` and `ExisR_Stmt_Expression` (`05_rules.ML:639-669`)**:
   Enforce `Fm.FFI(phi, t, x)` by calling `Truth_Expression_subst va Nat.zero x A` and raising a kernel error if the result is `NONE`.
2. **`ForaR_Stmt_Expression` and `ExisL_Stmt_Expression` (`05_rules.ML:675-775`)**:
   Enforce both formula freshness and context freshness (`not Ctx.IFV(y, Gamma)`) by constructing `va = mk_tyvar_large_obj ty y` and checking:
   - `Truth_Expression_isFree (isFree_cons [] (TyVariable_id (y, ty)) Nat.zero) A` (when `y` is distinct from `x`), and
   - `Ctx_Expression_isFree (isFree_cons [] (TyVariable_id (y, ty)) Nat.zero) l` over the undischarged sequent context `l : Ctx.Expression`.

### 2.4 Executable Side-Condition Decision Procedure (`program/newchecker/08_tactics.ML:1060-1225`)

- `FFI_eval (evt, evX, evx, evphi)` (`08_tactics.ML:1079-1097`) extracts `t`, `x`, and `phi` and checks `Option.isSome (Truth_Expression_subst (EInject (HLO (VClass t))) Nat.zero v phi)`.
- `NFV_eval (evX, evx, evphi)` (`08_tactics.ML:1099-1111`) checks free-variable absence via `Truth_Expression_Expression_isFree`.
- `eval_truth_p_side_condition` (`08_tactics.ML:1131-1195`) directly evaluates boolean combinations (`TpTop`, `TpBot`, `TpNeg`, `TpAnd`, `TpOr`, `TpImpl`, `TpIff`) of `TpFFI`, `TpIFV`, `TpCtxIFV`, and syntactic `TpEq`, while raising `NoncomputableSideCondition` on unbounded object-level quantifiers (`TpFora`, `TpExis`, `TpUniq`, `TpExisUniq`) or object-theoretic membership (`TpIn`).

---

## 3. Section 4 Metalogical Laws (`4.01` `axm_meta_instantiation` through `4.06` `axm_meta_class_comprehension`)

### 3.1 `4.01 axm_meta_instantiation` (`def_meta_instantiation_cert`, `universe_definitions.ML:1447-1485`)

- **Registry Name**: `"axm_meta_instantiation"` (`KernelDefinitions.new_general_definition`)
- **Bound Variables**: `[vA : TType, vG : TCtx_Expression, vphi : TTruth_Expression, vt : EEval(vA).Expression, vv : TVariable]`
- **AST Structure**:
  Quantifies over type `A`, context expression `G`, formula expression `phi`, term expression `t` of type `A`, and variable `v`, asserting:
  ```sml
  Holds (EInject (HA (ApStmt (
    Wau,
    EAnti (EVar gG),
    Fm_EQuote (
      Impl
        (Fora (TyVariable_id (IVariable_t (EVar gv), EAnti (EVar gA))) (EAnti (EVar gphi)))
        (ESubst (
          EAnti (EVar gphi),
          EInject (HLO (VClass (EAnti (EVar gt)))),
          IVariable_t (EAnti (EVar gv))
        ))
    )
  ))))
  ```
- **Metalogical Meaning**: Internalizes the universal instantiation schema (`2.02 rul_forall_instantiation`) inside an arbitrary theory `W` and context `G`.

### 3.2 `4.02 axm_meta_generalisation` (`def_meta_generalisation_cert`, `universe_definitions.ML:1489-1525`)

- **Registry Name**: `"axm_meta_generalisation"` (`KernelDefinitions.new_general_definition`)
- **Bound Variables**: `[vA : TType, vGamma : TCtx, vphi : TTruth_Expression, vv : TVariable]`
- **AST Structure**:
  - Context freshness premise `f000`:
    ```sml
    EInject (HP (TpNeg (
      EInject (HP (TpCtxIFV (
        EVar gv,
        EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EVar gGamma))))))
      )))
    )))
    ```
  - Premise sequent `f001`: `Holds (EInject (HA (ApStmt (Wau, EVar gGamma, EVar gphi))))`
  - Conclusion sequent `f002`: `Holds (EInject (HA (ApStmt (Wau, EVar gGamma, Fm_EQuote (Fora (TyVariable_id (IVariable_t (EVar gv), EVar gA)) (EAnti (EVar gphi)))))))`
  - Body: `Impl f000 (Impl f001 f002)` wrapped in `Fora` binders for `gA`, `gGamma`, `gphi`, `gv`.
- **Metalogical Meaning**: Context-indexed generalisation rule on the metalevel (`W, Gamma |- phi` yields `W, Gamma |- forall (v:A), phi` provided `not Ctx.IFV(v, Gamma)`), complementing the empty-context object-level rule `2.06 rul_generalisation`.

### 3.3 `4.03 axm_meta_conecessitation` (`def_meta_conecessitation_cert`, `universe_definitions.ML:1546-1575`)

- **Registry Name**: `"axm_meta_conecessitation"` (`KernelDefinitions.new_general_definition`)
- **Bound Variables**: `[vGamma : TCtx, vphi : TTruth_Expression]`
- **AST Structure**:
  - `inner_stmt`: `EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI IpFau), EVar gGamma, EVar gphi))))))`
  - `ant`: `EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI IpFau), empctx, Fm_EQuote inner_stmt))))))`
  - `kon`: `inner_stmt`
  - Body: `Fora (TyVariable_id (gGamma, TCtx)) (Fora (TyVariable_id (gphi, TTruth_Expression)) (EInject (HP (TpImpl (ant, kon)))))`
- **Metalogical Meaning**: Internalizes the co-necessitation rule (`Omnis_Stmt_Expression` / `POmnis_prf` in `05_rules.ML:399-413`) for the complete theory `Fau`: if `Fau, [] |- (Fau, Gamma |- phi)` holds, then `Fau, Gamma |- phi` holds.

### 3.4 `4.04 def_at_most_one_binder` (`def_uniq_binder_cert`, `universe_definitions.ML:1596-1637`)

- **Registry Name**: `"def_at_most_one_binder"` (`KernelDefinitions.new_general_definition`)
- **Bound Variables**: `[vphi : TTruth_Expression, vz : TClass, vx : TClass, vy : TClass]`
- **AST Structure**:
  Defines the uniqueness ("at most one") binder `TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (TyVariable_id (gz, TClass), EAnti (EVar gphi))))` via `TpIff` with:
  ```sml
  Fora (TyVariable_id (gx, TClass))
    (Fora (TyVariable_id (gy, TClass))
      (EInject (HP (TpImpl (
        EInject (HP (TpAnd (su1, su2))),
        EInject (HP (TpEq (EVar gx, EVar gy)))
      )))))
  ```
  where `su1` and `su2` substitute `gx` and `gy` for `gz` in `gphi`.

### 3.5 `4.05 def_exists_unique_binder` (`def_exis_uniq_binder_cert`, `universe_definitions.ML:1641-1675`)

- **Registry Name**: `"def_exists_unique_binder"` (`KernelDefinitions.new_general_definition`)
- **Bound Variables**: `[vphi : TTruth_Expression, vx : TClass]`
- **AST Structure**:
  Defines the unique-existence binder `TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi))))` inside `Tau` (`ApStmt (EInject (HI IpTau), empctx, ...)`) as the conjunction `TpAnd (kon1, kon2)` of `TpExis` (`kon1`) and `TpUniq` (`kon2`) over the same `TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi))`.
- **Conservative Class-Level Counterparts (`Section 9` of `program/types/universe_definitions.ML` and `program/variant_bridge.ML`)**:
  - `def_at_most_one_member_cert` (`"def_at_most_one_member"`, alias `"def_unique_pair_member"`):
    Class-level uniqueness predicate `AtMostOneMember(A)` equivalent to `forall (x:Class) (y:Class), if ((x in A) and (y in A)) then (x = y)`.
  - `def_exists_unique_member_cert` (`"def_exists_unique_member"`, alias `"def_singleton_member"`):
    Class-level unique-existence predicate `ExistsUniqueMember(A)` equivalent to `(exists (x:Class), (x in A)) and (forall (x:Class) (y:Class), if ((x in A) and (y in A)) then (x = y))`.
  - Kernel-checked sequent derivations (`Thm.checkPipeline` and `Thm.slow_check`):
    `at_most_one_member_def_thm`, `exists_unique_member_def_thm`, `exists_unique_member_ctx_exists_thm`, `exists_unique_member_ctx_uniqueness_unfolded_thm`, `exists_unique_member_ctx_at_most_one_thm`, `forall_exists_unique_to_exists_thm`, `forall_exists_unique_to_uniqueness_unfolded_thm`, and `forall_exists_unique_to_at_most_one_thm`.

### 3.6 `4.06 axm_meta_class_comprehension` (`class_comprehension_meta_axm_fm`, `foundations.ML:1356-1585`)

- **Registry Name**: `"axm_meta_class_comprehension"` (`YAxm` entry in `entries.ML:1589`)
- **Quantified Metavariables**: `[vphi : TTruth_Expression, vx : TName, vk : TClass_Expression]`
- **AST Structure**:
  - Side-condition antecedent:
    ```sml
    EInject (HP (TpFFI (
      EInject (HLT (VTruth (EVar vphi))),
      EInject (HLT (VClass (EVar vk))),
      EInject (IVariable_Expre (HQuote (EVar vx)))
    )))
    ```
  - Consequent:
    ```sml
    EInject (HP (TpHolds (EInject (HA (ApStmt (
      EInject (HI IpTau),
      empctx,
      EInject (HQuote (EInject (HP (TpIff (lhs, rhs)))))
    ))))))
    ```
    where:
    - `lhs` is `TpIn (EAnti (EVar vk), EInject (HC (CpKappa (Fm_LBound_id (LBound_id (LVariable_id locavari, EAnti (EVar vphi)))))))`
    - `rhs` is `TpAnd (TpSet (EAnti (EVar vk)), ESubst (EAnti (EVar vphi), k_classterm001, IVariable_t (EVar vx)))`
- **Metalogical Meaning**: Internalizes the general class comprehension schema (`3.01 axm_class_comprehension` / `ComprAx_Stmt_Expression` in `06_definitions.ML:315-336`) inside the base theory `Tau` guarded by the explicit substitutability condition `Fm.FFI(phi, k, x)`.

---

## 4. Section 5 Incompleteness-Related Statements (`5.01` `thm_loeb` and `5.02` `thm_second_incompleteness`)

**Kernel status (audit 2026-11-24).** Both statements are *postulated*, not derived. Each is
registered with `KernelDefinitions.new_general_definition`, whose closed body the kernel emits
as a theorem without any check (an axiom schema; the allowed names are fixed in
`general_definition_allowlist`, `newchecker/06_definitions.ML`). `5.02` `thm_second_incompleteness` is postulated on its
own; it is not obtained from `5.01` `thm_loeb` inside the kernel. The "sequent" values
`build_sequent_5_01/5_02` only conjoin (`AndR`) the postulate with unrelated propositional
axiom instances, so they add no evidence. The derivation of `5.02` `thm_second_incompleteness` from `5.01` `thm_loeb` described in
section 4.2 is the intended proof, not a checked one.

### 4.1 `5.01 thm_loeb` (`loeb_thm_entry_fm`, `foundations.ML:6806-6825`, `entries.ML:1405-1416`)

- **Registry Name**: `"thm_loeb"`
- **Theory of the statement**: `Fau` since 2026-12-05 (#8194; before: `Eau`, `\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}`)
- **Object Theory**: `Tau` (`\mathcal{T}`, recursively enumerable base theory of classes)
- **AST Construction (`foundations.ML:6806-6825`)**:
  For `efphi = EVar vphi : Truth.Expression expression` quantified by `Fora (TyVariable_id (vphi, TFm))`:
  1. `stm1 = Stmt_Expression Tau ectx efphi` (`Tau, [] |- [|phi|]`)
  2. `f001 = Holds stm1` (`<(Tau, [] |- [|phi|])>`)
  3. `fphi = FAntiquote efphi` (`[|phi|]`)
  4. `f002 = Impl f001 fphi` (`<(Tau, [] |- [|phi|])> implies [|phi|]`)
  5. `f003 = Holds (Stmt_Expression Tau ectx (Fm_EQuote f002))` (`<(Tau, [] |- (<(Tau, [] |- [|phi|])> implies [|phi|]))>`)
  6. `f004 = Holds (Stmt_Expression Tau ectx efphi)` (`<(Tau, [] |- [|phi|])>`)
  7. `f005 = Impl f003 f004`
  8. `f006 = Holds (Stmt_Expression Fau ectx (Fm_EQuote f005))`
- **Classical derivation in an elementary metatheory `Eau`** (informal background; not how the entry is justified in the model, which uses `Fau`):
  Requires the three Hilbert-Bernays-Loeb (HBL) derivability conditions for the `r.e.` theory `Tau` inside `Eau`:
  - **D1 (Internalized Necessitation)**: From `Tau, [] |- psi`, `Eau` proves `<(Tau, [] |- psi)>`.
  - **D2 (Internalized Distribution / Modus Ponens)**: `Eau` proves that `<(Tau, [] |- (psi_1 implies psi_2))>` and `<(Tau, [] |- psi_1)>` imply `<(Tau, [] |- psi_2)>`.
  - **D3 (`Sigma_1`-Completeness / Internalized Necessitation)**: `Eau` proves that `<(Tau, [] |- psi)>` implies `<(Tau, [] |- <(Tau, [] |- psi)>)>` (requires `Sigma_1`-induction in `Eau`, which holds in `I Sigma_1, PA, Tau, NBG, MK` and fails in Robinson's `Q`).
  - **Diagonal Lemma (Fixed-Point Construction)**: Constructs a sentence `psi : Fm` such that `Tau, [] |- psi iff (<(Tau, [] |- psi)> implies [|phi|])`, from which `D1`, `D2`, and `D3` yield `Eau, [] |- (<(Tau, [] |- (<(Tau, [] |- [|phi|])> implies [|phi|]))> implies <(Tau, [] |- [|phi|])>)`.

### 4.2 `5.02 thm_second_incompleteness` (`second_incompleteness_thm_entry_fm`, `foundations.ML:6827-6839`, `entries.ML:1419-1430`)

- **Registry Name**: `"thm_second_incompleteness"`
- **Metatheory**: `Eau` (`\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}`)
- **Object Theory**: `Tau` (`\mathcal{T}`, recursively enumerable base theory of classes; distinct from `Fau`, which is non-r.e.)
- **AST Construction (`foundations.ML:6827-6839`)**:
  1. `f001 = Holds (EInject (HA (ApStmt (Tau, ectx, Fm_EQuote Bot))))` (`<(Tau, [] |- Bot)>`)
  2. `f002 = Neg f001` (`not <(Tau, [] |- Bot)>`, the consistency statement `Con(Tau)`)
  3. `f003 = Holds (Stmt_Expression Tau ectx (Fm_EQuote f002))` (`<(Tau, [] |- not <(Tau, [] |- Bot)>)>`)
  4. `f004 = Holds (Stmt_Expression Tau ectx (Fm_EQuote Bot))` (`<(Tau, [] |- Bot)>`)
  5. `f005 = Impl (Neg f004) (Neg f003)` (`(not <(Tau, [] |- Bot)>) implies (not <(Tau, [] |- not <(Tau, [] |- Bot)>)>)`)
  6. `f006 = Holds (Stmt_Expression Fau ectx (Fm_EQuote f005))`
- **Formal Derivation Structure from `5.01 thm_loeb`**:
  1. Instantiate `5.01 thm_loeb` (`forall (phi : Fm), ...`) at `phi := Fm_EQuote Bot` using `ForaL` / `inst` inside `Eau`:
     `Eau, [] |- (<(Tau, [] |- (<(Tau, [] |- Bot)> implies Bot))> implies <(Tau, [] |- Bot)>)`.
  2. Since `(psi implies Bot)` is propositionally equivalent to `not psi` (`A9`, `A10`, `A11` in `05_rules.ML`), internalizing the equivalence inside `Tau` via `D1` and `D2` identifies `<(Tau, [] |- (<(Tau, [] |- Bot)> implies Bot))>` with `f003 = <(Tau, [] |- not <(Tau, [] |- Bot)>)>`.
  3. Taking the contrapositive inside `Eau` yields `f005 = Impl (Neg f004) (Neg f003)`, completing the reduction of `5.02 thm_second_incompleteness` to `5.01 thm_loeb`.
