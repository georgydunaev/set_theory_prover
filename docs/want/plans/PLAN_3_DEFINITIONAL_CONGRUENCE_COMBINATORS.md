# Plan 3: Algorithmic Congruence, Unfolding & Conservativity Proof Generators from `KernelDefinitions.def_cert`

> [!IMPORTANT]
> **Core Principle (Algorithmic Proof Compression Over Manual Proof Boilerplate)**: Whenever a conservative class functional symbol $F(\vec{X}) \equiv \{z : \mathrm{Class} \mid \varphi(z, \vec{X})\}$ or predicate symbol $P(\vec{X}) \iff \psi(\vec{X})$ is registered in `KernelDefinitions` ([06_definitions.ML](file:///botworkspace/set_theory_prover/program/mktd1/kernel/06_definitions.ML)), its **definitional unfolding rule**, **extensional congruence theorem** ($\vec{A} = \vec{B} \vdash F(\vec{A}) = F(\vec{B})$), and **sethood/membership characterization** can be synthesized by a single SML proof-generating algorithm over `def_cert`.

---

## 1. Problem Diagnosis: Repetitive Hand-Written Unfolding & Congruence Proofs

In [07_theorems.ML](file:///botworkspace/set_theory_prover/program/mktd1/kernel/07_theorems.ML), [universe_definitions.ML](file:///botworkspace/set_theory_prover/program/universe_definitions.ML), and [foundations.ML](file:///botworkspace/set_theory_prover/program/mktd1/library/foundations.ML):
- Every time a new defined symbol (`LimitOrd`, `IndexedUnionClosed`, `VStageLaws`, `VStageGraph`, `SetRankLaws`, `Restrict`, `TransfiniteApprox`, `TransfiniteRec`, `VonNeumannStepG`, `SubstVar`) is introduced via `KernelDefinitions.register_def`, its unfolding steps and congruence lemmas are assembled manually using long chains of `PKernelDef_prf`, `PForaR_prf`, `PForaL_prf`, `PImplR_prf`, `PMP_prf`, and `PEqDef_prf`.
- Because every conservative definition in `KernelDefinitions` has a uniform certificate structure (`def_cert` storing `symbol_name`, `is_pred`, `param_vars`, `rhs_fm`, and freshness/object-level checks), these proofs follow a **100% deterministic structural algorithm**.

---

## 2. Target Architecture: Generic Proof Generators over `def_cert`

```mermaid
flowchart TD
    Cert["KernelDefinitions.def_cert\n(symbol_name, is_pred, params, rhs_ast, fm0_witness)"]
    Cert --> Gen1["derive_def_unfold_iff : def_cert -> Fm list -> Thm\nSynthesizes ⊢ P(t1..tn) ↔ rhs[t1/x1..tn/xn]"]
    Cert --> Gen2["derive_def_elem_iff : def_cert -> Fm -> Fm list -> Thm\nSynthesizes ⊢ (z ∈ F(t1..tn)) ↔ (z set ∧ rhs_matrix[z, t1..tn])"]
    Cert --> Gen3["derive_def_congruence : def_cert -> Thm\nSynthesizes (A1 = B1) ∧ ... ∧ (An = Bn) ⊢ F(A1..An) = F(B1..Bn)"]
    Cert --> Gen4["derive_mktd3_bridge_cert : def_cert -> VariantBridge.BridgeEntry\nRegisters the MKTD3 counterpart in bridge/variant_bridge.ML"]
```

### 2.1 Four Algorithmic Proof Combinators (`program/mktd1/library/def_generators.ML`)

1. **`derive_def_unfold_iff (cert : def_cert) (args : Class.Expression list) : Thm`**:
   - Automatically instantiates the universally quantified parameters of `PKernelDef_prf (cert, args)` via iterated `PForaL_prf` and `PMP_prf`, returning the ready-to-use equivalence theorem $\vdash P(\vec{t}) \longleftrightarrow \psi(\vec{t})$ (for predicates) or $\vdash F(\vec{t}) = \{z : \mathrm{Class} \mid \varphi(z, \vec{t})\}$ (for class operators).
2. **`derive_def_elem_iff (cert : def_cert) (z : Class.Expression) (args : Class.Expression list) : Thm`**:
   - Composes `derive_def_unfold_iff` with `PComprAx_prf` (`axm_class_comprehension`, verified `Fm_0` by `cert`) and `PLeftInSoundAx_prf` (`3.08`) to derive $\vdash (z \in F(\vec{t})) \longleftrightarrow ((z\ \mathrm{set}) \wedge \varphi(z, \vec{t}))$ in one call.
3. **`derive_def_congruence (cert : def_cert) : Thm`**:
   - By structural induction on the formula matrix `rhs_ast` (using `PRightInSoundAx_prf` `3.09`, `PLeftInSoundAx_prf` `3.08`, and `PExtDef_prf` `3.10`), automatically constructs the kernel proof tree for $\forall \vec{A}\,\vec{B},\ (\bigwedge_i A_i = B_i) \longrightarrow (F(\vec{A}) = F(\vec{B}))$ (or $P(\vec{A}) \longleftrightarrow P(\vec{B})$).
4. **`derive_def_symbol_spec (cert : def_cert) : SymbolSpec`**:
   - Automatically generates the `SymbolSpec` record (Plan 1) for any `KernelDefinitions.def_cert`, so newly registered defined symbols automatically receive their 4-stage SML constructors, HoTT formation rule, and personal symbol page metadata without touching lookup tables.

---

## 3. Execution Steps & Verification

1. **Step 3.1**: Implement `derive_def_unfold_iff`, `derive_def_elem_iff`, and `derive_def_congruence` in `/botworkspace/set_theory_prover/program/mktd1/library/def_generators.ML`.
2. **Step 3.2**: Apply these combinators to all 10 `universe_definitions.ML` certificates (`def_limit_ord_cert` through `def_reduced_var_subst_cert`) and verify that every generated `Thm` passes `Thm.checkPipeline` and `Thm.slow_check` (`07_theorems.ML`).
3. **Step 3.3**: Connect `derive_def_symbol_spec` to `symbol_ontology_registry.ML` (Plan 1) so defined symbols require zero manual metadata entries.
4. **Step 3.4**: Run `bash tools/export_site.sh` and `python3 tools/kernel_integrity_gate.py`, and commit atomically.

---

## 4. Status & Corrections (2026-11-23, Claude Code review)

**Corrections to the original draft** (it was written against stale file names):
- `04_definitions.ML` is actually `mktd1/kernel/06_definitions.ML`; `06_theorems.ML` is `mktd1/kernel/07_theorems.ML`.
- `09_def_generators.ML` would have collided with the existing `mktd1/main/09_entries.ML`. The generators live in `program/mktd1/library/def_generators.ML` (library, loaded before `universe_definitions.ML`) and `program/mktd1/library/def_generators_apply.ML` (application and verification, loaded after it), both from `mktd1/library/foundations.ML`.
- `def_cert` is abstract (`KernelDefinitions :> KERNEL_DEFINITIONS`). The generators read the cert only via `def_formula`, `def_name`, and one new read-only accessor `def_vars` (canonical instantiation variables). The kernel gains no rules and no axioms.
- The diagram's fourth generator (`derive_mktd3_bridge_cert`) and the text's fourth (`derive_def_symbol_spec`) disagreed. Both remain open; see below.

**Done (Step 3.1 partial, Step 3.2 for membership):**
- `DefGen.unfold cert args`: `|- lhs(args) <-> rhs(args)` / `|- lhs(args) = rhs(args)` for any registered cert, with a capture-safe fallback to fresh variables.
- `DefGen.elem_iff cert args z`, `DefGen.elem_iff_thm cert`, `DefGen.elem_iff_closed cert vars`: `|- (z in F(args)) <-> ((z set) /\ phi(z, args))` for every definition `F(X) = { w : Class | phi }`.
- Shared helpers `impl_trans`, `iff_intro`, `iff_trans`, `close_forall_direct`, `close_foralls` (previously copied locally 3 to 5 times inside `universe_definitions.ML`).
- Applied to all 16 comprehension-shaped definitions (`def_power_class`, `def_empty_set`, `def_universal_class`, `def_class_of_ordinals`, `def_unary_union`, `def_unary_intersection`, `def_big_domain`, `def_relational_image`, `def_singleton_set`, `def_singleton`, `def_unordered_pair`, `def_binary_union`, `def_binary_intersection`, `def_binary_inter`, `def_domain_restriction`, `def_reduced_var_subst`). Every theorem is re-verified at load time by `checkPipeline` and `slow_check`.
- Regression link: the generated theorems reproduce the hand-written `thm_in_power_iff`, `thm_in_unary_union_iff`, and `thm_in_on_iff` *syntactically*. `thm_in_bininter_iff` and `thm_in_restrict_iff` are the stronger forms without the redundant `(z set)` conjunct, which is derivable from `z in A`. A follow-up generator `elem_iff_drop_set` could produce them as well.

**Done (2026-11-23): congruence via one equality-substitution tactic** (`program/mktd1/library/eq_subst.ML`, structure `EqSubst`):
- `EqSubst.eq_subst_fm hyps p q : G |- p <-> q` and `EqSubst.eq_subst_tm hyps s t : G |- s = t` from hypotheses `G |- Ai = Bi`. They walk `p`/`q` in parallel: connectives, `forall`/`exists` (Class binders), `In` (RightInSoundAx 3.09 / LeftInSoundAx 3.08), `Eq` (symmetry and transitivity), comprehension (ComprAx plus extensionality through def_subclass/def_class_eq), and every other defined predicate or operator through paired unfolding of its certificate. No new rules.
- `EqSubst.congruence_thm cert`: `|- forall X Y. (X1 = Y1) --> ... --> (Xn = Yn) --> (F(X) = F(Y))` (or `P(X) <-> P(Y)`). Generated and verified at load time for **43** definitions. `thm_power_cong` is reproduced exactly.
- Design note: the recursion returns the two implications separately. Returning equivalences duplicated every child proof (size 2^depth; `def_card_less` did not finish in 5 minutes). Now every check takes milliseconds and the whole kernel load is unchanged at about 11 s.

**Blocked by a kernel gap (26 definitions, decision for the operator):** every definition whose definiens passes through `F(a)` (`def_value_at_arg`, definiens `IF exists s ((a, s) in F) THEN ... ELSE V FI`) or through `exists!` (`def_is_singleton`): all function, family, ordinal-arithmetic, rank, and transfinite-recursion definitions. The kernel characterises `EIf` and `TpExisUniq` only by the metalevel schemas `def_class_conditional` / `def_exists_unique_binder` (under `TpHolds`). No object-level rule exists, so congruence through them is not derivable today. The options are:
  1. add object-level conditional rules `phi |- IF phi THEN A ELSE B FI = A` and `~phi |- ... = B` (soundness-relevant kernel change), or
  2. redefine `F(a)` conservatively as a pure comprehension, e.g. `{ z | exists s ((a, s) in F /\ z in s /\ forall s' ((a, s') in F --> s' = s)) }` up to the intended V-default, or
  3. unfold `exists!` through an object-level definition `exists x phi /\ forall x y (phi(x) /\ phi(y) --> x = y)`.
  Once either path exists, `EqSubst` needs only one more case.

**Open: Step 3.3** (`derive_def_symbol_spec`) depends on Plan 1's `SymbolSpec` and should wait for it.
