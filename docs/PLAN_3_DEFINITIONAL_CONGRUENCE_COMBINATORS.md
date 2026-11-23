# Plan 3: Algorithmic Congruence, Unfolding & Conservativity Proof Generators from `KernelDefinitions.def_cert`

> [!IMPORTANT]
> **Core Principle (Algorithmic Proof Compression Over Manual Proof Boilerplate)**: Whenever a conservative class functional symbol $F(\vec{X}) \equiv \{z : \mathrm{Class} \mid \varphi(z, \vec{X})\}$ or predicate symbol $P(\vec{X}) \iff \psi(\vec{X})$ is registered in `KernelDefinitions` ([04_definitions.ML](file:///hostramdisk/set_theory_prover/program/newchecker/04_definitions.ML)), its **definitional unfolding rule**, **extensional congruence theorem** ($\vec{A} = \vec{B} \vdash F(\vec{A}) = F(\vec{B})$), and **sethood/membership characterization** can be synthesized by a single SML proof-generating algorithm over `def_cert`.

---

## 1. Problem Diagnosis: Repetitive Hand-Written Unfolding & Congruence Proofs

In [06_theorems.ML](file:///hostramdisk/set_theory_prover/program/newchecker/06_theorems.ML), [universe_definitions.ML](file:///hostramdisk/set_theory_prover/program/universe_definitions.ML), and [foundations.ML](file:///hostramdisk/set_theory_prover/program/types/foundations.ML):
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
    Cert --> Gen4["derive_mktd2_bridge_cert : def_cert -> VariantBridge.BridgeEntry\nRegisters the constructive MKTD2 counterpart in variant_bridge.ML"]
```

### 2.1 Four Algorithmic Proof Combinators (`program/newchecker/09_def_generators.ML`)

1. **`derive_def_unfold_iff (cert : def_cert) (args : Class.Expression list) : Thm`**:
   - Automatically instantiates the universally quantified parameters of `PKernelDef_prf (cert, args)` via iterated `PForaL_prf` and `PMP_prf`, returning the ready-to-use equivalence theorem $\vdash P(\vec{t}) \longleftrightarrow \psi(\vec{t})$ (for predicates) or $\vdash F(\vec{t}) = \{z : \mathrm{Class} \mid \varphi(z, \vec{t})\}$ (for class operators).
2. **`derive_def_elem_iff (cert : def_cert) (z : Class.Expression) (args : Class.Expression list) : Thm`**:
   - Composes `derive_def_unfold_iff` with `PComprAx_prf` (`RulClassComprehension`, verified `Fm_0` by `cert`) and `PLeftInSoundAx_prf` (`3.08`) to derive $\vdash (z \in F(\vec{t})) \longleftrightarrow ((z\ \mathrm{set}) \wedge \varphi(z, \vec{t}))$ in one call.
3. **`derive_def_congruence (cert : def_cert) : Thm`**:
   - By structural induction on the formula matrix `rhs_ast` (using `PRightInSoundAx_prf` `3.09`, `PLeftInSoundAx_prf` `3.08`, and `PExtDef_prf` `3.10`), automatically constructs the kernel proof tree for $\forall \vec{A}\,\vec{B},\ (\bigwedge_i A_i = B_i) \longrightarrow (F(\vec{A}) = F(\vec{B}))$ (or $P(\vec{A}) \longleftrightarrow P(\vec{B})$).
4. **`derive_def_symbol_spec (cert : def_cert) : SymbolSpec`**:
   - Automatically generates the `SymbolSpec` record (Plan 1) for any `KernelDefinitions.def_cert`, so newly registered defined symbols automatically receive their 4-stage SML constructors, HoTT formation rule, and personal symbol page metadata without touching lookup tables.

---

## 3. Execution Steps & Verification

1. **Step 3.1**: Implement `derive_def_unfold_iff`, `derive_def_elem_iff`, and `derive_def_congruence` in `/hostramdisk/set_theory_prover/program/newchecker/09_def_generators.ML`.
2. **Step 3.2**: Apply these combinators to all 10 `universe_definitions.ML` certificates (`def_limit_ord_cert` through `def_reduced_var_subst_cert`) and verify that every generated `Thm` passes `Thm.check` in the kernel (`05_rules.ML`).
3. **Step 3.3**: Connect `derive_def_symbol_spec` to `symbol_ontology_registry.ML` (Plan 1) so defined symbols require zero manual metadata entries.
4. **Step 3.4**: Run `poly -q --use export_theory_db.ML </dev/null` and `python3 tools/kernel_integrity_gate.py`, and commit atomically.
