# Companion Sidecar (`program/types/universe_definitions.ML.dev.md`)

## 1. Purpose & Invariants
`program/types/universe_definitions.ML` registers the conservative definitions that no kernel axiom depends on (the predefined ones, e.g. `DefOmega`, `DefCardinality`, `DefGrothendieckUniverse`, live in `newchecker/06_definitions.ML`, TKT-8105) (`KernelDefinitions.def_cert` / `PKernelDef_prf`) and proves the core class, ordinal, Grothendieck-Tarski universe, transfinite recursion, and reduced object-level substitution theorems in `MKTD1-system`. Every theorem in `all_universe_v_kappa_theorems`, `all_transfinite_recursion_theorems`, and Section 13 is verified at load time by both `Thm.checkPipeline` and `Thm.slow_check`.

## 2. Section index (search for the names; line numbers drift)
- 3.65 `ThmOmegaCardinal` (Card(ω), with the finite pigeonhole principle and the identity on ω) is
  proved in the separate file `program/types/omega_cardinal.ML` (header comment there), loaded
  by `types/foundations.ML` after `types/let_subst.ML`.
- Entry-formula accessors (`*_def_fm`) for the definitions predefined by the kernel
  (`DefIsSet` … `DefGrothendieckUniverse`, `DefDunaevOrderedPair`; certificates such as
  `def_omega_cert` are defined in `newchecker/06_definitions.ML`).
- Library definitions: the class conditional `DefClassConditional` (its type-level laws
  `ThmSimpleConditional`, `ThmDependentConditional` are theorems in `type_conditionals.ML`, #8183), `DefSemiSingleton`, `ThmSigmaModel`, `ThmPiPredicateModel`,
  natural-number models, lists, `DefKuratowskiPair`, `DefIsCardinal`, ordinal arithmetic graphs.
- Dunaev projections (`thm_3_77_dunaev_pr1`, `thm_3_78_dunaev_pr2`) and `v_universe_thm_proof` (`V universe`).
- **Section 11 — Grothendieck Universe $U = V_{U \cap \mathrm{On}}$, 45 Theorems**:
  - `thm_not_in_emptyset`, `thm_emptyset_subclass_all`, `thm_subclass_emptyset_to_eq_emptyset`, `thm_emptyset_is_ordinal`
  - `thm_in_imp_set`, `thm_in_on_iff`, `thm_in_on_to_set`, `thm_in_on_to_ordinal`, `thm_set_ord_to_in_on`
  - `thm_elem_of_ordinal_is_ordinal`, `thm_on_is_transitive`, `thm_on_is_ordinal`
  - `thm_in_bininter_iff`, `thm_bininter_transitive`, `thm_eq_refl`, `thm_eq_sym`, `thm_eq_trans`, `thm_in_power_iff`, `thm_in_unary_union_iff`
  - `thm_step0_*`, `thm_step1a_*`, `thm_step1b_*`, `thm_step1c_kappa_is_limit_ord`, `thm_step2_v_kappa_sub_u`, `thm_step3_u_sub_v_kappa`, `thm_universe_eq_v_inter_on`, `thm_universe_eq_canonical_v_inter_on`.
- **Section 12 — Transfinite Recursion on $\mathrm{On}$ & $V_\alpha$, 4 Definitions + 22 Theorems**:
  - Certificates: `def_domain_restriction_cert` (`DefDomainRestriction`), `def_transfinite_approx_cert` (`DefTransfiniteApproximation`), `def_transfinite_rec_graph_cert` (`DefTransfiniteRecursionGraph`), `def_von_neumann_step_g_cert` (`DefVonNeumannStepGenerator`).
  - Helper lemmas: `thm_in_restrict_iff` (quantified over `vP, vQ, vz`), `thm_restrict_subclass`, `thm_restrict_mono`, `thm_restrict_inter_eq`, `thm_approx_is_set`, `thm_in_approx_class_iff`, `thm_approx_sub_transfinite_rec`, `thm_restrict_agree_from_sub`, `thm_power_cong` (quantified over `vP, vQ`), `thm_restrict_eq_from_below`, `thm_von_neumann_step_g_on_stage`.
  - Main 4-Step Proofs:
    * Step 1 (`thm_transfinite_approx_coherence`): Proved via `EpsIndAx` on $K_1 = \{ B : \mathrm{Class} \mid B \in \mathrm{Dom}(g) \cap \mathrm{Dom}(h) \to g(B) = h(B) \}$.
    * Steps 2 & 3 (`thm_transfinite_recursion_equation`): Proved via `thm_approx_is_set`, `thm_approx_sub_transfinite_rec`, and `ExisL`.
    * Step 4 (`thm_transfinite_recursion_uniqueness`): Proved via `EpsIndAx` on $K_4 = \{ B : \mathrm{Class} \mid B \in \mathrm{On} \to F(B) = H(B) \}$.
    * Application to $V_\alpha$ (`thm_von_neumann_hierarchy_by_recursion`): Combines `thm_von_neumann_step_g_empty` and `thm_von_neumann_step_g_on_stage` (via `thm_power_cong`).
- **Section 13 — Reduced Object-Level Variable Substitution Inside `MKTD1-theory` & Set-Operation Lemmas**:
  - Certificate: `def_reduced_var_subst_cert` (`DefReducedVarSubst`: `SubstVar(t, x, v) = { u : Class | ((v = x /\ u in t) \/ (~(v = x) /\ u in v)) }`).
  - Theorems: `thm_def_reduced_var_subst`, `thm_reduced_var_subst_hit`, `thm_reduced_var_subst_miss`, `thm_reduced_var_subst_laws`, `thm_reduced_var_subst_idempotent_self`, `thm_reduced_var_subst_chain_same_var`, `thm_injective_class_function_to_family`, `thm_unary_inter_subclass_bininter`.
- **Section 14 — Genuine Kernel Proofs for Section 3 Ordinal, Induction, Transitive Class Induction, and $\Pi$-Model Theorems**:
  - Theorems: `thm_3_39_pi_predicate_model` (`3.39 ThmPiPredicateModel`), `thm_3_59_omega_inductive` (`3.59 ThmOmegaInductive`), `thm_3_61_omega_transitive` (`3.61 ThmOmegaTransitive`), `thm_3_62_omega_ordinal` (`3.62 ThmOmegaOrdinal`), `thm_3_63_omega_in_on` (`3.63 ThmOmegaInOrdinals`), `thm_3_71_transitive_class_induction` (`3.71 ThmTransitiveClassInduction` via `EpsIndAx`).

## 3. Critical Kernel Proof-Engineering Rules (Avoid `excErr`)
1. **`ComprAx` Bound Variable Rule**:
   - For `b = LBound_id (lv, fm_body)` and `eK = CKappa (Fm_LBound_id b)`, `ComprAx b` proves `(v in eK) <-> ((v set) /\ fm_body)` with the SAME variable `v` on the LHS of `in` as the binder `lv`.
   - To obtain `(C in eK) <-> ((C set) /\ fm_body[v := C])` for another variable `C`, close `ComprAx b` first and instantiate:
     `val th_C_in_K_iff = inst (lo_class ctC) (close_forall_direct v (ComprAx b))`.
     Never create a second `LBound_id (lvC, ...)` expecting its `CKappa` to be syntactically equal to `eK`.
2. **`inst` Capture-Avoidance Rule (`excErr "instance: such substitution is not possible"`)**:
   - When calling `inst (lo_class t) th` on `Fora (v1, Fora (v2, ...))`, `t` must NOT contain `v2` (or any inner bound variable of `th` whose scope contains `v1`) free!
   - Therefore, quantify general helper lemmas (`thm_in_restrict_iff`, `thm_power_cong`, `th_eq_trans_PQR`, `Thm.SubDef lvP lvQ lvu`) over fresh parameter variables (`vP, vQ, vR`) that do not appear in the target terms (`ctX, ctY, ctV, eVB`) being substituted.
3. **`Ctx_EQuote` is a Function, Not a Constructor**:
   - Never pattern-match on `Ctx_EQuote`; pass `Truth.Expression list` when building contexts or use `InCtx` / `Weak`.

## Canonical graph scope (2026-12-03)

`DefVonNeumannStageGraph` and `DefSetRankGraph` use membership comprehensions
with an internal universal class quantifier, not `Inter({graph | laws})`.
The latter collects only set graphs and excludes the global witnesses.
The two certificate argument lists include the graph variable and member
variable (`[lvV, lvz]` and `[lvR, lvz]`). This is MK impredicative comprehension;
it is not an elementary NBG construction. The universe characterization still
retains its stage/rank laws and closure premises. Registering a corrected
conservative definition is not a derivation of those premises.

The derived lemmas `thm_v_stage_graph_sub_witness` and
`thm_set_rank_graph_sub_witness` prove containment in any qualifying class
function, without a sethood premise on that witness. They are in
`all_universe_v_kappa_theorems` and were included in the passing full load.
They do not supply existence of a qualifying witness.
