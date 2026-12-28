# Companion Sidecar (`program/mktd1/library/universe_definitions.ML.dev.md`)

## 1. Purpose & Invariants
`program/mktd1/library/universe_definitions.ML` registers the conservative definitions that no pedestal axiom depends on (the predefined ones, e.g. `def_omega`, `def_cardinality`, `def_class_preuniverse`, `def_class_universe`, live in `mktd1/pedestal/06_definitions.ML`, TKT-8105) (`PedestalDefinitions.def_cert` / `PPedestalDef_prf`) and proves the core class, ordinal, Grothendieck-Tarski universe, transfinite recursion, and reduced object-level substitution theorems in `MKTD1A-system`. Every theorem in `all_universe_v_kappa_theorems`, `all_transfinite_recursion_theorems`, and Section 13 is verified at load time by both `Thm.checkPipeline` and `Thm.slow_check`.

## 2. Section index (search for the names; line numbers drift)
- `thm_omega_cardinal` (isCard(ω), with the finite pigeonhole principle and the identity on ω) is
  proved in the separate file `program/mktd1/library/omega_cardinal.ML` (header comment there), loaded
  by `mktd1/library/foundations.ML` after `mktd1/library/let_subst.ML`.
- Entry-formula accessors (`*_def_fm`) for the definitions predefined by the pedestal
  (`def_is_set` … `def_class_universe`, `def_dunaev_ordered_pair`, `def_kuratowski_pair`; certificates such as
  `def_omega_cert` are defined in `mktd1/pedestal/06_definitions.ML`).
- Library definitions: the class conditional `def_class_conditional` (its type-level laws
  `thm_simple_conditional_true`/`_false`, `thm_dependent_conditional_true`/`_false` are theorems in `mktd1/theories/type_conditionals.mktd1`, #8183), `def_semi_singleton`, `thm_sigma_model`,
  natural-number models, lists, `def_is_cardinal`, ordinal arithmetic graphs.
- Dunaev projections, whose interface is `DunaevPair` in `program/mktd1/library/ordered_pairs.ML` (`thm_3_77_dunaev_pr1`, `thm_3_78_dunaev_pr2`) and the closure facts of V (`v_universe_lemma_*`); tightness and the assembled `V class-universe` are in `card_order_choice.ML`, since they need global choice.
- **Section 11 — Grothendieck Universe $U = V_{U \cap \mathrm{On}}$, 45 Theorems**:
  - `thm_not_in_emptyset`, `thm_emptyset_subclass_all`, `thm_subclass_emptyset_to_eq_emptyset`, `thm_emptyset_is_ordinal`
  - `thm_in_imp_set`, `thm_in_on_iff`, `thm_in_on_to_set`, `thm_in_on_to_ordinal`, `thm_set_ord_to_in_on`
  - `thm_elem_of_ordinal_is_ordinal`, `thm_on_is_transitive`, `thm_on_is_ordinal`
  - `thm_in_bininter_iff`, `thm_bininter_transitive`, `thm_eq_refl`, `thm_eq_sym`, `thm_eq_trans`, `thm_in_power_iff`, `thm_in_unary_union_iff`
  - `thm_step0_*`, `thm_step1a_*`, `thm_step1b_*`, `thm_step1c_kappa_is_limit_ord`, `thm_step2_v_kappa_sub_u`, `thm_step3_u_sub_v_kappa`, `thm_universe_eq_v_inter_on`, `thm_universe_eq_canonical_v_inter_on`.
- **Section 12 — Transfinite Recursion on $\mathrm{On}$ & $V_\alpha$, 4 Definitions + 22 Theorems**:
  - Certificates: `def_domain_restriction_cert` (`def_domain_restriction`), `def_transfinite_approx_cert` (`def_transfinite_approximation`), `def_transfinite_rec_graph_cert` (`def_transfinite_recursion_graph`), `def_von_neumann_step_g_cert` (`def_von_neumann_step_generator`).
  - Helper lemmas: `thm_in_restrict_iff` (quantified over `vP, vQ, vz`), `thm_restrict_subclass`, `thm_restrict_mono`, `thm_restrict_inter_eq`, `thm_approx_is_set`, `thm_in_approx_class_iff`, `thm_approx_sub_transfinite_rec`, `thm_restrict_agree_from_sub`, `thm_power_cong` (quantified over `vP, vQ`), `thm_restrict_eq_from_below`, `thm_von_neumann_step_g_on_stage`.
  - Main 4-Step Proofs:
    * Step 1 (`thm_transfinite_approx_coherence`): Proved via `EpsIndAx` on $K_1 = \{ B : \mathrm{Class} \mid B \in \mathrm{Dom}(g) \cap \mathrm{Dom}(h) \to g(B) = h(B) \}$.
    * Steps 2 & 3 (`thm_transfinite_recursion_equation`): Proved via `thm_approx_is_set`, `thm_approx_sub_transfinite_rec`, and `ExisL`.
    * Step 4 (`thm_transfinite_recursion_uniqueness`): Proved via `EpsIndAx` on $K_4 = \{ B : \mathrm{Class} \mid B \in \mathrm{On} \to F(B) = H(B) \}$.
    * Application to $V_\alpha$ (`thm_von_neumann_hierarchy_by_recursion`): Combines `thm_von_neumann_step_g_empty` and `thm_von_neumann_step_g_on_stage` (via `thm_power_cong`).
- **Section 13 — Reduced Object-Level Variable Substitution Inside `MKTD1A-theory` & Set-Operation Lemmas**:
  - Certificate: `def_reduced_var_subst_cert` (`def_reduced_var_subst`: `SubstVar(t, x, v) = { u : Class | ((v = x /\ u in t) \/ (~(v = x) /\ u in v)) }`).
  - Theorems: `thm_def_reduced_var_subst`, `thm_reduced_var_subst_hit`, `thm_reduced_var_subst_miss`, `thm_reduced_var_subst_laws`, `thm_reduced_var_subst_idempotent_self`, `thm_reduced_var_subst_chain_same_var`, `thm_unary_inter_subclass_bininter`.
- **Section 14 — Genuine Pedestal Proofs for Section 3 Ordinal, Induction, and Transitive Class Induction Theorems**:
  - Theorems: `thm_3_59_omega_inductive` (`thm_omega_inductive`), `thm_3_61_omega_transitive` (`thm_omega_transitive`), `thm_3_62_omega_ordinal` (`thm_omega_ordinal`), `thm_3_63_omega_in_on` (`thm_omega_in_ordinals`), `thm_3_71_transitive_class_induction` (`thm_transitive_class_induction` via `EpsIndAx`).

## 3. Critical Pedestal Proof-Engineering Rules (Avoid `excErr`)
1. **`ComprIff` Bound Variable Rule**:
   - For `b = ClassBound v fm_body` and `eK = CKappa b`, `ComprIff b` proves `(v in eK) <-> ((v set) /\ fm_body)` with the SAME variable `v` on the LHS of `in` as the binder `v`.
   - To obtain `(C in eK) <-> ((C set) /\ fm_body[v := C])` for another variable `C`, close `ComprIff b` first and instantiate:
     `val th_C_in_K_iff = inst (lo_class ctC) (close_forall_direct v (ComprIff b))`.
     Never create a second `ClassBound vC ...` expecting its `CKappa` to be syntactically equal to `eK`.
2. **`inst` Capture-Avoidance Rule (`excErr "instance: such substitution is not possible"`)**:
   - When calling `inst (lo_class t) th` on `Fora (v1, Fora (v2, ...))`, `t` must NOT contain `v2` (or any inner bound variable of `th` whose scope contains `v1`) free!
   - Therefore, quantify general helper lemmas (`thm_in_restrict_iff`, `thm_power_cong`, `th_eq_trans_PQR`, `Thm.SubDef vP vQ vu`) over fresh parameter variables (`vP, vQ, vR`) that do not appear in the target terms (`ctX, ctY, ctV, eVB`) being substituted.
3. **`Ctx_EQuote` is a Function, Not a Constructor**:
   - Never pattern-match on `Ctx_EQuote`; pass `Truth.Expression list` when building contexts or use `InCtx` / `Weak`.

## Canonical graph scope (2026-12-03)

`def_von_neumann_stage_graph` and `def_set_rank_graph` use membership comprehensions
with an internal universal class quantifier, not `Inter({graph | laws})`.
The latter collects only set graphs and excludes the global witnesses.
The two certificate argument lists include the graph variable and member
variable (`[vV, vz]` and `[vR, vz]`). This is MK impredicative comprehension;
it is not an elementary NBG construction. `thm_universe_eq_von_neumann_stage_inter_on`
retains its stage/rank laws and closure premises; registering a corrected
conservative definition is not a derivation of those premises.

The derived lemmas `thm_v_stage_graph_sub_witness` and
`thm_set_rank_graph_sub_witness` prove containment in any qualifying class
function, without a sethood premise on that witness. They are in
`all_universe_v_kappa_theorems` and were included in the passing full load.
They do not supply existence of a qualifying witness; `mktd1/library/von_neumann_stages.ML` and
`mktd1/library/set_rank.ML` construct the witnesses by transfinite recursion and state the laws of both
graphs without hypotheses. `mktd1/library/class_universe_stages.ML` then removes the stage, rank and
indexed-union premises from the universe characterization.
