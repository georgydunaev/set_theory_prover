# Removed documents and files

The archive snapshots were removed on 2026-12-07. Historical paths below identify files in earlier Git revisions.


Files removed from the tree because they were superseded, duplicated, stale or wrong. Nothing is
lost: restore any of them with

    git -C /botworkspace/set_theory_prover log --diff-filter=D --format=%h -1 -- <path>
    git -C /botworkspace/set_theory_prover show <hash>^:<path>



## 2026-12-05: `program/experiments/demo_newchecker.ML` and `program/ALL_DEPENDENT/` archived (#8187)

`demo_newchecker.ML` (6294 lines) is the old single-file MKTD1 prover with its own `ThmWithPrf`;
no build loads it. It is now `archive/DEPRECATED/demo_newchecker.ML`; the regression test
`tests/test_uncertain_bugs_regression.py` still compiles it from there. `ALL_DEPENDENT/attempt.ML`
and `first_attempt.ML` were early drafts of a dependent type datatype, loaded by nothing; they are
now `archive/approaches/ALL_DEPENDENT/`. Operator decision of 2026-12-05 (archive both).
## 2026-12-05: historical commented blocks moved to `archive/commented_blocks/` (#8188)

The informal MK + Tarski presentation (a comment in `program/newchecker/09_entries.ML`) and
`program/types/PreChar.ML` (commented out as a whole, loaded by nothing) were moved to
`archive/commented_blocks/`, together with the Hilbert/Bernays rules and the `ThmWithoutPrf` draft
that the cleanup 549775c had deleted from `newchecker/05_rules.ML` and `07_theorems.ML` (restored
from 549775c^). Operator decision: `docs/decisions.txt` @ commented-blocks.
## 2026-11-28: toy "tagged pair" modules moved to `archive/dunaev_toy_pairs_2026-11-28/`

`program/dunaev_pairs.ML` was a stand-alone syntax tree with pair, triple and k-tuple "tags" and a
rank rule rank = 1 + max, which is not the rank of the real Dunaev pair. `program/dunaev_tagged_pairs_proof.ML`
described a different tagging (markers {0, n}, elements {{{a}}, n}) and called its results a
"rigorous formal deduction", but three of its four statements were assumed as axioms and only
injectivity was derived from them. Neither used entry 3.76. The Dunaev pair is entry 3.76
(`docs/decisions.txt`, entry "dunaev-pair"); its projections are the kernel theorems 3.77 and 3.78.
The two modules were unloaded from `all_obelisk_modules.ML`, the bundle exporters and the CakeML
linter, and their tests were removed.

## 2026-11-28: `docs/glossary.md` replaced by `docs/glossary.txt`

`docs/glossary.md` defined the Dunaev pair as (A, B) = ({1} x A) u ({2} x B), which is not the
definition (3.76), and cited entry 3.39 as `def_class_lists` (3.39 is the Pi model). The glossary
page was hand-coded in `html_generator.ML` while claiming to be built from that file. Now
`docs/glossary.txt` is the single source, and `program/site/glossary_page.ML` builds the page and
rejects links to unknown terms or entries.

## 2026-11-28: Python tools and tests retired (moved to `archive/python_2026-11-28/`)

A sweep ran all 52 `tests/*.py` once (none was in the gate, and `pytest` was not installed).
44 passed and 8 failed. All 8 failures were stale expectations after deliberate changes
(#8096 steps 2-4, TKT-8105, the explicit-substitution glyphs), not bugs. Retired:

| Files | Reason |
|---|---|
| `tools/{MKTD1_unification,clause_subsumption,resolution_prover,tableaux_prover,sledgehammer,tptp_cnf_translator,export_tptp}.py` | string-clause prototypes that never touch the kernel; SML versions exist (`program/{unification,resolution_prover,tableaux_prover}.ML`) |
| `tools/{verify_dedukti_certificates,validate_dedukti_export}.py` | called "independent verifiers" but only parse `.lp` text in Python; no Dedukti/Lambdapi checker is installed |
| `tools/{test_kernel_semantics,verify_shared_proof_artifacts,nbg_repl,obelisk_repl,lint_theorem_names}.py`, `dist/theorem_lint_report.json` | no users, or duplicated by the SML loaders and `obelisk_cli.py` |
| tests of the files above: `test_{resolution,tableaux,subsumption,unification,tptp_translator,dedukti_validator,nbg_repl_and_dedukti,repl_batch,theorem_linter}.py`, `acceptance_stp.py` | their subject was retired |
| `test_{dependent_compiler,nat_prover,size_limitation_regression,demo_types}.py` | only checked that strings occur in source files |
| `test_comprehension_reduction.py` | tested the `Refine` membership rewrite that #8096 step 2 removed on purpose |

Kept: `tools/{check_symbol_ctors,check_cakeml_subset,kernel_integrity_gate,run_ml_safe,unfold_obelisk_to_polyml}.py`,
`obelisk_cli.py` (Poly/ML commands only), and 35 tests that drive Poly/ML. The CLI's Python tactic
prover (`obelisk_kernel.py`, `obelisk_tactics.py`, with `tests/test_interactive_tactic_engine.py` and
`tests/test_obelisk_engine.py`) was archived too: it printed "Successfully certified" for proofs that no
Obelisk kernel checked. Four stale expectations were updated (fixed counts replaced by checks that do not need
hand-maintained numbers).

## 2026-11-26: MKTD2 records 115-220 replaced by general lemmas (#8096)

Records 115-220 of `program/mktd3/verified_theorems.ML` were named after unrelated theories (forcing,
Yoneda, monads, sheaves, PDE, ...) but proved logic tautologies, mostly about 36 uninterpreted
constants (`MonadT`, `YonedaMap`, `PasteCanon`, ...). Each statement and proof was generalised by
abstracting its atomic propositions to proposition/predicate variables; the results were
re-checked by `DependentTypeChecker`, merged when equal or a special case of another, and kept as
the records 240-289 with names that say what they state. Nine records that are real facts about
specific set operations keep their ids under accurate names. The 36 constants, their symbol
entries in `nbg_html_generator.ML`, the 97 matching bridge entries in `variant_bridge.ML` and 21
theorems of `examples/cognitive_synthesis_theorems.nbg` that used them were removed.

| Old id | Old name | Now |
|---|---|---|
| 115 | `thm_forcing_check_name_refl` | renamed, same id: thm_dunaev_pair_refl_conj |
| 116 | `thm_veblen_normal_fixed_point` | renamed, same id: thm_eq_sym_with_ord |
| 117 | `thm_club_intersection_closed` | renamed, same id: thm_union_in_inter_of_union_closed |
| 118 | `thm_fodor_regressive_witness` | thm_exists_exists_swap (240) |
| 119 | `thm_bval_extensionality_witness` | renamed, same id: thm_eq_sym_with_pair_member |
| 120 | `thm_gale_stewart_strategy_exclusivity` | thm_not_and_to_impl_not (241) |
| 121 | `thm_gale_stewart_closed_det_proj` | thm_and_modus_ponens_exists (242) |
| 122 | `thm_borel_determinacy_modus_ponens` | thm_forall_impl_apply (243) |
| 123 | `thm_semigroup_dyson_phillips_step` | thm_binary_rule_apply (244) |
| 124 | `thm_dunaev_list_append_nil_right` | renamed, same id: thm_subclass_union_empty |
| 125 | `thm_family_canonical_record_proj` | renamed, same id: thm_subclass_transfer_pair_member |
| 126 | `thm_yoneda_identity_eval` | thm_and_modus_ponens (245) |
| 127 | `thm_yoneda_roundtrip_id` | renamed, same id: thm_eq_sym_mutual_inverse_values |
| 128 | `thm_kan_extension_adjunction_unit` | thm_and_impl_carry (246) |
| 129 | `thm_schrodinger_feynman_kac_positivity` | renamed, same id: thm_closed_under_composite_value |
| 130 | `thm_lipschitz_regularity_composition` | thm_binary_rule_apply (244) |
| 131 | `thm_dunaev_pair_union_left_distributivity` | thm_or_and_distrib_right (247) |
| 132 | `thm_dunaev_pair_union_right_distributivity` | thm_and_or_distrib_left (248) |
| 133 | `thm_dunaev_pair_intersection_factoring` | thm_and_interchange (249) |
| 134 | `thm_class_difference_union_absorption` | thm_or_both_cases_left (250) |
| 135 | `thm_forall_biconditional_to_conjunction_of_forall` | thm_forall_iff_split (251) |
| 136 | `thm_conjunction_of_forall_to_forall_biconditional` | thm_forall_iff_join (252) |
| 137 | `thm_relational_composition_witness_monotonicity_left` | thm_and_map_left (253) |
| 138 | `thm_relational_composition_witness_monotonicity_right` | thm_and_map_right (254) |
| 139 | `thm_class_symmetric_difference_left_elimination` | thm_xor_elim_left (255) |
| 140 | `thm_class_symmetric_difference_right_elimination` | thm_xor_elim_right (256) |
| 141 | `thm_function_fiber_intersection_disjointness` | thm_modus_ponens_absurd (257) |
| 142 | `thm_image_subclass_transitivity_witness` | thm_and_map_both (258) |
| 143 | `thm_preimage_union_decomposition_witness` | thm_and_or_distrib_left (248) |
| 144 | `thm_equivalence_relation_symmetry_transitivity_step` | thm_impl_then_and_rule (259) |
| 145 | `thm_forall_implication_conjunction_merging` | thm_forall_impl_and_intro (260) |
| 146 | `thm_forall_conjunction_implication_distribution` | thm_forall_impl_trans_through_and (261) |
| 147 | `thm_dunaev_pair_converse_involutive_equivalence` | thm_impl_trans_and (262) |
| 148 | `thm_subclass_antitone_complement_contraposition` | thm_modus_tollens_absurd (263) |
| 149 | `thm_binary_relation_field_membership_introduction` | thm_impl_and_to_two_ors (264) |
| 150 | `thm_universal_subclass_antisymmetry_witness` | renamed, same id: thm_reflexive_pair_on_members |
| 151 | `thm_dunaev_pair_diagonal_subclass_product` | thm_impl_back_and_forth (265) |
| 152 | `thm_preorder_upper_bound_transitivity` | thm_transitive_common_upper_bound (266) |
| 153 | `thm_preorder_lower_bound_transitivity` | thm_transitive_common_lower_bound (267) |
| 154 | `thm_functional_graph_uniqueness_contraposition` | thm_not_conclusion_to_not_and (268) |
| 155 | `thm_injective_graph_uniqueness_contraposition` | thm_not_conclusion_to_not_and (268) |
| 156 | `thm_galois_connection_adjunction_modus_ponens` | thm_impl_chain_apply (269) |
| 157 | `thm_closure_operator_extensivity_idempotence_step` | thm_or_elim_common_goal (270) |
| 158 | `thm_interior_operator_contraction_idempotence_step` | thm_impl_and_intro (271) |
| 159 | `thm_dunaev_pair_filter_upward_closure_intersection` | thm_impl_then_and_rule (259) (via a special case) |
| 160 | `thm_ideal_downward_closure_union` | thm_and_rule_then_rule (272) |
| 161 | `thm_complete_lattice_supremum_least_upper_bound` | thm_member_forall_apply (273) |
| 162 | `thm_complete_lattice_infimum_greatest_lower_bound` | thm_member_forall_apply (273) |
| 163 | `thm_monotone_operator_post_fixed_point_closure` | thm_impl_trans_keep_premise (274) |
| 164 | `thm_well_founded_inductive_heredity_step` | thm_apply_hypothesis (275) |
| 165 | `thm_dunaev_pair_equivalence_quotient_canonical_map` | thm_impl_and_apply_swap (276) |
| 166 | `thm_heyting_implication_modus_ponens_internal` | thm_modus_ponens_then_impl (277) |
| 167 | `thm_heyting_implication_exportation_witness` | thm_curry (278) |
| 168 | `thm_heyting_implication_importation_witness` | thm_uncurry (279) |
| 169 | `thm_dunaev_pair_lexicographic_order_first_branch` | instance of existing thm_a06 |
| 170 | `thm_dunaev_pair_lexicographic_order_second_branch` | instance of existing thm_a07 |
| 171 | `thm_dunaev_pair_lexicographic_irreflexivity_step` | thm_or_both_refuted (280) |
| 172 | `thm_directed_class_upper_bound_pair_witness` | thm_modus_ponens_and (289) (via a special case) |
| 173 | `thm_filtered_class_lower_bound_pair_witness` | thm_modus_ponens_and (289) (via a special case) |
| 174 | `thm_coinitial_subclass_transitivity_witness` | thm_and_modus_ponens (245) (via a special case) |
| 175 | `thm_cofinal_subclass_transitivity_witness` | thm_and_modus_ponens (245) (via a special case) |
| 176 | `thm_boolean_algebra_complement_uniqueness_forward` | thm_disjunctive_syllogism_under_impl (281) |
| 177 | `thm_boolean_algebra_complement_uniqueness_backward` | thm_disjunctive_syllogism_under_impl (281) |
| 178 | `thm_dunaev_pair_pullback_fiber_product_projection_left` | thm_and3_drop_middle (282) |
| 179 | `thm_dunaev_pair_pullback_fiber_product_projection_right` | thm_and3_drop_first (283) |
| 180 | `thm_dunaev_pair_pullback_universal_mediating_pair` | thm_impl_and3_intro (284) |
| 181 | `thm_equalizer_inclusion_fork_commutativity` | thm_impl_and_proj_right (285) |
| 182 | `thm_equalizer_universal_factorization_uniqueness` | thm_impl_trans_three (286) |
| 183 | `thm_pushout_amalgamated_sum_left_injection` | thm_impl_trans_and (262) |
| 184 | `thm_pushout_amalgamated_sum_right_injection` | thm_impl_trans_and (262) |
| 185 | `thm_pushout_cocone_glueing_compatibility` | thm_impl_and_intro (271) |
| 186 | `thm_coequalizer_quotient_fork_commutativity` | thm_impl_trans_and (262) |
| 187 | `thm_coequalizer_universal_mediating_uniqueness` | thm_impl_chain_apply (269) |
| 188 | `thm_exponential_evaluation_beta_reduction_step` | thm_and_modus_ponens (245) (via a special case) |
| 189 | `thm_exponential_transpose_eta_uniqueness_step` | thm_and_right_impl (287) |
| 190 | `thm_subobject_classifier_characteristic_pullback_iff` | instance of existing thm_identity |
| 191 | `thm_lawvere_tierney_topology_idempotence_step` | thm_impl_and_intro_then_rule (288) |
| 192 | `thm_lawvere_tierney_topology_meet_preservation_step` | thm_modus_ponens_and (289) (via a special case) |
| 193 | `thm_monad_left_unit_law_coherence` | thm_impl_trans_and (262) |
| 194 | `thm_monad_right_unit_law_coherence` | thm_impl_trans_and (262) |
| 195 | `thm_monad_associativity_square_coherence` | thm_impl_trans_and (262) |
| 196 | `thm_eilenberg_moore_algebra_unit_coherence` | thm_impl_trans_and (262) |
| 197 | `thm_eilenberg_moore_algebra_multiplication_coherence` | thm_modus_ponens_and (289) |
| 198 | `thm_kleisli_category_identity_left_composition` | thm_impl_trans_and (262) |
| 199 | `thm_yoneda_natural_transformation_evaluation_bijection` | thm_impl_trans_and (262) |
| 200 | `thm_yoneda_embedding_full_faithfulness_isomorphism` | thm_impl_trans_and (262) |
| 201 | `thm_grothendieck_sieve_pullback_stability_step` | thm_modus_ponens_and (289) (via a special case) |
| 202 | `thm_grothendieck_topology_transitivity_step` | thm_modus_ponens_and (289) (via a special case) |
| 203 | `thm_sheaf_matching_family_unique_gluing_step` | thm_impl_trans_and (262) |
| 204 | `thm_abelian_short_exact_kernel_image_coincidence` | instance of existing thm_identity |
| 205 | `thm_spectral_differential_squared_zero_kernel_inclusion` | thm_impl_trans_and (262) |
| 206 | `thm_monoidal_pentagon_associator_coherence_step` | thm_impl_trans_and (262) |
| 207 | `thm_monoidal_triangle_unitor_coherence_step` | thm_impl_trans_and (262) |
| 208 | `thm_symmetric_braiding_involutive_coherence` | thm_impl_trans_and (262) |
| 209 | `thm_tensor_internal_hom_currying_adjunction_step` | thm_impl_trans_and (262) |
| 210 | `thm_day_convolution_coend_wedge_factorization` | thm_impl_trans_and (262) |
| 211 | `thm_extranatural_wedge_dinaturality_square` | thm_impl_trans_and (262) |
| 212 | `thm_categorical_end_universal_wedge_factorization` | thm_impl_trans_and (262) |
| 213 | `thm_categorical_coend_universal_cowedge_factorization` | thm_impl_trans_and (262) |
| 214 | `thm_fubini_iterated_end_interchange_isomorphism` | thm_impl_trans_and (262) |
| 215 | `thm_weighted_limit_enriched_end_representation` | thm_impl_trans_and (262) |
| 216 | `thm_bicategory_two_cell_middle_four_interchange` | thm_impl_trans_and (262) |
| 217 | `thm_eckmann_hilton_two_cell_commutativity` | thm_impl_trans_and (262) (via a special case) |
| 218 | `thm_internal_adjunction_zig_zag_left_triangle` | thm_impl_trans_and (262) |
| 219 | `thm_internal_adjunction_zig_zag_right_triangle` | thm_impl_trans_and (262) |
| 220 | `thm_benabou_bicategory_strictification_coherence` | thm_impl_trans_and (262) |

## 2026-11-24: rule-layer consolidation (workspace_config/CLARITY_PLAN_2026-11-24.md)

| Path | Why | Content now lives in |
|---|---|---|
| `HARDEST_INVARIANTS_REMINDER.md` | duplicated the FACTBOOK; required "STOP and escalate" for any conflict | `FACTBOOK.md` §4, `docs/PRESENTATION_RULES.md` |
| `rules.txt`, `.cursorrules` | old copies of user directives with stale paths and mandatory "Step 0" audits | `/botworkspace/AGENTS.md`, `index/user_directives.html` |
| `instructions.txt` | agent self-instructions describing a superseded Python/ReportLab pipeline with `data/theory_database.json` as source of truth | `PROJECT.dev.md`, `CAKEML_POLYML_GUIDE.md` |
| `TERMINOLOGY_AND_SEMANTICS.md` | overlapped FACTBOOK and glossary | `FACTBOOK.md` §4–§5; unique sections moved to `docs/glossary.md` §11–§12 |
| `PROJECT.md`, `ARCHITECTURE.md` | overviews with obsolete "Variant 1 (1st-Order)" naming and claims about subprojects | `README.md`, `PROJECT.dev.md` |
| `BUGREPORT.md` | October 2026 report of already-resolved items | git history; current issues are in GitLab |
| `question_from_another_ai_process/`, `uncertain_bugs/` | inter-agent notes and unconfirmed bug notes from October 2026 | GitLab issues |
| `probably-outdated/` | files the previous owner marked outdated; not loaded by anything | none |
| `variants/variant2_higher_order/verified_theorems.ML` | stale 93-record copy of `program/mktd3/verified_theorems.ML` (239 records); loaded by nothing | `program/mktd3/verified_theorems.ML` |
| `devsessions/session*.txt` | old session transcripts | none (`devsessions/proof_telemetry.jsonl` is kept) |
| `docs/LOGICAL_VULNERABILITIES_AND_WEAK_PLACES.md`, `docs/MATHEMATICAL_ANALYSIS_AND_OPEN_QUESTIONS.md`, `docs/UNFINISHED_IMPORTANT_TASKS.md`, `docs/CRITICAL_TICKETS_AUDIT_REPORT.md` | October-November 2026 reports with no status tracking. Items verified as fixed were dropped (e.g. the non-injective cardinal order: `def_card_less_eq` now requires `f injective`); unverified items moved to a GitLab carry-over issue | GitLab #8091 (project 3) |
| `docs/STEP_BY_STEP_PROOF_DERIVATIONS_TKT_601.md`, `docs/MKTD1_KERNEL_AUDIT.md` | point-in-time audits with hand-written counts; parts became false (e.g. the V closure lemmas no longer use `VUniverseAx`) | `program/types/*.ML` and the generated `theory_db.json` |
| `docs/ARGON_ARCHITECTURAL_BLUEPRINT_AND_ROADMAP.md`, `docs/architecture_sml_pivot.md`, `docs/metaprogramming_and_code_generation_architecture.md`, `docs/SEMANTICS_AND_NOTATION_DECOUPLING_DRAFT.md` | superseded architecture notes and drafts from October-November 2026 | `README.md`, `PROJECT.dev.md`, `FACTBOOK.md`, `NOTATION.txt`, `docs/PLAN_1..3` |
| `program/approaches/`, `program/DEPRECATED/` | not loaded | moved to `archive/` (not deleted) |
| `docs/AUDIT_2026-11-24_CROSS_REPO_TOP_PROBLEMS.md` (2026-11-25) | point-in-time audit; P1-P3, P5, P7, P8 are fixed, so it described the code wrongly | open items: P9 GitLab #8086 (site), P10 #8089 (foundations), P6 new foundations ticket; P4 is settled by `AGENTS.md` section 6 (`tools/verify_kernels.sh` is the gate) |

`docs/MKTD2_CONSTRUCTIVE_INDEX.md` was renamed `docs/MKTD2_RECORDS.md`: MKTD2 is classical (FACTBOOK §1).

2026-12-04 (#8120): 768 ticket snapshots of closed or never-filed tickets moved from `tickets/` to `archive/tickets/`, and `settickets/` (51 files) to `archive/settickets/`. `tickets/` keeps its README, the snapshots of open GitLab issues and Astra's `local-2026-12-03-*.md` files (triaged "Keep" in ASTRA-10). Later the same day the snapshots of the closed issues #8120 and #8128 followed; the local GitLab server no longer writes snapshots and archives a snapshot when its issue is closed.

2026-12-04 (#8119 step 4): the untrusted toy illustration `IncompletenessMechanization` (lines 18-1443 of `program/incompleteness.ML`, its own formula type, loaded by nothing outside the file, no load-time checks) moved to `archive/incompleteness_toy_illustration_2026-12-04.ML`; the functor `IncompletenessMKTD1KernelFn` stays in `program/incompleteness.ML`.

## 2026-12-04: copies and dead drafts
- `books/output.txt`, `data/theory_db_raw.json`, `data/theory_database.json`, `dist/obelisk_index.html`:
  copies of `generated/mktd1_entries.txt`, `generated/theory_db.json` and `generated/MKTD1/mktd1_entries.html`
  that the export also wrote into this repository. The export no longer writes them; read the site's `generated/`.
- `generated/data/nbg_library.json` (site): copy of `generated/nbg_library.json`; the export deletes it.
- `program/types/outdated_drafts/` (`epyt.ML`, `newesttt.ML`, `outdated_1st_attempt.ML`, README): early
  type-theory drafts, superseded by `program/types/`; nothing loaded them.
- `books/output.pdf`: PDF from the retired Python index pipeline (operator 2026-12-04).
- `tools/unfold_obelisk_to_polyml.py` (now `archive/tools/`), `tests/test_unfolding.py` and
  `tests/test_unfold_runner.py` (now `archive/tests/`), `dist/` (`obelisk_unfolded.ML`,
  `obelisk_index.html`, `nbg_compiler_certificates.lp`): the Python producer of the unfolded SML bundle. The
  bundle has one producer, `program/site/export_certificates_and_bundles.ML`, which writes
  `generated/export/obelisk_unfolded.ML` and now runs in every regeneration (operator 2026-12-04).
- From `program/site/certificate_exporter.ML`: the copies of the Lambdapi, Lean, bundle and README renderers
  and the unused `exportAllToDir`; the file keeps the recursion check report only.
- To `archive/`: `export/cantor_conjecture.p`, `export/morse_kelley.p`, `export/nbg_finite_axioms.p`
  (October TPTP files without readers), `data/sml_kernel_export.json` (read only by the retired Python
  pipeline), `run_afterwards.sh` (pushed the retired `bot0001` worker branch).
- `docs/PURE_SML_GENERATOR_ARCHITECTURE.md`: the plan for moving the site from hand-made pages to the
  SML generators. The move is done; the file had gone stale (hand-written page counts and source line
  numbers, retired outputs such as `item-<num>.html` and `data/theory_db_raw.json`, the removed
  `exportAllToDir`). The rules it stated are in `docs/PRESENTATION_RULES.md`, the commands in
  `PROJECT.dev.md`.
- `docs/REFLECTION_RULES_SOUNDNESS.md` renamed to `docs/REFLECTION_RULES_SIDE_CONDITIONS.md` and
  rewritten: it gave source line numbers, described the conclusion as a quoted formula (before D1),
  used the retired wording "metalevel +1" for strata, and called the rules sound on the ground that
  ℱ is the theory of the intended model. No soundness argument exists yet (QUARANTINED_CLAIMS.md).
- `docs/obelisk_language_specification.md` (November 2026): an early description of the ODL language,
  linked from nowhere. Its examples used `Vec` and `vcons`, which the language does not have, and it
  said that a successful compilation "constitutes machine-checked mathematical proof". The language
  as implemented is described in `docs/bootstrap/BOOTSTRAP.md` and `docs/bootstrap/COMPUTATION_CONTRACT.md`.
- `program/types/entries.ML.prev`, `foundations.ML.prev`, `typetheory.ML.prev` (2026-12-04, #8185):
  untracked copies from 2026-11-06, byte-identical to committed versions (4ec8345, c73ab31); no
  process read them.
- `program/explanation1.txt` (2026-12-10): notes on set-theoretic modelling from March 2024,
  read by nothing; FACTBOOK.md defines the entities.
- `program/code_examples/` (`delayed_comp.ML`, `stlc.ML`, `universal.ML`, `void.ML`; 2026-12-10):
  SML snippets from 2025, loaded by nothing; `stlc.ML` did not parse.
- `program/types/former_definition_names.ML` (2026-12-10): map from the KindCamelCase definition
  names used until 2026-12-05 to their snake_case names, with `register_former_name` in
  `newchecker/06_definitions.ML`; nothing used a former name, and principle 5 forbids such maps.
- `docs/plans/PLAN_6_UNION_AND_CARD_ORDER.md` (2026-12-12): plan to derive UnionSetAx and
  CardLessOrderAx; both are done (`thm_union`; `thm_card_less_order` in
  `program/types/card_order_choice.ML`, the kernel rule is deleted). Levy's union argument, which
  it sketched as unscheduled, is in the git history.
- `tests/soundness_report_2026_11_28/bug1_mktd1_bot.ML`, `bug1_mktd1_void.ML` (2026-12-13): replays of
  the #8109 derivations through the object `VDec`, which is no longer in the language (#8242); the
  regression is `tests/sml_slices/slice_l_soundness_report.ML`.
- `program/libs/counter.ML`, `set.ML`, `hide.ML`, `tagless.ML` (2026-12-13): SML exercises that no file
  loaded; `program/libs/main.ML`: loaded, but nothing called `LibsMain.main`.
- `program/run_afterwards.sh` (2026-12-13): an exact copy of `program/build.sh`, called by nothing;
  `program/tmp/`: an empty folder.
- `program/nbg/nbg_dedukti_exporter.ML`, `program/site/export_dedukti.ML`, `export/*.lp` and the CLI options
  `--emit-lp` and `export-lp` (2026-12-14): text in the syntax of Lambdapi that neither Lambdapi nor
  Dedukti ever read, so it was evidence of nothing.
- `docs/papers/math/same_theorems_five_systems.tex` (2026-12-14): compared all systems in one paper. The
  mathematics is in `docs/papers/math/{basic_theorems,nbg_inside_mk,union_and_size}.tex`, each system's
  versions of the theorems are in the papers of that system. `docs/papers/part_schematic.tex`: now a section of
  `docs/papers/base/equality_and_definitions.tex`, its only user.
- `docs/QUARANTINED_CLAIMS.md` (2026-12-15): listed the claims cut from the front-page section "Theory at
  a Glance", which was itself archived on 2026-12-15 (operator). The open proof obligations it named
  are tickets in `AstraTasks/`.
- `docs/GOAL_ASSESSMENT.txt` (2026-12-15): a dated, hand-written evidence review full of test tallies;
  goal state lives in `GOALS_DETAILED.txt` and generated reports (operator).
- `program/newchecker/README.md` (2026-12-15): hand-written line counts and load timings; how to build
  and load is in `PROJECT.dev.md` and the `.dev.md` files (operator).
- `CAKEML_POLYML_GUIDE.md`, `docs/CAKEML_POLYML_BUNDLE_AND_CERTIFICATES.md` (2026-12-15): restated the
  portable-SML rule (AGENTS.md section 7) with "User Directive" citations and a hand-written audit
  table; the rule's check is `tests/test_unicode_in_source.py` (operator).
- `docs/plans/PLAN_4_BINDERS.md` (2026-12-15): finished (steps A to E, D4 fixed); D4 and D11 are
  described in FACTBOOK and `docs/syntaxes/mktd1_syntax.tex`; its "Later" item is ticket #8257.

## 2026-12-16: `program/` reorganised into one folder per system (#8268)

Every file of `program/` moved with `git mv` (history follows it: `git log --follow`); the old
paths are in earlier revisions. Old folder -> new folder: `newchecker/00-07` and the syntax files
of `types/` -> `mktd1/kernel/`; the rest of `types/` and `incompleteness.ML` -> `mktd1/library/`;
`newchecker/08` -> `mktd1/tactics/`; `newchecker/09, 11, all.ML`, `newchecker.ML` -> `mktd1/main/`;
`newchecker/10` -> `mktd1/site/`; `mktd3/dependent_*` -> `mktd3/kernel/`; `mktd3/library_*` and the
other records -> `mktd3/library/`; `mktd3/mktd2_classification.ML` -> `mktd2/`; `nbg/`, `odl/`,
`compiler/` -> `mktd3/`; `libs/` -> `shared/libs/`; the system-free part of `site/` ->
`shared/html/`, the pages of one system -> `<system>/site/`; `outlines/<s>_sections.txt` ->
`<s>/outline.txt`; `variant_bridge.ML` -> `bridge/`. Layout: `program/README.md`.

- `program/types/Bool.ML`, `PreString.ML`, `Void.ML`: loaded and named by nothing.
- `variants/` (`README.md` of each variant and the folder's own): the two entry points moved,
  `variant1_MKTD1/MKTD1_assistant.ML` -> `program/bridge/bridge_demo.ML` (it runs the bridge, not the
  MKTD1 kernel) and `variant2_higher_order/higher_order_assistant.ML` -> `program/mktd3/assistant.ML`;
  the READMEs repeated FACTBOOK and the module docs and are replaced by `program/<system>/README.md`.
