(* The formulas of definitions and theorems for the entries of the index (entries.ML). No other library uses this one. *)
use "mktd1/theories/dependent_products.mktd1";
use "mktd1/library/pair_projections.ML";
use "mktd1/library/singleton_models.ML";
use "mktd1/library/unique_members.ML";
use "mktd1/library/normal_functions.ML";
use "mktd1/library/ordinal_arithmetic_definitions.ML";
use "mktd1/library/indexed_unions.ML";
use "mktd1/theories/union_closure.mktd1";
use "mktd1/library/stage_laws.ML";
use "mktd1/theories/universe_is_a_stage.mktd1";
use "mktd1/theories/recursion_coherence.mktd1";
use "mktd1/library/von_neumann_step.ML";
use "mktd1/theories/von_neumann_hierarchy.mktd1";
use "mktd1/library/reduced_substitution.ML";
use "mktd1/theories/mktd1_reader.ML";


fun set_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_set_cert;

fun isSet_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_set_cert;

(* def_subclass:
   forall (X:Class) (Y:Class), (X c= Y) <-> forall (a:Class), ((a in X) -> (a in Y)) *)
fun subclass_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_subclass_cert;

(* def_class_eq:
   forall (A:Class) (B:Class), (A = B) <-> ((A c= B) /\ (B c= A)) *)
fun classeq_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_classeq_cert;

(* def_power_class:
   forall (K:Class), Pow(K) = {x | x c= K} *)
fun power_class_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_power_class_cert;

fun isProper_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_proper_class_cert;

fun empty_set_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_empty_set_cert;

fun universal_class_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_universal_class_cert;

fun trans_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_transitive_class_cert;

fun ord_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ordinal_class_cert;

fun on_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_class_of_ordinals_cert;

fun unary_union_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_unary_union_cert;

fun unary_intersection_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_unary_intersection_cert;

fun big_domain_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_big_domain_cert;

fun class_if_then_else_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_class_conditional_cert;

(* The conditionals over types (thm_simple_conditional_true/_false, thm_dependent_conditional_true/
   _false) are theorems derived from rule IfDef since 2026-12-05 (#8183): mktd1/theories/type_conditionals.mktd1. *)

fun value_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_value_at_arg_cert;

fun image_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_relational_image_cert;

fun is_singleton_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_is_singleton_cert;

val is_singleton_def_entry_fm = is_singleton_def_fm;

fun set_valued_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_set_valued_cert;

val is_set_valued_def_entry_fm = set_valued_def_fm;

fun has_concentrated_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_has_concentrated_cert;

fun flat_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_flat_cert;

val flat_def_entry_fm = flat_def_fm;

fun family_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_family_cert;

val family_def_entry_fm = family_def_fm;

fun class_function_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_class_function_cert;

val class_function_def_entry_fm = class_function_def_fm;

fun injective_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_injective_cert;

val injective_def_entry_fm = injective_def_fm;

fun class_injection_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_class_injection_cert;

fun function_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_function_cert;

val function_def_entry_fm = function_def_fm;

fun semi_singleton_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_semi_singleton_cert;

fun sss_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_sss_cert;

(* thm_pi_predicate_model removed 2026-12-10: superseded by thm_dependent_product_characterization
   (f in Pi(B) <-> f function /\ FamIn(f, B)), proved in dependent_products.mktd1. *)

fun lesseq_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_card_lesseq_cert;

fun card_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_cardinality_cert;

fun less_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_card_less_cert;

fun hereditary_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_hereditary_class_cert;

fun powerful_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_powerful_class_cert;

fun pairful_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_pairful_class_cert;

fun tight_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_tight_class_cert;

fun singleton_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_singleton_cert;

val singleton_def_entry_fm = singleton_def_fm;

fun upair_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_upair_cert;

fun natural_number_models_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_natural_number_models_cert;

fun mark_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_mark_cert;

fun binunion_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_binunion_cert;

val binary_union_def_entry_fm = binunion_def_fm;

fun bininter_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_bininter_cert;

val binary_inter_def_entry_fm = bininter_def_fm;

fun ind_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_inductive_class_cert;

fun omega_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_omega_cert;

fun isCard_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_is_cardinal_cert;

fun class_preuniverse_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_class_preuniverse_cert;

fun class_universe_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_class_universe_cert;

fun dunaev_opair_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_dunaev_opair_cert;

fun v_universe_thm_entry_fm () : Truth.Expression =
  let
    open GlobVar
  in
    EInject (HPClassUniverse (EInject (CHSets)))
  end;

fun set0_def_entry_fm () = PedestalDefinitions.def_formula def_set0_cert;
fun set1_def_entry_fm () = PedestalDefinitions.def_formula def_set1_cert;
fun set2_def_entry_fm () = PedestalDefinitions.def_formula def_set2_cert;

fun successor_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_successor_cert;

fun normal_ord_func_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_normal_ord_func_cert;

fun ord_fixed_point_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_fixed_point_cert;

fun veblen_fixed_point_prop_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_veblen_fixed_point_prop_cert;

fun ord_add_laws_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_add_laws_cert;

fun ord_mul_laws_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_mul_laws_cert;

fun ord_exp_laws_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_exp_laws_cert;

fun ord_add_graph_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_add_graph_cert;

fun ord_mul_graph_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_mul_graph_cert;

fun ord_exp_graph_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_ord_exp_graph_cert;

fun at_most_one_member_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_at_most_one_member_cert;

fun exists_unique_member_def_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_exists_unique_member_cert;

fun maps_into_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_maps_into_cert;

fun limit_ord_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_limit_ord_cert;

fun indexed_union_closed_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_indexed_union_closed_cert;

fun v_stage_laws_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_v_stage_laws_cert;

fun v_stage_graph_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_v_stage_graph_cert;

fun set_rank_laws_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_rank_laws_cert;

fun set_rank_graph_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_rank_graph_cert;

val step0_universe_inter_on_ord_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_universe_inter_on_is_ordinal");

val step1a_union_closed_from_indexed_union_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "lem_union_closed_from_identity_witness");

val step1c_kappa_is_limit_ord_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_universe_inter_on_is_limit_ordinal");

val step2_v_kappa_sub_u_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_von_neumann_stage_sub_universe");

val step3_u_sub_v_kappa_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_universe_sub_von_neumann_stage");

val universe_eq_canonical_v_inter_on_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_universe_eq_von_neumann_stage_inter_on");

fun tagged_projection_def_entry_fm () = PedestalDefinitions.def_formula def_tagged_projection_cert;
fun first_projection_def_entry_fm () = PedestalDefinitions.def_formula def_pr1_cert;
fun second_projection_def_entry_fm () = PedestalDefinitions.def_formula def_pr2_cert;

fun family_equality_over_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_family_equality_over_cert;

fun family_membership_over_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_family_membership_over_cert;

fun family_equality_def_entry_fm () = PedestalDefinitions.def_formula def_family_equality_cert;
fun family_membership_def_entry_fm () = PedestalDefinitions.def_formula def_family_membership_cert;

fun graph_agreement_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_graph_agreement_cert;

fun recursion_solution_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_recursion_solution_cert;

fun domain_restriction_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_domain_restriction_cert;

fun transfinite_approx_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_transfinite_approx_cert;

fun recursion_law_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_recursion_law_cert;

fun approximation_on_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_approximation_on_cert;

fun transfinite_rec_graph_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_transfinite_rec_graph_cert;

fun von_neumann_step_g_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_von_neumann_step_g_cert;

val transfinite_approx_coherence_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_transfinite_approx_coherence");

val transfinite_recursion_equation_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_transfinite_recursion_equation");

val transfinite_recursion_uniqueness_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_transfinite_recursion_uniqueness");

val von_neumann_hierarchy_by_recursion_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm (Mktd1Reader.theorem "thm_von_neumann_hierarchy_by_transfinite_recursion");

fun reduced_var_subst_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_reduced_var_subst_cert;

val reduced_var_subst_laws_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_reduced_var_subst_laws;
