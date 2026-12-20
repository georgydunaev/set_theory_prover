(**
  program/mktd1/library/entry_proofs.ML -- the proof term of every index entry, as a typed value.

  [WHY] Until 2026-11-28 the "Proof Term" column of the generated pages was a hand-written
  string per entry (prf_constructor_table in MKTD1_html_generator.ML). A string is not type-checked:
  about forty rows named the formula or class constructor being defined instead of a proof
  (def_is_proper_class showed "TpProper (X)", the predicate itself) or proof constructors the kernel had
  retired (PTransDef_prf, PUniverseDef_prf, ...). Here every proof is a value of type Thm, so a
  formula constructor in its place is a compile-time type error, and check_all (run when this
  file is loaded) compares every statement with the entry formula. The generators only print
  these values.

  Loaded by mktd1/library/demo.ML right after mktd1/library/entries.ML.
**)

structure EntryProofs =
struct
  (* Why an entry has no proof term. A fixed list, so that no free text can stand in for a
     proof. *)
  datatype no_proof_reason =
      Metatheorem        (* a statement (prefix Stm): holds by the definition of F, not a kernel rule *)
    | NotLinked          (* a stated theorem whose kernel proof is not linked yet *)
    | WitnessDiffers     (* the linked kernel proof states something else (GitLab #8101) *)

  datatype entry_proof =
      Proved of Thm      (* a kernel proof whose statement is exactly (F, [] |- entry formula) *)
    | Rule of Thm        (* an inference rule: a checked instance; its root is the rule's node *)
    | NoProof of no_proof_reason

  local
    open GlobVar
    val c0 = Ctx_EQuote (XCtx [])
    (* the formula metavariables 𝛂, 𝛃, 𝛄 of the propositional axiom entries (mktd1/library/foundations.ML) *)
    val A = EAnti (EVar valpha)
    val B = EAnti (EVar vbeta)
    val C = EAnti (EVar vgamma)
    val top = EInject (HP TpTop)
    fun lv v = v
    fun fimp (a, b) = EInject (HP (TpImpl (a, b)))
    fun fand (a, b) = EInject (HP (TpAnd (a, b)))
    fun fiff (a, b) = EInject (HP (TpIff (a, b)))
    fun fin (a, b) = EInject (HP (TpIn (a, b)))
    val vz_lower = zero_name "z"

    (* thm_iff_conjunction states (a <-> b) <-> ((a -> b) /\ (b -> a)). iff_elim2 and iff_elim1
       (mktd1/main/09_entries.ML, from the axioms IffFwd, IffBwd, IffIntro) give the two
       implications, and IffIntro joins them. *)
    fun iff_def_derived () : Thm =
      let
        val I = fiff (A, B)
        val R = fand (fimp (A, B), fimp (B, A))
      in
        SeqKit.mp (SeqKit.mp (IffIntro I R) (iff_elim2 A B)) (iff_elim1 A B)
      end

    (* Extensionality, forall X Y ((forall z (z in X <-> z in Y)) -> X = Y): the kernel has no
       extensionality axiom; it follows from def_class_eq and def_subclass. *)
    fun extensionality_derived () : Thm =
      let
        val X = EVar vX
        val Y = EVar vY
        val z = EVar vz_lower
        val H = SeqKit.Fa vz_lower (fiff (fin (z, X), fin (z, Y)))
        val gl = [H]
        fun half (P, Q, dir) =
          let
            val g2 = fin (z, P) :: gl
            val iffz = SeqKit.allE (SeqKit.hyp g2 H) [z]
          in
            SeqKit.subI P Q vz_lower (dir iffz (SeqKit.hyp g2 (fin (z, P))))
          end
      in
        SeqKit.allI vX (SeqKit.allI vY
          (SeqKit.impI (SeqKit.eqI (half (X, Y, SeqKit.fwd)) (half (Y, X, SeqKit.bwd)))))
      end
  in
    (* Theorems: the library proof of each stated theorem. *)
    fun theorem_witness (ename: string) : Thm option =
      case ename of
      "thm_empty_set_is_subclass"        => SOME thm_emptyset_subclass_all
    | "axm_tarski_universes"           => SOME (Thm.TarskiAx ())
    | "thm_unordered_set_pair" => SOME (Mktd1Reader.theorem "thm_unordered_set_pair")
    | "thm_in_own_successor_cardinal" => SOME thm_in_own_successor_cardinal
    | "thm_on_member_subclass" => SOME thm_on_member_subclass
    | "thm_burali_forti_on_proper" => SOME thm_burali_forti_on_proper
    | "thm_set_in_universal_class" => SOME thm_set_in_universal_class
    | "thm_v_is_proper_class" => SOME thm_v_is_proper_class
    | "thm_not_in_self" => SOME thm_not_in_self
    | "thm_power_member_subclass" => SOME thm_power_member_subclass
    | "thm_singleton_is_set" => SOME (Mktd1Reader.theorem "thm_singleton_is_set")
    | "thm_class_function_agreement" => SOME thm_class_function_agreement
    | "thm_approx_coherence_on_overlap" => SOME thm_approx_coherence_on_overlap
    | "thm_approximation_unique" => SOME thm_approximation_unique
    | "thm_recursion_graph_unique" => SOME thm_recursion_graph_unique
    | "thm_set_by_ordinal_injection_bounds" => SOME (Mktd1Reader.theorem "thm_set_by_ordinal_injection_bounds")
    | "thm_set_image" => SOME thm_set_image
    | "thm_set_restriction" => SOME thm_set_restriction
    | "thm_set_domain" => SOME thm_set_domain
    | "thm_dependent_type_sizes" => SOME thm_dependent_type_sizes
    | "thm_dependent_product_characterization" => SOME thm_dependent_product_characterization
    | "thm_dependent_product_abstraction" => SOME thm_dependent_product_abstraction
    | "thm_empty_recursion_approximation" => SOME (Mktd1Reader.theorem "thm_empty_recursion_approximation")
    | "thm_successor_recursion_approximation" => SOME thm_successor_recursion_approximation
    | "thm_set1_singleton" => SOME thm_set1_singleton
    | "thm_set2_pair" => SOME thm_set2_pair
    | "thm_numeral_tags_distinct" => SOME thm_numeral_tags_distinct
    | "thm_limit_recursion_approximation" => SOME thm_limit_recursion_approximation
    | "thm_ordinal_recursion_approximation" => SOME thm_ordinal_recursion_approximation
    | "thm_transfinite_recursion" => SOME thm_transfinite_recursion
    | "thm_von_neumann_stage_graph_is_class_function" => SOME thm_von_neumann_stage_graph_is_class_function
    | "thm_von_neumann_stage_graph_laws" => SOME thm_von_neumann_stage_graph_laws
    | "thm_every_set_in_von_neumann_stage" => SOME thm_every_set_in_von_neumann_stage
    | "thm_set_rank_graph_is_class_function" => SOME thm_set_rank_graph_is_class_function
    | "thm_set_rank_is_least_stage" => SOME thm_set_rank_is_least_stage
    | "thm_set_rank_graph_laws" => SOME thm_set_rank_graph_laws
    | "thm_set_rank_emptyset" => SOME thm_set_rank_emptyset
    | "thm_set_rank_singleton" => SOME thm_set_rank_singleton
    | "thm_set_rank_one" => SOME thm_set_rank_one
    | "thm_set_rank_two" => SOME thm_set_rank_two
    | "thm_class_universe_indexed_union_closed" => SOME thm_class_universe_indexed_union_closed
    | "thm_class_universe_eq_von_neumann_stage" => SOME thm_class_universe_eq_von_neumann_stage
    | "thm_hf_not_class_universe" => SOME thm_hf_not_class_universe
    | "thm_cardinality_injects" => SOME thm_cardinality_injects
    | "thm_universe_injects_into_ordinals" => SOME thm_universe_injects_into_ordinals
    | "thm_card_less_order" => SOME thm_card_less_order
    | "thm_cardinality_sub_ordinals" => SOME thm_cardinality_sub_ordinals
    | "thm_class_le_iff_cardinality_sub" => SOME thm_class_le_iff_cardinality_sub
    | "thm_cantor_bernstein" => SOME thm_cantor_bernstein
    | "thm_cardinality_eq_iff" => SOME thm_cardinality_eq_iff
    | "thm_cardinality_idempotent" => SOME thm_cardinality_idempotent
    | "thm_cardinal_iff_own_cardinality" => SOME thm_cardinal_iff_own_cardinality
    | "thm_cardinality_is_cardinal" => SOME thm_cardinality_is_cardinal
    | "thm_set_cardinality_in_on" => SOME thm_set_cardinality_in_on
    | "thm_class_size_comparable" => SOME thm_class_size_comparable
    | "thm_class_less_iff_cardinality_member" => SOME thm_class_less_iff_cardinality_member
    | "thm_smaller_class_is_set" => SOME thm_smaller_class_is_set
    | "thm_cardinal_induction" => SOME thm_cardinal_induction
    | "thm_induction_on_set_size" => SOME thm_induction_on_set_size
    | "thm_least_size_member" => SOME thm_least_size_member
    | "thm_cantor_no_injection" => SOME thm_cantor_no_injection
    | "thm_cantor" => SOME thm_cantor
    | "thm_class_injects_into_power_class" => SOME thm_class_injects_into_power_class
    | "thm_proper_classes_same_cardinality" => SOME thm_proper_classes_same_cardinality
    | "thm_proper_power_class_same_cardinality" => SOME thm_proper_power_class_same_cardinality
    | "thm_no_largest_set_size" => SOME thm_no_largest_set_size
    | "thm_set_cardinals_proper" => SOME thm_set_cardinals_proper
    | "thm_power_class_monotone" => SOME thm_power_class_monotone
    | "thm_power_class_cardinality_cong" => SOME thm_power_class_cardinality_cong
    | "thm_successor_cardinal_ordinal" => SOME thm_successor_cardinal_ordinal
    | "thm_successor_cardinal_set" => SOME thm_successor_cardinal_set
    | "thm_successor_cardinal_in_on" => SOME thm_successor_cardinal_in_on
    | "thm_successor_cardinal_is_cardinal" => SOME thm_successor_cardinal_is_cardinal
    | "thm_successor_cardinal_of_proper_class" => SOME thm_successor_cardinal_of_proper_class
    | "thm_set_less_than_successor_cardinal" => SOME thm_set_less_than_successor_cardinal
    | "thm_successor_cardinal_least" => SOME thm_successor_cardinal_least
    | "thm_less_iff_successor_cardinal_le" => SOME thm_less_iff_successor_cardinal_le
    | "thm_less_successor_cardinal_iff" => SOME thm_less_successor_cardinal_iff
    | "thm_pair_in_class_product" => SOME thm_pair_in_class_product
    | "thm_class_product_set" => SOME thm_class_product_set
    | "thm_class_product_monotone" => SOME thm_class_product_monotone
    | "thm_class_product_cardinality_cong" => SOME thm_class_product_cardinality_cong
    | "thm_class_product_commutative" => SOME thm_class_product_commutative
    | "thm_class_product_associative" => SOME thm_class_product_associative
    | "thm_class_injects_into_product" => SOME thm_class_injects_into_product
    | "thm_class_product_singleton" => SOME thm_class_product_singleton
    | "thm_class_product_empty" => SOME thm_class_product_empty
    | "thm_class_product_proper" => SOME thm_class_product_proper
    | "thm_class_sum_set" => SOME thm_class_sum_set
    | "thm_class_sum_monotone" => SOME thm_class_sum_monotone
    | "thm_class_sum_cardinality_cong" => SOME thm_class_sum_cardinality_cong
    | "thm_class_sum_commutative" => SOME thm_class_sum_commutative
    | "thm_class_sum_associative" => SOME thm_class_sum_associative
    | "thm_class_sum_empty" => SOME thm_class_sum_empty
    | "thm_exhaustion_by_rank" => SOME thm_exhaustion_by_rank
    | "thm_product_injects_into_ordinal_product" => SOME thm_product_injects_into_ordinal_product
    | "thm_omega_closed_under_sum" => SOME thm_omega_closed_under_sum
    | "thm_omega_closed_under_product" => SOME thm_omega_closed_under_product
    | "thm_infinite_ordinal_square" => SOME thm_infinite_ordinal_square
    | "thm_infinite_class_square" => SOME thm_infinite_class_square
    | "thm_infinite_class_product" => SOME thm_infinite_class_product
    | "thm_infinite_class_sum" => SOME thm_infinite_class_sum
    | "thm_infinite_class_union" => SOME thm_infinite_class_union
    | "thm_infinite_union_bound" => SOME thm_infinite_union_bound
    | "thm_countable_union" => SOME thm_countable_union
    | "thm_successor_cardinal_regular" => SOME thm_successor_cardinal_regular
    | "thm_functions_agreeing_sub" => SOME thm_functions_agreeing_sub
    | "thm_functions_extensional" => SOME thm_functions_extensional
    | "thm_power_class_injects_into_functions" => SOME thm_power_class_injects_into_functions
    | "thm_functions_inject_into_power_of_square" => SOME thm_functions_inject_into_power_of_square
    | "thm_infinite_functions_cardinality" => SOME thm_infinite_functions_cardinality
    | "thm_koenig" => SOME thm_koenig
    | "thm_koenig_cofinality" => SOME thm_koenig_cofinality
    | "thm_functions_monotone_values" => SOME thm_functions_monotone_values
    | "thm_functions_monotone_domain" => SOME thm_functions_monotone_domain
    | "thm_functions_size_cong" => SOME thm_functions_size_cong
    | "thm_functions_into_product" => SOME thm_functions_into_product
    | "thm_functions_on_product" => SOME thm_functions_on_product
    | "thm_functions_on_sum" => SOME thm_functions_on_sum
    | "thm_two_valued_functions" => SOME thm_two_valued_functions
    | "thm_cardinal_induction_by_cases" => SOME thm_cardinal_induction_by_cases
    | "thm_limit_cardinal_closed" => SOME thm_limit_cardinal_closed
    | "thm_functions_into_successor_bounded" => SOME thm_functions_into_successor_bounded
    | "thm_hausdorff_formula" => SOME thm_hausdorff_formula
    | "thm_aleph_power" => SOME thm_aleph_power
    | "thm_aleph_sequence_exists" => SOME thm_aleph_sequence_exists
    | "thm_aleph_is_cardinal" => SOME thm_aleph_is_cardinal
    | "thm_aleph_strictly_increasing" => SOME thm_aleph_strictly_increasing
    | "thm_infinite_cardinal_is_aleph" => SOME thm_infinite_cardinal_is_aleph
    | "thm_closed_class_is_tight" => SOME thm_closed_class_is_tight
    | "thm_class_universe_iff_grothendieck" => SOME thm_class_universe_iff_grothendieck
    | "thm_class_universe_cardinality" => SOME thm_class_universe_cardinality
    | "thm_class_universe_strong_limit" => SOME thm_class_universe_strong_limit
    | "thm_class_universe_regular" => SOME thm_class_universe_regular
    | "thm_inaccessible_above_ordinal" => SOME thm_inaccessible_above_ordinal
    | "thm_inaccessible_stage_is_class_universe" => SOME thm_inaccessible_stage_is_class_universe
    | "thm_class_universe_cardinality_inaccessible" => SOME thm_class_universe_cardinality_inaccessible
    | "thm_ordinal_iteration_solution" => SOME thm_ordinal_iteration_solution
    | "thm_ordinal_iteration_in_on" => SOME thm_ordinal_iteration_in_on
    | "thm_ordinal_iteration_members" => SOME thm_ordinal_iteration_members
    | "thm_ordinal_sum_in_on" => SOME thm_ordinal_sum_in_on
    | "thm_ordinal_sum_members" => SOME thm_ordinal_sum_members
    | "thm_ordinal_sum_zero" => SOME thm_ordinal_sum_zero
    | "thm_ordinal_zero_sum" => SOME thm_ordinal_zero_sum
    | "thm_ordinal_sum_successor" => SOME thm_ordinal_sum_successor
    | "thm_ordinal_sum_one" => SOME thm_ordinal_sum_one
    | "thm_ordinal_sum_limit" => SOME thm_ordinal_sum_limit
    | "thm_ordinal_sum_right_monotone" => SOME thm_ordinal_sum_right_monotone
    | "thm_ordinal_sum_reflects_order" => SOME thm_ordinal_sum_reflects_order
    | "thm_ordinal_sum_left_cancellation" => SOME thm_ordinal_sum_left_cancellation
    | "thm_ordinal_sum_left_monotone" => SOME thm_ordinal_sum_left_monotone
    | "thm_ordinal_sum_contains_left" => SOME thm_ordinal_sum_contains_left
    | "thm_ordinal_sum_contains_right" => SOME thm_ordinal_sum_contains_right
    | "thm_ordinal_sum_associative" => SOME thm_ordinal_sum_associative
    | "thm_ordinal_sum_is_limit" => SOME thm_ordinal_sum_is_limit
    | "thm_ordinal_subtraction" => SOME thm_ordinal_subtraction
    | "thm_ordinal_product_in_on" => SOME thm_ordinal_product_in_on
    | "thm_ordinal_product_one_step" => SOME thm_ordinal_product_one_step
    | "thm_ordinal_product_members" => SOME thm_ordinal_product_members
    | "thm_ordinal_product_zero" => SOME thm_ordinal_product_zero
    | "thm_ordinal_zero_product" => SOME thm_ordinal_zero_product
    | "thm_ordinal_product_successor" => SOME thm_ordinal_product_successor
    | "thm_ordinal_product_one" => SOME thm_ordinal_product_one
    | "thm_ordinal_one_product" => SOME thm_ordinal_one_product
    | "thm_ordinal_product_limit" => SOME thm_ordinal_product_limit
    | "thm_ordinal_product_right_monotone" => SOME thm_ordinal_product_right_monotone
    | "thm_ordinal_product_right_weakly_monotone" => SOME thm_ordinal_product_right_weakly_monotone
    | "thm_ordinal_product_left_monotone" => SOME thm_ordinal_product_left_monotone
    | "thm_ordinal_product_left_cancellation" => SOME thm_ordinal_product_left_cancellation
    | "thm_ordinal_product_contains_right" => SOME thm_ordinal_product_contains_right
    | "thm_ordinal_product_distributive" => SOME thm_ordinal_product_distributive
    | "thm_ordinal_product_associative" => SOME thm_ordinal_product_associative
    | "thm_ordinal_product_is_limit" => SOME thm_ordinal_product_is_limit
    | "thm_ordinal_division" => SOME thm_ordinal_division
    | "thm_ordinal_division_unique" => SOME thm_ordinal_division_unique
    | "thm_ordinal_power_in_on" => SOME thm_ordinal_power_in_on
    | "thm_ordinal_power_one_step" => SOME thm_ordinal_power_one_step
    | "thm_ordinal_power_zero" => SOME thm_ordinal_power_zero
    | "thm_ordinal_power_successor" => SOME thm_ordinal_power_successor
    | "thm_ordinal_power_one" => SOME thm_ordinal_power_one
    | "thm_ordinal_one_power" => SOME thm_ordinal_one_power
    | "thm_ordinal_power_limit" => SOME thm_ordinal_power_limit
    | "thm_ordinal_power_right_weakly_monotone" => SOME thm_ordinal_power_right_weakly_monotone
    | "thm_ordinal_power_right_monotone" => SOME thm_ordinal_power_right_monotone
    | "thm_ordinal_power_left_monotone" => SOME thm_ordinal_power_left_monotone
    | "thm_ordinal_power_left_cancellation" => SOME thm_ordinal_power_left_cancellation
    | "thm_ordinal_power_contains_exponent" => SOME thm_ordinal_power_contains_exponent
    | "thm_ordinal_power_of_sum" => SOME thm_ordinal_power_of_sum
    | "thm_ordinal_power_of_product" => SOME thm_ordinal_power_of_product
    | "thm_ordinal_power_is_limit" => SOME thm_ordinal_power_is_limit
    | "thm_class_injects_into_sum" => SOME thm_class_injects_into_sum
    | "thm_union_injects_into_sum" => SOME thm_union_injects_into_sum
    | "thm_class_product_distributive" => SOME thm_class_product_distributive
    | "thm_universal_class_is_tight" => SOME thm_universal_class_is_tight
    | "thm_union"                     => SOME thm_union_set_from_tarski
    | "thm_simple_conditional_true"     => SOME (Mktd1Reader.theorem "thm_simple_conditional_true")
    | "thm_simple_conditional_false"    => SOME (Mktd1Reader.theorem "thm_simple_conditional_false")
    | "thm_dependent_conditional_true"  => SOME (Mktd1Reader.theorem "thm_dependent_conditional_true")
    | "thm_dependent_conditional_false" => SOME (Mktd1Reader.theorem "thm_dependent_conditional_false")
    | "thm_intensionality"            => SOME thm_3_11_intensionality
    | "thm_ordinals_is_ordinal"         => SOME thm_on_is_ordinal
    | "thm_family_evaluation"          => SOME thm_3_37_family_eval_when_defined
    | "thm_sigma_model"                => SOME thm_3_38_sigma_model
    | "thm_projections_of_pair"         => SOME thm_projections_of_pair
    | "thm_dependent_sum_pairs"         => SOME thm_sigma_pair
    | "thm_dependent_sum_projections"   => SOME thm_sigma_proj
    | "thm_evaluation_at_unique_pair"    => SOME thm_eval_unique_pair
    | "thm_dependent_product_application" => SOME thm_pi_app
    | "thm_dependent_product_lambda"    => SOME thm_pi_lambda
    | "thm_dependent_product_extensionality" => SOME thm_pi_ext
    | "thm_m_root" => SOME thm_m_root
    | "thm_m_branch" => SOME thm_m_branch
    | "thm_m_bisimulation" => SOME thm_m_bisimulation
    | "thm_w_type_recursion" => SOME thm_w_type_recursion
    | "thm_w_type_recursion_unique" => SOME thm_w_type_recursion_unique
    | "thm_m_corecursion" => SOME thm_m_corecursion
    | "thm_m_corecursion_unique" => SOME thm_m_corecursion_unique
    | "thm_w_type_introduction"         => SOME thm_w_intro
    | "thm_w_type_induction"            => SOME thm_w_induction
    | "thm_w_type_inversion"            => SOME thm_w_inversion
    | "thm_universal_class_inductive"   => SOME thm_3_58_v_inductive
    | "thm_omega_inductive"            => SOME thm_3_59_omega_inductive
    | "thm_ordinals_inductive"         => SOME thm_3_60_on_inductive
    | "thm_omega_transitive"           => SOME thm_3_61_omega_transitive
    | "thm_omega_ordinal"              => SOME thm_3_62_omega_ordinal
    | "thm_omega_in_ordinals"           => SOME thm_3_63_omega_in_on
    | "thm_omega_cardinal"             => SOME thm_3_65_omega_cardinal
    | "thm_subclass_implies_card_less_eq" => SOME thm_subclass_implies_card_less_eq
    | "thm_card_le_implies_cardinal_le" => SOME lem_card_le_implies_cardinal_le
    | "thm_card_less_eq_transitive" => SOME thm_card_less_eq_transitive
    | "thm_set_from_injection_into_set" => SOME thm_set_from_injection_into_set
    | "thm_proper_class_iff_cardinality_ordinals" => SOME thm_proper_class_iff_cardinality_ordinals
    | "thm_cardinality_of_universal_class" => SOME (Mktd1Reader.theorem "thm_cardinality_of_universal_class")
    | "thm_set_less_than_universal_class" => SOME (Mktd1Reader.theorem "thm_set_less_than_universal_class")
    | "thm_universal_tightness_iff_proper_class_injections" => SOME (Mktd1Reader.theorem "thm_universal_tightness_iff_proper_class_injections")
    | "thm_universal_tightness_implies_ordinal_injection" => SOME (Mktd1Reader.theorem "thm_universal_tightness_implies_ordinal_injection")
    | "thm_tightness_implies_union" => SOME thm_tightness_implies_union
    | "thm_union_iff_tightness" => SOME thm_union_iff_tightness
    | "thm_epsilon_induction_iff_regularity" => SOME (Mktd1Reader.theorem "thm_epsilon_induction_iff_regularity")
    | "thm_regularity" => SOME (Mktd1Reader.theorem "thm_regularity")
    | "thm_ordinals_cardinal"          => SOME (Mktd1Reader.theorem "thm_ordinals_cardinal")
    | "thm_universal_class_not_cardinal" => SOME thm_3_67_v_not_cardinal
    | "thm_universal_class_is_class_universe"  => SOME thm_universal_class_is_class_universe
    | "thm_transitive_class_induction"  => SOME thm_3_71_transitive_class_induction
    | "thm_dunaev_first_projection"     => SOME thm_dunaev_first_projection
    | "thm_dunaev_second_projection"    => SOME thm_dunaev_second_projection
    | "thm_dunaev_opair_injective" => SOME thm_dunaev_opair_injective
    | "thm_universe_inter_on_is_ordinal"  => SOME thm_step0_universe_inter_on_is_ordinal
    | "thm_omega_not_class_preuniverse" => SOME thm_omega_not_class_preuniverse
    | "thm_empty_limit_ordinal" => SOME thm_empty_limit_ordinal
    | "thm_card_less_eq_iff_injection_on_superdomain" => SOME thm_card_less_eq_iff_injection_on_superdomain
    | "thm_identity_class_function" => SOME thm_identity_class_function
    | "thm_universe_union_closed_from_indexed_union" => SOME thm_universe_union_closed_from_indexed_union
    | "thm_transitive_successor_sub_power" => SOME thm_transitive_successor_sub_power
    | "thm_class_comprehension_at_class" => SOME thm_class_comprehension_at_class
    | "thm_exists_via_epsilon" => SOME thm_exists_via_epsilon
    | "thm_forall_via_epsilon" => SOME thm_forall_via_epsilon
    | "thm_exists_via_class_epsilon" => SOME thm_exists_via_class_epsilon
    | "thm_forall_via_class_epsilon" => SOME thm_forall_via_class_epsilon
    | "thm_von_neumann_stage_zero" => SOME thm_von_neumann_stage_zero
    | "thm_von_neumann_stage_successor" => SOME thm_von_neumann_stage_successor
    | "thm_von_neumann_stage_limit" => SOME thm_von_neumann_stage_limit
    | "thm_universe_inter_on_is_limit_ordinal" => SOME thm_step1c_kappa_is_limit_ord
    | "thm_von_neumann_stage_sub_universe" => SOME thm_step2_v_kappa_sub_u
    | "thm_universe_sub_von_neumann_stage" => SOME thm_step3_u_sub_v_kappa
    | "thm_universe_eq_von_neumann_stage_inter_on" => SOME thm_universe_eq_canonical_v_inter_on
    | "thm_transfinite_approx_coherence" => SOME thm_transfinite_approx_coherence
    | "thm_transfinite_recursion_equation" => SOME thm_transfinite_recursion_equation
    | "thm_transfinite_recursion_uniqueness" => SOME thm_transfinite_recursion_uniqueness
    | "thm_von_neumann_hierarchy_by_transfinite_recursion" => SOME thm_von_neumann_hierarchy_by_recursion
    | "thm_reduced_var_subst_laws"       => SOME thm_reduced_var_subst_laws
    (* [WHY] these two rest on the unchecked postulates thm_loeb and thm_second_incompleteness
       (kernel allowlist). *)
    | "thm_loeb"                      => SOME IncompletenessMKTD1Kernel.thm_5_01_loeb
    | "thm_second_incompleteness"      => SOME IncompletenessMKTD1Kernel.thm_5_02_second_incompleteness
      | _ => NONE

    (* Axioms: the kernel axiom constructor, closed by generalisation where the entry states the
       closed formula; and the derivations above. *)
    fun axiom_witness (ename: string) : Thm option =
      case ename of
          "axm_prop_weakening"      => SOME Thm.A1_closed
        | "axm_prop_frege"          => SOME Thm.A2_closed
        | "axm_prop_conj_left"       => SOME Thm.A3_closed
        | "axm_prop_conj_right"      => SOME Thm.A4_closed
        | "axm_prop_conj_intro"      => SOME Thm.A5_closed
        | "axm_prop_disj_left"       => SOME Thm.A6_closed
        | "axm_prop_disj_right"      => SOME Thm.A7_closed
        | "axm_prop_disj_elim"       => SOME Thm.A8_closed
        | "axm_prop_neg_elim"        => SOME Thm.A9_closed
        | "axm_prop_neg_intro"       => SOME Thm.A10_closed
        | "axm_prop_ex_falso"        => SOME Thm.A11_closed
        | "axm_prop_excluded_middle" => SOME Thm.A12_closed
        | "axm_prop_verum"          => SOME Thm.A13_closed
        | "axm_prop_iff_forward"   => SOME Thm.IffFwd_closed
        | "axm_prop_iff_backward"  => SOME Thm.IffBwd_closed
        | "axm_prop_iff_intro"     => SOME Thm.IffIntro_closed
        | "thm_iff_conjunction"    => SOME (iff_def_derived ())
        | "axm_discourse_non_empty"  => SOME Thm.A0_closed
        | "axm_equal_elements"       => SOME Thm.EqElemAx_closed
        | "axm_size_limitation_elim"  => SOME Thm.SizeLimElimAx_closed
        | "axm_size_limitation_intro" => SOME Thm.SizeLimIntroAx_closed
        | "axm_comprehension_elim"   => SOME (Thm.ComprElimAx_closed vx)
        | "axm_comprehension_intro"  => SOME (Thm.ComprIntroAx_closed vx)
        | "thm_class_comprehension"  => SOME (ComprIff_derived vx)
        | "thm_left_in_sound"        => SOME LeftInSound_closed
        | "thm_right_in_sound"       => SOME RightInSound_closed
        | "thm_extensionality"     => SOME (extensionality_derived ())
        | "axm_heredity"           => SOME Thm.HeredityAx_closed
        | "axm_exponent"           => SOME Thm.PowSetAx_closed
        | "axm_regularity"         => SOME Thm.EpsIndAx_closed
        | "thm_size_limitation"     => SOME SizeLimIff_closed
        | "axm_omega_is_set"         => SOME (Thm.OmegaSetAx ())
        | "axm_tarski_universes"    => SOME (Thm.TarskiAx ())
        | _ => NONE

    (* Inference rules: a small checked application of the kernel rule. Only its root node is
       shown; the premises are an arbitrary example. *)
    fun rule_instance (ename: string) : Thm option =
      case ename of
          "rul_modus_ponens"         => SOME (Thm.MP (A13 c0) (A1 c0 top top))
        | "rul_forall_instantiation" => SOME (Thm.ForaL (Fm_EQuote top) (SeqKit.lo (EVar vY)) vX (SeqKit.hyp [top] top))
        | "rul_exists_instantiation" => SOME (SeqKit.exI (SeqKit.Ex vX top) (EVar vY) (A13 c0))
        | "rul_forall_abstraction"   => SOME (SeqKit.allI vX (PowSetAx (EVar vX)))
        | "rul_exists_abstraction"   => SOME (Thm.ExisL (Fm_EQuote top) vX vX TClass (SeqKit.hyp [top] top))
        | "rul_generalisation"      => SOME (SeqKit.allI vX (PowSetAx (EVar vX)))
        | "rul_soundness_of_full_theory"    => SOME (Thm.Credo (Thm.Omnis (A13 c0)))
        | "rul_omnis"                    => SOME (Thm.Omnis (A13 c0))
        | "axm_global_choice"             => SOME (Thm.EpsChoiceAx_closed vx)
        | "axm_class_epsilon"             => SOME (Thm.EpsClassAx_closed vx)
        | "axm_enc_bot" => SOME (Thm.EncAx "bot")
        | "axm_enc_top" => SOME (Thm.EncAx "top")
        | "axm_enc_neg" => SOME (Thm.EncAx "neg")
        | "axm_enc_impl" => SOME (Thm.EncAx "impl")
        | "axm_enc_and" => SOME (Thm.EncAx "and")
        | "axm_enc_or" => SOME (Thm.EncAx "or")
        | "axm_enc_iff" => SOME (Thm.EncAx "iff")
        | "axm_enc_in" => SOME (Thm.EncAx "in")
        (* #8219: its node also cites def_unordered_pair (the statement speaks of {A, B}), so it is
           a premise-free rule instance, like the comprehension and choice axioms *)
        | "axm_pair_set"                  => SOME Thm.PairSetAx_closed
        | "rul_in_t"                      => SOME (Thm.InT (A13 c0))
        | "def_description_binder"        => SOME (Thm.BinderDef "def_description" vx top [vz])
        | _ => NONE
  end

  fun entry_of (ename: string) : Entry option =
    case List.find (fn (n, _) => n = ename) entry_registry of
        SOME (_, mk) => SOME (mk ())
      | NONE => NONE

  (* [WHY] decided by the kind of the entry, not by a list of names *)
  fun no_proof_reason (ename: string) : no_proof_reason =
    case entry_of ename of
        SOME e => (case #field_yty e of YEmp => Metatheorem | _ => NotLinked)
      | NONE => NotLinked

  (* Definitions: every definition registered in the kernel under the entry's own name. *)
  fun definition_witness (ename: string) : Thm option =
    if KernelDefinitions.is_registered ename
    then SOME (Thm.KernelDefByName ename (KernelDefinitions.lookup_vars ename))
    else NONE

  (* [WHY] #8220: a witness checked by DefGen.verify is the citation PThm_prf of its name; the
     entry shows the theorem with its own proof (the same statement). *)
  fun own_proof (th: Thm) : Thm =
    case Thm.prf th of
        Prf_id (PThm_prf nm) => Thm.named_theorem nm
      | _ => th

  fun raw_witness (ename: string) : Thm option =
    case theorem_witness ename of
        SOME th => SOME (own_proof th)
      | NONE =>
          (case axiom_witness ename of
               SOME th => SOME (own_proof th)
             | NONE => definition_witness ename)

  fun entry_formula (ename: string) : Truth.Expression option =
    case entry_of ename of
        SOME e => (case #field_data e of DFm f => SOME (f ()) | _ => NONE)
      | NONE => NONE

  fun entry_stmt (f: Truth.Expression) : Stmt.Expression =
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (f)

  datatype witness_check = WitnessProves | WitnessStatesOther | NoWitness

  (* [WHY] An entry without a formula (it is shown by other means) can only be matched by the
     kernel definition registered under its own name. *)
  fun check_witness (ename: string) : witness_check =
    case (raw_witness ename, entry_formula ename) of
        (SOME th, SOME f) =>
          if Thm.Stmt_Expression th = entry_stmt f then WitnessProves else WitnessStatesOther
      | (SOME _, NONE) =>
          if KernelDefinitions.is_registered ename then WitnessProves else WitnessStatesOther
      | (NONE, _) => NoWitness

  fun witness (ename: string) : Thm option =
    case check_witness ename of
        WitnessProves => raw_witness ename
      | _ => NONE

  fun proof_of (ename: string) : entry_proof =
    case check_witness ename of
        WitnessProves => Proved (valOf (raw_witness ename))
      | WitnessStatesOther => NoProof WitnessDiffers
      | NoWitness =>
          (case rule_instance ename of
               SOME th => Rule th
             | NONE => NoProof (no_proof_reason ename))

  (* [WHY] A rule without premises is an axiom schema. The witness of a
     rule-like entry is an instance of a kernel rule; it has premises exactly when its root node
     has subproofs. *)
  fun premise_free (th: Thm) : bool = List.null (Thm.prev_proofs (Thm.prf th))

  fun reason_text (r: no_proof_reason) : string =
    case r of
        Metatheorem => "(no proof term: a metatheorem that holds by the definition of F, not a kernel rule)"
      | NotLinked => "(no kernel proof term linked yet)"
      | WitnessDiffers => "(the linked kernel proof has a different statement; see GitLab #8101)"

  (* The root of a proof term, e.g. "PMP_prf (..., ...)" or "PKernelDef_prf (\"def_is_proper_class\")". *)
  fun root_text (th: Thm) : string =
    let
      val s = Thm.prf_tree_summary 0 (Thm.prf th)
      val lines = String.fields (fn c => c = #"\n") s
    in
      String.concatWith "\n" (List.filter (fn l => not (String.isPrefix "(*" l)) lines)
    end

  (* One-line summary for tables and JSON: the root of the proof term and its size.
     [WHY] #8212: the export asks for it on several pages per entry, and counting the nodes walks
     the whole derivation tree; the result is a function of the entry, so it is computed once. *)
  val summary_cache : (string * string) list ref = ref []
  fun summary_uncached (ename: string) : string =
    case proof_of ename of
        Proved th =>
          let val n = Thm.prf_node_count (Thm.prf th)
          in root_text th ^ "  (" ^ Int.toString n ^ (if n = 1 then " kernel proof node)" else " kernel proof nodes)") end
      | Rule th =>
          (if premise_free th then "schema (kernel rule without premises); kernel proof node: "
           else "inference rule; kernel proof node: ") ^ root_text th
      | NoProof r => reason_text r
  fun summary (ename: string) : string =
    case List.find (fn (n, _) => n = ename) (!summary_cache) of
        SOME (_, r) => r
      | NONE => let val r = summary_uncached ename in summary_cache := (ename, r) :: !summary_cache; r end

  (* The unchecked statements an entry depends on: the kernel's flag Thm.unchecked_assumptions of
     its proof, so a dependency is visible on every entry that uses one, however indirectly. *)
  fun unchecked (ename: string) : string list =
    case proof_of ename of
        Proved th => Thm.unchecked_assumptions (Thm.prf th)
      | Rule th => Thm.unchecked_assumptions (Thm.prf th)
      | NoProof _ => []

  (* [WHY] (by #8195) A quarantined entry is kept in the index, but the kernel
     refuses its rule until its statement is settled, so it has no proof term. Only the entries
     listed here are exempt from checks 3 and 7 below; remove a name when its ticket is resolved. *)
  val quarantined_entries : string list = []   (* rul_in_t released 2026-12-05, #8195 *)
  fun is_quarantined (n: string) : bool = List.exists (fn q => q = n) quarantined_entries;

  fun kind_prefix (s: Entry_Sort) : string =
    case s of YAxm => "axm_" | YDef => "def_" | YThm => "thm_" | YRul => "rul_" | YEmp => "stm_"

  (* [WHY] One rule for every entry: the status follows from the kind of the entry and from its
     proof term. No entry has a status of its own (until 2026-11-28 the generator special-cased
     entry names and searched titles for "admissible"). *)
  fun status (ename: string) : string =
    if is_quarantined ename then "Quarantined (WIP, #8195: the kernel refuses this rule)" else
    case proof_of ename of
        NoProof Metatheorem => "Metatheorem (Holds by the Definition of F, Not a Kernel Rule)"
      | NoProof NotLinked => "Stated (No Kernel Proof Linked)"
      | NoProof WitnessDiffers => "Stated (Linked Kernel Proof Has a Different Statement)"
      | Rule th =>
          if not (premise_free th) then "Primitive / Derived Rule (Kernel)"
          else (case Option.map #field_yty (entry_of ename) of
                    SOME YDef => "Definition Schema (Kernel Rule Without Premises)"
                  | _ => "Axiom Schema (Kernel Rule Without Premises)")
      | Proved th =>
          let
            val u = Thm.unchecked_assumptions (Thm.prf th)
            val others = List.filter (fn n => n <> ename) u
            val base =
              if List.exists (fn n => n = ename) u
              then "Postulated (Unchecked Kernel Schema, Not Derived)"
              else
                case Option.map #field_yty (entry_of ename) of
                    SOME YAxm => "Postulated (Kernel Axiom)"
                  | SOME YDef => "Definitional (Kernel AST)"
                  | SOME YThm => "Verified"
                  | SOME YRul => "Primitive / Derived Rule (Kernel)"
                  | _ => "Formalized Statement (Kernel AST)"
          in
            if null others then base
            else base ^ " (Depends on Unchecked: " ^ String.concatWith ", " others ^ ")"
          end

  (* Load-time check of every entry:
     1. every proof term (Proved or Rule) is accepted by the kernel: derive (prf th) is its
        statement;
     2. a Proved statement is exactly the entry formula (by construction of proof_of);
     3. every axiom, definition and inference rule has a proof term;
     4. every name in the tables above is an index entry (no misspelt row);
     5. the registry and the displayed sections (types/order_sec1-5.txt) list the same entries;
     6. a name starts with the prefix of its kind (Axm, Def, Thm, Rul, Stm);
     7. the kind agrees with the proof: a rule entry has a rule proof with at least one premise;
        an axiom or definition entry has either a proof that uses that entry alone or a rule proof
        without premises (an axiom or definition schema); a theorem has no
        rule proof; a statement (stm) has no kernel proof;
     8. every former name points to a current entry and is not itself a current name.
     Entries in quarantined_entries are exempt from 3 and 7 (and only from them). *)
  fun check_all () : unit =
    let
      fun sort_is_basic s = case s of YAxm => true | YDef => true | YRul => true | _ => false
      fun derives th = Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
      fun problem (n, e : Entry) =
        (case proof_of n of
             Proved th => if derives th then NONE else SOME (n ^ ": proof term not accepted by derive")
           | Rule th => if derives th then NONE else SOME (n ^ ": rule instance not accepted by derive")
           | NoProof WitnessDiffers => SOME (n ^ ": linked kernel proof states something else")
           | NoProof NotLinked =>
               if sort_is_basic (#field_yty e) andalso not (is_quarantined n)
               then SOME (n ^ ": axiom, definition or rule without a kernel proof term")
               else NONE
           | NoProof _ => NONE)
        handle ex => SOME (n ^ ": " ^ exnMessage ex)
      val entries = List.map (fn (n, mk) => (n, mk ())) entry_registry
      val problems = List.mapPartial problem entries
      val names = List.map #1 entries
      val table_names =
        ["axm_comprehension_elim", "axm_comprehension_intro", "axm_equal_elements",
         "axm_size_limitation_elim", "axm_size_limitation_intro",
         "axm_prop_weakening", "axm_prop_frege", "axm_prop_conj_left", "axm_prop_conj_right",
         "axm_prop_conj_intro", "axm_prop_disj_left", "axm_prop_disj_right", "axm_prop_disj_elim",
         "axm_prop_neg_elim", "axm_prop_neg_intro", "axm_prop_ex_falso", "axm_prop_excluded_middle",
         "axm_prop_verum", "axm_prop_iff_forward", "axm_prop_iff_backward", "axm_prop_iff_intro",
         "thm_iff_conjunction", "axm_discourse_non_empty", "thm_left_in_sound", "thm_right_in_sound",
         "thm_extensionality", "axm_heredity", "axm_exponent", "axm_regularity", "thm_size_limitation",
         "axm_omega_is_set", "axm_tarski_universes",
         "rul_modus_ponens", "rul_forall_instantiation", "rul_exists_instantiation",
         "rul_forall_abstraction", "rul_exists_abstraction", "rul_generalisation",
         "thm_class_comprehension", "axm_pair_set", "rul_soundness_of_full_theory", "rul_omnis"]
      val unknown =
        List.map (fn n => n ^ ": table row for an unknown entry")
          (List.filter (fn n => not (List.exists (fn m => m = n) names)) table_names)
      val shown =
        List.map #1 (allPropNamedEntriesU () @ allPredNamedEntriesU () @ allClassNamedEntriesU ()
                     @ allMetaNamedEntriesU () @ allIncompletenessNamedEntriesU ())
      fun mem x l = List.exists (fn y => y = x) l
      val registry_vs_shown =
        List.map (fn n => n ^ ": in the registry but in no section list")
          (List.filter (fn n => not (mem n shown)) names)
        @ List.map (fn n => n ^ ": in a section list but not in the registry")
            (List.filter (fn n => not (mem n names)) shown)
      fun kind_problems (n, e : Entry) =
        let
          val k = #field_yty e
          val p = proof_of n
          val prefix_ok = String.isPrefix (kind_prefix k) n
          fun uses th = Thm.axioms_used (Thm.prf th) @ Thm.defs_used (Thm.prf th)
          val kind_ok =
            is_quarantined n orelse
            case (k, p) of
                (YRul, Rule th) => not (premise_free th)
              | (YRul, _) => false
              | (YAxm, Rule th) => premise_free th
              | (YDef, Rule th) => premise_free th
              | (_, Rule _) => false
              | (YAxm, Proved th) => uses th = [n]
              | (YDef, Proved th) => uses th = [n]
              | (YEmp, Proved _) => false
              | _ => true
        in
          (if prefix_ok then [] else [n ^ ": name does not start with " ^ kind_prefix k])
          @ (if kind_ok then [] else [n ^ ": kind " ^ kind_prefix k ^ " does not match its proof"])
        end handle ex => [n ^ ": " ^ exnMessage ex]
      val kinds = List.concat (List.map kind_problems entries)
      val formers =
        List.concat (List.map (fn (old, new) =>
          (if mem old names then [old ^ ": former name is still a current name"] else [])
          @ (if mem new names then [] else [old ^ ": former name points to unknown " ^ new]))
          former_entry_names)
      val all_problems = problems @ unknown @ registry_vs_shown @ kinds @ formers
      fun count p = List.length (List.filter p entries)
      fun is_proved (n, _) = case proof_of n of Proved _ => true | _ => false
      fun is_rule (n, _) = case proof_of n of Rule _ => true | _ => false
      val unlinked = List.map #1 (List.filter (fn (n, _) =>
        String.isPrefix "thm_" n andalso (case proof_of n of NoProof NotLinked => true | _ => false)) entries)
    in
      if null all_problems then
        print ("[EntryProofs] " ^ Int.toString (count is_proved) ^ " entries with a kernel proof term, "
               ^ Int.toString (count is_rule) ^ " inference rules, "
               ^ Int.toString (List.length entries - count is_proved - count is_rule)
               ^ " without a proof term (reason stated); all checked.\n"
               (* #8245: a theorem may be proved and only its link missing, so name the unlinked ones *)
               ^ (case unlinked of [] => "" | _ =>
                    "[EntryProofs] theorems without a linked proof: " ^ String.concatWith ", " unlinked ^ "\n"))
      else
        raise Fail ("EntryProofs.check_all:\n  " ^ String.concatWith "\n  " all_problems)
    end

  (* Selected checking (shared/libs/check_selection.ML): the proof term of each selected entry, by the
     same test as check_all; the registry-wide tables are checked only by check_all. *)
  fun check_selected () : unit =
    List.app (fn (n, _) =>
      if CheckSelection.wants n then
        let
          fun derives th = Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
          val problem =
            (case proof_of n of
                 Proved th => if derives th then NONE else SOME "proof term not accepted by derive"
               | Rule th => if derives th then NONE else SOME "rule instance not accepted by derive"
               | NoProof WitnessDiffers => SOME "linked kernel proof states something else"
               | NoProof _ => NONE)
            handle ex => SOME (exnMessage ex)
        in
          CheckSelection.report "entry" n (not (Option.isSome problem)) (getOpt (problem, ""))
        end
      else ())
      entry_registry
end;

val _ = if CheckSelection.active then EntryProofs.check_selected () else EntryProofs.check_all ();
