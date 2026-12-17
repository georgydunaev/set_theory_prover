(**
  set_theory_prover/program/mktd3/library/verified_theorems.ML
  Verified Mathematical Theorems and Proof Programs in Obelisk Dependent Language
  (MKTD3-framework / MKTD3-system / MKTD3-prover / MKTD3-theory).

  FOUNDATIONAL TRUTH SOURCE (MKTD1-system & MKTD3-system Alignment):
    - Primary Mathematical Definitions (MKTD1-theory): program/mktd1/library/foundations.ML (Georgy Dunaev, Jul 28 2026)
    - Sequent Calculus & Inference Rules (MKTD1-system): program/mktd1/main/newchecker.ML (Georgy Dunaev, Mar 13 2026)
    - Dependent Type Kernel (MKTD3-system): program/mktd3/kernel/dependent_eval.ML, program/mktd3/kernel/dependent_typechecker.ML

  INVARIANT:
    "Every theorem should have at least a mock (or a plan) of proof which your
     new ai-developed checker will verify. It is not okay to say that something
     is verified, unless you have a program with such type."

    Every theorem in this MKTD3-theory index is paired with an explicit proof
    program (term) that strictly type-checks against its theorem type using
    DependentTypeChecker in MKTD3-system.

    EPISTEMIC NOTE: a record whose whole proof is one postulate (`Const "pst_*"` or `Const "axm_*"`,
    `Const "def_*"`) is not a derivation. `proofKind` classifies it as either
    Definitional (conservative definitions of Set, Proper, EmptySet, V, Ord, union, ...)
    or Axiomatic (the class-theory axioms of mktdAxiomTable: Extensionality, Heredity,
    Power, Regularity, Infinity, Tarski universes, Global Choice).
    `countProofKinds()` reports the three counts separately, and the module refuses
    to load an unclassified one or any `plan_` postulate (#8114).
**)

(* The files of the library, in load order. [WHY] The list is written once, here: every loader loads
   only this file, and the bundle exporter reads the list. The loader works from the repository
   root and from program/. *)
val mktd3LibraryParts : string list =
  ["library_base.ML", "library_logic.ML", "library_set_axioms.ML", "library_naturals.ML",
   "library_membership.ML", "library_relations.ML", "library_recursion.ML",
   "library_families.ML", "library_dunaev_pairs.ML", "library_inductive_types.ML",
   "library_definitions.ML", "library_class_algebra.ML", "library_ordinals.ML",
   "library_cardinals.ML"];
fun mktd3LibraryPath part =
  case List.find (fn d => OS.FileSys.access (d ^ part, [])) ["mktd3/library/", "program/mktd3/library/", "/botworkspace/set_theory_prover/program/mktd3/library/"] of
    SOME d => d ^ part
  | NONE => raise Fail ("library file not found: " ^ part);
val _ = List.app (use o mktd3LibraryPath) mktd3LibraryParts;

structure VerifiedTheorems =
struct
  open LibraryCardinals

  val allTheorems : TheoremRecord list = [
    thm_01_A01,
    thm_02_A02,
    thm_03_A03,
    thm_04_A04,
    thm_05_A05,
    thm_06_A06,
    thm_07_A07,
    thm_08_A08,
    thm_09_A09,
    thm_10_A10,
    thm_11_A11,
    thm_12_A12,
    thm_13_identity,
    thm_14_modus_ponens,
    thm_15_transitivity,
    thm_16_and_comm,
    thm_17_contraposition,
    thm_18_D01,
    thm_19_forall_inst,
    thm_20_exists_intro,
    def_21_is_set,
    def_22_is_proper,
    def_23_empty_set,
    def_24_universal_class,
    def_25_subclass,
    thm_26_emptyset_is_subclass,
    axm_27_extensionality,
    axm_28_heredity,
    axm_29_exponent,
    axm_30_regularity,
    def_31_ord,
    axm_32_global_choice,
    thm_33_subset_refl,
    thm_34_subset_trans,
    def_35_dunaev_opair,
    def_36_relational_func,
    thm_37_zero_is_nat,
    thm_38_succ_preserves_nat,
    thm_39_zero_not_succ,
    thm_40_succ_injective,
    thm_41_add_zero_left,
    thm_42_mathematical_induction,
    thm_43_v_ind,
    def_44_omega,
    thm_45_omega_set,
    thm_46_omega_ind,
    thm_47_tr_omega,
    thm_48_ord_omega,
    thm_49_omega_in_on,
    thm_50_on_ind,
    def_51_is_card,
    thm_53_on_card,
    thm_54_v_not_card,
    axm_55_tarski_universes,
    def_56_binary_union,
    def_57_binary_inter,
    def_58_unary_union,
    def_59_unary_inter,
    def_60_singleton,
    def_61_upair,
    thm_62_russell_class_not_set,
    thm_63_dunaev_tagged_pair_proj,
    thm_64_dunaev_pair_injectivity,
    thm_65_empty_set_elim,
    thm_66_every_set_in_v,
    thm_67_in_v_is_set,
    thm_68_emptyset_in_v,
    thm_69_omega_in_v,
    thm_70_power_omega_is_set,
    thm_71_singleton_self_in,
    thm_72_upair_left_in,
    thm_73_upair_right_in,
    thm_74_inter_subset_left,
    thm_75_inter_subset_right,
    thm_76_union_subset_left,
    thm_77_union_subset_right,
    thm_78_inter_idem_subset,
    thm_79_union_idem_subset,
    thm_80_inter_set_left,
    thm_81_semi_singleton_sub_char,
    thm_82_family_value_eval,
    thm_83_sigma_model_proj,
    thm_84_pi_model_elim,
    thm_85_if_dep_true_branch,
    thm_86_if_dep_false_branch,
    thm_87_model_stratification_trans,
    thm_88_dunaev_pair_fst_beta,
    thm_89_dunaev_pair_snd_beta,
    thm_90_singleton_elem_eq,
    thm_91_singleton_subset_upair_left,
    thm_92_singleton_subset_upair_right,
    thm_93_inter_subset_union,
    thm_94_inter_set_right,
    thm_95_emptyset_subset_all,
    thm_96_subset_antisym,
    thm_97_every_set_subset_v,
    thm_98_singleton_in_v_if_set,
    thm_99_power_omega_in_v,
    thm_100_inter_subset_both,
    thm_101_semi_singleton_eq,
    thm_102_semi_singleton_subclass_proj,
    thm_103_class_lists_dunaev_step,
    thm_image_of_singleton,
    thm_union_singleton,
    thm_104_family_value_vs_image,
    thm_indexed_union_closed_elim,
    thm_107_inter_assoc,
    thm_108_union_distrib_inter,
    thm_109_dunaev_pair_fst_snd_eq,
    thm_110_cantor_no_surjection_power,
    thm_111_ord_succ_trans,
    thm_112_knaster_tarski_post_fixed,
    thm_113_dunaev_rel_comp_assoc_proj,
    thm_114_universe_power_pair_closure,
    thm_dunaev_pair_refl_conj,
    thm_eq_sym_with_ord,
    thm_union_in_inter_of_union_closed,
    thm_eq_sym_with_pair_member,
    thm_subclass_union_empty,
    thm_subclass_transfer_pair_member,
    thm_eq_sym_mutual_inverse_values,
    thm_closed_under_composite_value,
    thm_reflexive_pair_on_members,
    thm_221_limit_ordinal_successor_closure_proj,
    thm_223_universe_inter_on_limit_irreflexivity_step,
    thm_224_von_neumann_stage_sub_universe_step,
    thm_225_universe_sub_von_neumann_stage_rank_step,
    thm_226_domain_restriction_elem_iff,
    thm_227_transfinite_approx_coherence_step,
    thm_228_transfinite_recursion_equation_step,
    thm_229_transfinite_recursion_uniqueness_step,
    thm_230_von_neumann_hierarchy_by_transfinite_recursion_step,
    thm_231_sigma_family_model_dependent_pair_bridge,
    thm_232_pi_family_model_dependent_product_bridge,
    thm_233_reduced_var_subst_hit_and_miss,
    thm_234_unary_inter_subset_bin_inter,
    thm_235_reduced_var_subst_diagonal_eval,
    thm_236_reduced_var_subst_idempotent_self,
    thm_237_intensionality_via_singleton_witness,
    thm_238_irreflexivity_from_well_founded_step,
    thm_239_burali_forti_ordinal_proper_class_step,
    thm_exists_exists_swap,
    thm_not_and_to_impl_not,
    thm_and_modus_ponens_exists,
    thm_forall_impl_apply,
    thm_binary_rule_apply,
    thm_and_modus_ponens,
    thm_and_impl_carry,
    thm_or_and_distrib_right,
    thm_and_or_distrib_left,
    thm_and_interchange,
    thm_or_both_cases_left,
    thm_forall_iff_split,
    thm_forall_iff_join,
    thm_and_map_left,
    thm_and_map_right,
    thm_xor_elim_left,
    thm_xor_elim_right,
    thm_modus_ponens_absurd,
    thm_and_map_both,
    thm_impl_then_and_rule,
    thm_forall_impl_and_intro,
    thm_forall_impl_trans_through_and,
    thm_impl_trans_and,
    thm_modus_tollens_absurd,
    thm_impl_and_to_two_ors,
    thm_impl_back_and_forth,
    thm_transitive_common_upper_bound,
    thm_transitive_common_lower_bound,
    thm_not_conclusion_to_not_and,
    thm_impl_chain_apply,
    thm_or_elim_common_goal,
    thm_impl_and_intro,
    thm_and_rule_then_rule,
    thm_member_forall_apply,
    thm_impl_trans_keep_premise,
    thm_apply_hypothesis,
    thm_impl_and_apply_swap,
    thm_modus_ponens_then_impl,
    thm_curry,
    thm_uncurry,
    thm_or_both_refuted,
    thm_disjunctive_syllogism_under_impl,
    thm_and3_drop_middle,
    thm_and3_drop_first,
    thm_impl_and3_intro,
    thm_impl_and_proj_right,
    thm_impl_trans_three,
    thm_and_right_impl,
    thm_impl_and_intro_then_rule,
    thm_modus_ponens_and,
    thm_315_pigraph_empty_domain,
    thm_316_pigraph_set_func,
    thm_317_pigraph_total,
    thm_318_pigraph_intro,
    thm_value_of_graph_pair,
    thm_319_pigraph_value,
    thm_320_pigraph_sub_pimodel,
    thm_321_pigraph_ext,
    thm_binary_union_set, thm_mark_set, thm_dunaev_pair_set,
    thm_322_dunaev_pr1_derived,
    thm_323_dunaev_pr2_derived,
    thm_300_unit_eta,
    thm_301_natw_zero_not_succ,
    thm_302_natw_succ_inj,
    thm_303_natw_induction,
    thm_304_listw_cons_not_nil,
    thm_305_listw_cons_inj_head,
    thm_306_listw_cons_inj_tail,
    thm_307_listw_induction,
    thm_308_treew_leaf_not_branch,
    thm_309_treew_leaf_inj,
    thm_310_treew_branch_inj_left,
    thm_311_treew_branch_inj_right,
    thm_312_treew_induction,
    thm_313_nat_to_natw_round_trip,
    thm_314_natw_to_nat_round_trip,
    thm_324_list_to_listw_round_trip,
    thm_325_listw_to_list_round_trip,
    thm_326_tree_to_treew_round_trip,
    thm_327_treew_to_tree_round_trip,
    thm_328_small_identity,
    thm_329_small_identity_by_large,
    thm_330_natws_induction,
    thm_331_listws_induction,
    thm_332_treews_induction,
    def_class_function, def_identity_class_function, def_indexed_union_closed,
    def_family_equality_over, def_family_membership_over, def_family_equality, def_family_membership,
    def_pointwise_product, def_relational_image,
    thm_class_preuniverse_pair_closed,
    thm_empty_limit_ordinal,
    thm_omega_nonempty_limit_ordinal,
    thm_omega_not_class_preuniverse,
    def_class_preuniverse,
    def_limit_ordinal,
    def_nonempty_limit_ordinal_class,
    def_class_universe,
    def_universe,
    def_set1,
    def_set2,
    def_tagged_element,
    def_mark,
    def_tagged_projection,
    def_first_projection,
    def_second_projection,
    def_class_map,
    def_at_most_one,
    def_injective,
    def_class_injection,
    def_card_less_eq,
    def_or, def_complement, def_difference, def_rel_converse
  ] @ setRecords @ ordinalRecords @ cardinalRecords

  (* #8213: a record number names one record (entry and outline enumeration must be unambiguous) *)
  val _ =
    let
      fun dup [] = NONE
        | dup ((th : TheoremRecord) :: r) =
            (case List.find (fn (o' : TheoremRecord) => #id o' = #id th) r of
               SOME o' => SOME (#id th, #name th, #name o')
             | NONE => dup r)
    in
      case dup allTheorems of
        NONE => ()
      | SOME (i, a, b) => raise Fail ("record number " ^ Int.toString i ^ " is used by " ^ a ^ " and " ^ b)
    end

  (* Verification Result Datatype *)
  datatype VerificationResult =
      Verified of { id: int, name: string, statement: Term, program: Term }
    | VerificationFailed of { id: int, name: string, error: string }

  (* ----------------------------------------------------------------------- *)
  (* Epistemic classification of theorem records.                            *)
  (*                                                                         *)
  (* Records whose whole proof is one postulate are NOT derived proofs. They *)
  (* are either conservative definitions of the language (e.g. Set, Ord,     *)
  (* EmptySet, union, power) or class-theory axioms (mktdAxiomTable).                *)
  (* Keeping them in the index as a single undifferentiated "verified"     *)
  (* count would overstate the kernel's actual derivations.                  *)
  (* ----------------------------------------------------------------------- *)
  datatype ProofKind = Derived | Definitional | Axiomatic

  val definitionalTheoremNames : string list = [
    "def_class_function", "def_identity_class_function", "def_indexed_union_closed",
    "def_family_equality_over", "def_family_membership_over", "def_family_equality", "def_family_membership",
    "def_pointwise_product", "def_relational_image",
    "def_class_preuniverse",
    "def_limit_ordinal",
    "def_nonempty_limit_ordinal_class",
    "def_class_universe",
    "def_universe",
    "def_set1",
    "def_set2",
    "def_tagged_element",
    "def_mark",
    "def_tagged_projection",
    "def_first_projection",
    "def_second_projection",
    "def_class_map",
    "def_at_most_one",
    "def_injective",
    "def_class_injection",
    "def_card_less_eq",
    "def_or", "def_complement", "def_difference", "def_rel_converse",
    "def_is_set",
    "def_is_proper",
    "def_empty_set",
    "def_universal_class",
    "def_subclass",
    "def_ord",
    "def_dunaev_opair",
    "def_relational_func",
    "def_omega",
    "def_is_card",
    "def_binary_union",
    "def_binary_inter",
    "def_unary_union",
    "def_unary_inter",
    "def_singleton",
    "def_upair"
  ]

  val definitionalWitnessNames : string list = [
    "def_dunaev_opair_witness"
  ]

  (* [WHY] #8114: the class-theory axioms postulated in MKTD3, written once. Each postulate has the
     name of the record that states it; the second column is the MKTD1 index entry with the
     same content; all belong to the core (MK with global choice and Tarski's axiom,
     docs/reference/extensions.txt). The laws of logic (pst_false_elim, pst_dneg_elim, pst_peirce) and the
     facts about particular classes (pst_cardof_never_v, pst_on_*, pst_ind_*, ...) are not in this table;
     they are classified by the footprint report (docs/generated/MKTD3_AXIOM_FOOTPRINT.txt). *)
  val mktdAxiomTable : (string * string * string) list = [
    ("axm_extensionality", "thm_extensionality", (nameMKTD1 ^ " proves it; " ^ nameMKTD3 ^ " postulates it")),
    ("axm_heredity", "axm_heredity", "axiom in both"),
    ("axm_exponent", "axm_exponent", "axiom in both"),
    ("axm_regularity", "axm_regularity", "axiom in both"),
    ("axm_omega_set", "axm_omega_is_set", "axiom in both"),
    ("axm_pair_set", "axm_pair_set", "axiom in both"),
    ("axm_union_set", "thm_union", (nameMKTD3 ^ " postulates it; " ^ nameMKTD1 ^ " proves it from TarskiAx")),
    ("axm_tarski_universes", "axm_tarski_universes", "axiom in both"),
    ("axm_global_choice", "axm_global_choice", (nameMKTD1 ^ " states it for the binder epsilon, " ^ nameMKTD3 ^ " for the constant choice"))
  ]

  val axiomaticWitnessNames : string list = List.map #1 mktdAxiomTable

  (* [WHY] #8114: every primitive axiom rule of the MKTD1 kernel (a row of Thm.rule_principle in
     mktd1/kernel/07_theorems.ML whose constructor ends in Ax_prf) with its MKTD3 counterpart: an
     class-theory axiom of mktdAxiomTable, a definition, or "none" and the reason. Both directions are
     checked by tests/test_mktd_axiom_table.py (gate step 5e). *)
  val mktd1AxiomRules : (string * string) list = [
    ("ComprElimAx", "definition: In_Kappa of DependentEval.definitionTable (members of {x | phi} are the sets satisfying phi)"),
    ("ComprIntroAx", "definition: In_Kappa of DependentEval.definitionTable (members of {x | phi} are the sets satisfying phi)"),
    ("EpsIndAx", "axm_regularity"),
    ("PowSetAx", "axm_exponent"),
    ("HeredityAx", "axm_heredity"),
    ("OmegaSetAx", "axm_omega_set"),
    ("TarskiAx", "axm_tarski_universes"),
    ("EpsChoiceAx", "axm_global_choice"),
    ("EpsClassAx", "none: extension 'Class epsilon'"),
    ("EncAx", "none: extension 'Coding of syntax by classes'"),
    ("EqElemAx", "logic: the identity type Id and its transport"),
    ("SizeLimElimAx", ("none: " ^ nameMKTD3 ^ " does not postulate limitation of size; no " ^ nameMKTD3 ^ " theorem needs it")),
    ("SizeLimIntroAx", ("none: " ^ nameMKTD3 ^ " does not postulate limitation of size; no " ^ nameMKTD3 ^ " theorem needs it")),
    ("PairSetAx", "axm_pair_set"),
    ("SigmaAx", "logic: substitution, carried out by the evaluator"),
    ("SigmaClassAx", "logic: substitution, carried out by the evaluator"),
    ("ZetaAx", "logic: the let term and its reduction"),
    ("ZetaClassAx", "logic: the let term and its reduction")
  ]

  fun nameIn (names: string list) (name: string) : bool =
    List.exists (fn n => n = name) names

  fun startsWithPlan (c: string) : bool =
    String.size c >= 5 andalso String.substring (c, 0, 5) = "plan_"

  fun startsWithDef (c: string) : bool =
    String.size c >= 4 andalso String.substring (c, 0, 4) = "def_"

  (* [WHY] A postulated constant is pst_<name> (context postulate) or
     axm_<name> (the postulate of an axiomatic record); until then ax_<name>. *)
  fun startsWithAx (c: string) : bool =
    String.isPrefix "pst_" c orelse String.isPrefix "axm_" c

  (* a record with a proof: its name in a term is a citation, not a postulate, also when it begins with def_ *)
  fun isProved (c: string) : bool =
    List.exists (fn (r: TheoremRecord) => #name r = c andalso (case #proofProgram r of Const d => d <> c | _ => true)) allTheorems

  fun axiomsUsedInTerm (tm: Term) (acc: string list) : string list =
    let
      fun addUnique s xs =
        if List.exists (fn x => x = s) xs then xs else xs @ [s]
    in
      case tm of
        Const c =>
          if (startsWithAx c orelse startsWithPlan c orelse startsWithDef c) andalso not (isProved c)
          then addUnique c acc
          else acc
      | Succ u => axiomsUsedInTerm u acc
      | Pi (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | Sigma (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | Id (ty, l, r) => axiomsUsedInTerm r (axiomsUsedInTerm l (axiomsUsedInTerm ty acc))
      | Lam (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | App (f, a) => axiomsUsedInTerm a (axiomsUsedInTerm f acc)
      | Pair (a, b) => axiomsUsedInTerm b (axiomsUsedInTerm a acc)
      | Fst p => axiomsUsedInTerm p acc
      | Snd p => axiomsUsedInTerm p acc
      | Transport (a, p, x, y, e, px) =>
          List.foldl (fn (t, used) => axiomsUsedInTerm t used) acc [a, p, x, y, e, px]
      | TSum (a, b) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b]
      | InL (a, b, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x]
      | InR (a, b, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x]
      | SumRec (a, b, p, l, r, v) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, p, l, r, v]
      | TW (a, b) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b]
      | Sup (a, b, x, s) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x, s]
      | WRec (a, b, p, e, t) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, p, e, t]
      | TTree a => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a]
      | Leaf (a, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, x]
      | Branch (a, l, r) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, l, r]
      | TreeRec (a, p, l, b, t) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, p, l, b, t]
      | TList a => axiomsUsedInTerm a acc
      | Nil a => axiomsUsedInTerm a acc
      | Cons (a, h, t) => List.foldl (fn (x, used) => axiomsUsedInTerm x used) acc [a, h, t]
      | ListRec (a, p, b, s, t) => List.foldl (fn (x, used) => axiomsUsedInTerm x used) acc [a, p, b, s, t]
      | Refl u => axiomsUsedInTerm u acc
      | NatRec (p, z, s, n) =>
          axiomsUsedInTerm n (axiomsUsedInTerm s (axiomsUsedInTerm z (axiomsUsedInTerm p acc)))
      | Let (_, ty, v, b) =>
          axiomsUsedInTerm b (axiomsUsedInTerm v (axiomsUsedInTerm ty acc))
      | _ => acc
    end

  fun recordNamed (c: string) : TheoremRecord option =
    List.find (fn (r: TheoremRecord) => #name r = c) allTheorems

  (* the records that a term cites, directly or through other records, each once *)
  fun recordsCitedIn (tm: Term) : TheoremRecord list =
    let
      fun close seen [] = List.rev seen
        | close seen (c :: rest) =
            if List.exists (fn (r: TheoremRecord) => #name r = c) seen then close seen rest
            else case recordNamed c of
                   SOME r => close (r :: seen) (DependentEval.constsOf (#proofProgram r) @ rest)
                 | NONE => close seen rest
    in close [] (DependentEval.constsOf tm) end

  (* the context of a record's check: the postulates, then the records before it, as constants *)
  fun citationContext (th: TheoremRecord) : Context =
    let
      fun earlier [] = []
        | earlier ((r: TheoremRecord) :: rest) =
            if #name r = #name th then [] else (#name r, #statement r) :: earlier rest
    in globalTheoremContext @ earlier allTheorems end

  (* the postulates in a proof and in the records it cites *)
  fun axiomsBehind (proof: Term) : string list =
    List.foldl (fn (r: TheoremRecord, acc) => axiomsUsedInTerm (#proofProgram r) acc)
      (axiomsUsedInTerm proof []) (recordsCitedIn proof)
  fun axiomsUsed (th: TheoremRecord) : string list = axiomsBehind (#proofProgram th)

  fun proofKind (th: TheoremRecord) : ProofKind =
    if nameIn definitionalTheoremNames (#name th) then Definitional
    else
      case #proofProgram th of
        Const c =>
          if nameIn definitionalWitnessNames c then Definitional
          else if nameIn axiomaticWitnessNames c then Axiomatic
          else Derived
      | _ => Derived

  fun proofKindName (k: ProofKind) : string =
    case k of
      Derived => "Derived"
    | Definitional => "Definitional"
    | Axiomatic => "Axiomatic"

  (* A record whose whole proof is one postulate (ax_..., def_...) must be classified explicitly;
     otherwise it would count as Derived. Adding one without classifying it is a build-time error. *)
  fun unclassifiedWitnesses () : (string * string) list =
    let
      val allWitnesses = definitionalWitnessNames @ axiomaticWitnessNames
      fun collect (th: TheoremRecord, acc: (string * string) list) =
        case #proofProgram th of
          Const c =>
            if (startsWithPlan c orelse startsWithDef c orelse startsWithAx c)
               andalso not (nameIn allWitnesses c)
            then (#name th, c) :: acc
            else acc
        | _ => acc
    in
      List.foldl collect [] allTheorems
    end

  val _ =
    case unclassifiedWitnesses () of
      [] => ()
    | missing =>
        raise Fail ("Unclassified postulate proof witnesses: " ^
                    String.concatWith ", "
                      (List.map (fn (n, c) => n ^ " (" ^ c ^ ")") missing))

  (* [WHY] #8114 step 3: placeholder names hid which class-theory axiom a postulate is. *)
  val _ =
    case List.filter (fn (n, _) => startsWithPlan n) globalTheoremContext of
      [] => ()
    | bad => raise Fail ("plan_ postulates are not allowed; name the axiom (mktdAxiomTable): " ^
                         String.concatWith ", " (List.map #1 bad))

  (* Counts are returned separately so callers cannot mistake axioms and     *)
  (* definitions for derived theorems.                                       *)
  fun countProofKinds () : { derived: int, definitional: int, axiomatic: int, total: int } =
    let
      val kinds = List.map proofKind allTheorems
      fun count k = List.length (List.filter (fn x => x = k) kinds)
    in
      {
        derived = count Derived,
        definitional = count Definitional,
        axiomatic = count Axiomatic,
        total = List.length kinds
      }
    end

  (* Check single theorem program against its statement type *)
  fun verifyTheorem (th: TheoremRecord) : VerificationResult =
    let
      (* [WHY] #8079: the statement must itself be a well-formed type (its sort is
         Universe i or Prop) before the proof is checked against it; previously an
         ill-formed statement (e.g. one using an undeclared constant) could pass. *)
      val _ = sortOf globalTheoremContext (#statement th)
      val _ = check (citationContext th) (#proofProgram th) (#statement th)
    in
      Verified {
        id = #id th,
        name = #name th,
        statement = #statement th,
        program = #proofProgram th
      }
    end
    handle TypeError msg =>
      VerificationFailed {
        id = #id th,
        name = #name th,
        error = msg
      }

  (* Verify every MKTD3-theory theorem record against its declared type *)
  fun verifyAll () : VerificationResult list =
    List.map verifyTheorem allTheorems

  (* Summary statistics: (typecheckCount, totalCount).  Use countProofKinds()
     to distinguish derived proofs from definitional/axiomatic witnesses. *)
  fun countVerified () : int * int =
    let
      val results = verifyAll ()
      val passes = List.filter (fn (Verified _) => true | _ => false) results
    in
      (List.length passes, List.length results)
    end

  (* ------------------------------------------------------------------------ *)
  (* Eliminable postulates (#8079 axiom footprint).                           *)
  (* [WHY] A postulate `c : T` in globalTheoremContext is eliminable when a    *)
  (* closed proof term of T exists that does not use c nor any other          *)
  (* eliminable postulate.  Every use of c can then be replaced by that term, *)
  (* so c adds no logical strength.  Each justification is re-checked at load *)
  (* time against the context with ALL eliminable postulates removed.         *)
  (* ------------------------------------------------------------------------ *)
  (* [WHY] #8114: each postulate here has a closed proof from the remaining context, so it adds
     no strength; the proofs use the definitions of DependentEval.definitionTable. *)
  local
    val emptyNoElements =
      Lam ("z", TClass, Lam ("h", In (Var "z") EmptySet,
        Let ("h2", And (IsSet (Var "z")) (Const "False"), Var "h", Snd (Var "h2"))))
    fun absurd z h p = App (App (Const "pst_false_elim", p), App (App (emptyNoElements, z), h))
    fun fromEmpty p = Lam ("B", TClass, Lam ("h", In (Var "B") EmptySet, absurd (Var "B") (Var "h") (p (Var "B"))))
    val emptySubOmega = Lam ("z", TClass, Lam ("h", In (Var "z") EmptySet, absurd (Var "z") (Var "h") (In (Var "z") Omega)))
    val indBody = And (In EmptySet (Var "X"))
                      (Forall "y" TClass (Impl (In (Var "y") (Var "X")) (In (App (Const "SuccOrd", Var "y")) (Var "X"))))
    val emptySetProof = App (App (App (Const "axm_heredity", EmptySet), Omega), Pair (emptySubOmega, Const "axm_omega_set"))
    val transEmpty = fromEmpty (fn b => Subset b EmptySet)

    (* [WHY] #8114: the checker unfolds a definition when it checks a term against a type, but an
       eliminator (Fst, Snd, application) needs the unfolded shape syntactically; asT states it. *)
    fun asT ty t = Let ("asT", ty, t, Var "asT")
    fun so y = App (Const "SuccOrd", y)
    fun subTy x y = Pi ("z", TClass, Impl (In (Var "z") x) (In (Var "z") y))
    fun transTy x = Pi ("B", TClass, Impl (In (Var "B") x) (Subset (Var "B") x))
    fun orInl a b t = orIntro a b true t
    fun eqSym x y h = App (App (App (equalityProof "pst_eq_sym", x), y), h)
    (* pst_eq_subst P x y (h : x = y) (px : P x) : P y *)
    fun transport p x y h px = App (App (App (App (App (equalityProof "pst_eq_subst", p), x), y), h), px)
    fun mkSucc y = so y
    (* cases on hB : B in a u {a}: inA (B in a) or isA (B = a) *)
    fun succCases (b, a, hB, goal) inA isA =
      App (App (App (unfolded (Or (In b a) (In b (App (Const "Singleton", a)))) hB, goal), inA),
        Lam ("hsg%", In b (App (Const "Singleton", a)),
          App (isA, Snd (asT (And (IsSet a) (Eq b a)) (Var "hsg%")))))
    (* a subset of a u {a} *)
    fun subSucc a =
      Lam ("z", TClass, Lam ("hz%", In (Var "z") a,
        asT (In (Var "z") (mkSucc a))
          (asT (Or (In (Var "z") a) (In (Var "z") (App (Const "Singleton", a)))) (orInl (In (Var "z") a) (In (Var "z") (App (Const "Singleton", a))) (Var "hz%")))))
    fun compose x y w s1 s2 =
      Lam ("z", TClass, Lam ("hz%", In (Var "z") x,
        App (App (asT (subTy y w) s2, Var "z"), App (App (asT (subTy x y) s1, Var "z"), Var "hz%"))))
    (* Trans a  ==>  Trans (a u {a}) *)
    fun transSucc a ta =
      Lam ("B", TClass, Lam ("hB%", In (Var "B") (mkSucc a),
        succCases (Var "B", a, Var "hB%", Subset (Var "B") (mkSucc a))
          (Lam ("hBa%", In (Var "B") a,
             compose (Var "B") a (mkSucc a) (App (App (asT (transTy a) ta, Var "B"), Var "hBa%")) (subSucc a)))
          (Lam ("e%", Eq (Var "B") a,
             transport (Lam ("w", TClass, Subset (Var "w") (mkSucc a))) a (Var "B")
                       (eqSym (Var "B") a (Var "e%")) (subSucc a)))))
    val ordSuccOrd =
      Lam ("a", TClass, Lam ("h%", And (IsSet (Var "a")) (Ord (Var "a")),
        Let ("ho%", And (Trans (Var "a")) (Forall "B" TClass (Impl (In (Var "B") (Var "a")) (Trans (Var "B")))), Snd (Var "h%"),
          asT (Ord (mkSucc (Var "a")))
            (Pair (transSucc (Var "a") (Fst (Var "ho%")),
                   Lam ("C", TClass, Lam ("hC%", In (Var "C") (mkSucc (Var "a")),
                     succCases (Var "C", Var "a", Var "hC%", Trans (Var "C"))
                       (Lam ("hCa%", In (Var "C") (Var "a"), App (App (Snd (Var "ho%"), Var "C"), Var "hCa%")))
                       (Lam ("e%", Eq (Var "C") (Var "a"),
                          transport (Lam ("w", TClass, Trans (Var "w"))) (Var "a") (Var "C")
                                    (eqSym (Var "C") (Var "a") (Var "e%")) (Fst (Var "ho%")))))))))))
    (* Set(a) ==> Set(a u {a}): {a} is a subclass of the set {a, a}; a u {a} is a subclass of the
       set U{a, {a}} (pairing, union, heredity; MKTD1 PairSetAx, thm_union). *)
    val ordSuccSet =
      let
        val a = Var "a"
        val sg = App (Const "Singleton", a)
        val pr = UPair a sg
        fun her x y sub sety = App (App (App (Const "axm_heredity", x), y), Pair (sub, sety))
        fun pairSet x y hx hy = App (App (App (Const "axm_pair_set", x), y), Pair (hx, hy))
        fun inUPair z x y = And (IsSet z) (Or (Eq z x) (Eq z y))
        fun orInr a' b' t = orIntro a' b' false t
        val sgSubPair =
          Lam ("z", TClass, Lam ("hz%", In (Var "z") sg,
            Let ("hz2%", And (IsSet a) (Eq (Var "z") a), Var "hz%",
              asT (In (Var "z") (UPair a a)) (asT (inUPair (Var "z") a a)
                (Pair (transport (Lam ("w", TClass, IsSet (Var "w"))) a (Var "z")
                                 (eqSym (Var "z") a (Snd (Var "hz2%"))) (Var "hs%"),
                       orInl (Eq (Var "z") a) (Eq (Var "z") a) (Snd (Var "hz2%"))))))))
        val sgSet = her sg (UPair a a) sgSubPair (pairSet a a (Var "hs%") (Var "hs%"))
        val unionTy = fn z => Exists "y" TClass (And (In (Var "y") pr) (In z (Var "y")))
        val aInPr = asT (In a pr) (asT (inUPair a a sg) (Pair (Var "hs%", orInl (Eq a a) (Eq a sg) (Refl a))))
        val sgInPr = asT (In sg pr) (asT (inUPair sg a sg) (Pair (sgSet, orInr (Eq sg a) (Eq sg sg) (Refl sg))))
        val succSubUnion =
          Lam ("z", TClass, Lam ("hz%", In (Var "z") (mkSucc a),
            asT (In (Var "z") (App (Const "Union", pr))) (
              succCases (Var "z", a, Var "hz%", unionTy (Var "z"))
                (Lam ("hza%", In (Var "z") a,
                   ExIntro ("y", TClass, And (In (Var "y") pr) (In (Var "z") (Var "y"))) a (Pair (aInPr, Var "hza%"))))
                (Lam ("e%", Eq (Var "z") a,
                   ExIntro ("y", TClass, And (In (Var "y") pr) (In (Var "z") (Var "y"))) sg
                     (Pair (sgInPr, asT (In (Var "z") sg) (asT (And (IsSet a) (Eq (Var "z") a)) (Pair (Var "hs%", Var "e%"))))))))))
        val unionSet = App (App (Const "axm_union_set", pr), pairSet a sg (Var "hs%") sgSet)
      in
        Lam ("a", TClass, Lam ("hs%", IsSet a, her (mkSucc a) (App (Const "Union", pr)) succSubUnion unionSet))
      end
    (* |K| is never V: |K| is a subclass of On, but {{0}} is a set that is not an ordinal
       ({0} in {{0}} would give 0 in {{0}}, so 0 = {0}, so 0 in 0). *)
    val cardOfNeverV =
      let
        val e0 = EmptySet
        val s1 = UPair e0 e0
        val w = UPair s1 s1
        fun inUPair z x y = And (IsSet z) (Or (Eq z x) (Eq z y))
        fun pairSet x y hx hy = App (App (App (Const "axm_pair_set", x), y), Pair (hx, hy))
        val setS1 = pairSet e0 e0 emptySetProof emptySetProof
        val setW = pairSet s1 s1 setS1 setS1
        val wInV = asT (In w UnivV) (asT (And (IsSet w) (Const "True")) (Pair (setW, TrueIntro)))
        val s1InW = asT (inUPair s1 s1 s1) (Pair (setS1, orInl (Eq s1 s1) (Eq s1 s1) (Refl s1)))
        val e0InS1 = asT (In e0 s1) (asT (inUPair e0 e0 e0) (Pair (emptySetProof, orInl (Eq e0 e0) (Eq e0 e0) (Refl e0))))
        val card = App (Const "CardOf", Var "K")
        val interPart = App (Const "Inter", App (Const "Kappa", Lam ("a", TClass,
                          And (In (Var "a") (Const "On")) (App (App (Const "CardLessEq", Var "K"), Var "a")))))
        fun absurdFrom e = (* e : 0 = {0} *)
          App (App (emptyNoElements, e0),
            transport (Lam ("X", TClass, In e0 (Var "X"))) s1 e0 (eqSym e0 s1 e) e0InS1)
      in
        Lam ("K", TClass, Lam ("h%", Eq card UnivV,
          Let ("wc%", And (In w (Const "On")) (In w interPart),
            transport (Lam ("X", TClass, In w (Var "X"))) UnivV card (eqSym card UnivV (Var "h%")) wInV,
            Let ("ow%", And (Trans w) (Forall "B" TClass (Impl (In (Var "B") w) (Trans (Var "B")))),
              Snd (asT (And (IsSet w) (Ord w)) (Fst (Var "wc%"))),
              Let ("e0w%", inUPair e0 s1 s1,
                App (App (asT (subTy s1 w) (App (App (asT (transTy w) (Fst (Var "ow%")), s1), s1InW)), e0), e0InS1),
                App (App (App (unfolded (Or (Eq e0 s1) (Eq e0 s1)) (Snd (Var "e0w%")), Const "False"),
                          Lam ("e1%", Eq e0 s1, absurdFrom (Var "e1%"))),
                     Lam ("e2%", Eq e0 s1, absurdFrom (Var "e2%"))))))))
      end
    fun kappa x body = App (Const "Kappa", Lam (x, TClass, body))
    fun indTy q = And (In EmptySet q) (Forall "y" TClass (Impl (In (Var "y") q) (In (mkSucc (Var "y")) q)))
    fun omegaTy b = Pi ("Q", TClass, Impl (Ind (Var "Q")) (In b (Var "Q")))
    (* every element of omega is transitive: induction over {x | Trans x} *)
    val omegaElementsTrans =
      let
        val q = kappa "x" (Trans (Var "x"))
        val step =
          Lam ("y", TClass, Lam ("hy%", In (Var "y") q,
            Let ("hy2%", And (IsSet (Var "y")) (Trans (Var "y")), Var "hy%",
              asT (In (mkSucc (Var "y")) q)
                (asT (And (IsSet (mkSucc (Var "y"))) (Trans (mkSucc (Var "y"))))
                  (Pair (App (App (ordSuccSet, Var "y"), Fst (Var "hy2%")),
                         transSucc (Var "y") (Snd (Var "hy2%"))))))))
        val indQ = asT (Ind q) (asT (indTy q) (Pair (asT (In EmptySet q) (asT (And (IsSet EmptySet) (Trans EmptySet)) (Pair (emptySetProof, transEmpty))), step)))
      in
        Lam ("B", TClass, Lam ("hB%", In (Var "B") Omega,
          Snd (asT (And (IsSet (Var "B")) (Trans (Var "B")))
                 (App (App (asT (omegaTy (Var "B")) (Var "hB%"), q), indQ)))))
      end
    (* Ind omega ==> ... ==> Trans omega: induction over {x | x in omega and x subset omega} *)
    val omegaTransFromInd =
      let
        val q = kappa "x" (And (In (Var "x") Omega) (Subset (Var "x") Omega))
        fun qTy x = And (IsSet x) (And (In x Omega) (Subset x Omega))
        val io = asT (indTy Omega) (Var "hi%")
        val emptyIn = asT (In EmptySet q) (asT (qTy EmptySet)
                        (Pair (emptySetProof, Pair (Fst io, emptySubOmega))))
        val step =
          Lam ("y", TClass, Lam ("hy%", In (Var "y") q,
            Let ("hy2%", qTy (Var "y"), Var "hy%",
              let
                val yInO = Fst (Snd (Var "hy2%"))
                val ySubO = Snd (Snd (Var "hy2%"))
                val succSub =
                  Lam ("z", TClass, Lam ("hz%", In (Var "z") (mkSucc (Var "y")),
                    succCases (Var "z", Var "y", Var "hz%", In (Var "z") Omega)
                      (Lam ("hzy%", In (Var "z") (Var "y"), App (App (asT (subTy (Var "y") Omega) ySubO, Var "z"), Var "hzy%")))
                      (Lam ("e%", Eq (Var "z") (Var "y"),
                         transport (Lam ("w", TClass, In (Var "w") Omega)) (Var "y") (Var "z")
                                   (eqSym (Var "z") (Var "y") (Var "e%")) yInO))))
              in
                asT (In (mkSucc (Var "y")) q) (asT (qTy (mkSucc (Var "y")))
                  (Pair (App (App (ordSuccSet, Var "y"), Fst (Var "hy2%")),
                         Pair (App (App (Snd io, Var "y"), yInO), succSub))))
              end)))
        val indQ = asT (Ind q) (asT (indTy q) (Pair (emptyIn, step)))
      in
        Lam ("hi%", Ind Omega, Lam ("_", Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B"))),
          asT (Trans Omega) (Lam ("B", TClass, Lam ("hB%", In (Var "B") Omega,
            Snd (Snd (asT (qTy (Var "B")) (App (App (asT (omegaTy (Var "B")) (Var "hB%"), q), indQ)))))))))
      end
    (* [WHY] #8114: thm_dunaev_pr1_derived and thm_dunaev_pr2_derived derive pst_dunaev_pr1/pr2 but cite the eliminable postulates
       pst_empty_set / pst_empty_no_elements; a justification is checked without the eliminable
       postulates, so those constants are replaced by their (closed) justification terms. *)
    fun inlineConsts (binds : (string * Term) list) (t : Term) : Term =
      let
        val f = inlineConsts binds
      in
        case t of
          Const c => (case List.find (fn (n, _) => n = c) binds of SOME (_, r) => r | NONE => t)
        | Succ n => Succ (f n)
        | Pi (x, a, b) => Pi (x, f a, f b)
        | Sigma (x, a, b) => Sigma (x, f a, f b)
        | Id (a, u, w) => Id (f a, f u, f w)
        | Lam (x, a, b) => Lam (x, f a, f b)
        | App (e1, e2) => App (f e1, f e2)
        | Pair (e1, e2) => Pair (f e1, f e2)
        | Fst e => Fst (f e)
        | Snd e => Snd (f e)
        | Transport (a, q, x, y, e, px) => Transport (f a, f q, f x, f y, f e, f px)
        | Refl e => Refl (f e)
        | Let (x, ty, e1, e2) => Let (x, f ty, f e1, f e2)
        | _ => t
      end
    val inlineEmpty = inlineConsts [("pst_empty_set", emptySetProof),
                                    ("pst_empty_no_elements", emptyNoElements)]
  in
    val successorTransitivityProof = Lam ("a", TClass, Lam ("h", Trans (Var "a"),
      transSucc (Var "a") (Var "h")))

    (* [WHY] ex falso is eliminable and its justification uses no postulate, so the other
       justifications may cite it: it is replaced by its proof before they are checked *)
    (* [WHY] #8226: NatRec eliminates into Type, so IsZero and Pred are definable on the primitive
       Nat and the two Peano laws hold by computation (as for NatW). *)
    fun isZeroNat t = NatRec (Lam ("w_m", TNat, TProp), Const "True", Lam ("w_n", TNat, Lam ("w_ih", TProp, Const "False")), t)
    fun predNat t = NatRec (Lam ("w_m", TNat, TNat), NatLit 0, Lam ("w_n", TNat, Lam ("w_ih", TNat, Var "w_n")), t)
    val peanoZeroNotSucc =
      Lam ("n", TNat, Lam ("h", Id (TNat, Succ (Var "n"), NatLit 0),
        App (Transport (TNat, Lam ("w_q", TNat, Pi ("_", isZeroNat (Var "w_q"), isZeroNat (Succ (Var "n")))),
                        Succ (Var "n"), NatLit 0, Var "h", Lam ("w_z", isZeroNat (Succ (Var "n")), Var "w_z")),
             Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h")))))
    val peanoSuccInj =
      Lam ("n", TNat, Lam ("m", TNat, Lam ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
        Transport (TNat, Lam ("w_q", TNat, Id (TNat, Var "n", predNat (Var "w_q"))),
                   Succ (Var "n"), Succ (Var "m"), Var "h", Refl (Var "n")))))
    val inlineFalseElim =
      inlineConsts [("pst_false_elim", Lam ("P", TProp, Lam ("h", Pi ("Q", TProp, Var "Q"), App (Var "h", Var "P"))))]
    val eliminablePostulates : (string * Term) list = [
      (* h is annotated with the definiens of False: application does not unfold definitions,
         conversion against the declared type does *)
      ("pst_false_elim", Lam ("P", TProp, Lam ("h", Pi ("Q", TProp, Var "Q"), App (Var "h", Var "P")))),
      ("pst_peano_zero_not_succ", peanoZeroNotSucc),
      ("pst_peano_succ_inj", peanoSuccInj),
      ("pst_empty_no_elements", emptyNoElements),
      ("pst_empty_set", emptySetProof),
      ("pst_empty_ord", Pair (transEmpty, fromEmpty Trans)),
      ("pst_on_intro", Lam ("x", TClass, Lam ("h", And (IsSet (Var "x")) (Ord (Var "x")), Var "h"))),
      ("pst_on_elim", Lam ("x", TClass, Lam ("h", In (Var "x") (Const "On"), Var "h"))),
      ("pst_ind_intro", Lam ("X", TClass, Lam ("h", indBody, Var "h"))),
      ("pst_ind_elim", Lam ("Q", TClass, Lam ("h", Ind (Var "Q"), Var "h"))),
      ("pst_ord_succ_set", ordSuccSet),
      ("pst_ord_succ_ord", ordSuccOrd),
      ("pst_cardof_never_v", cardOfNeverV),
      ("pst_omega_elements_trans", omegaElementsTrans),
      ("pst_omega_trans_from_ind", omegaTransFromInd),
      ("pst_dunaev_pr1", inlineEmpty (#proofProgram thm_322_dunaev_pr1_derived)),
      ("pst_dunaev_pr2", inlineEmpty (#proofProgram thm_323_dunaev_pr2_derived))
    ]
  end

  (* [WHY] #8114: every other postulate of MKTD3, classified once. Kinds:
       "logic"   - a law of classical logic (MKTD1: the propositional axioms A0-A13);
       "type theory" - a principle of the type theory that holds in its set model (#8226);
       "theorem" - a theorem of MKTD1, assumed in MKTD3 until it is derived there; the note names
                   the MKTD1 entry that proves it, or says why the MKTD3 form differs.
     Together with mktdAxiomTable and eliminablePostulates this covers every pst_ and axm_ postulate of
     globalTheoremContext; the load-time checks below refuse an unclassified postulate and a row for
     an undeclared one. No row is of kind "theorem" now; the kind stays so that a new one is reported. *)
  val mktd3PostulateTable : (string * string * string) list = [
    ("pst_dneg_elim", "logic", ("double negation elimination (" ^ nameMKTD1 ^ " axm_prop_excluded_middle)")),
    ("pst_peirce", "logic", "Peirce's law"),
    ("pst_funext", "type theory", "function extensionality (" ^ DependentSyntax.largeTypeWord ^ "_0); holds in the set model, where a function is its graph"),
    ("pst_funext_small", "type theory", "function extensionality for a domain in " ^ DependentSyntax.smallTypeWord ^ "_0, the strict form of pst_funext used by " ^ nameMKTD2 ^ "; holds in the model of " ^ nameMKTD2 ^ ", where such a function is a family with a set domain"),
    ("pst_proof_irrelevance", "type theory", "any two proofs of a proposition are equal; holds in the set model, where Prop = {false, true}")
  ]

  fun postulateClass (c : string) : string option =
    if nameIn axiomaticWitnessNames c then SOME "class-theory axiom"
    else if List.exists (fn (n, _) => n = c) eliminablePostulates then SOME "eliminable"
    else case List.find (fn (n, _, _) => n = c) mktd3PostulateTable of
           SOME (_, k, _) => SOME k
         | NONE => NONE

  val _ =
    case List.filter (fn (n, _) => startsWithAx n andalso postulateClass n = NONE) globalTheoremContext of
      [] => ()
    | bad => raise Fail (("Unclassified " ^ nameMKTD3 ^ " postulates (add them to mktdAxiomTable or mktd3PostulateTable): ") ^
                         String.concatWith ", " (List.map #1 bad))

  val _ =
    case List.filter (fn (n, _, _) => not (List.exists (fn (m, _) => m = n) globalTheoremContext)) mktd3PostulateTable of
      [] => ()
    | bad => raise Fail ("mktd3PostulateTable has rows for undeclared postulates: " ^
                         String.concatWith ", " (List.map #1 bad))

  (* Equality lemmas are checked without declarations for their old axiom names. *)
  val _ = List.app (fn (name, body) =>
    case List.find (fn (n, _) => n = name) derivedEqualityTypes of
      SOME (_, ty) => check globalTheoremContext body ty
    | NONE => raise Fail ("Missing equality lemma type: " ^ name)) derivedEqualityProofs

  (* ------------------------------------------------------------------------ *)
  (* Selected checking (tools/check_selected.sh; hook in dependent_syntax.ML). *)
  (* [WHY] Checking a list of records loads and checks    *)
  (* only what the list uses: the selected records, the definitions whose     *)
  (* heads occur in them (closed under definition bodies) and the eliminable   *)
  (* postulates they mention. Conversion still sees the whole definitionTable, *)
  (* so a selected proof is checked exactly as in the full load. With the hook *)
  (* NONE (every other loader) everything below is checked as before.          *)
  (* ------------------------------------------------------------------------ *)
  val selectionActive : bool = Option.isSome (!mktd3CheckSelection)
  fun selectedName (n : string) : bool =
    case !mktd3CheckSelection of NONE => true | SOME w => w n
  val selectedRecords : TheoremRecord list =
    let
      val named = List.filter (fn (r : TheoremRecord) => selectedName (#name r)) allTheorems
      (* a proof that cites a record is no proof until that record is checked too *)
      val cited = if not selectionActive then []
                  else List.concat (List.map recordsCitedIn
                         (List.map (fn (r : TheoremRecord) => #proofProgram r) named @ List.map #2 eliminablePostulates))
      fun isIn l (r : TheoremRecord) = List.exists (fn (q : TheoremRecord) => #name q = #name r) l
    in
      List.filter (fn r => isIn named r orelse isIn cited r) allTheorems
    end
  val usedConstants : string list =
    let
      fun addU (x, acc) = if List.exists (fn y => y = x) acc then acc else x :: acc
      val direct =
        List.foldl (fn (r : TheoremRecord, acc) =>
            List.foldl addU acc (DependentEval.constsOf (#statement r) @
                                 DependentEval.constsOf (#proofProgram r)))
          [] selectedRecords
      fun bodyConsts c =
        List.concat (List.map (fn d => if DependentEval.definitionHead d = c
                                       then DependentEval.constsOf (DependentEval.definitionBody d)
                                       else []) DependentEval.definitionTable)
      fun close seen [] = seen
        | close seen (c :: rest) =
            if List.exists (fn y => y = c) seen then close seen rest
            else close (c :: seen) (bodyConsts c @ rest)
    in
      close [] direct
    end
  fun usesConst (c : string) : bool =
    not selectionActive orelse List.exists (fn y => y = c) usedConstants
  val checkedDefinitions =
    List.filter (fn d => usesConst (DependentEval.definitionHead d) orelse
                         (selectionActive andalso selectedName (DependentEval.definitionName d)))
      DependentEval.definitionTable
  val checkedEliminable : (string * Term) list =
    List.filter (fn (n, _) => usesConst n) eliminablePostulates
  val _ =
    if selectionActive then
      print (("[check-selection] " ^ nameMKTD3 ^ ": ") ^ Int.toString (List.length selectedRecords) ^
             " records, " ^ Int.toString (List.length checkedDefinitions) ^ " definitions, " ^
             Int.toString (List.length checkedEliminable) ^ " eliminable postulates\n")
    else ()

  val contextWithoutEliminable : Context =
    List.filter (fn (n, _) => not (List.exists (fn (m, _) => m = n) eliminablePostulates))
                globalTheoremContext

  (* The records a justification may cite. [WHY] Only those that rest on no eliminable postulate: so no
     justification depends on a postulate that it, or another justification, is to eliminate. *)
  val citableInJustification : Context =
    let
      fun isEliminable c = List.exists (fn (m, _) => m = c) eliminablePostulates
      val cited = List.concat (List.map (recordsCitedIn o #2) checkedEliminable)
    in List.mapPartial (fn r : TheoremRecord =>
         if List.exists isEliminable (axiomsUsed r) then NONE else SOME (#name r, #statement r)) cited end

  val _ =
    List.app
      (fn (name, prf) =>
         let
           val ty = case List.find (fn (n, _) => n = name) globalTheoremContext of
                      SOME (_, t) => t
                    | NONE => raise Fail ("eliminablePostulates: unknown postulate " ^ name)
         in
           check (contextWithoutEliminable @ citableInJustification) (inlineFalseElim prf) ty
           handle TypeError msg =>
             raise Fail ("eliminablePostulates: justification of " ^ name ^ " failed: " ^ msg)
         end)
      checkedEliminable

  (* Irreducible postulates a theorem rests on: its axiom footprint minus the
     eliminable ones (whose justifications use only irreducible postulates). *)
  fun irreducibleAxiomsUsed (th : TheoremRecord) : string list =
    let
      val direct = axiomsUsed th
      val viaElim =
        List.concat (List.map (fn (n, prf) =>
          if List.exists (fn d => d = n) direct
          then axiomsBehind prf else []) eliminablePostulates)
      fun isElim c = List.exists (fn (n, _) => n = c) eliminablePostulates
      fun addU (c, acc) = if List.exists (fn x => x = c) acc then acc else acc @ [c]
    in
      List.filter (not o isElim) (List.foldl addU [] (direct @ viaElim))
    end

  (* Mandatory load-time well-formedness of the axiom/constant context (#8079) *)
  val _ =
    case illFormedContextEntries globalTheoremContext of
      [] => ()
    | bad =>
        raise Fail ("VerifiedTheorems: ill-formed context entries: " ^
                    String.concatWith "; " (List.map (fn (n, m) => n ^ ": " ^ m) bad))

  (* Mandatory load-time check of the registered definitions (#8096 step 2): with every
     parameter (and the member) a class, or of its listed type (DefMemberTyped, DefType), each
     body must be a proposition. *)
  val _ =
    List.app (fn d =>
      let
        fun classes ps = List.map (fn p => (p, TClass)) ps
        fun params n = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
        val (body, pctx) =
          case d of
            DependentEval.DefPred (_, n, b) => (b, classes (params n))
          | DependentEval.DefMember (_, n, b) => (b, classes ("%0" :: params n))
          | DependentEval.DefPairMember (_, n, b) => (b, classes (["%x", "%y"] @ params n))
          | DependentEval.DefMemberTyped (_, tys, b) =>
              (b, ("%0", TClass) :: ListPair.zip (params (List.length tys), tys))
          | DependentEval.DefClass (_, b) => (b, [])
          | DependentEval.DefOperator (_, n, b) => (b, classes (params n))
          | DependentEval.DefType (_, tys, b) => (b, ListPair.zip (params (List.length tys), tys))
          | DependentEval.DefTerm (_, _, b) => (b, [])
        val ctx = pctx @ globalTheoremContext
      in
        (case d of
           DependentEval.DefClass (_, b) =>
             (check ctx b TClass handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | DependentEval.DefTerm (_, ty, b) =>
             (check ctx b ty handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | DependentEval.DefOperator (_, _, b) =>
             (check ctx b TClass handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | _ =>
             case (sortOf ctx body handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m)) of
               TProp => ()
             | _ => raise Fail ("definition " ^ DependentEval.definitionName d ^ " is not a proposition"))
      end) checkedDefinitions

  (* [WHY] M1 (ticket #8133): the definitions are declared constants with
     checked bodies.  Besides the typing above: each definition has its own name; a body uses no
     free variable except its template parameters; and no definition depends on itself, directly
     or through other definitions (the heads are partly ordered), so unfolding terminates and
     every definition is an abbreviation. *)
  val _ =
    let
      val defs = DependentEval.definitionTable
      val names = List.map DependentEval.definitionName defs
      fun dup [] = NONE
        | dup (n :: r) = if List.exists (fn m => m = n) r then SOME n else dup r
      val _ = case dup names of SOME n => raise Fail ("definition " ^ n ^ " is declared twice") | NONE => ()
      val _ =
        List.app (fn d =>
          case List.filter (fn x => not (List.exists (fn p => p = x) (DependentEval.definitionParams d)))
                 (DependentEval.freeVars (DependentEval.definitionBody d)) of
            [] => ()
          | x :: _ => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": free variable " ^ x)) defs
      val heads = List.map DependentEval.definitionHead defs
      fun uses h =
        List.concat (List.map (fn d => if DependentEval.definitionHead d = h
                                       then DependentEval.constsOf (DependentEval.definitionBody d) else []) defs)
      fun visit path h =
        if List.exists (fn p => p = h) path then
          raise Fail ("definitions are circular: " ^ String.concatWith " -> " (List.rev (h :: path)))
        else
          List.app (fn c => if List.exists (fn k => k = c) heads then visit (h :: path) c else ()) (uses h)
    in
      List.app (visit []) heads
    end

  (* #8193: every membership definition is false for a proper-class member (see
     DependentEval.properClassFalse and the MKTD3 model article). *)
  val _ =
    List.app (fn d => case DependentEval.membershipGuardViolation d of
                        NONE => () | SOME reason => raise Fail reason)
      DependentEval.definitionTable

  (* Mandatory load-time verification of all MKTD3-system theorems; in selected checking one
     PASS/FAIL line per selected record and no exception, so every selected record is reported. *)
  val _ =
    if selectionActive then
      (List.app (fn r =>
         case verifyTheorem r of
           Verified _ => print ("[check-selection] PASS record " ^ #name r ^ "\n")
         | VerificationFailed e => print ("[check-selection] FAIL record " ^ #name r ^ ": " ^ #error e ^ "\n"))
         selectedRecords;
       List.app (fn d => if selectedName (DependentEval.definitionName d)
                         then print ("[check-selection] PASS definition " ^ DependentEval.definitionName d ^ "\n")
                         else ())
         checkedDefinitions)
    else
    case List.filter (fn (VerificationFailed _) => true | _ => false) (verifyAll ()) of
      [] => ()
    | failures =>
        raise Fail ("VerifiedTheorems load-time check failed: " ^
                    String.concatWith "; "
                      (List.map (fn VerificationFailed r => #name r ^ ": " ^ #error r | _ => "") failures))

end;
