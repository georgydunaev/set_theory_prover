(* program/shared/html/shared_theorems.ML: the statements that several formal systems have, and the field
   "In Systems" of their standalone pages. Loaded by html_common.ML.

   [WHY] Every system is exported by its own process, which does not see the entries of the others;
   the names also differ from system to system. This table is the only place that says which entries
   state the same thing. One row per statement, one column per system; "" means that the system has
   no such axiom or theorem. A second name in a column is a second entry with the same statement;
   the first name is the one that the other systems link to. MKTD2 and MKTD3 share their names.

   Two entries are the same statement when they differ only in notation, in the form of the
   connectives (conjunction or implications, order of the premises), in unfolded definitions, or in
   how the quantifiers are restricted to sets; an axiom may be a theorem elsewhere. A weaker or
   stronger statement does not belong to the row: NBGT's regularity (for sets only), the facts about
   Kuratowski pairs (NBGT, MKTDS, BASE) next to those about Dunaev pairs (MKTD1A, MKTD2, MKTD3).
   A scheme with a class term T and one with a variable for it, or with a quantifier over it, state the same.
   Definitions and rules of inference are not listed, and the theory ZFCT has no column.

   The names are checked when the pages are made (check_shared_theorems): each generator refuses a
   name of its own column that it does not have. The outline anchors of MKTD1A
   come from its outline specification. *)

val shared_theorems : (string * string * string * string * string) list = [
  (* NBGT, MKTDS, BASE, MKTD1A, MKTD2 and MKTD3 *)
  (* logic *)
  ("weakening", "", "weakening", "axm_prop_weakening", "thm_a01"),
  ("frege", "", "frege", "axm_prop_frege", "thm_a02"),
  ("", "", "", "axm_prop_conj_left", "thm_a03"),
  ("", "", "", "axm_prop_conj_right", "thm_a04"),
  ("", "", "", "axm_prop_conj_intro", "thm_a05"),
  ("", "", "", "axm_prop_disj_left", "thm_a06"),
  ("", "", "", "axm_prop_disj_right", "thm_a07"),
  ("", "", "", "axm_prop_disj_elim", "thm_a08"),
  ("", "", "", "axm_prop_neg_intro", "thm_a09"),
  ("double_negation", "double_negation", "double_negation", "", "thm_a10"),
  ("", "", "", "axm_prop_ex_falso", "thm_a11"),
  ("instantiation", "", "instantiation", "", "thm_forall_inst"),
  ("quantified_implication", "all_imp", "quantified_implication", "", "thm_d01"),
  ("", "ex_intro", "", "", "thm_exists_intro"),
  ("refl", "refl", "refl", "", ""),
  ("leibniz", "leibniz", "leibniz", "", ""),
  ("eq_symmetric", "", "eq_symmetric", "", ""),
  (* classes and sets *)
  ("extensionality", "extensionality", "extensionality", "thm_extensionality", "axm_extensionality"),
  ("equal_classes_same_elements", "", "equal_classes_same_elements", "thm_left_in_sound", ""),
  ("members_are_sets", "", "members_are_sets", "", ""),
  ("empty_is_empty", "", "empty_is_empty", "", ""),
  ("universal_class_members", "", "universal_class_members", "thm_set_in_universal_class", "thm_every_set_in_v"),
  ("universal_class_is_proper", "", "universal_class_is_proper", "thm_v_is_proper_class", "thm_universal_class_proper"),
  ("", "russell_class_is_proper", "russell_class_is_proper", "", "thm_russell_class_not_set"),
  ("pairing", "", "pairing", "axm_pair_set", "axm_pair_set"),
  ("union_set", "union_set", "union_set union_is_set", "thm_union", "axm_union_set"),
  ("power_set", "", "power_of_set_is_set", "axm_exponent", "axm_exponent"),
  ("subclass_of_set_is_set", "", "subclass_of_set_is_set", "axm_heredity", "axm_heredity"),
  ("", "comprehension_elim", "comprehension_elim", "axm_comprehension_elim", ""),
  ("", "comprehension_intro", "comprehension_intro", "axm_comprehension_intro", ""),
  ("", "class_member", "", "thm_class_comprehension", ""),
  ("", "set_exists", "set_exists", "", ""),
  ("empty_is_set", "empty_is_set", "empty_is_set", "", "thm_emptyset_is_set"),
  ("replacement", "replacement", "replacement", "", ""),
  ("infinity", "", "omega_is_set", "axm_omega_is_set", "axm_omega_set"),
  ("global_choice", "global_choice", "global_choice", "", ""),
  ("", "", "", "axm_global_choice", "axm_global_choice"),
  ("", "tarski", "tarski", "axm_tarski_universes", "axm_tarski_universes"),
  ("", "", "join_is_set", "", "thm_binary_union_set"),
  ("inter_is_set", "", "separation", "", "thm_inter_set_left"),
  (* regularity *)
  ("", "regularity", "regularity", "thm_regularity", "thm_minimal_member"),
  ("", "", "", "axm_regularity", "axm_regularity"),
  ("no_self_member", "", "not_in_itself", "thm_not_in_self", "thm_no_class_in_itself"),
  ("not_in_each_other", "", "not_in_each_other", "", "thm_no_two_cycle"),
  (* inclusion *)
  ("empty_sub", "", "empty_sub", "thm_empty_set_is_subclass", "thm_emptyset_subset_all thm_emptyset_is_subclass"),
  ("sub_reflexive", "", "sub_reflexive", "", "thm_subset_refl"),
  ("sub_transitive", "", "sub_transitive", "", "thm_subset_trans"),
  ("sub_antisymmetric", "", "sub_antisymmetric", "", "thm_subset_antisym"),
  ("", "", "in_join_left", "", "thm_union_subset_left"),
  ("", "", "in_join_right", "", "thm_union_subset_right"),
  ("", "", "inter_greatest_lower_bound", "", "thm_subset_inter"),
  ("", "", "join_least_upper_bound", "", "thm_union_subset"),
  ("", "", "compl_antitone", "", "thm_complement_antitone"),
  ("", "", "union_monotone", "", "thm_big_union_monotone"),
  ("", "", "union_upper_bound", "", "thm_member_subset_big_union"),
  ("", "", "meet_lower_bound", "", "thm_big_inter_subset_member"),
  ("", "", "power_monotone", "", "thm_power_monotone"),
  (* the algebra of classes *)
  ("", "", "inter_idempotent", "", "thm_inter_idem"),
  ("", "", "", "thm_inter_of_equals_right", "thm_inter_of_equals_right"),
  ("", "", "", "thm_inter_of_equals_left", "thm_inter_of_equals_left"),
  ("", "", "inter_commutative", "", "thm_inter_comm"),
  ("", "", "inter_associative", "", "thm_inter_assoc_eq thm_inter_assoc"),
  ("", "", "inter_empty", "", "thm_inter_emptyset"),
  ("", "", "inter_universal", "", "thm_inter_universal_class"),
  ("", "", "join_idempotent", "", "thm_union_idem"),
  ("", "", "join_commutative", "", "thm_union_comm"),
  ("", "", "join_associative", "", "thm_union_assoc"),
  ("", "", "join_empty", "", "thm_union_emptyset"),
  ("", "", "join_universal", "", "thm_union_universal_class"),
  ("", "", "absorption_join", "", "thm_union_absorbs_inter"),
  ("", "", "absorption_inter", "", "thm_inter_absorbs_union"),
  ("", "", "distributive_inter", "", "thm_inter_distrib_union"),
  ("", "", "distributive_join", "", "thm_union_distrib_inter_eq thm_union_distrib_inter"),
  ("", "", "compl_compl", "", "thm_complement_involutive"),
  ("", "", "de_morgan_join", "", "thm_complement_union"),
  ("", "", "de_morgan_inter", "", "thm_complement_inter"),
  ("", "", "inter_compl", "", "thm_inter_complement"),
  ("", "", "join_compl", "", "thm_union_complement"),
  ("", "", "diff_as_inter", "", "thm_difference_as_inter"),
  ("", "", "diff_of_join", "", "thm_difference_union"),
  ("", "", "diff_of_inter", "", "thm_difference_inter"),
  ("", "", "upair_commutative", "", "thm_upair_comm"),
  ("", "", "", "thm_singleton_is_set", "thm_singleton_is_set"),
  (* pairs *)
  ("pair_of_sets_is_set", "pair_is_set", "pair_of_sets_is_set", "", ""),
  ("pair_injective", "pair_injective", "pair_injective", "", "thm_kuratowski_pair_injectivity"),
  ("", "", "", "thm_projections_of_pair", "thm_dunaev_tagged_pair_proj"),
  ("", "", "", "thm_dunaev_first_projection", "thm_dunaev_pr1_derived thm_dunaev_pair_fst_beta"),
  ("", "", "", "thm_dunaev_second_projection", "thm_dunaev_pr2_derived thm_dunaev_pair_snd_beta"),
  (* ordinals *)
  ("eq_transitive", "", "eq_transitive", "", ""),
  ("sub_universal", "", "sub_universal", "", ""),
  ("singleton_of_set_is_set", "", "singleton_of_set_is_set", "", ""),
  ("successor_is_set", "", "successor_is_set", "", ""),
  ("successor_not_empty", "", "successor_not_empty", "", ""),
  ("zero_natural", "", "zero_natural", "", ""),
  ("successor_natural", "", "successor_natural", "", ""),
  ("natural_induction", "", "natural_induction", "", ""),
  ("omega_least", "", "omega_least", "", ""),
  ("in_successor", "", "in_successor", "", "thm_member_of_successor"),
  ("successor_injective", "", "successor_injective", "", "thm_successor_injective"),
  ("omega_inductive", "", "omega_inductive", "thm_omega_inductive", "thm_omega_ind"),
  ("", "", "", "thm_universal_class_inductive", "thm_v_ind"),
  ("", "", "", "thm_ordinals_inductive", "thm_on_ind"),
  ("omega_transitive", "", "omega_transitive", "thm_omega_transitive", "thm_tr_omega"),
  ("", "", "", "thm_omega_ordinal", "thm_ord_omega"),
  ("", "", "", "thm_omega_in_ordinals", "thm_omega_in_on"),
  ("", "", "", "thm_ordinals_is_ordinal", "thm_ordinals_is_ordinal"),
  ("", "", "", "thm_empty_limit_ordinal", "thm_empty_limit_ordinal"),
  ("", "", "", "thm_omega_not_class_preuniverse", "thm_omega_not_class_preuniverse"),
  ("", "", "", "thm_burali_forti_on_proper", "thm_ordinals_proper"),
  (* Ordinal arithmetic. Both columns define the sum, the product and the power by the same recursion:
     F(b) is the union of a start and of all S(F(c)) for c in b. The number 1 is written Succ(0) in
     MKTD1A and {0} in MKTD3. *)
  ("", "", "", "thm_ordinal_sum_zero", "thm_ordinal_sum_zero"),
  ("", "", "", "thm_ordinal_sum_successor", "thm_ordinal_sum_successor"),
  ("", "", "", "thm_ordinal_sum_one", "thm_ordinal_sum_one"),
  ("", "", "", "thm_ordinal_sum_left_monotone", "thm_ordinal_sum_left_monotone"),
  ("", "", "", "thm_ordinal_sum_associative", "thm_ordinal_sum_associative"),
  ("", "", "", "thm_ordinal_subtraction", "thm_ordinal_subtraction"),
  ("", "", "", "thm_ordinal_product_zero", "thm_ordinal_product_zero"),
  ("", "", "", "thm_ordinal_product_successor", "thm_ordinal_product_successor"),
  ("", "", "", "thm_ordinal_product_one", "thm_ordinal_product_one"),
  ("", "", "", "thm_ordinal_product_left_monotone", "thm_ordinal_product_left_monotone"),
  ("", "", "", "thm_ordinal_product_distributive", "thm_ordinal_product_distributive"),
  ("", "", "", "thm_ordinal_product_associative", "thm_ordinal_product_associative"),
  ("", "", "", "thm_ordinal_division", "thm_ordinal_division"),
  ("", "", "", "thm_ordinal_division_unique", "thm_ordinal_division_unique"),
  ("", "", "", "thm_ordinal_power_zero", "thm_ordinal_power_zero"),
  ("", "", "", "thm_ordinal_power_successor", "thm_ordinal_power_successor"),
  ("", "", "", "thm_ordinal_power_left_monotone", "thm_ordinal_power_left_monotone"),
  ("", "", "", "thm_ordinal_power_of_sum", "thm_ordinal_power_of_sum"),
  ("", "", "", "thm_ordinal_power_of_product", "thm_ordinal_power_of_product"),
  (* cardinals *)
  ("", "", "", "thm_subclass_implies_card_less_eq", "thm_subclass_implies_card_less_eq"),
  ("", "", "", "thm_card_less_eq_transitive", "thm_card_less_eq_transitive"),
  ("", "", "", "thm_cantor_no_injection", "thm_power_not_card_less_eq"),
  ("", "", "", "thm_cantor_bernstein", "thm_equinumerous_classes_same_cardinality"),
  ("", "", "", "thm_cardinality_idempotent", "thm_cardinality_idempotent"),
  ("", "", "", "thm_cardinal_iff_own_cardinality", "thm_cardinal_iff_own_cardinality"),
  ("", "", "", "thm_cardinality_is_cardinal", "thm_cardinality_is_cardinal"),
  ("", "", "", "thm_omega_cardinal", "thm_omega_card"),
  ("", "", "", "thm_set_less_than_universal_class", "thm_set_less_than_universal_class"),
  ("", "", "", "thm_cardinality_of_universal_class", "thm_cardinality_of_universal_class"),
  ("", "", "", "thm_ordinals_cardinal", "thm_ordinals_is_cardinal thm_on_card"),
  ("", "", "", "thm_universal_class_not_cardinal", "thm_v_not_card"),
  ("", "", "", "thm_universal_class_is_tight", "thm_universal_class_tight")
];

(* The names of a row in one system. *)
fun shared_names system (nbgt, mktds, base, mktd1, mktd23) =
  String.tokens Char.isSpace
    (if system = nameNBGT then nbgt else if system = nameMKTDS then mktds else if system = nameBASE then base
     else if system = nameMKTD1A then mktd1
     else if system = nameMKTD2 orelse system = nameMKTD3 then mktd23 else "");

(* The anchors that an outline specification gives to its rows: (name, anchor). Only MKTD1A's headings have
   a namespace; in the other systems the anchor of a row is its name.
   [WHY] So no system reads the files of another one for its links, and a change of one system leaves the pages of the
   others as they are (tools/render_inputs.py). *)
fun outline_spec_anchors (spec : outline_spec_line list) =
  let
    fun scope ((_, st) :: _) = st | scope [] = NONE
    fun leave level ((l, st) :: up) = if l >= level then leave level up else (l, st) :: up
      | leave _ [] = []
    fun step (OlsHeading (level, _, _, mark), (up, found)) =
          let val outer = leave level up
          in ((level, outline_scope (scope outer) mark) :: outer, found) end
      | step (OlsPlace _, state) = state
      | step (OlsEntry n, (up, found)) = (up, (n, outline_derived_name (scope up) n) :: found)
  in #2 (List.foldl step ([], []) spec) end;

local
  val mktd1_anchors = outline_spec_anchors (read_outline_spec "mktd1/outline.txt")
in
  fun outline_anchor system name =
    let
      val anchors = if system = nameMKTD1A then mktd1_anchors else []
    in case List.find (fn (n, _) => n = name) anchors of SOME (_, a) => a | NONE => name end
end;

(* The cell of the field "In Systems" from (system, name in that system): all systems in their
   order; a system with the theorem is a link to its outline row. NONE when fewer than two have it.
   [prefix] leads from the page to the root of the logical page addresses. *)
fun systems_cell prefix present =
  let
    fun one system =
      case List.find (fn (s, _) => s = system) present of
          SOME (_, name) =>
            htAA [htAttr "class" "sym-link",
                  htAttr "href" (prefix ^ system_file system "outline" ^ ".html#" ^ outline_anchor system name),
                  htAttr "title" name] system
        | NONE => system
  in
    if List.length present < 2 then NONE
    else SOME (String.concatWith ", " (List.map one all_systems))
  end;

(* (system, name) of the statement that [system] calls [name]; [] when the table has no such row.
   In its own system the entry itself is named, also when it is a second entry of the row. *)
fun same_statement system name =
  case List.find (fn r => List.exists (fn n => n = name) (shared_names system r)) shared_theorems of
      NONE => []
    | SOME r => List.mapPartial (fn s =>
        if s = system then SOME (s, name)
        else case shared_names s r of n :: _ => SOME (s, n) | [] => NONE) all_systems;

val in_systems_label = "In Systems";

(* Stop the export when the column of [system] names an entry that the system does not have. *)
fun check_shared_theorems system has_entry =
  List.app (fn r => List.app (fn n =>
      if has_entry n then ()
      else raise Fail ("shared_theorems.ML: " ^ system ^ " has no axiom or theorem " ^ n))
    (shared_names system r)) shared_theorems;
