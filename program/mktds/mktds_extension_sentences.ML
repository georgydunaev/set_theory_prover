(* program/mktds/mktds_extension_sentences.ML: the assignment that gives 0 to each name, and formulas without free variables, which mean the same at
   each assignment. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md. *)
use "mktds/mktds_extension_matching.ML";
structure MKTDSExtensionSentences =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure R = MKTDSExtensionTruth
    structure V' = MKTDSMetalemmaVerifier
    structure W = MKTDSExtensionValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionMatching
    val (s, v, y, z) = (V "s", V "v", V "y", V "z")
    val [vs, vv, vy, vz] = List.map Var [s, v, y, z]
    val (names, codes) = (A.names, V'.codes)
    val set_of = A.member_set
    val row = Model.row
    val zero_set = is_set [] zero
    fun out th = case concl th of Node ("In", _, [u, Node ("Class", [w], [p])]) => impE (class_elim w p u) th | _ => raise MKTDS "out"
    fun into (u, t) su th = case t of Node ("Class", [w], [p]) => impEs (class_intro w p u) [su, th] | _ => raise MKTDS "into"
  in
    (* ---- the assignment that gives 0 to each name ---- *)
    val u' = V "u" val z' = V "z'"
    val value_ = class z' (conj (mem (Var u') names) (mem (Var z') zero_))
    val () = define_term ("all_zero", ["h"], Model.graph u' value_)
    val all_zero = sy "all_zero" [vh_]
    fun value_at y = class z' (conj (mem y names) (mem (Var z') zero_))
    fun zero_row sy_ = let val y = set_name sy_ in Model.named_row [sy_] all_zero (u', value_) y end       (* |- its value at y is value_at y *)
    val zero_at_names = allInI y names (let val hy = assume (mem vy names) in
      trans (zero_row (set_of hy)) (same_class (value_at vy) zero_ (fn h => andE2 (out h)) (fn h => into (element h, value_at vy) (set_of h) (andI2 hy h))) end)
    val zero_elsewhere = allSetI y (let val sy_ = assume (set vy) val no = assume (neg (mem vy names)) in
      impI (concl no) (trans (zero_row sy_) (same_class (value_at vy) zero (fn h => raa (mem (element h) zero) (notE no (andE1 (out h))))
        (fn h => raa (mem (element h) (value_at vy)) (MKTDSTruthClasses.not_in_empty h)))) end)
    val all_zero_is_set =
      let
        val g = Model.graph u' value_
        val def = unfold (Model.own_names all_zero) all_zero
        val th = Model.with_universe (set_of zero_point) (fn (su, hw, us) =>
          let
            val u = set_name su
            val trans_ = List.nth (us, 1)
            fun into_u h h' = allInE (open_def (allInE (open_def trans_) h)) h'
            val zero_in = into_u (hd us) MKTDSTheoryTowers.zero_natural
            val one_in = move (fn w => mem w u) (sym (unfold [] (one zero))) (allInE (allInE (open_def (List.nth (us, 5))) zero_in) zero_in)
            fun bit f tag = fn [(_, SOME h)] => move (fn w => mem w u) (sym (unfold [] (sy f [element h]))) (Model.pair_in_universe us tag h) | _ => raise MKTDS "all_zero_is_set"
            val names_in = K.least_induction ("isNameClosed", names) (fn w => mem w u) [fn _ => zero_in, bit "bit0" zero_in, bit "bit1" one_in]
            val inside = close_def_with [z] (sub g u) (allInI z g ((fn h => obtain (out h) (fn (_, h') => obtain h' (fn (_, h') =>
              let val ths = parts 4 h' val (is_pair, m) = (List.nth (ths, 2), List.nth (ths, 3))
                  val both = out m
              in move (fn w => mem w u) (sym is_pair) (Model.pair_in_universe us (allInE names_in (andE1 both)) (into_u hw (andE2 both))) end))) (assume (mem vz g))))
          in Model.included_in su inside end)
      in move set (sym def) th end
    val all_zero_is_assignment = close_def_with [y] (R.assignment all_zero) (andI2 all_zero_is_set (allSetI y
      (let val sy_ = assume (set vy)
           val p = W.is_value points
       in two_cases (mem vy names) (fn hy => move p (sym (allInE zero_at_names hy)) (W.member_is_value zero_point))
            (fn no => move p (sym (impE (allSetE zero_elsewhere sy_) no)) (W.none_is_value points)) end)))
    val all_zero_is_given =                       (* the assignment without entries gives it *)
      let val hy = assume (mem vy names) val hv = point_of vv
          val i = at_points nothing_assigned_gives_zero [tree_point_in (M.name_tree hy), hv]
          fun p w = conj (mem w points) (all_in v points (iff (assigns nothing_assigned (tree_point vy) vv) (eq vv w)))
          val th = move p (sym (allInE zero_at_names hy)) (andI2 zero_point (allInI v points i))
      in folded_ (given_by all_zero nothing_assigned) (andI2 all_zero_is_assignment (allInI y names th)) end

    (* ---- a formula without free variables ---- *)
    val () = define_form ("isSentence", ["c"], all_in y names (not_free vy vc))
    fun sentence c = sy "isSentence" [c]
    val sentences_hold =                             (* a sentence holds at the assignment all_zero <-> it is in h *)
      let val hc = assume (mem vc codes) val h = assume (sentence vc)
          val sz = assume (set vz)
          val needs = allSetI z (two_cases (mem vz names) (fn hz => orI2 (eq (row all_zero vz) zero) (allInE (opened_fresh h) hz))
                (fn no => orI1 (not_free vz vc) (impE (allSetE zero_elsewhere sz) no)))
          val e = impEs (allE all_zero (allInE W.codes_without_values hc)) [all_zero_is_set, needs]
          val u = R.holds vc all_zero
          val def = iffI (unfold [] u) (fold [] u)
      in allInI c codes (impI (concl h) (move (fn w => iff u (mem w vh_)) e def)) end
  end
end;
