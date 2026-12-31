(* program/mktds/mktds_variable_list_values.ML: in a complete extension the value of a list of variables gives the values of the variables; and a formula
   that is true for all values of the variables in a list is true. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_variable_lists.ML";
structure MKTDSVariableListValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    val some_member = MKTDSExtensionSets.some_member
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSExtensionSentences MKTDSEvaluationFormulas
         MKTDSEvaluationConditions MKTDSEvaluationTruth MKTDSVariableLists
    val zero = MKTDSProofCodes.zero
    val (c, e, m, r, s, t, v, y, z) = (V "c'", V "e'", V "m'", V "r'", V "s'", V "t'", V "v'", V "y'", V "z'")
    val [vc, ve, vm, vr, vs, vt, vv, vy, vz] = List.map Var [c, e, m, r, s, t, v, y, z]
    val (set_of, row, update) = (A.member_set, Model.row, Model.update)
    val (hm, hv) = (point_of vm, point_of vv)
    val sz = assume (set vz)
    val hy = assume (mem vy listed_names)
    val sy_ = set_of hy
    val y_plain = #1 (listed_parts hy)
    val hr = assume (R.assignment vr)
  in
    (* r gives a point to each variable of the term t; and r and s are the same there *)
    fun valued r t = all_set z (disj (not_free vz t) (mem (row r vz) points))
    fun same_values t r s = all_set z (disj (not_free vz t) (eq (row r vz) (row s vz)))
    (* |- p(z) for a set z, from proofs for z = y and for not z = y *)
    fun at_y_or_not f g = allSetI z (two_cases (eq vz vy) f g)
    fun row_at_y (s, ss, hm) e = trans (cong (row (update s vy (element hm))) e) (at_with [ss, sy_, set_of hm] [s, vy, element hm] Model.update_same)
    fun row_elsewhere (s, ss, hm) no = impE (at_with [ss, sy_, set_of hm, sz] [s, vy, element hm, vz] Model.update_other) no

    (* ---- the value of a list ---- *)
    (* |- the quotation of the tree c has the value tree_point(c) at each assignment *)
    fun value_of_quotation hs hc =
      move (R.has_value (Pr.quotation (element hc)) (R.assignment_name hs)) (sym (is_tree_point (element hc))) (R.closed_value hs (quotation_closed hc))
    fun has_list_value t r = ex_in e points (conj (R.has_value t r ve) (ex s (conj (gives ve vs) (same_values t r vs))))
    val lists_have_values =       (* all t in variable_lists. for an assignment with points for its variables, t has a value; the value gives these points *)
      let
        fun p t = all r (imps [R.assignment vr, valued vr t] (has_list_value t vr))
        fun enter t th = allI r (impIs [R.assignment vr, valued vr t] th)
        val nothing_given =
          let val hn = assume (mem vy A.names)
              val i = at_points value_of_other_variable [tree_point_in (M.name_tree hn), hv]
              val th = move (gives_row zero_ vy) (sym (allInE zero_at_names hn)) (andI2 zero_point (allInI v points i))
          in folded_ (gives zero_ all_zero) (andI2 all_zero_is_assignment (allInI y A.names th)) end
        val at_0 =
          let val value_ = allSetE R.value_of_zero (R.set_of_assignment hr)
              val same = allSetI z (orI1 (eq (row vr vz) (row all_zero vz)) (L.absent_from [sz] vz A.pa_zero))
          in enter A.pa_zero (some_member (has_list_value A.pa_zero vr) zero_point (andI2 value_
               (exI s (conj (gives zero_ vs) (same_values A.pa_zero vr vs)) all_zero (andI2 nothing_given same)))) end
        fun step (ht, ih) =
          let
            val u = longer_list vy vt
            val given_ = assume (valued vr u)
            val st = set_of ht
            val hm = orE2 (allSetE given_ sy_) (raa (mem (row vr vy) points) (notE (#1 (names_of_longer (hy, st, sy_) (assume (not_free vy u)))) (refl vy)))
                          (assume (mem (row vr vy) points))
            val old = allSetI z (orE2 (allSetE given_ sz) (orI1 (mem (row vr vz) points) (#2 (names_of_longer (hy, st, sz) (assume (not_free vz u)))))
                          (orI2 (not_free vz vt) (assume (mem (row vr vz) points))))
            val y_name = name_of_listed hy
          in enter u (cut_members (impEs (allE vr ih) [hr, old], fn (he, th) => obtain (andE2 th) (fn (_, h) =>
              let
                val (hg, same) = (andE1 h, andE2 h)
                val s = (case concl hg of Node (_, _, [_, _, s]) => s | _ => raise MKTDS "lists_have_values")
                val q_value = value_of_quotation hr (M.name_tree y_name)
                val y_value = impEs (allInE (allSetE (allE vr R.value_of_variable) sy_) hm) [hr, refl (row vr vy)]
                val known_ = [q_value, y_value, andE1 th]
                fun leaf w = List.find (fn h => (case concl h of Node (_, _, [_, w', _, _]) => w' = w | _ => false)) known_
                val value_ = R.value_from (leaf, [sy_, st, set_of (quotation_closed (M.name_tree y_name))], R.set_of_assignment hr) u
                val hs = assignment_given hg
                val new = (s, R.set_of_assignment hs, hm)
                val s' = update s vy (row vr vy)
                fun q w = disj (not_free vz u) (eq (row vr vz) w)
                val same' = at_y_or_not (fn e => orI2 (not_free vz u) (trans (cong (row vr) e) (sym (row_at_y new e))))
                      (fn no => move q (sym (row_elsewhere new no)) (orE2 (allSetE same sz)
                          (orI1 (eq (row vr vz) (row s vz)) (not_in_longer (hy, term_of_list ht, sz) (no, assume (not_free vz vt))))
                          (orI2 (not_free vz u) (assume (eq (row vr vz) (row s vz))))))
                val w = R.value_name value_
              in some_member (has_list_value u vr) (point [he, hm, tree_point_in (M.name_tree y_name)] w)
                   (andI2 value_ (exI (V "s'") (conj (gives w vs) (same_values u vr vs)) s' (andI2 (longer (y_name, hm, he) hg) same'))) end))) end
      in list_induction p at_0 step end

    (* ---- all values ---- *)
    val hc = assume (mem vc R.plain_codes)
    val all_hold_open =           (* y in plain_names, c a formula: if (for all y, c) is in h, then c is, with the variable y in it *)
      let
        val hy = assume (mem vy R.plain)
        val (name_, code_) = (#1 (R.plain_name hy), R.plain_is_code hc)
        val all_ = R.over [hy, hc] (A.forall vy vc)
        val h = assume (R.holds (A.forall vy vc) zero)
        val itself = allInE (allSetE K.substitution_of_itself (set_of hy)) code_
        val instance_ = A.proved (A.instantiation_member name_ (A.variable_term name_) itself)
        val th = P.follows [code_, name_] instance_ [impE (iffE1 (R.holds_is_member (R.plain_is_code all_))) h]
      in allInI y R.plain (allInI c R.plain_codes (impI (concl h) (impE (iffE2 (R.holds_is_member code_)) th))) end
    fun at_all_values t c = all r (imps [R.assignment vr, valued vr t] (R.holds c vr))
    val true_for_all_values =     (* t in variable_lists, c a formula: c is true if it is true at each assignment with points for the variables of t *)
      let
        fun p t = all_in c R.plain_codes (imp (at_all_values t vc) (R.holds vc zero))
        fun enter t th = allInI c R.plain_codes (impI (at_all_values t vc) th)
        val at_0 = enter A.pa_zero (impEs (allE zero (assume (at_all_values A.pa_zero vc)))
              [R.none_for_all, allSetI z (orI1 (mem (row zero vz) points) (L.absent_from [sz] vz A.pa_zero))])
        fun step (ht, ih) =
          let
            val u = longer_list vy vt
            val given_ = assume (at_all_values u vc)
            val old = assume (valued vr vt)
            val all_ = allInE (allInI y R.plain (R.over [assume (mem vy R.plain), hc] (A.forall vy vc))) y_plain
            val ss = R.set_of_assignment hr
            val new = (vr, ss, hm)
            val r' = update vr vy vm
            val valued_ = at_y_or_not
              (fn e => orI2 (not_free vz u) (move (fn w => mem w points) (sym (row_at_y new e)) hm))
              (fn no => orE2 (allSetE old sz) (orI1 (mem (row r' vz) points) (not_in_longer (hy, term_of_list ht, sz) (no, assume (not_free vz vt))))
                  (orI2 (not_free vz u) (move (fn w => mem w points) (sym (row_elsewhere new no)) (assume (mem (row vr vz) points)))))
            val each = allInI m points (impEs (allE r' given_) [R.updated hr sy_ hm, valued_])
            val i = impE (allE vr (allInE (allInE R.holds_universal y_plain) hc)) hr
            val th = allI r (impIs [concl hr, concl old] (impE (iffE2 i) (renamed_to (right_side i) each)))
          in enter u (impE (allInE (allInE all_hold_open y_plain) hc) (impE (allInE ih all_) th)) end
      in list_induction p at_0 step end
  end
end;
