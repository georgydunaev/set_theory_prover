(* program/mktds/mktds_evaluation_truth.ML: in a complete extension the evaluations give a bounded formula the value 1 if it is true and the value 0 if not.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md.

   givesValuesOf(h, e, s): the assignment s gives a point to each name, and it is the value that the list e gives to the variable. *)
use "mktds/mktds_evaluation_conditions.ML";
use "mktds/mktds_values_agreement.ML";
structure MKTDSEvaluationTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionMatching MKTDSEvaluationFormulas MKTDSEvaluationSteps
         MKTDSEvaluationJoins MKTDSEvaluationValues MKTDSEvaluationConditions
    val (e, m, k, s, t, v, y, z) = (V "e'", V "m'", V "k'", V "s'", V "t'", V "v'", V "y'", V "z'")
    val [ve, vm, vk, vs, vt, vv, vy, vz] = List.map Var [e, m, k, s, t, v, y, z]
    val [he, hm, hv] = List.map point_of [ve, vm, vv]
    val (names, terms, set_of, row, update) = (A.names, A.terms, A.member_set, Model.row, Model.update)
    fun number_of_variable y = symbol "code_var" [tree_point y]
  in
    fun value_at_0 (x, e, v) = evaluated (x, e, zero_, v)
    fun gives_row e y m = conj (mem m points) (all_in v points (iff (value_at_0 (number_of_variable y, e, vv)) (eq vv m)))
    val () = define_form ("givesValuesOf", ["h", "e'", "s'"], conj (R.assignment vs) (all_in y names (gives_row ve vy (row vs vy))))
    fun gives e s = sy "givesValuesOf" [vh_, e, s]
    val hg = assume (gives ve vs)
    fun assignment_given h = andE1 (opened_fresh h)
    fun row_given h hy = let val th = allInE (andE2 (opened_fresh h)) hy in (andE1 th, andE2 th) end
    val list = given in_points
    val one_is_not_zero = at_points P.next_not_zero [zero_point]
    val zero_is_not_one = notI (eq zero_ one_) (notE one_is_not_zero (sym (assume (eq zero_ one_))))

    (* ---- the list with one more variable, and the empty list ---- *)
    val longer_list_gives =
      let
        val hy = assume (mem vy names)
        val hs = assignment_given hg
        val new = update vs vy vm
        val e1 = list (tree_point vy, vm) ve
        val hz = assume (mem vz names)
        val sets = [R.set_of_assignment hs, set_of hy, set_of hm, set_of hz]
        val (hy', hz') = (tree_point_in (M.name_tree hy), tree_point_in (M.name_tree hz))
        val own = at_points value_of_listed_variable [hz', hy', hm, he, hv]
        val value_ = value_at_0 (number_of_variable vz, e1, vv)
        val th = two_cases (eq vz vy)
          (fn same =>
             let val e_row = trans (cong (row new) same) (at_with sets [vs, vy, vm] Model.update_same)
                 val i = by [own, cong tree_point same] (iff value_ (eq vv vm))
             in move (gives_row e1 vz) (sym e_row) (andI2 hm (allInI v points i)) end)
          (fn no =>
             let val e_row = impE (at_with sets [vs, vy, vm, vz] Model.update_other) no
                 val same = eq (tree_point vz) (tree_point vy)
                 val no_point = notI same (notE no (same_tree (M.name_tree hz, M.name_tree hy) (assume same)))
                 val (h_row, i_old) = row_given hg hz
                 val i = by [own, no_point, allInE i_old hv] (iff value_ (eq vv (row vs vz)))
             in move (gives_row e1 vz) (sym e_row) (andI2 h_row (allInI v points i)) end)
        val whole = folded_ (gives e1 new) (andI2 (R.updated hs (set_of hy) hm) (allInI z names th))
      in allInI y names (allInI m points (allInI e points (allI s (impI (concl hg) whole)))) end
    fun longer (hy, hm, he) h = impE (allE (case concl h of Node (_, _, [_, _, s]) => s | _ => vs) (allInE (allInE (allInE longer_list_gives hy) hm) he)) h

    (* ---- terms ---- *)
    val hs = assignment_given hg
    val ss = R.set_of_assignment hs
    fun value_is t m = conj (R.has_value t vs m) (all_in v points (iff (value_at_0 (tree_point t, ve, vv)) (eq vv m)))
    val terms_have_values =
      let
        fun has_one t = ex_in m points (value_is t vm)
        fun moved t hts i = let val e_ = point_of_tree_term hts t in move (fn w => iff (value_at_0 (w, ve, vv)) (right_side i)) (sym e_) i end
        fun one t hm (value_, i) = some_member (has_one t) hm (andI2 value_ (allInI v points i))
        fun variable_case hy =
          let val y = element hy val ht = M.name_tree hy
              val (h_row, i) = row_given hg hy
              val value_ = impEs (allInE (allSetE (allE vs R.value_of_variable) (set_of hy)) h_row) [hs, refl (row vs y)]
          in one (A.variable y) h_row (value_, moved (A.variable y) [ht] (allInE i hv)) end
        fun composed (f, f', condition_, law) hts =          (* hts: |- u in terms and |- u has one value, for the parts *)
          let
            val us = List.map (element o #1) hts
            val t = f us
            val trees_ = List.map (fn (h, _) => allInE J.terms_are_trees h) hts
            val i = at_points condition_ (List.map tree_point_in trees_ @ [he, hv])
            val q = right_side i
            fun go [] ms =
                  let
                    val hms = List.map #1 ms
                    val m = f' (List.map element hms)
                    val value_ = impEs (at_with (List.map (fn (h, _) => set_of h) hts @ [ss]) (us @ [vs] @ List.map element hms) law) (List.map #2 ms)
                    fun with_values_ hs' th =
                      let val ths = parts (length ms + 1) th
                          val es = ListPair.map (fn (h', ((_, _, i), e)) => impE (iffE1 (allInE i h')) e) (hs', ListPair.zip (ms, tl ths))
                          fun rest _ [] th = th
                            | rest done (e :: more) th = rest (done @ [right_side e]) more
                                  (move (fn w => eq vv (f' (done @ w :: List.map left_side more))) e th)
                      in rest [] es (hd ths) end
                    val out = impI q (with_points_ (length ms) (assume q) with_values_)
                    val e_ = assume (eq vv m)
                    val back = impI (concl e_) (intro_ q hms (fn q => renamed_to q
                          (andIs (e_ :: List.map (fn (hm, _, i) => impE (iffE2 (allInE i hm)) (refl (element hm))) ms))))
                  in one t (point hms m) (value_, moved t trees_ (F.iff_trans i (iffI out back))) end
              | go ((_, th) :: more) ms = cut_members (th, fn (hm, th) => go more (ms @ [(hm, andE1 th, andE2 th)]))
          in go hts [] end
        fun one_ f = fn us => f (hd us)
        fun two f = fn us => f (hd us) (List.last us)
        fun use r hs = composed r (List.map (fn (h, p) => (h, valOf p)) hs)
        val th = K.least_induction ("isTermClosed", terms) has_one
          [fn hs => variable_case (#1 (hd hs)), use (fn _ => A.pa_zero, fn _ => zero_, value_of_zero, R.value_of_zero),
           use (one_ A.succ, one_ next, value_of_next, R.value_of_successor), use (two A.plus, two sum, value_of_sum, R.value_of_sum),
           use (two A.times, two product, value_of_product, R.value_of_product)]
      in allInI e points (allI s (impI (concl hg) th)) end
    fun with_term_value (he, hg) ht use = with_points_ 1 (allInE (impE (allE (case concl hg of Node (_, _, [_, _, s]) => s | _ => vs)
          (allInE terms_have_values he)) hg) ht)
          (fn hs => fn th => use (hd hs) (andE1 th, andE2 th))
  end
end;
