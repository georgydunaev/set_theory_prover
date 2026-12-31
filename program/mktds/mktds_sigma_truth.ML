(* program/mktds/mktds_sigma_truth.ML: for each n the formula sigma_truth(n): "the formula with this number is true at this list of values", for formulas of
   the level Sigma_n; and pi_truth(n) for Pi_n. What they say in a complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_levels.ML";
structure MKTDSSigmaTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure L = MKTDSFormulaLevels
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure PT = MKTDSPrefixTruth
    structure Q = MKTDSQuantifierPrefix
    structure R = MKTDSExtensionTruth
    structure W = MKTDSTheoryTowers
    structure X = MKTDSCompleteExtensions
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSExtensionSets
         MKTDSExtensionAssignments MKTDSEvaluationFormulas MKTDSEvaluationSteps MKTDSEvaluationJoins MKTDSEvaluationValues MKTDSEvaluationTruth
         MKTDSEvaluationLevels
    val zero = MKTDSProofCodes.zero
    val (c, e, n, r, s, t, v, x, y) = (V "c'", V "e'", V "n'", V "r'", V "s'", V "t'", V "v'", V "x'", V "y'")
    val [vc, ve, vn, vr, vs, vt, vv, vx, vy] = List.map Var [c, e, n, r, s, t, v, x, y]
    val [he, hv, hx] = List.map point_of [ve, vv, vx]
    val (set_of, omega, row, update, n_) = (A.member_set, W.omega, Model.row, Model.update, F.n_)
    val hn = assume (mem vn omega)
    val pair_ = R.point_pair
    fun wrong s = raise MKTDS ("sigma truth: " ^ s)
  in
    val () = List.app define_term
      [("sigma_truth", ["n"], Q.some_prefix (code_true_after (Q.some_moves (Var (V "n")))) (Var (V "n"))),
       ("pi_truth", ["n"], Q.all_prefix (code_true_after (Q.all_moves (Var (V "n")))) (Var (V "n")))]
    fun sigma_truth n = sy "sigma_truth" [n]
    fun pi_truth n = sy "pi_truth" [n]
    val sigma_truth_has_level =                        (* (A): for each n, sigma_truth(n) is Sigma_(n + 1) *)
      let val h = allInE (allInE Q.prefix_levels (allInE true_after_is_sigma_one (andE1 (allInE Q.moves_are_plain_terms hn)))) hn
          val n0 = V "n"
      in allInI n0 omega (allInE (allInI n omega (move (fn w => mem w (L.sigma (Model.next vn))) (sym (unfold [] (sigma_truth vn))) h))
            (assume (mem (Var n0) omega))) end
    (* |- code_true_after(moves(n)) in plain_codes; own: andE1 for some_moves, andE2 for all_moves *)
    fun matrix_is_plain hn own =
      let val h = allInE true_after_is_sigma_one (own (allInE Q.moves_are_plain_terms hn))
      in allInE (open_def (andE1 (allInE L.levels_are_plain (W.next_natural W.zero_natural)))) h end
    val truths_are_plain =
      let fun one u own = move (fn w => mem w R.plain_codes) (sym (unfold [] u)) (own (allInE (allInE Q.prefixes_are_plain (matrix_is_plain hn own)) hn))
      in allInI n omega (andI2 (one (sigma_truth vn) andE1) (one (pi_truth vn) andE2)) end

    (* ---- the formula before the quantifiers for the moves ----
       It has the list of moves as a term t; the names that the formula binds are not free in t. *)
    val bound_names = [F.u_, F.a_, F.b_, F.c_]
    fun without_names t = conjs (List.map (fn y => not_free y t) bound_names)
    fun other_variable y =                             (* all sets m. not y = m --> y is not free in the variable m *)
      let val no = assume (neg (eq y vv))
      in allSetI v (impI (concl no) (E.given [assume (set vv)] (#not_free (MKTDSSideConditions.prover [no]) y (A.variable vv)))) end
    val moves_are_without_names =
      let
        fun p n = conj (without_names (Q.some_moves n)) (without_names (Q.all_moves n))
        fun place y = let fun go i (z :: zs) = if z = y then i else go (i + 1) zs | go _ [] = wrong "place" in go 0 F.all_names end
        fun moved_ e th = move without_names (sym e) th
        val base = let fun one e = moved_ e (andIs (List.map (fn y => L.absent_from [] y A.pa_zero) bound_names)) in andI2 (one (#some_begins Q.moves))
              (one (#all_begins Q.moves)) end
        fun step hn h =
          let
            val new = parts (length F.all_names) (allInE Q.move_names_are_new hn)
            val hm = allInE Q.move_names_are_plain hn
            fun one (sign, t, own, goes_on) =
              let val term_ = own (allInE Q.moves_are_plain_terms hn)
                  val m = element hm
                  fun other (y, no) = impE (allSetE (other_variable y) (set_of hm)) (notI (eq y m) (notE no (sym (assume (eq y m)))))
                  fun absent (y, no) = L.absent_from [hm, term_, other (y, List.nth (new, place y)), no] y (Q.moved (sign, element hn, t))
              in moved_ (allInE goes_on hn) (andIs (ListPair.map absent (bound_names, parts (length bound_names) (own h)))) end
          in andI2 (one (Q.some_sign, Q.all_moves (element hn), andE2, #some_goes_on Q.moves))
                (one (Q.all_sign, Q.some_moves (element hn), andE1, #all_goes_on Q.moves)) end
      in allInI n omega (W.natural_induction (n, p vn) base step hn) end
    val ht = assume (mem vt L.plain_terms)
    val h_names = assume (without_names vt)
    val hr = assume (R.assignment vr)
    val h_value = assume (R.has_value vt vr vv)
    val t_code = P.term_code (#1 (L.plain_term_parts ht))
    (* |- t has the value v at the assignment of env, which comes from r by values for the bound names *)
    val () = R.atoms := ("code_is_value", fn env : R.environment => fn us =>
      let
        val u = List.last us
        val () = if hd us = vt then () else wrong "code_is_value: only for one term"
        val hs = #hs env
        val s = R.assignment_name hs
        val absent = parts (length bound_names) h_names
        fun set_of_row s = (case s of
              Node ("update", _, [s', y, m]) => at_with [set_of_row s', is_set [] y, set_of (point_of m)] [s', y, m] Model.update_is_set
            | _ => R.set_of_assignment hr)
        fun same s = (case s of          (* |- with_values(t, s) = with_values(t, r) *)
              Node ("update", _, [s', y, m]) =>
                let val no = valOf (List.find (fn th => concl th = not_free y vt) absent)
                in trans (MKTDSValuesAgreement.value_stays t_code (set_of_row s') (is_set [] y, set_of (point_of m)) no) (same s') end
            | _ => if s = vr then refl (MKTDSExtensionValues.with_values vt vr) else wrong "code_is_value")
        val value_ = close_def_with [] (R.has_value vt s vv) (move (fn w => conj (mem w A.terms) (eq (P.point w) vv)) (sym (same s)) (open_def_with [] h_value))
        val value_u = R.value env u
        val i = impEs (at_with [set_of ht, is_set [] u, R.set_of_assignment hs] [vt, u, s, vv, R.value_name value_u] R.holds_equation) [value_, value_u]
      in move (fn w => iff (R.holds w s) (right_side i)) (sym (R.definition (sy "code_is_value" us))) i end) :: !R.atoms
    val true_after_reading =
      let
        val h_row = assume (eq (row vr n_) (pair_ vx ve))
        val env = {hs = hr, values = [(n_, (h_row, point [hx, he] (pair_ vx ve)))], depth = 0} : R.environment
        val h_plain = #2 (L.plain_term_parts ht)
        val i = impE (impI (concl h_plain) (R.reading env (code_true_after vt))) h_plain              (* [WHY] reading assumes that t is a code *)
        val q = right_side i
        val goal = evaluated (vx, ve, vv, one_)
        val out = impI q (with_points_ 4 (assume q) (fn hs => fn th =>
              let val [e1, c0, e2] = parts 3 th
                  val rest = tl hs val set_ = set_of_points rest
                  val th = move (fn w => at_entry (vx, ve, w, one_) set_) (sym e1) e2
              in evaluated_intro (vx, ve, vv, one_) rest (c0, th) end))
        val back = impI goal (with_evaluation (assume goal) (fn hs => fn (c0, e0) => intro_ q (hv :: hs) (fn q => renamed_to q (andIs [refl vv, c0, e0]))))
        val hyps_ = List.map concl [hr, h_row, h_names, h_value]
      in allInI t L.plain_terms (all_points [x, e, v] (allI r (impIs hyps_ (F.iff_trans i (iffI out back))))) end

    (* ---- the formula in a complete extension ---- *)
    val no_move_is_n =                                 (* n_ is not the variable of a move *)
      let val h = assume (mem n_ (Q.earlier vn))
          fun p w = neg (eq w n_)
          val m = V "m'" val hm = assume (mem (Var m) omega)
          val news = parts (length F.all_names) (allInE Q.move_names_are_new hm)
          val new = valOf (List.find (fn th => concl th = p (Q.move_name (Var m))) news)
      in allInI n omega (notI (concl h) (notE (Q.of_earlier hn p (allInI m omega new) h) (refl n_))) end
    val r_row = assume (eq (row vr n_) (pair_ vx ve))
    fun moves_decide (moves, own) =                    (* the winning moves decide the formula before the quantifiers, if n_ has the value (x, e) *)
      let
        val (r1, v1) = (V "r_1", V "v_1")
        val h1 = assume (R.assignment (Var r1))
        val same = assume (PT.agrees (Var r1) vr (Q.earlier vn))
        val value_ = assume (R.has_value (moves vn) (Var r1) (Var v1))
        val row1 = trans (impE (allSetE (open_def same) (is_set [] n_)) (allInE no_move_is_n hn)) r_row
        val hv = let val (ht, e) = R.opened_value value_ in move (fn u => mem u points) e (allInE P.point_in ht) end
        val term_ = own (allInE Q.moves_are_plain_terms hn)
        val i = impEs (allE (Var r1) (at_points (allInE true_after_reading term_) [hx, he, hv])) [h1, row1, own (allInE moves_are_without_names hn), value_]
        val th = F.iff_trans i (symmetric_iff (is_winning hv (vx, ve)))
        val goal = sy "movesDecide" [vh_, code_true_after (moves vn), moves vn, Q.earlier vn, vr, winning vx ve]
      in close_def_with [r1, v1] goal (allI r1 (allI v1 (impIs (List.map concl [h1, same, value_]) th))) end
    val truths_say_truth =       (* for each n: sigma_truth(n) holds at the number of c and a list <-> c holds at the values of the list, for c in
                                    Sigma_n; the same for Pi_n *)
      let
        val hg = assume (gives ve vs)
        fun one (truth_, moves, own, level) =
          let
            val hc = assume (mem vc (level vn))
            val f = code_true_after (moves vn)
            val hf = matrix_is_plain hn own
            val lemma_w = impE (allE vh_ PT.prefix_is_true_iff_win) P.hh
            val set_ = at_points winning_is_set [hx, he]
            val both = impE (allSetE (allE vr (allInE (allInE lemma_w hf) hn)) set_) hr
            val i = impE (own both) (moves_decide (moves, own))
            val i = move (fn w => iff (R.holds w vr) (right_side i)) (sym (unfold [] (truth_ vn))) i
            val hp = tree_point_in (MKTDSArithmeticNumbers.code_tree (R.plain_is_code (allInE (open_def (own (allInE L.levels_are_plain hn))) hc)))
            val at_c = allInE (allInI x points (impI (concl r_row) i)) hp
            val row_ = assume (eq (row vr n_) (pair_ (tree_point vc) ve))
            val j = impE (allE vs (allInE (allInE (own (allInE levels_are_won hn)) hc) he)) hg
            val th = F.iff_trans (impE at_c row_) j
          in allInI c (level vn) (allInI e points (allIs [s, r] (impIs [concl hg, concl hr, concl row_] th))) end
      in allInI n omega (andI2 (one (sigma_truth, Q.some_moves, andE1, L.sigma)) (one (pi_truth, Q.all_moves, andE2, L.pi))) end
  end
end;
