(* program/mktds/mktds_extension_matching.ML: a number e of a complete extension h as an assignment s of points, and the terms that have the same value at
   both. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   isGivenBy(h, s, e): s gives a point to each name, and it is the value that e gives to the number of this name. *)
use "mktds/mktds_extension_term_values.ML";
structure MKTDSExtensionMatching =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure D = MKTDSTrueNumbers
    structure E = MKTDSArithmeticEquations
    structure J = MKTDSJudgements
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionTermValues
    val (e, f, m, s, t, u, v, y) = (V "e", V "f", V "m", V "s", V "t", V "u", V "v", V "y")
    val [ve, vf, vm, vs, vt, vu, vv, vy] = List.map Var [e, f, m, s, t, u, v, y]
    val [he, hf, hm, hv] = List.map point_of [ve, vf, vm, vv]
    val (names, trees, terms) = (A.names, M.trees, A.terms)
    val set_of = A.member_set
    val row = Model.row
    val update = Model.update
  in
    val point_determines_tree =                                     (* trees with one point are equal *)
      let val (t, u) = (V "t'", V "u'") val (vt, vu) = (Var t, Var u)
          val (ht, hu) = (assume (mem vt trees), assume (mem vu trees))
          val e = assume (eq (tree_point vt) (tree_point vu))
          val (nt, nu) = (quotation_number ht, quotation_number hu)
          val (ct, cu) = (closed_number nt, closed_number nu)
          val (qt, qu) = (Pr.quotation vt, Pr.quotation vu)
          val e' = trans (sym (is_tree_point vt)) (trans e (is_tree_point vu))
          val yes = P.equal_in_h (term_of_closed ct, term_of_closed cu) e'
          val goal = eq vt vu
          val th = orE2 (allInE (allInE E.arithmetic_decides_equations ct) cu)
            (impEs (at_with [] [qt, qu, vt, vu] D.equal_trees) [nt, nu, assume (E.shows (A.equal qt qu))])
            (let val no = assume (E.shows (oneg (A.equal qt qu)))
                 val code = MKTDSArithmeticSearch.code [P.term_code (term_of_closed ct), P.term_code (term_of_closed cu)] (oneg (A.equal qt qu))
             in P.contradiction goal yes (P.theorem_in code no) end)
      in allInI t trees (allInI u trees (impI (concl e) th)) end
    fun same_tree (ht, hu) e = impE (allInE (allInE point_determines_tree ht) hu) e

    fun matches s e = conj (R.assignment s) (all_in y names (conj (mem (row s vy) points) (all_in v points (iff (assigns e (tree_point vy) vv) (eq vv (row s vy))))))
    val () = define_form ("isGivenBy", ["h", "s", "e"], matches vs ve)
    fun given_by s e = sy "isGivenBy" [vh_, s, e]
    val hg = assume (given_by vs ve)
    fun parts_of_given h = let val th = opened_fresh h in (andE1 th, andE2 th) end
    (* use gets |- the value of y at s is a point, and |- for each point v, e gives v to the number of y <-> v is this value *)
    fun value_given h hy = let val th = allInE (#2 (parts_of_given h)) hy in (andE1 th, andE2 th) end

    (* e with the value m for the number of y gives s with the value m for y *)
    val updates_match =
      let
        val hy = assume (mem vy names)
        val u_ = assume (updates (vf, ve, tree_point vy, vm))
        val (hs, _) = parts_of_given hg
        val new = update vs vy vm
        val z = V "z" val hz = assume (mem (Var z) names)
        val sets = [R.set_of_assignment hs, set_of hy, set_of hm, set_of hz]
        val all_ = opened_fresh u_
        val hq = tree_point_in (M.name_tree hz)
        val hy' = tree_point_in (M.name_tree hy)
        val at_q = allInE (allInE all_ hq) hv
        val (q, y') = (tree_point (Var z), tree_point vy)
        fun goal w = conj (mem w points) (all_in v points (iff (assigns vf q vv) (eq vv w)))
        val th = two_cases (eq (Var z) vy)
          (fn e =>
             let val e_row = trans (cong (row new) e) (at_with sets [vs, vy, vm] Model.update_same)
                 val e_q = cong tree_point e
                 val i = by [at_q, e_q] (iff (assigns vf q vv) (eq vv vm))
             in move goal (sym e_row) (andI2 hm (allInI v points i)) end)
          (fn no =>
             let val e_row = impE (at_with sets [vs, vy, vm, Var z] Model.update_other) no
                 val no_q = notI (eq q y') (notE no (same_tree (M.name_tree hz, M.name_tree hy) (assume (eq q y'))))
                 val (h_row, i_old) = value_given hg hz
                 val i = by [at_q, no_q, allInE i_old hv] (iff (assigns vf q vv) (eq vv (row vs (Var z))))
             in move goal (sym e_row) (andI2 h_row (allInI v points i)) end)
        val whole = folded_ (given_by new vf) (andI2 (R.updated hs (set_of hy) hm) (allInI z names th))
      in allInI y names (allInI m points (allIs [s, e, f] (impIs [concl hg, concl u_, concl he, concl hf] whole))) end

    (* ---- terms ----
       At s and e each term has one value m. *)
    fun has_one_value t = ex_in m points (conj (R.has_value t vs vm) (all_in v points (iff (evaluates (tree_point t) vv) (eq vv vm))))
    val terms_have_one_value =
      let
        val (hs, _) = parts_of_given hg
        val ss = R.set_of_assignment hs
        fun one t hm (value_, both) =          (* both: |- v is a value of the tree t <-> v = m *)
          exInI m (conj (R.has_value t vs vm) (all_in v points (iff (evaluates (tree_point t) vv) (eq vv vm)))) hm (andI2 value_ (allInI v points both))
        fun moved t hts i = let val e_ = point_of_tree_term hts t in move (fn w => iff (evaluates w vv) (right_side i)) (sym e_) i end
        val var_case =
          let val hy = assume (mem vy names) val t = A.variable vy
              val ht = M.name_tree hy val hp = tree_point_in ht val p = tree_point vy
              val (h_row, i) = value_given hg hy
              val m = row vs vy
              val u = symbol "code_var" [p]
              val out = impI (evaluates u vv) (cut_members (impE (at_points value_of_variable [he, hp, hv]) (assume (evaluates u vv)), fn (h1, th) =>
                    impE (iffE1 (allInE i hv)) (move (fn w => assigns ve p w) (sym (andE1 th)) (andE2 th))))
              val back = impI (eq vv m) (impE (at_points variable_has_value [he, hp, hv]) (impE (iffE2 (allInE i hv)) (assume (eq vv m))))
              val value_ = impEs (allInE (allSetE (allE vs R.value_of_variable) (set_of hy)) h_row) [hs, refl m]
          in (hy, one t h_row (value_, moved t [ht] (iffI out back))) end
        fun composed (f, f', has, of_, law) hts =          (* hts: |- u in terms, with |- u has one value *)
          let
            val us = List.map (element o #1) hts
            val t = f us
            val trees_ = List.map (fn (h, _) => allInE J.terms_are_trees h) hts
            val ps = List.map tree_point_in trees_
            fun go [] ms = 
                  let
                    val vs' = List.map (element o #1) ms
                    val hms = List.map #1 ms
                    val m = f' vs'
                    val hm' = point hms m
                    val value_ = impEs (at_with (List.map (fn (h, _) => set_of h) hts @ [ss]) (us @ [vs] @ vs') law) (List.map (fn (_, (a, _)) => a) ms)
                    val u = right_side (point_of_tree_term trees_ t)
                    val hu = point ps u
                    val args = List.concat (ListPair.map (fn (p, h) => [p, h]) (ps, hms))
                    val h = assume (evaluates u vv)
                    val out = impI (concl h) (values_out hms ms (impE (at_points of_ (he :: ps @ [hv])) h))
                    val back = impI (eq vv m) (move (fn w => evaluates u w) (sym (assume (eq vv m)))
                          (impEs (at_points has (he :: args)) (List.map (fn (hm, (_, i)) => impE (iffE2 (allInE i hm)) (refl (element hm))) ms)))
                  in one t hm' (value_, moved t trees_ (iffI out back)) end
              | go ((_, th) :: more) ms = cut_members (th, fn (hm, th) => go more (ms @ [(hm, (andE1 th, andE2 th))]))
            (* |- v = f'(m1, ...), from |- for some v1, ..., v = f'(v1, ...) and these are values *)
            and values_out hms ms th =
              let val k = length ms
              in if k = 0 then th else with_points_ k th (fn hs' => fn th =>
                   let val ths = parts (k + 1) th val (first, rest) = (hd ths, tl ths)
                       val es = ListPair.map (fn (h', ((_, (_, i)), e)) => impE (iffE1 (allInE i h')) e) (hs', ListPair.zip (ms, rest))
                       fun go _ [] th = th
                         | go done (e :: more) th = go (done @ [right_side e]) more (move (fn w => eq vv (f' (done @ w :: List.map left_side more))) e th)
                   in go [] es first end) end
          in go hts [] end
        fun rule (f, f', has, of_, law) = composed (f, f', has, of_, law)
        val zero_ok = rule (fn _ => A.pa_zero, fn _ => zero_, zero_has_value, value_of_zero, R.value_of_zero) []
        fun one_ f = fn us => f (hd us)
        fun two f = fn us => f (hd us) (List.last us)
        val th = K.least_induction ("isTermClosed", terms) has_one_value
          [fn [(hy, _)] => (allInE (allInI y names (#2 var_case)) hy) | _ => raise MKTDS "terms_have_one_value",
           fn _ => zero_ok,
           fn hs => composed (one_ A.succ, one_ next, next_has_value, value_of_next, R.value_of_successor) (List.map (fn (h, p) => (h, valOf p)) hs),
           fn hs => composed (two A.plus, two sum, sum_has_value, value_of_sum, R.value_of_sum) (List.map (fn (h, p) => (h, valOf p)) hs),
           fn hs => composed (two A.times, two product, product_has_value, value_of_product, R.value_of_product) (List.map (fn (h, p) => (h, valOf p)) hs)]
      in allIs [s, e] (impIs [concl he, concl hg] th) end
  end
end;
