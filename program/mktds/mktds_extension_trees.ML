(* program/mktds/mktds_extension_trees.ML: the points of the numbers of trees, and why the number of a true judgement is true in each complete
   extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_quotations.ML";
structure MKTDSExtensionTrees =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure D = MKTDSTrueNumbers
    structure E = MKTDSArithmeticEquations
    structure Fr = MKTDSFreshNames
    structure J = MKTDSJudgements
    structure L = MKTDSArithmeticLaws
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticSets
    structure O = MKTDSTreeOrder
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure S = MKTDSExtensionValues
    structure V = MKTDSArithmeticSearch
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs
    val element = A.element
    val points = P.points
    val trees = M.trees
    val (numerals, truths) = (A.numerals, J.truths)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    val [k, l, m, n, t] = List.map V ["k", "l", "m", "n", "t"]
    val [vk, vl, vm, vn, vt] = List.map Var [k, l, m, n, t]
    val ht = assume (mem vt trees)
    val (e0, ss) = (zero, is_set [] zero)
  in
    (* ---- the point of a tree ----
       The point of its quotation, and so of each closed term with the number of the tree as value. *)
    val () = define_term ("point_of_tree", ["h", "t"], P.point (Pr.quotation vt))
    fun tree_point t = sy "point_of_tree" [vh_, t]
    fun is_tree_point t = unfold [] (tree_point t)
    fun quotation_number ht = allInE Pr.number_of_quotation ht                       (* |- isNumberOf(tree_quotation(t), t) *)
    fun closed_number h = #2 (C.number_parts h)
    fun term_of_closed h = allInE E.closed_terms_are_terms h
    val number_has_point =              (* isNumberOf(c, t), and c has the value m: the point of the tree t is m *)
      let
        val h = assume (C.is_number vc vt)
        val (ht, hc, _) = C.number_parts h
        val q = quotation_number ht
        val same = impEs (at_with [] [vc, Pr.quotation vt, vt] D.equal_numbers) [h, q]
        val (tc, tq) = (term_of_closed hc, term_of_closed (closed_number q))
        val m_ = P.theorem_in (V.code [P.term_code tc, P.term_code tq] (A.equal vc (Pr.quotation vt))) same
        val hv = assume (R.has_value vc e0 vm)
        val kept = at_with [ss] [e0] (allInE S.closed_terms_keep hc)
        val e = #2 (R.opened_value hv)
        val e1 = trans (cong P.point (sym kept)) e
      in allIs [c, t, m] (impIs [concl h, concl hv] (trans (is_tree_point vt) (trans (sym (P.points_equal (tc, tq) m_)) e1))) end
    val quotation_has_value =
      let val hq = closed_number (quotation_number ht)
          val u = Pr.quotation vt
          val kept = at_with [ss] [e0] (allInE S.closed_terms_keep hq)
          val body = andI2 (move (fn w => mem w A.terms) (sym kept) (term_of_closed hq)) (trans (cong P.point kept) (sym (is_tree_point vt)))
      in allInI t trees (R.is_folded (R.has_value u e0 (tree_point vt)) body) end
    val tree_points_are_points = allInI t trees (move (fn w => mem w points) (sym (is_tree_point vt)) (allInE P.point_in (term_of_closed (closed_number (quotation_number ht)))))
    fun tree_point_in ht = allInE tree_points_are_points ht
    (* |- point_of_tree(h, u) = its point, written with the points of the trees ts *)
    fun point_of_tree_term ts u =
      let
        val numbers = List.map quotation_number ts
        val own = C.number_of numbers u
        val c = (case concl own of Node (_, _, [c, _]) => c | _ => raise MKTDS "point_of_tree_term")
        fun leaf w = Option.map (fn t => allInE quotation_has_value t) (List.find (fn t => Pr.quotation (element t) = w) ts)
        val value_ = R.value_from (leaf, List.map (fn h => A.member_set (closed_number h)) numbers, ss) c
      in impEs (at_with [] [c, u, R.value_name value_] number_has_point) [own, value_] end

    (* ---- true judgements ---- *)
    fun tree_true t = is_true (tree_point t)
    fun less_than k n = O.less k n
    val less_cases =        (* k less than S(n): less than n, or n *)
      let
        val (hk, hn, h) = (assume (mem vk numerals), assume (mem vn numerals), assume (O.less vk (A.succ vn)))
        val goal = disj (eq vk vn) (O.less vk vn)
        val th = members (open_def_with [l] h, fn (hl, e) => members (allInE E.closed_terms_have_values hl, fn (hj, e1) =>
          let
            val hs = [hl, E.closed_numeral hj, E.closed_numeral hk, E.closed_numeral hn]
            val (l', j) = (element hl, element hj)
            val one = A.succ A.pa_zero
            val e2 = L.law_at N.plus_cancels hs [one, A.plus vk l', vn] [L.chain hs [L.calculate hs (A.plus one (A.plus vk l')) (A.plus vk (A.succ l')), e, L.calculate hs (A.succ vn) (A.plus one vn)]]
            val e3 = L.chain hs [L.symmetric hs (L.rewritten hs [e1] (A.plus vk l')), e2]
            fun claim j = imp (E.shows (A.equal (A.plus vk j) vn)) goal
            val by_j = N.numeral_cases (fresh ()) claim
              (let val e = assume (E.shows (A.equal (A.plus vk A.pa_zero) vn)) val hs = tl (tl hs)
               in impI (concl e) (orI1 (O.less vk vn) (M.same_numeral (hk, hn) (L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vk] []), e]))) end)
              (fn hi => let val e = assume (E.shows (A.equal (A.plus vk (A.succ (element hi))) vn))
                        in impI (concl e) (orI2 (eq vk vn) (close_def_with [l] (O.less vk vn) (exInI l (E.shows (A.equal (A.plus vk (A.succ vl)) vn)) (E.closed_numeral hi) e))) end)
          in impE (allInE by_j hj) e3 end))
      in allInI k numerals (allInI n numerals (impI (concl h) th)) end
    val truths_are_true =
      let
        fun claim n = all_in t truths (all_in k numerals (imps [M.has vt vk, O.less vk n] (tree_true vt)))
        val (hj, hk) = (assume (mem vt truths), assume (mem vk numerals))
        val h1 = assume (M.has vt vk)
        fun shut n th = allInI t truths (allInI k numerals (impIs [concl h1, O.less vk n] th))
        val base =
          let val h = assume (O.less vk A.pa_zero)
              val th = members (open_def_with [l] h, fn (hl, e) =>
                let val hs = [hl, E.closed_numeral hk] val s = A.plus vk (element hl)
                in N.absurd (tree_true vt) (L.law_at N.succ_not_zero hs [s] [L.chain hs [L.calculate hs (A.succ s) (A.plus vk (A.succ (element hl))), e]]) end)
          in shut A.pa_zero th end
        fun step (hn, ih) =
          let
            val n = element hn
            val h = assume (O.less vk (A.succ n))
            fun at_ (hj, hk, h1) small = impEs (allInE (allInE ih hj) hk) [h1, small]
            val equal_ =          (* the judgement with the number n *)
              let
                val e = assume (eq vk n)
                val th = MKTDSJudgementRules.by_rules hj (fn j => imp (M.has j vk) (tree_true j)) (fn {rule = r, us, trees = ts, premises, smaller} =>
                  let
                    val j = J.says (#conclusion r us)
                    val own = assume (M.has j vk)
                    val e_j = point_of_tree_term ts j
                    fun smaller_true (p, hp) =          (* hp: |- p in truths *)
                      let val th = O.with_below (smaller p) (fn (m1, m2, (hl, less_)) =>
                            let val hm = #1 m1
                                val same = O.same_number m2 (hk, own, #3 m2)
                                val less_ = move (fn w => E.shows (A.equal (A.plus (element hm) (A.succ (element hl))) w)) (trans same e) less_
                            in at_ (hp, hm, #2 m1) (close_def_with [l] (O.less (element hm) n) (exInI l (E.shows (A.equal (A.plus (element hm) (A.succ vl)) n)) hl less_)) end)
                      in move is_true (point_of_tree_term ts p) th end
                    val facts = List.map (fn t => smaller_true (J.says ("says_tree", [element t]), J.state ("says_tree", [element t]) [t])) ts
                                @ List.map (fn (p, h) => smaller_true (J.says p, h)) (ListPair.zip (#premises r us, premises))
                    val law = case #name r of "axiom_instance" => instance | "proof_detachment" => detachment | name => rule name
                    val th = impEs (at_points law (List.map tree_point_in ts)) facts
                  in impI (concl own) (move is_true (sym e_j) th) end)
              in impI (concl e) (impE th h1) end
            val th = orE2 (impE (allInE (allInE less_cases hk) hn) h) (impE equal_ (assume (eq vk n)))
                       (at_ (hj, hk, h1) (assume (O.less vk n)))
          in shut (A.succ n) th end
        val all_ = E.numeral_induction (n, claim) base step
        val judgement_is_tree = J.by_kinds hj (mem vt trees) (fn (s, us) => fn e => fn hs => move (fn w => mem w trees) (sym e) (M.tree (List.take (hs, length us)) (J.says (s, us))))
        val th = O.with_number judgement_is_tree (fn (hk, h, _) =>
          let val u = element hk val hs = [E.closed_numeral hk]
              val less_ = close_def_with [l] (O.less u (A.succ u)) (exInI l (E.shows (A.equal (A.plus u (A.succ vl)) (A.succ u))) E.zero_closed (L.calculate hs (A.plus u (A.succ A.pa_zero)) (A.succ u)))
          in impEs (allInE (allInE (allInE all_ (E.succ_numeral hk)) hj) hk) [h, less_] end)
      in allInI t truths th end
  end
end;
