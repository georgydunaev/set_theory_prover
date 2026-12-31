(* program/mktds/mktds_evaluation_bounded.ML: in a complete extension each bounded formula has at each list one of the values 1 and 0: 1 if it is true, 0 if
   not. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_truth.ML";
structure MKTDSEvaluationBounded =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSEvaluationFormulas MKTDSEvaluationSteps
         MKTDSEvaluationJoins MKTDSEvaluationValues MKTDSEvaluationConditions MKTDSEvaluationTruth
    val (e, s, v) = (V "e'", V "s'", V "v'")
    val [ve, vs, vv] = List.map Var [e, s, v]
    val [he, hv] = List.map point_of [ve, vv]
    val (set_of, update) = (A.member_set, Model.update)
    val bounded = sy "bounded_formulas" []
    val hg = assume (gives ve vs)
    val hs = assignment_given hg
    val ss = R.set_of_assignment hs
  in
    fun plain_bounded hc = allInE (open_def L.bounded_are_plain) hc                         (* |- c in plain_codes, for |- c in bounded_formulas *)
    fun bounded_tree hc = M.code_tree (R.plain_is_code (plain_bounded hc))
    fun plain_in_names hy = #1 (R.plain_name hy)
    fun decided_at u c e s = conj (iff (value_at_0 (u, e, one_)) (R.holds c s)) (iff (value_at_0 (u, e, zero_)) (neg (R.holds c s)))
    fun decided c = all_in e points (all s (imp (gives ve vs) (decided_at (tree_point c) c ve vs)))
    fun decided_use h (he, hg) = case concl hg of Node (_, _, [_, _, s]) => impE (allE s (allInE h he)) hg | _ => raise MKTDS "decided_use"
    (* |- decided c, from the values of c written with the points of its parts *)
    fun decided_by c trees_ th = allInI e points (allI s (impI (concl hg) (move (fn w => decided_at w c ve vs) (sym (point_of_tree_term trees_ c)) th)))
    (* v is 1 and p, or v is 0 and not p *)
    fun says_whether p v = disj (conj (eq v one_) p) (conj (eq v zero_) (neg p))
    val constants = [refl one_, refl zero_, one_is_not_zero, zero_is_not_one]
    (* from |- the value v is given exactly if says_whether p v, for all v, and |- c holds <-> p *)
    fun by_truth u c (i, j) =
      let val all_ = allInI v points i
      in by (j :: allInE all_ (point [] one_) :: allInE all_ zero_point :: constants) (decided_at u c ve vs) end
    val bounded_formulas_have_values =
      let
        fun right c trees_ = right_side (point_of_tree_term trees_ c)
        val falsity =
          let val u = right code_bot []
              fun at h = at_points value_of_falsity [he, h]
              val no = impE (allE vs R.holds_falsity) hs
          in decided_by code_bot [] (by (no :: at (point [] one_) :: at zero_point :: constants) (decided_at u code_bot ve vs)) end
        fun equation (ha, hb) =
          let
            val (a, b) = (element ha, element hb)
            val (ta, tb) = (#1 (L.plain_term_parts ha), #1 (L.plain_term_parts hb))
            val trees_ = List.map (allInE J.terms_are_trees) [ta, tb]
            val c = A.equal a b
            val i = at_points value_of_equation (List.map tree_point_in trees_ @ [he, hv])
            val q = right_side i
          in decided_by c trees_ (with_term_value (he, hg) ta (fn h1 => fn (v1, i1) => with_term_value (he, hg) tb (fn h2 => fn (v2, i2) =>
               let
                 val (m1, m2) = (element h1, element h2)
                 val p = eq m1 m2
                 val says = says_whether p vv
                 val j = impEs (at_with [set_of ta, set_of tb, ss] [a, b, vs, m1, m2] R.holds_equation) [v1, v2]
                 fun is_value i h th = impE (iffE1 (allInE i h)) th                                 (* |- m = m1 *)
                 val (q1, q2) = (case q of Node (_, _, [q1, q2]) => (q1, q2) | _ => raise MKTDS "equation")
                 val out = impI q (orE2 (assume q)
                   (with_points_ 1 (assume q1) (fn hm => fn th => let val [e1, x1, x2] = parts 3 th val h = hd hm
                      in by [e1, trans (sym (is_value i1 h x1)) (is_value i2 h x2)] says end))
                   (with_points_ 2 (assume q2) (fn hm => fn th => let val [e1, x1, x2, no] = parts 4 th val (h, h') = (hd hm, List.last hm)
                      val no' = notI p (notE no (trans (is_value i1 h x1) (trans (assume p) (sym (is_value i2 h' x2)))))
                      in by [e1, no'] says end)))
                 val yes = assume p
                 val own1 = impE (iffE2 (allInE i1 h1)) (refl m1)
                 val own2 = impE (iffE2 (allInE i2 h2)) (refl m2)
                 val (c1, c2) = (assume (conj (eq vv one_) p), assume (conj (eq vv zero_) (neg p)))
                 val back = impI says (orE2 (assume says)
                   (orI1 q2 (intro_ q1 [h1] (fn q => renamed_to q (andIs [andE1 c1, own1, impE (iffE2 (allInE i2 h1)) (andE2 c1)]))))
                   (orI2 q1 (intro_ q2 [h1, h2] (fn q => renamed_to q (andIs [andE1 c2, own1, own2, andE2 c2])))))
               in by_truth (right c trees_) c (F.iff_trans i (iffI out back), j) end))) end
        fun implication (ha, da) (hb, db) =
          let val (a, b) = (element ha, element hb)
              val trees_ = List.map bounded_tree [ha, hb]
              val c = oimp a b
              fun at h = at_points value_of_implication (List.map tree_point_in trees_ @ [he, h])
              val j = impE (allE vs (allInE (allInE R.holds_implication (R.plain_is_code (plain_bounded ha))) (R.plain_is_code (plain_bounded hb)))) hs
          in decided_by c trees_ (by (j :: decided_use da (he, hg) :: decided_use db (he, hg) :: at (point [] one_) :: at zero_point :: constants)
               (decided_at (right c trees_) c ve vs)) end
        fun quantifier (hy, hz, ht, hc) dc =
          let
            val [y, z, t, c0] = List.map element [hy, hz, ht, hc]
            val [ht', _, _, _] = parts 4 (A.out_of ht)
            val t_term = #1 (L.plain_term_parts ht')
            val (ny, nz) = (plain_in_names hy, plain_in_names hz)
            val trees_ = [M.name_tree ny, M.name_tree nz, allInE J.terms_are_trees t_term, bounded_tree hc]
            val ps as [p1, p2, _, p4] = List.map tree_point_in trees_
            val c = sy F.bounded_all [y, z, t, c0]
            val i = at_points value_of_bounded_all (ps @ [he, hv])
            val q = right_side i
          in decided_by c trees_ (with_term_value (he, hg) t_term (fn hm => fn (value_, it) =>
               let
                 val m = element hm
                 val j = impEs (alls [vs, m] (allInE (allInE (allInE (allInE MKTDSValuesAgreement.holds_bounded_all hy) hz) ht) (plain_bounded hc)))
                       [hs, value_]
                 val p = right_side j
                 val says = says_whether p vv
                 (* the values of the part c0 when the bounded variables have the values of hv and hw *)
                 fun split (hv, hw) b = evaluated (splitting in_points (element p1, element p2, element p4, ve, element hv, element hw, b))
                 fun part (hv, hw) =
                   let val e1 = list (element p1, element hv) ve
                       val g1 = longer (ny, hv, he) hg
                       val h1 = point [hv, p1, he] e1
                       val g2 = longer (nz, hw, h1) g1
                   in decided_use dc (point [hw, p2, h1] (list (element p2, element hw) e1), g2) end
                 fun all_two goal prove =          (* goal: for all v and w with v + w = a point *)
                   let val (hv, hw) = (new_point (), new_point ()) val e1 = assume (eq (sum (element hv) (element hw)) m)
                   in renamed_to goal (allInI (name_of hv) points (allInI (name_of hw) points (impI (concl e1) (prove (hv, hw) e1)))) end
                 val (q1, q2) = (case q of Node (_, _, [q1, q2]) => (q1, q2) | _ => raise MKTDS "quantifier")
                 val out = impI q (orE2 (assume q)
                   (with_points_ 1 (assume q1) (fn hs' => fn th =>
                      let val [e1, x1, x2] = parts 3 th
                          val same = impE (iffE1 (allInE it (hd hs'))) x1
                          val all_ = opened_fresh x2
                          val th = all_two p (fn (hv, hw) => fn e' => impE (iffE1 (andE1 (part (hv, hw))))
                                (impE (allInE (allInE all_ hv) hw) (trans e' (sym same))))
                      in by [e1, th] says end))
                   (with_points_ 2 (assume q2) (fn hs' => fn th =>
                      let val [e1, x1, x2] = parts 3 th val (hv, hw) = (hd hs', List.last hs')
                          val same = impE (iffE1 (allInE it (point hs' (sum (element hv) (element hw))))) x1
                          val no = impE (iffE1 (andE2 (part (hv, hw)))) x2
                      in by [e1, notI p (notE no (impE (allInE (allInE (assume p) hv) hw) same))] says end)))
                 val (c1, c2) = (assume (conj (eq vv one_) p), assume (conj (eq vv zero_) (neg p)))
                 val own = impE (iffE2 (allInE it hm)) (refl m)
                 val yes =
                   let val x2 = all_evaluated (element p1, element p2, element p4, ve, m)
                       val th = folded_ x2 (all_two (body_of x2) (fn (hv, hw) => fn e' =>
                             impE (iffE2 (andE1 (part (hv, hw)))) (impE (allInE (allInE (andE2 c1) hv) hw) e')))
                   in orI1 q2 (intro_ q1 [hm] (fn q => renamed_to q (andIs [andE1 c1, own, th]))) end
                 val no = orI2 q1 (raa_not q2 (notE (andE2 c2) (all_two p (fn (hv, hw) => fn e' =>
                       let val both = part (hv, hw)
                           val truth = case concl both of Node (_, _, [Node (_, _, [_, r]), _]) => r | _ => raise MKTDS "quantifier"
                           val value_ = impE (iffE2 (andE2 both)) (assume (neg truth))
                           val own' = move (fn w => value_at_0 (element (List.nth (ps, 2)), ve, w)) (sym e') own
                           val some = intro_ q2 [hv, hw] (fn q => renamed_to q (andIs [andE1 c2, own', value_]))
                       in raa_not truth (notE (assume (neg q2)) some) end))))
               in by_truth (right c trees_) c (F.iff_trans i (iffI out (impI says (orE2 (assume says) yes no))), j) end)) end
        fun wrong _ = raise MKTDS "bounded_formulas_have_values"
      in L.bounded_induction decided
           [fn _ => falsity, fn [(ha, _), (hb, _)] => equation (ha, hb) | _ => wrong (),
            fn [(ha, SOME da), (hb, SOME db)] => implication (ha, da) (hb, db) | _ => wrong (),
            fn [(hy, _), (hz, _), (ht, _), (hc, SOME dc)] => quantifier (hy, hz, ht, hc) dc | _ => wrong ()] end
  end
end;
