(* program/mktds/mktds_extension_smaller.ML: the logic of PA inside a complete extension, and the true numbers below n, for mktds_extension_refutation.ML. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_tuples.ML";
structure MKTDSExtensionSmaller =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples
    open MKTDSExtensionTuples.Words
    val (a, b, k, n, p, s, t) = (V "a", V "b", V "k", V "n", V "p", V "s", V "t")
    val [va, vb, vk, vn, vp, vs, vt] = List.map Var [a, b, k, n, p, s, t]
    val [ha, hb, hk, hn, hp, hs_, ht] = List.map point_of [va, vb, vk, vn, vp, vs, vt]
  in
    (* ---- the logic of PA inside a complete extension: for all numbers a, b, c of trees ---- *)
    val p_bot = symbol "code_bot" []
    fun axiom_is_provable name hs ths u =        (* u = point_axiom_k(a, b), ...: |- the definition of u is provable *)
      let val ax = by_theorem (rule name) [] hs ths (judgement ("says_axiom", [u]))
          val f = symbol "by_axiom" [u]
          val pr = use_rule "proof_axiom" hs (ax :: ths) (proves_point (f, u))
      in move provable_point (R.definition u) (provable_by (point hs f) pr) end
    fun use_law th hs us ths = impEs (at_points th (List.map (point hs) us)) ths
    val c = V "c" val vc = Var c val hc = point_of vc
    val [ta, tb, tc] = List.map (assume o tree) [va, vb, vc]
    fun provable_tree hs h = impE (at_points provable_is_tree [point hs (provable_name h)]) h
    and provable_name h = case concl h of Node (_, _, [_, u]) => u | _ => raise MKTDS "provable_tree"
    (* |- a and b are trees, from |- a --> b is provable *)
    fun implication_parts hs (a, b) h = let val th = impE (at_points implication_trees (List.map (point hs) [a, b])) (provable_tree hs h) in [andE1 th, andE2 th] end
    val weakened = all_points [a, b] (let val h = assume (provable_point vb) in impIs (List.map concl [ta, h])             (* from b: a --> b, for a tree a *)
          (detached [ha, hb] (axiom_is_provable "axiom_first" [ha, hb] [ta, provable_tree [hb] h] (symbol "axiom_k" [vb, va])) [h]) end)
    val composed = all_points [a, b, c] (                                      (* from a --> b and b --> c: a --> c *)
      let val hs = [ha, hb, hc]
          val (h1, h2) = (assume (provable_point (p_imp va vb)), assume (provable_point (p_imp vb vc)))
          val ts = implication_parts hs (va, vb) h1 @ implication_parts hs (vb, vc) h2
          val h2' = use_law weakened hs [va, p_imp vb vc] [hd ts, h2]
      in impIs (List.map concl [h1, h2]) (detached hs (axiom_is_provable "axiom_second" hs ts (symbol "axiom_s" [va, vb, vc])) [h2', h1]) end)
    val refuted_implies = all_points [a, b] (                                  (* from not a: a --> b, for a tree b *)
      let val hs = [ha, hb] val ts = [tb]
          val h = assume (provable_point (p_not va))
          val to_bot = move provable_point (R.definition (p_not va)) h
          val (no, nn) = (p_not vb, p_not (p_not vb))
          val first = axiom_is_provable "axiom_first" hs ts (symbol "axiom_k" [p_bot, no])
          val first = move (fn w => provable_point (p_imp p_bot w)) (sym (R.definition nn)) first
          val classical = axiom_is_provable "axiom_classical" hs ts (symbol "axiom_dn" [vb])
          val th = use_law composed hs [p_bot, nn, vb] [first, classical]
      in impIs (List.map concl [tb, h]) (use_law composed hs [va, p_bot, vb] [to_bot, th]) end)
    fun tree_of hs ts u = true_tree hs ts u

    (* ---- numbers below n ---- *)
    fun refuted p = all_in k points (imp (numeral vk p) (provable_point (p_not (of_point truth_ vk))))
    (* the hypothesis of the induction for untrue_is_refuted: PA refutes "p is true" for each numeral of a number p < n that is not true *)
    val () = define_form ("refutesUntrueBelow", ["h", "n"], all_in p points (imps [less vp vn, neg (is_true vp)] (refuted vp)))
    fun refuted_below n = sy "refutesUntrueBelow" [vh_, n]
    fun true_below p n = conj (less p n) (is_true p)
    val seventh_absent = absent_in [] seventh_name T
    fun T_given x = [if x = seventh_name then seventh_absent else absent_in step_facts x T]
    val smaller = define_predicate T_given ("code_smaller_true",             (* n_ is a pair (x, y), x < y and x is true *)
          code_all_ [n1, n2] (oimp (equal xn (pa_pair xx xy)) (sy "code_and" [code_less xx xy, of_term truth_ xx])))
    val () = name_predicate smaller "isSmallerTrueIn"
    fun is_smaller u = sy "isSmallerTrueIn" [vh_, u]
    val smaller_meaning = all_points [p, n] (
      let val u = is_smaller (pair_ vp vn) val h = assume u val h' = assume (true_below vp vn)
          val hw = point [hp, hn] (pair_ vp vn)
          val th = impE (at_points (opened_fresh h) [hp, hn]) (refl (element hw))
          val z = fresh () val hz = point_of (Var z) val e = assume (eq (Var z) vp)
          val out = andI2 (andE1 th) (said (andE2 th) hp)
          val [z1, z2] = [fresh (), fresh ()] val (h1, h2) = (point_of (Var z1), point_of (Var z2))
          val e = assume (eq (pair_ vp vn) (pair_ (Var z1) (Var z2)))
          val both = impE (at_points pair_is_injective [hp, hn, h1, h2]) e
          val e3 = assume (eq (Var z) (Var z1))
          val body = andI2 (move (fn w => less w (Var z2)) (andE1 both) (move (less vp) (andE2 both) (andE1 h')))
                       (allInI z points (impI (concl e3) (move is_true (sym (trans e3 (sym (andE1 both)))) (andE2 h'))))
      in iffI (impI u out) (impI (true_below vp vn) (folded_ u (all_points [z1, z2] (impI (concl e) body)))) end)
    (* |- x < y and x is true, from what the predicate says of the pair (x, y) *)
    fun holds_smaller h (hx, hy) = impE (iffE1 (at_points smaller_meaning [hx, hy])) (said h (point [hx, hy] (pair_ (element hx) (element hy))))
    val too_large = theorem_about [smaller] ("aaai", code_all_ [n1, n2, n3] (oimp (equal xx (plus xy xz)) (oneg (of_term smaller (pa_pair xx xy)))))
          (fn ([hx, hy, hz], [e]) => (fn q => refute q (fn h => with_most (andE1 (holds_smaller h (hx, hy))) (fn (hj, e') =>
             absurd (bot ()) [hx, hy, hz, hj] [(one_, e'), (one_, sym e)] (sum (element hz) (element hj))))) | _ => raise MKTDS "too_large")
    val not_true = theorem_about [smaller, truth_] ("aaaii", code_all_ [n1, n2, n3] (oimp (equal xx xz) (oimp (oneg (of_term truth_ xz)) (oneg (of_term smaller (pa_pair xx xy))))))
          (fn ([hx, hy, hz], [e, no]) => (fn q => refute q (fn h =>
             let val all_ = (case concl no of Node (_, _, [p]) => p | _ => raise MKTDS "not_true")
                 val z = fresh () val hz' = point_of (Var z)
                 val e' = assume (eq (Var z) (element hz))
             in notE no (renamed_to all_ (allInI z points (impI (concl e') (move is_true (sym (trans e' (sym e))) (andE2 (holds_smaller h (hx, hy))))))) end))
           | _ => raise MKTDS "not_true")
    val premise_is_refuted = all_points [p, n, t, s] (
      let val hs = [hp, hn, ht, hs_]
          val (h1, h2, below, no) = (assume (named vt vp), assume (named vs vn), assume (refuted_below vn), assume (neg (true_below vp vn)))
          val th = by_order (hn, hp)
            (fn h => with_most h (fn (hj, e) => numeral_of [hj] (element hj) (fn (hq, k) =>
               let val hs = hj :: hq :: hs
                   val k' = move (named (p_sum vs (element hq))) e (name_by hs [h2, k] (p_sum vs (element hq), sum vn (element hj)))
               in follow [smaller] hs too_large [h1, h2, k] [use_law same_value_is_proved hs [vt, p_sum vs (element hq), vp] [h1, k']] end)))
            (fn h => cut_members (at_points numerals_exist [hp], fn (hq, kq) =>
               let val hs = hq :: hs val k = name_of_numeral hs kq
                   val not_t = notI (is_true vp) (notE no (andI2 h (assume (is_true vp))))
                   val r = impE (allInE (impEs (allInE (opened_fresh below) hp) [h, not_t]) hq) kq
               in follow [smaller, truth_] hs not_true [h1, h2, k] [use_law same_value_is_proved hs [vt, element hq, vp] [h1, k], r] end))
      in impIs (List.map concl [h1, h2, below, no]) th end)
  end
end;
