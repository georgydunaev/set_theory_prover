(* program/mktds/mktds_extension_refutation.ML: if a number of a complete extension is not true, PA proves so for its numeral. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   A step to n is a rule with values u1, ..., u6 of its variables, whose conclusion is n and whose premises are true numbers below n. The number n is
   true exactly if there is a step to it. For numbers below n the claim holds by induction, so PA refutes each step to n; and it suffices to look at
   the steps up to a bound, where u1, ..., u6 are given by the one number of a tuple. *)
use "mktds/mktds_extension_tuples.ML";
structure MKTDSExtensionRefutation =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    val (a, b, k, n, p, s, t) = (V "a", V "b", V "k", V "n", V "p", V "s", V "t")
    val [va, vb, vk, vn, vp, vs, vt] = List.map Var [a, b, k, n, p, s, t]
    val [ha, hb, hk, hn, hp, hs_, ht] = List.map point_of [va, vb, vk, vn, vp, vs, vt]
    val [xx, xy, xz, _, _, _] = List.map v rule_names
    val [n1, n2, n3, _, _, _] = rule_names
    val (equal, plus, succ) = (A.equal, A.plus, A.succ)
    val xn = v bound_name
    val (pa_pair, pair_) = (F.pa_pair, R.point_pair)
    fun p_pair s t = symbol "pa_pair" [s, t]
    fun p_imp a b = symbol "code_imp" [a, b]
    val truth_ = truth_predicate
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
    val weakened = all_points [a, b] (let val h = assume (provable_point vb) in impIs (List.map concl [ta, tb, h])         (* from b: a --> b *)
          (detached [ha, hb] (axiom_is_provable "axiom_first" [ha, hb] [ta, tb] (symbol "axiom_k" [vb, va])) [h]) end)
    val composed = all_points [a, b, c] (                                      (* from a --> b and b --> c: a --> c *)
      let val hs = [ha, hb, hc] val ts = [ta, tb, tc]
          val (h1, h2) = (assume (provable_point (p_imp va vb)), assume (provable_point (p_imp vb vc)))
          val h2' = use_law weakened hs [va, p_imp vb vc] [ta, true_tree hs ts (p_imp vb vc), h2]
      in impIs (List.map concl (ts @ [h1, h2])) (detached hs (axiom_is_provable "axiom_second" hs ts (symbol "axiom_s" [va, vb, vc])) [h2', h1]) end)
    val refuted_implies = all_points [a, b] (                                  (* from not a: a --> b *)
      let val hs = [ha, hb] val ts = [ta, tb]
          val h = assume (provable_point (p_not va))
          val bot_ = true_tree hs ts p_bot
          val (no, nn) = (p_not vb, p_not (p_not vb))
          val first = axiom_is_provable "axiom_first" hs ts (symbol "axiom_k" [p_bot, no])
          val first = move (fn w => provable_point (p_imp p_bot w)) (sym (R.definition nn)) first
          val classical = axiom_is_provable "axiom_classical" hs ts (symbol "axiom_dn" [vb])
          val th = use_law composed hs [p_bot, nn, vb] [bot_, true_tree hs ts nn, tb, first, classical]
      in impIs (List.map concl (ts @ [h])) (use_law composed hs [va, p_bot, vb] [ta, bot_, tb, move provable_point (R.definition (p_not va)) h, th]) end)
    fun tree_of hs ts u = true_tree hs ts u

    (* ---- numbers below n ---- *)
    fun refuted p = all_in k points (imp (numeral vk p) (provable_point (p_not (of_point truth_ vk))))
    fun refuted_below n = all_in p points (imps [less vp n, neg (is_true vp)] (refuted vp))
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
            (fn h => members (at_points numerals_exist [hp], fn (hq, kq) =>
               let val hs = hq :: hs val k = name_of_numeral hs kq
                   val not_t = notI (is_true vp) (notE no (andI2 h (assume (is_true vp))))
                   val r = impE (allInE (impEs (allInE below hp) [h, not_t]) hq) kq
               in follow [smaller, truth_] hs not_true [h1, h2, k] [use_law same_value_is_proved hs [vt, element hq, vp] [h1, k], r] end))
      in impIs (List.map concl [h1, h2, below, no]) th end)

    (* ---- a step by one rule ----
       code_no_step_R(n_): n_ is no pair of a number n and a tuple that is a step to n by the rule R *)
    val step_names = seventh_name :: rule_names
    val step_code = pa_pair (v seventh_name) (code_tuple (List.map v rule_names))
    fun step_premises r = let val (_, js, c) = rule_parts r in
          equal (v seventh_name) (number_term c) :: List.map (fn j => of_term smaller (pa_pair (number_term j) (v seventh_name))) js end
    fun no_step_name (r : J.rule) = "code_no_step_" ^ #name r
    val no_steps = List.map (fn r =>
      let val chain = List.foldr (fn (p, q) => oimp p q) code_bot (step_premises r)
          val c = code_all_ step_names (oimp (equal xn step_code) chain)
          val p = define_predicate (fn _ => []) (no_step_name r, c)
          val () = name_predicate p ("isNoStepIn_" ^ #name r)
      in (r, chain, p) end) J.rules
    fun no_step_at (r : J.rule) z = sy ("isNoStepIn_" ^ #name r) [vh_, z]
    (* |- what the rule asks is impossible at n and the points us, from |- n and the tuple us are no step *)
    fun no_step_of h (hn, hus) =
      let val hz = point (hn :: hus) (pair_ (element hn) (number_tuple (List.map element hus)))
      in impE (at_points (opened_fresh (said h hz)) (hn :: hus)) (refl (element hz)) end
    val us = List.map (fn i => V ("u" ^ Int.toString i)) [1, 2, 3, 4, 5, 6]
    val qs = List.map (fn i => V ("q" ^ Int.toString i)) [1, 2, 3, 4, 5, 6]
    fun equal_parts hs (us, us') e =          (* |- u1 = u1', ... from |- the tuples us and us' are the same *)
      case (us, us') of
        ([_], [_]) => [e]
      | (u :: us, u' :: us') => let val both = impE (at_points pair_is_injective [point hs u, point hs (number_tuple us), point hs u', point hs (number_tuple us')]) e
                                in andE1 both :: equal_parts hs (us, us') (andE2 both) end
      | _ => raise MKTDS "equal_parts"
    (* PA proves for all n and us: if the premises of the rule imply falsity, the pair of n and the tuple us is no step *)
    fun impossible_step (r, chain, p : predicate) =
      theorem_about [p, smaller] ("aaaaaaaiai", code_all_ step_names (oimp chain (of_term p step_code)))
        (fn (hs as hn' :: hus, [h, e]) => (fn goal =>
           let
             val hz = List.last hs val hus = List.take (hus, 6)
             val u = no_step_at r (element hz)
             val zs = List.map (fn _ => fresh ()) (hn' :: hus)
             val hzs = List.map (point_of o Var) zs
             val e' = assume (eq (element hz) (pair_ (element (hd hzs)) (number_tuple (List.map element (tl hzs)))))
             val both = impE (at_points pair_is_injective [hn', point hus (number_tuple (List.map element hus)), hd hzs, point hzs (number_tuple (List.map element (tl hzs)))]) (trans (sym e) e')
             val es = andE1 both :: equal_parts (hus @ hzs) (List.map element hus, List.map element (tl hzs)) (andE2 both)
             val th = List.foldl (fn ((x, e), th) => move (fn w => put [] w x (concl th)) e th) h (ListPair.zip (List.map (fn h => case element h of Var x => x | _ => raise MKTDS "impossible_step") (hn' :: hus), es))
           in folded_ u (all_points zs (impI (concl e') th)) end) | _ => raise MKTDS "impossible_step")
    fun premises_of q = case q of Node ("Imp", _, [p, q]) => let val (ps, c) = premises_of q in (p :: ps, c) end | _ => ([], q)
    fun number_of_truth q = case q of Node (_, _, [_, n]) => n | _ => raise MKTDS "number_of_truth"
    (* for n that is not true, numbers us with names qs, and a name t of n: PA proves that n and us are no step by the rule *)
    fun step_is_refuted (r, chain, p : predicate) =
      let
        val hs = hn :: ht :: List.map (point_of o Var) (us @ qs)
        val hn_ = assume (named vt vn)
        val hqs = ListPair.map (fn (q, u) => assume (named (Var q) (Var u))) (qs, us)
        val (below, no) = (assume (refuted_below vn), assume (neg (is_true vn)))
        val inst = instance_about [p, smaller] hs (impossible_step (r, chain, p)) (List.map (named_term hs) (hn_ :: hqs))
        val whole = (case concl inst of Node (_, _, [_, Node (_, _, [_, c, _])]) => c | _ => raise MKTDS "step_is_refuted")
        val law = at_points (law_of r) (List.map (point hs o Var) (List.take (us, #n r)))
        val (ps, c) = premises_of (concl law)
        val (ps, c) = (List.map number_of_truth ps, number_of_truth c)
        val trees = truth_tree smaller :: truth_tree p :: List.map (fn h => #is_tree (named_term hs h)) (hn_ :: hqs) @ name_facts
        val hs_all = tree_point_in (#tree smaller) :: tree_point_in (#tree p) :: hs
        fun parts_of c = case c of Node ("point_code_imp", _, [_, a, b]) => (a, b) | _ => raise MKTDS "step_is_refuted"
        fun tree_ u = true_tree hs_all trees u
        fun later (a, b) th = use_law weakened hs_all [a, b] [tree_ a, tree_ b, th]
        fun false_ (a, b) th = use_law refuted_implies hs_all [a, b] [tree_ a, tree_ b, th]
        fun by_cases p yes no = orE2 (by [] (disj p (neg p))) (yes (assume p)) (no (assume (neg p)))
        (* the premises one after the other; facts: those that hold *)
        fun go c [] facts e = raa (provable_point c) (notE no (move is_true (sym e) (impEs law (List.map andE2 (List.rev facts)))))
          | go c (m :: ms) facts e =
              let val (a, b) = parts_of c
                  val term = (case a of Node (_, _, [_, _, Node (_, _, [_, t, _])]) => t | _ => raise MKTDS "step_is_refuted")
              in by_cases (true_below m vn) (fn h => later (a, b) (go b ms (h :: facts) e))
                   (fn h => false_ (a, b) (use_law premise_is_refuted hs [m, vn, term, vt] [name_by hs hqs (term, m), hn_, below, h])) end
        val (a, b) = parts_of whole
        val term = (case a of Node (_, _, [_, _, t]) => t | _ => raise MKTDS "step_is_refuted")
        val chain_ = by_cases (eq vn c) (fn e => later (a, b) (go b ps [] e))
              (fn h => false_ (a, b) (use_law other_value_is_refuted hs [vt, term, vn, c] [hn_, name_by hs hqs (term, c), h]))
      in all_points (n :: t :: us @ qs) (impIs (List.map concl (hn_ :: below :: no :: hqs)) (detached_about [p, smaller] hs inst [chain_])) end
    and truth_tree (p : predicate) = #3 (#known p (name_point (hd rule_names)))
    fun named_error (r : J.rule) f x = f x handle MKTDS m => raise MKTDS (#name r ^ ": " ^ m)
    val steps_are_refuted = List.map (fn (r, c, p) => (r, p, named_error r step_is_refuted (r, c, p))) no_steps
  end
end;
