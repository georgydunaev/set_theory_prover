(* program/mktds/mktds_arithmetic_truth.ML: truth of formulas with bounded quantifiers, as provability in PA. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   holds(c, s) says that PA proves c with the numerals of the environment s put for its variables, and decided(c, s) that PA proves or refutes
   it. PA is consistent, so holds follows the connectives and the bounded quantifiers, as truth does. *)
use "mktds/mktds_arithmetic_values.ML";
structure MKTDSArithmeticTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSArithmeticSets
    structure V = MKTDSMetalemmaVerifier
    structure W = MKTDSArithmeticValues
    val [e, k, l, t] = List.map MKTDSLanguage.V ["e", "k", "l", "t"]
    val [ve, vk, vl, vt] = List.map Var [e, k, l, t]
    val (numerals, names, shows, closes, environments) = (A.numerals, A.names, E.shows, W.closes, W.environments)
  in
    val () = List.app define_term
      [("code_and", ["a", "b"], oneg (oimp va (oneg vb))), ("code_or", ["a", "b"], oimp (oneg va) vb),
       ("bounded_ex", ["y", "z", "t", "c"], oneg (sy "bounded_all" [vy, vz, vt, oneg vc]))]
    val () = constructors := !constructors @ ["code_and", "code_or", "bounded_ex"]
    fun undecided_ e = disj (shows e) (shows (oneg e))
    fun value_with p c s = ex e (conjs [set ve, closes ve c s, p ve])
    val () = List.app define_form [("holds", ["c", "s"], value_with shows vc vs), ("decided", ["c", "s"], value_with undecided_ vc vs)]
    fun by_value (symbol, p) sets h th = let val (c, s, e') = W.ends h
      in close_def_with [e] (sy symbol [c, s]) (exI e (conjs [set ve, closes ve c s, p ve]) e' (andIs [is_set sets e', h, th])) end
    val holds_by = by_value ("holds", shows)
    val decided_by = by_value ("decided", undecided_)
    (* k gets |- isSet e, |- closes e c s and |- p(e) for a new e *)
    fun with_value th k = obtain (open_def_with [e] th) (fn (_, h) => let val [se, h1, h2] = parts 3 h in k (se, h1, h2) end)
    (* env: |- s in environments(y); h: |- closes e c s; h': |- closes e' c s. Then |- e = e' *)
    fun one_value sets env h h' =
      let val (c, _, e1) = W.ends h val (_, _, e2) = W.ends h'
          val y = #1 (W.any_env [env])
      in impEs (at_with (List.map (is_set sets) [c, e1, e2]) [c, e1, e2] (allInE (at_with [is_set sets y] [y] W.closing_is_unique) env)) [h, h'] end
    (* th: |- p(c, s) for holds or decided; h: |- closes e c s. Then |- shows e, or |- undecided_ e *)
    fun at_value p sets env h th = with_value th (fn (se, h1, h2) => move p (one_value (se :: sets) env h1 h) h2)

    (* env: |- s in environments(y), sets: for y and s and the variables of the codes *)
    val hs = assume (mem vs (environments vy))
    val own = List.map set_ [vy, vs]
    fun general xs th = allSetI y (allInI s (environments vy) (allSetIs xs th))
    fun contradiction sets goal no yes = N.absurd goal (A.in_pa sets code_bot (App (Known no, Known yes)))
    val falsity_is_decided =
      let val h = W.closing_of [hs] own [] code_bot
      in general [] (decided_by [] h (orI2 (shows code_bot) (A.in_pa [] (oneg code_bot) (Lam (code_bot, Hyp code_bot))))) end
    val falsity_does_not_hold =
      let val h = W.closing_of [hs] own [] code_bot
          val yes = assume (holds code_bot vs)
      in general [] (notI (concl yes) (N.absurd (bot ()) (at_value shows own hs h yes))) end
    val implication_is_decided =
      let
        val sets = own @ List.map set_ [va, vb]
        val (d1, d2) = (assume (decided va vs), assume (decided vb vs))
        val u = oimp va vb
        fun prove (s1, h1, p1) (s2, h2, p2) =
          let
            val (e1, e2) = (#3 (W.ends h1), #3 (W.ends h2))
            val sets = s1 :: s2 :: sets
            val h = W.closing_of [hs] sets [h1, h2] u
            val (ca, cb, cu) = (holds va vs, holds vb vs, holds u vs)
            val in_ = A.in_pa [s1, s2]
            fun yes th = decided_by sets h (orI1 (shows (oneg (oimp e1 e2))) th)
            fun result d th = andI2 d (by th (iff cu (imp ca cb)))
            val (y1, y2, n1, n2) = (assume (shows e1), assume (shows e2), assume (shows (oneg e1)), assume (shows (oneg e2)))
            fun not_holds c h no = notI c (contradiction sets (bot ()) no (at_value shows sets hs h (assume c)))
            val b_true =
              let val th = in_ (oimp e1 e2) (Lam (e1, Known y2))
              in result (yes th) [holds_by sets h th, holds_by sets h2 y2] end
            val a_false =
              let val th = in_ (oimp e1 e2) (Lam (e1, App (Classical e2, Lam (oneg e2, App (Known n1, Hyp e1)))))
              in result (yes th) [holds_by sets h th, not_holds ca h1 n1] end
            val refuted =
              let val th = in_ (oneg (oimp e1 e2)) (Lam (oimp e1 e2, App (Known n2, App (Hyp (oimp e1 e2), Known y1))))
              in result (decided_by sets h (orI2 (shows (oimp e1 e2)) th)) [not_holds cu h th, holds_by sets h1 y1, not_holds cb h2 n2] end
          in orE2 p2 b_true (orE2 p1 refuted a_false) end
        val th = with_value d1 (fn v1 => with_value d2 (fn v2 => prove v1 v2))
      in general [a, b] (impIs [concl d1, concl d2] th) end
    (* the theorem th about the codes us, at the environment env *)
    fun at_env sets env th us hs = let val y = #1 (W.any_env [env])
      in impEs (at_with (List.map (is_set sets) us) us (allInE (at_with [is_set sets y] [y] th) env)) hs end
    fun implied sets env (a, b) (d1, d2) = let val th = at_env sets env implication_is_decided [a, b] [d1, d2] in (andE1 th, andE2 th) end
    val negation_is_decided =
      let
        val sets = own @ [set_ va]
        val d = assume (decided va vs)
        val (dn, th) = implied sets hs (va, code_bot) (d, allInE (at_with own [vy] falsity_is_decided) hs)
        val no = allInE (at_with own [vy] falsity_does_not_hold) hs
        fun says u = conj (decided u vs) (iff (holds u vs) (neg (holds va vs)))
        val whole = andI2 dn (by [th, no] (iff (holds (oimp va code_bot) vs) (neg (holds va vs))))
      in general [a] (impI (concl d) (up_to ["code_neg"] (says (oneg va)) whole)) end
    fun negated sets env a d = let val th = at_env sets env negation_is_decided [a] [d] in (andE1 th, andE2 th) end
    fun connective symbol build result =
      let
        val sets = own @ List.map set_ [va, vb]
        val (d1, d2) = (assume (decided va vs), assume (decided vb vs))
        val (d, ths) = build sets (d1, d2)
        fun says u = conj (decided u vs) (iff (holds u vs) (result (holds va vs, holds vb vs)))
        val u = sy symbol [va, vb]
        val u' = definiens (unfold [] u)
      in general [a, b] (impIs [concl d1, concl d2] (up_to [symbol] (says u) (andI2 d (by ths (iff (holds u' vs) (result (holds va vs, holds vb vs))))))) end
    val conjunction_is_decided = connective "code_and" (fn sets => fn (d1, d2) =>
      let val (n, t1) = negated sets hs vb d2
          val (i, t2) = implied sets hs (va, oneg vb) (d1, n)
          val (d, t3) = negated sets hs (oimp va (oneg vb)) i
      in (d, [t1, t2, t3]) end) (fn (p, q) => conj p q)
    val disjunction_is_decided = connective "code_or" (fn sets => fn (d1, d2) =>
      let val (n, t1) = negated sets hs va d1
          val (d, t2) = implied sets hs (oneg va, vb) (n, d2)
      in (d, [t1, t2]) end) (fn (p, q) => disj p q)
    val () = List.app W.add_function [("code_and", 2), ("code_or", 2)]

    val equation_is_decided =
      let
        (* [WHY] names that no user of this theorem takes: a value p that contains q would be caught by "for all q" *)
        val [p, q] = List.map MKTDSLanguage.V ["p'", "q'"]
        val [vp, vq] = List.map Var [p, q]
        val sets = own @ List.map set_ [va, vb]
        val (hp, hq) = (assume (mem vp E.closed_terms), assume (mem vq E.closed_terms))
        val (h1, h2) = (assume (closes vp va vs), assume (closes vq vb vs))
        val sets = List.map A.member_set [hp, hq] @ sets
        val h = W.closing_of [hs] sets [h1, h2] (A.equal va vb)
        val (c, e1) = (A.equal va vb, A.equal vp vq)
        val d = decided_by sets h (allInE (allInE E.arithmetic_decides_equations hp) hq)
        val truth = iffI (impI (holds c vs) (at_value shows sets hs h (assume (holds c vs)))) (impI (shows e1) (holds_by sets h (assume (shows e1))))
      in general [a, b] (allInI p E.closed_terms (allInI q E.closed_terms (impIs [concl h1, concl h2] (andI2 d truth)))) end

    (* ---- bounded quantifiers ---- *)
    fun entry y k s = W.entry y k s
    fun below k t = ex_in l numerals (shows (A.equal (A.plus k vl) t))
    fun each t p = all_in k numerals (imp (below vk t) (p vk))
    (* decidedUpTo(c, y, t, s): each instance of c with y up to t is decided *)
    val () = define_form ("decidedUpTo", ["c", "y", "t", "s"], each vt (fn k => decided vc (entry vy k vs)))
    fun decided_up_to c y t s = sy "decidedUpTo" [c, y, t, s]
    (* canBound(y, z, s, c, t, b): what the next two theorems assume; b is the value of the term t *)
    val () = define_form ("canBound", ["y", "z", "s", "c", "t", "b"],
      conjs [K.auxiliary vz vy vc, mem vs (environments vy), mem vs (environments vz), mem vb E.closed_terms, closes vb vt vs, decided_up_to vc vy vb vs])
    fun can_bound c = sy "canBound" [vy, vz, vs, c, vt, vb]
    fun for_bounds th = allIs [y, z, s, c] (allSetI t (allI b (impI (can_bound vc) th)))
    local
      val [given_, env_y, env_z, he, ht, all_decided] = parts 6 (open_def (assume (can_bound vc)))
      val [hy, hz, apart, hc, absent] = K.auxiliary_parts given_
      val sets = List.map set_ [vt] @ List.map A.member_set [hy, hz, hc, he, env_y]
      val (hk, small) = (assume (mem vk numerals), assume (below vk vb))
      val s_k = entry vy vk vs
      val decided_k = impE (allInE (open_def_with [k, l] all_decided) hk) small
      val env_k = W.longer vz (hy, hk, env_z) apart                    (* the environment s_k, as one without z *)
      fun each_k th = allInI k numerals (impI (concl small) th)
      fun at_k (hk', small') th = impE (allInE (each_k th) hk') small'          (* from the numeral k to another one *)
    in
    (* The closed formula is "for all y up to b, c'". If c holds for each k up to b, PA proves it; else PA refutes one instance, and the formula. *)
    val bounded_all_is_decided =
      let
        val whole = sy "bounded_all" [vy, vz, vt, vc]
        val truth = each vb (fn k => holds vc (entry vy k vs))
        val th = members (allInE (allInE (at_with sets [vy] W.codes_are_closed) hc) env_y, fn (hc', h1) =>
          let
            val c' = A.element hc'
            val sets = A.member_set hc' :: sets
            val absent' = impEs (at_with sets [vc, c'] (allInE (at_with sets [vy, vz] W.closing_keeps_absence) env_y)) [absent, h1]
            val aux = close_def_with [] (K.auxiliary vz vy c') (andIs [hy, hz, apart, hc', absent'])
            fun use th = impEs (at_with sets [vy, vz, c', vb] th) [aux, he]
            val closed_ = W.closing_of [env_y, env_z] sets [h1, ht] whole
            val e' = #3 (W.ends closed_)
            val proved =
              let
                val (d', d) = let val d = fresh () in (d, Var d) end
                val put_ = assume (A.substitution d c' vy vk)
                val th = at_value shows sets env_k (W.closes_more sets (h1, hy, hk, put_)) (impE (allInE (assume truth) hk) small)
              in impE (use K.bounded_all_proved) (close_def_with [k, d', l] (sy "instancesProved" [vy, vb, c'])
                   (allInI k numerals (allI d' (impIs [concl small, concl put_] (E.given [hd (W.result_sets put_)] th))))) end
            val no = shows (oneg e')
            val fails = neg (holds vc s_k)
            val refuted = members (allInE (allInE (at_with sets [vy] W.codes_with_closed_terms) (E.closed_numeral hk)) hc', fn (hd_, put_) =>
              let
                val d = A.element hd_
                val sets = A.member_set hd_ :: sets
                val h = W.closes_more sets (h1, hy, hk, put_)
                val refuted_d = orE2 (at_value undecided_ sets env_k h decided_k)
                  (raa (shows (oneg d)) (notE (assume fails) (holds_by sets h (assume (shows d))))) (assume (shows (oneg d)))
              in members (small, fn (hl, e1) => impEs (at [vk, A.element hl, d] (use K.bounded_all_refuted)) [hk, hl, e1, put_, refuted_d]) end)
            val refuted_one = raa_not no (notE (assume (neg truth)) (each_k (raa_not (holds vc s_k) (notE (assume (neg no)) refuted))))
            fun yes_case truth_ = andI2 (decided_by sets closed_ (orI1 no proved)) (by [truth_, holds_by sets closed_ proved] (iff (holds whole vs) truth))
            fun no_case untrue =
              let val fails_ = notI (holds whole vs) (contradiction sets (bot ()) refuted_one (at_value shows sets env_y closed_ (assume (holds whole vs))))
              in andI2 (decided_by sets closed_ (orI2 (shows e') refuted_one)) (by [untrue, fails_] (iff (holds whole vs) truth)) end
          in two_cases truth yes_case no_case end)
      in for_bounds th end
    (* "For some y up to t, c" is "not for all y up to t, not c". *)
    val bounded_some_is_decided =
      let
        val nc = oneg vc
        val whole = sy "bounded_all" [vy, vz, vt, nc]
        val (decided_no, opposite) = negated (A.member_set env_k :: sets) env_k vc decided_k
        val able_no = close_def_with [] (can_bound nc) (andIs [impE (at [vy, vz, vc] MKTDSArithmeticSearch.auxiliary_beside_negation) given_,
                        env_y, env_z, he, ht, close_def_with [k, l] (decided_up_to nc vy vb vs) (each_k decided_no)])
        val for_all = impE (at_with sets [vy, vz, vs, nc, vt, vb] bounded_all_is_decided) able_no
        val (d, not_all) = negated sets env_y whole (andE1 for_all)
        val some = ex_in k numerals (conj (below vk vb) (holds vc s_k))
        val none = each vb (fn k => holds nc (entry vy k vs))
        val none_is_not_some = iffI
          (impI none (notI some (members (assume some, fn (hk', h) =>
             by [at_k (hk', andE1 h) opposite, impE (allInE (assume none) hk') (andE1 h), andE2 h] (bot ())))))
          (impI (neg some) (each_k (by [opposite, notI (holds vc s_k) (notE (assume (neg some)) (exInI k (conj (below vk vb) (holds vc s_k)) hk (andI2 small (assume (holds vc s_k)))))] (holds nc s_k))))
        val u = sy "bounded_ex" [vy, vz, vt, vc]
        fun says u = conj (decided u vs) (iff (holds u vs) some)
      in for_bounds (up_to ["bounded_ex"] (says u) (andI2 d (by [not_all, andE2 for_all, none_is_not_some] (iff (holds (oneg whole) vs) some)))) end
    end
  end
end;
