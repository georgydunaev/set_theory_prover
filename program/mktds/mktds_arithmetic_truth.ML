(* program/mktds/mktds_arithmetic_truth.ML: truth of formulas with bounded quantifiers, as provability in PA. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   holds(c, s) says that PA proves c with the numerals of the environment s put for its variables, and decided(c, s) that PA proves or refutes
   it. If PA is consistent, holds follows the connectives and the bounded quantifiers, as truth does. *)
use "mktds/mktds_arithmetic_values.ML";
structure MKTDSArithmeticTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSArithmeticSets
    structure V = MKTDSMetalemmaVerifier
    structure W = MKTDSArithmeticValues
    val [e, k, l, t] = List.map MKTDSLanguage.V ["e", "k", "l", "t"]
    val [ve, vk, vl, vt] = List.map Var [e, k, l, t]
    val (numerals, names, shows, closes, environments) = (A.numerals, A.names, E.shows, W.closes, W.environments)
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun holds c s = sy "holds" [c, s]
    fun decided c s = sy "decided" [c, s]
    val set_ = assume o set
  in
    val () = List.app define_term
      [("code_and", ["a", "b"], oneg (oimp va (oneg vb))), ("code_or", ["a", "b"], oimp (oneg va) vb),
       ("bounded_ex", ["y", "z", "t", "c"], oneg (sy "bounded_all" [vy, vz, vt, oneg vc]))]
    val () = constructors := !constructors @ ["code_and", "code_or", "bounded_all", "bounded_ex"]
    fun undecided_ e = disj (shows e) (shows (oneg e))
    fun value_with p c s = ex e (conjs [set ve, closes ve c s, p ve])
    val () = List.app define_form [("holds", ["c", "s"], value_with shows vc vs), ("decided", ["c", "s"], value_with undecided_ vc vs)]
    fun by_value (symbol, p) sets h th = let val (c, s, e') = W.ends h
      in close_def_with [e] (sy symbol [c, s]) (exI e (conjs [set ve, closes ve c s, p ve]) e' (andIs [is_set sets e', h, th])) end
    val holds_by = by_value ("holds", shows)
    val decided_by = by_value ("decided", undecided_)
    (* k gets |- isSet e, |- closes e c s and |- p(e) for a new e *)
    fun with_value th k = obtain (open_def_with [e] th) (fn (_, h) => let val [se, h1, h2] = parts 3 h in k (se, h1, h2) end)
    fun moved f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    (* env: |- s in environments(y); h: |- closes e c s; h': |- closes e' c s. Then |- e = e' *)
    fun one_value sets env h h' =
      let val (c, _, e1) = W.ends h val (_, _, e2) = W.ends h'
          val y = #1 (W.any_env [env])
      in impEs (at_with (List.map (is_set sets) [c, e1, e2]) [c, e1, e2] (allInE (at_with [is_set sets y] [y] W.closing_is_unique) env)) [h, h'] end
    (* th: |- p(c, s) for holds or decided; h: |- closes e c s. Then |- shows e, or |- undecided_ e *)
    fun at_value p sets env h th = with_value th (fn (se, h1, h2) => moved p (one_value (se :: sets) env h1 h) h2)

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
      in impI (concl N.hc) (general [] (notI (concl yes) (N.absurd (bot ()) (at_value shows own hs h yes)))) end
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
      in impI (concl N.hc) (general [a, b] (impIs [concl d1, concl d2] th)) end
    (* the theorem th about the codes us, at the environment env *)
    fun at_env sets env th us hs = let val y = #1 (W.any_env [env])
      in impEs (at_with (List.map (is_set sets) us) us (allInE (at_with [is_set sets y] [y] (impE th N.hc)) env)) hs end
    fun implied sets env (a, b) (d1, d2) = let val th = at_env sets env implication_is_decided [a, b] [d1, d2] in (andE1 th, andE2 th) end
    val negation_is_decided =
      let
        val sets = own @ [set_ va]
        val d = assume (decided va vs)
        val (dn, th) = implied sets hs (va, code_bot) (d, allInE (at_with own [vy] falsity_is_decided) hs)
        val no = allInE (at_with own [vy] (impE falsity_does_not_hold N.hc)) hs
        fun says u = conj (decided u vs) (iff (holds u vs) (neg (holds va vs)))
        val whole = andI2 dn (by [th, no] (iff (holds (oimp va code_bot) vs) (neg (holds va vs))))
      in impI (concl N.hc) (general [a] (impI (concl d) (up_to ["code_neg"] (says (oneg va)) whole))) end
    fun negated sets env a d = let val th = at_env sets env negation_is_decided [a] [d] in (andE1 th, andE2 th) end
    fun connective symbol build result =
      let
        val sets = own @ List.map set_ [va, vb]
        val (d1, d2) = (assume (decided va vs), assume (decided vb vs))
        val (d, ths) = build sets (d1, d2)
        fun says u = conj (decided u vs) (iff (holds u vs) (result (holds va vs, holds vb vs)))
        val u = sy symbol [va, vb]
        val u' = definiens (unfold [] u)
      in impI (concl N.hc) (general [a, b] (impIs [concl d1, concl d2] (up_to [symbol] (says u) (andI2 d (by ths (iff (holds u' vs) (result (holds va vs, holds vb vs)))))))) end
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
    val quantifier_is_decided =
      let
        val given_ = [mem vy names, mem vz names, neg (eq vy vz), mem vs (environments vy), mem vs (environments vz), mem vc V.codes, not_free vz vc,
                      mem vb E.closed_terms, closes vb vt vs, decided_up_to vc vy vb vs]
        val given_hs = List.map assume given_
        val [hy, hz, apart, env_y, env_z, hc, absent, he, ht, all_decided] = given_hs
        val st = set_ vt
        val sets = st :: List.map A.member_set [hy, hz, hc, he, env_y]
        val whole = sy "bounded_all" [vy, vz, vt, vc]
        val th = obtain (allInE (allInE (at_with sets [vy] W.codes_are_closed) hc) env_y) (fn (c', h) =>
          let
            val c' = Var c'
            val (hc', h1) = (andE1 h, andE2 h)
            val sets = A.member_set hc' :: sets
            val absent' = impEs (at_with sets [vc, c'] (allInE (at_with sets [vy, vz] W.closing_keeps_absence) env_y)) [absent, h1]
            val closed_ = W.closing_of [env_y, env_z] sets [h1, ht] whole
            val e' = #3 (W.ends closed_)
            val five = [hy, hz, apart, hc', absent']
            fun use th = impEs (at_with sets [vy, vz, c', vb] th) (five @ [he])
            val opened_ = open_def_with [k, l] all_decided
            fun name_env hk = W.longer vz (hy, hk, env_z) apart             (* the longer environment, as one without z *)
            fun some_value hk k_ = obtain (allInE (allInE (at_with sets [vy] W.codes_with_closed_terms) (E.closed_numeral hk)) hc') (fn (d, h) =>
              let val sd = A.member_set (andE1 h)
              in k_ (Var d, sd, andE2 h, W.closes_more sets (h1, hy, hk, andE2 h)) end)
            val truth = each vb (fn k => holds vc (entry vy k vs))
            val yes = assume truth
            val shows_all =
              let
                val (hk, hb) = (assume (mem vk numerals), assume (below vk vb))
                val (d', d) = let val d = fresh () in (d, Var d) end
                val hs' = assume (A.substitution d c' vy vk)
                val h = impE (allInE yes hk) hb
                val th = at_value shows sets (name_env hk) (W.closes_more sets (h1, hy, hk, hs')) h
                val sd = hd (W.result_sets hs')
              in impE (use K.bounded_all_proved) (close_def_with [k, d', l] (sy "instancesProved" [vy, vb, c'])
                   (allInI k numerals (allI d' (impIs [concl hb, concl hs'] (E.given [sd] th))))) end
            fun refuted hk hb no =        (* one instance that does not hold *)
              some_value hk (fn (d, sd, s1, h) =>
                let
                  val sets = sd :: sets
                  val p = at_value undecided_ sets (name_env hk) h (impE (allInE opened_ hk) hb)
                  val n = orE2 p (raa (shows (oneg d)) (notE no (holds_by sets h (assume (shows d))))) (assume (shows (oneg d)))
                in obtain hb (fn (l', hl) => impEs (at_with [] [A.element hk, Var l', d] (use K.bounded_all_refuted)) [hk, andE1 hl, andE2 hl, s1, n]) end)
            val cu = holds whole vs
            val out =
              let
                val (hk, hb) = (assume (mem vk numerals), assume (below vk vb))
                val goal = holds vc (entry vy vk vs)
                val no = assume (neg goal)
                val th = at_value shows sets env_y closed_ (assume cu)
              in impI cu (allInI k numerals (impI (concl hb) (raa_not goal (contradiction sets (bot ()) (refuted hk hb no) th)))) end
            val back = impI truth (holds_by sets closed_ shows_all)
            val d =
              let
                val open_goal = assume (neg (decided whole vs))
                val all_ = 
                  let
                    val (hk, hb) = (assume (mem vk numerals), assume (below vk vb))
                    val goal = holds vc (entry vy vk vs)
                    val no = assume (neg goal)
                  in allInI k numerals (impI (concl hb) (raa_not goal (notE open_goal (decided_by sets closed_ (orI2 (shows e') (refuted hk hb no)))))) end
              in raa_not (decided whole vs) (notE open_goal (decided_by sets closed_ (orI1 (shows (oneg e')) (impE (impI truth shows_all) all_)))) end
          in andI2 d (iffI out back) end)
      in impI (concl N.hc) (allIs [y, z, s, c] (allSetI t (allI b (impIs given_ th)))) end
    val some_is_decided =
      let
        val given_ = [mem vy names, mem vz names, neg (eq vy vz), mem vs (environments vy), mem vs (environments vz), mem vc V.codes, not_free vz vc,
                      mem vb E.closed_terms, closes vb vt vs, decided_up_to vc vy vb vs]
        val given_hs = List.map assume given_
        val [hy, hz, apart, env_y, env_z, hc, absent, hb, ht, all_decided] = given_hs
        val sets = set_ vt :: List.map A.member_set [hy, hz, hc, hb, env_y]
        val hk = assume (mem vk numerals)
        val h_below = assume (below vk vb)
        val s' = entry vy vk vs
        val env' = W.longer vz (hy, hk, env_z) apart
        val at_k = impE (allInE (open_def_with [k, l] all_decided) hk) h_below
        val (d', no) = negated (A.member_set env' :: sets) env' vc at_k            (* under the longer environment: not c holds iff c does not *)
        val all_no = close_def_with [k, l] (decided_up_to (oneg vc) vy vb vs) (allInI k numerals (impI (concl h_below) d'))
        val nc = oneg vc
        val hn = MKTDSArithmeticSearch.code [hc] nc
        val absent' = up_to ["code_neg"] (not_free vz nc) (MKTDSArithmeticSearch.absent_in [absent] sets vz (oimp vc code_bot))
        val both = impEs (at_with sets [vy, vz, vs, nc, vt, vb] (impE quantifier_is_decided N.hc)) [hy, hz, apart, env_y, env_z, hn, absent', hb, ht, all_no]
        val whole = sy "bounded_all" [vy, vz, vt, nc]
        val (d, th) = negated sets env_y whole (andE1 both)
        val some = ex_in k numerals (conj (below vk vb) (holds vc s'))
        val truth = holds (oneg whole) vs
        val all_ = each vb (fn k => holds nc (entry vy k vs))
        val out = impI truth (raa_not some (notE (impE (iffE1 th) (assume truth)) (impE (iffE2 (andE2 both))
                    (allInI k numerals (impI (concl h_below) (raa_not (holds nc s')
                      (let val yes = by [no, assume (neg (holds nc s'))] (holds vc s')
                       in notE (assume (neg some)) (exInI k (conj (below vk vb) (holds vc s')) hk (andI2 h_below yes)) end)))))))
        val back = impI some (impE (iffE2 th) (notI (holds whole vs) (obtain (assume some) (fn (k', h) =>
                    let val (hk', h) = (andE1 h, andE2 h)
                        val no' = impE (impE (allE (Var k') (allI k (impI (concl hk) (impI (concl h_below) no)))) hk') (andE1 h)
                        val n' = impE (allInE (impE (iffE1 (andE2 both)) (assume (holds whole vs))) hk') (andE1 h)
                    in by [no', n', andE2 h] (bot ()) end))))
        val u = sy "bounded_ex" [vy, vz, vt, vc]
        fun says u = conj (decided u vs) (iff (holds u vs) some)
      in impI (concl N.hc) (allIs [y, z, s, c] (allSetI t (allI b (impIs given_ (up_to ["bounded_ex"] (says u) (andI2 d (iffI out back))))))) end

    (* ---- the two theorems with one premise, for the page ----
       canBound(y, z, s, c, t, b): what they assume; b is the value of the term t *)
    val () = define_form ("canBound", ["y", "z", "s", "c", "t", "b"],
      conjs [mem vy names, mem vz names, neg (eq vy vz), mem vs (environments vy), mem vs (environments vz), mem vc V.codes, not_free vz vc,
             mem vb E.closed_terms, closes vb vt vs, decided_up_to vc vy vb vs])
    val [bounded_all_is_decided, bounded_some_is_decided] =
      List.map (fn th =>
        let val h = assume (sy "canBound" [vy, vz, vs, vc, vt, vb])
        in impI (concl N.hc) (allIs [y, z, s, c] (allSetI t (allI b (impI (concl h)
             (impEs (at_with [set_ vt] [vy, vz, vs, vc, vt, vb] (impE th N.hc)) (parts 10 (open_def h))))))) end)
        [quantifier_is_decided, some_is_decided]
  end
end;
