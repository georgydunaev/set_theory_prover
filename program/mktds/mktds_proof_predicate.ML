(* program/mktds/mktds_proof_predicate.ML: PA proves or refutes each instance of "x is the number of a proof and of its last formula", as it
   should. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md.

   The argument, for a judgement of any kind (MKTDSJudgementPredicate):
     1. a certificate is right: a set in which each member up to c, and no other number, is given by a rule from smaller members has exactly the
        numbers of the true judgements up to c, by induction on the numbers (correct_means);
     2. so each certificate gives the right answer (answer_is_right), and there is one for each number (certificate_exists);
     3. PA decides "y is a certificate" for each numeral y, and so finds the least one (least_member_is_found), and decides the answer there
        (search_decides_fact, instance_is_decided). *)
use "mktds/mktds_theory_files.ML";
use "mktds/mktds_selector_instances.mktds";
use "mktds/mktds_provability_logic.mktds";
use "mktds/mktds_named_sets.ML";
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_proof_formula.ML";
(* the names that the structures of this file share; they open it *)
structure MKTDSPredicateWords =
struct
  local open MKTDSLanguage MKTDSProver in
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure F = MKTDSArithmeticFormulas
    structure T = MKTDSArithmeticTruth
    structure W = MKTDSArithmeticValues
    structure C = MKTDSTreeCodes
    structure G = MKTDSRuleFormulas
    structure D = MKTDSTrueNumbers
    open E.Numbers
    val (has, trees) = (M.has, M.trees)
    val element = A.element
    val [i, j, k, l, m, n] = List.map V ["i", "j", "k", "l", "m", "n"]
    val [vi, vj, vk, vl, vm, vn] = List.map Var [i, j, k, l, m, n]
    val (code_pair, pa_pair, below) = (M.code_pair, F.pa_pair, T.below)
    fun opened_pairs q th = up_to [F.pa_pair_name] q th
  end
end;
structure MKTDSCertificateLaws =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    open MKTDSPredicateWords
    structure P = MKTDSCertificates
    val [w, e] = List.map V ["w", "e"]
    val [vw, ve] = List.map Var [w, e]
    val [k1, n1] = List.map V ["k1", "n1"]             (* [WHY] names that no property has free that is put for w *)
    val hn_ = number n
  in
    (* ---- induction along the smaller numerals, and the least number with a property ---- *)
    fun smaller k n = ex_in l numerals (is (plus k (succ vl)) n)
    fun none_below p n = all_in k numerals (imp (smaller vk n) (neg (p vk)))
    val next_is_least =                (* a numeral less than S(m) is m, or less than m *)
      let
        val (hk, hm) = (number k, number m)
        val goal = disj (eq vk vm) (smaller vk vm)
        val s = assume (smaller vk (succ vm))
        val th = members (s, fn (hl, e) =>
          let
            val hs = List.map number_closed [hk, hl, hm]
            val e' = L.law_at MKTDSArithmeticDivisibility.plus_cancels hs [succ A.pa_zero, plus vk (element hl), vm]          (* k + l = m *)
              [L.chain hs [L.calculate hs (plus (succ A.pa_zero) (plus vk (element hl))) (plus vk (succ (element hl))), e, L.calculate hs (succ vm) (plus (succ A.pa_zero) vm)]]
            fun rest r = is (plus vk r) vm
            val none = let val h = assume (rest A.pa_zero) in impI (concl h)
              (orI1 (smaller vk vm) (M.same_numeral (hk, hm) (L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vk] []), h]))) end
            fun some h = impI (rest (succ (element h))) (orI2 (eq vk vm) (exInI l (is (plus vk (succ vl)) vm) h (assume (rest (succ (element h))))))
          in impE (allInE (MKTDSArithmeticDivisibility.numeral_cases (fresh ()) (fn r => imp (rest r) goal) none some) hl) e' end)
      in allInI k numerals (allInI m numerals (impI (concl s) th)) end
    val numerals_are_well_founded =    (* a class w that has each numeral n if it has all smaller ones has all numerals *)
      let
        val w = Var (V "w")
        fun below_in n = all_in k1 numerals (imp (smaller (Var k1) n) (mem (Var k1) w))
        val (hk, h) = (number k1, assume (all_in n1 numerals (imp (below_in (Var n1)) (mem (Var n1) w))))
        val none = let val s = assume (smaller (Var k1) A.pa_zero) in allInI k1 numerals (impI (concl s) (members (s, fn (hl, e) =>
          let val hs = List.map number_closed [hk, hl]
          in N.absurd (mem (Var k1) w) (L.law_at MKTDSArithmeticDivisibility.succ_not_zero hs [plus (Var k1) (element hl)]
               [L.chain hs [L.symmetric hs (L.law_at L.plus_succ hs [Var k1, element hl] []), e]]) end))) end
        fun next (hm, ih) =
          let val s = assume (smaller (Var k1) (succ (element hm)))
              val here = move (fn u => mem u w) (sym (assume (eq (Var k1) (element hm)))) (impE (allInE h hm) ih)
          in allInI k1 numerals (impI (concl s) (orE2 (impE (allInE (allInE next_is_least hk) hm) s) here
               (impE (allInE ih hk) (assume (smaller (Var k1) (element hm)))))) end
        val hn = number n1
      in allI (V "w") (impI (concl h) (allInI n1 numerals (impE (allInE h hn) (allInE (E.numeral_induction (n1, below_in) none next) hn)))) end
    (* |- for all n in numerals, p(n): step proves p(n) from |- n in numerals and |- for all k in numerals, p(k) if k < n *)
    fun strong_induction p step =
      let
        val z = fresh ()
        val whole = class z (p (Var z))
        val (hn, hk) = (number n1, number k)
        fun out h = impE (class_elim z (p (Var z)) (element h)) h
        val ih = assume (all_in k1 numerals (imp (smaller (Var k1) (Var n1)) (mem (Var k1) whole)))
        val ih' = let val s = smaller vk (Var n1) in allInI k numerals (impI s (out (impE (allInE ih hk) (assume s)))) end
        val th = impEs (class_intro z (p (Var z)) (Var n1)) [A.member_set hn, step (hn, ih')]
        val all_ = impE (allE whole numerals_are_well_founded) (allInI n1 numerals (impI (concl ih) th))
      in allInI n1 numerals (out (allInE all_ hn)) end
    (* from |- n in numerals and |- p(n): some numeral has p, and no smaller one has *)
    fun least_number p (hn, h) =
      let val goal = ex_in m numerals (conj (p vm) (none_below p vm)) val none = assume (neg goal)
          val all_ = strong_induction (neg o p) (fn (hm, ih) => let val n = element hm in
                notI (p n) (notE none (exInI m (conj (p vm) (none_below p vm)) hm (andI2 (assume (p n)) ih))) end)
      in raa_not goal (notE (allInE all_ hn) h) end

    (* ---- a class of numerals that a formula represents ----
       represents(y, u, r, s, w): PA proves the code r at the numeral k (for the variable y) if k is in w, and else refutes it; s with the variable u gives the same
       codes. Then the search of mktds_arithmetic_search.ML finds the least member of w. *)
    fun both_put (e, k) = conj (A.substitution e vr vy k) (A.substitution e vs vu k)
    fun decided_at (e, k) = conjs [both_put (e, k), imp (mem k vw) (shows e), imp (neg (mem k vw)) (shows (oneg e))]
    val () = define_form ("represents", ["y", "u", "r", "s", "w"], all_in k numerals (ex e (decided_at (ve, vk))))
    val least_member_is_found =
      let
        val h = assume (sy "represents" [vy, vu, vr, vs, vw])
        val (hn, m0) = (number n, assume (mem vn vw))
        val some_a = fn m => ex a (sy "isLeastWith" [m, va, vy, vu, vr, vs])
        fun at hk = allInE (open_def_with [k, e] h) hk
        val th = members (least_number (fn m => mem m vw) (hn, m0), fn (hm, th) => obtain (at hm) (fn (a', d) =>
          let
            val m = element hm
            val [puts, yes, _] = parts 3 d
            val refuted = obtain (at (number k)) (fn (e', d) =>
              let val [puts, _, no] = parts 3 d
                  val th = impE no (impE (allInE (andE2 th) (number k)) (assume (smaller vk m)))
              in exI e (conj (both_put (ve, vk)) (shows (oimp ve code_bot))) (Var e') (andI2 puts (up_to ["code_neg"] (shows (oimp (Var e') code_bot)) th)) end)
            val below_ = close_def_with [k, l, e] (sy "refutedBelow" [m, vy, vu, vr, vs]) (allInI k numerals (impI (smaller vk m) refuted))
            val least = close_def_with [] (sy "isLeastWith" [m, Var a', vy, vu, vr, vs]) (andIs [puts, impE yes (andE1 th), below_])
          in exInI n (conj (mem vn vw) (some_a vn)) hm (andI2 (andE1 th) (exI a (sy "isLeastWith" [m, va, vy, vu, vr, vs]) (Var a') least)) end))
      in allIs [y, u, r, s, w] (impI (concl h) (allInI n numerals (impI (concl m0) th))) end
    (* The same for the class of the numerals with the property p. each gives the code at the numeral k with its three facts; from |- p(n), use gets a numeral m,
       |- p(m) and |- isLeastWith(m, a, ...) *)
    fun least_represented p (y', u', r', s') each (hn, h) use =
      let
        val x = fresh ()
        val whole = class x (p (Var x))
        fun into h th = impEs (class_intro x (p (Var x)) (element h)) [A.member_set h, th]
        fun out h m = impE (class_elim x (p (Var x)) (element h)) m
        val hk = number k
        val goal = ex e (conjs [conj (A.substitution ve r' y' vk) (A.substitution ve s' u' vk), imp (mem vk whole) (shows ve), imp (neg (mem vk whole)) (shows (oneg ve))])
        val in_whole = iffI (impI (mem vk whole) (out hk (assume (mem vk whole)))) (impI (p vk) (into hk (assume (p vk))))
        val each_ = each hk (fn (e', [puts, yes, no]) =>
              let val body = case goal of Node (_, _, [q]) => q | _ => raise MKTDS "least_represented"
              in exI e body e' (andIs [puts, by [in_whole, yes] (imp (mem vk whole) (shows e')), by [in_whole, no] (imp (neg (mem vk whole)) (shows (oneg e')))]) end
            | _ => raise MKTDS "least_represented")
        val represented = close_def_with [k, e] (sy "represents" [y', u', r', s', whole]) (allInI k numerals each_)
        val th = impE (allInE (impE (at_with [] [y', u', r', s', whole] least_member_is_found) represented) hn) (into hn h)
      in members (th, fn (hm, th) => obtain (andE2 th) (fn (_, least) => use (hm, out hm (andE1 th), least))) end

    fun same_parts hs (r, s, r', s') e = let val both = L.law_at D.pairs_equal hs [r, s, r', s'] [e] in (andE1 both, andE2 both) end
    fun closed_all hs = List.map number_closed hs
    (* "u is in the set of a and b" as the formula has it, and back *)
    fun member_out hs (m, a, b) th = members (th, fn (hq, th) => MKTDSArithmeticDivisibility.divides_intro (number_closed hq :: hs) (N.member_modulus m b, a) (element hq) (andE2 th))
    fun body_of goal = case goal of Node ("ExIn", [x], [_, p]) => (x, p) | _ => raise MKTDS "body_of"
    fun some goal hn th = let val (x, p) = body_of goal in exInI x p hn th end
    fun some_body goal hn = let val (x, p) = body_of goal in case put [] (element hn) x p of Node (_, _, [_, q]) => q | _ => raise MKTDS "some_body" end
    fun member_in hs (m, a, b) goal th = G.numeral_factor hs (m, a, b) th (fn (hq, small, e) => some goal hq (andI2 small e))
    fun in_set m (a, b) = N.member_divides m (a, b)
    fun true_number m = mem m D.true_numbers
    (* |- r is at most n, from r < m and |- m is at most n; hs: for m and n *)
    fun less_is_below hs (hr, m, n) less small = members (open_def_with [fresh ()] less, fn (hl, e1) => members (small, fn (hs_, e2) =>
      let
        val (r, l', s') = (element hr, element hl, element hs_)
        val hs = hl :: closed_all [hr, hs_] @ hs
        val w = plus (succ l') s'
        val whole = plus (plus r (succ l')) s'
      in G.below_by hs (hr, n) (L.closed hs w, L.chain hs [L.calculate hs (plus r w) whole, L.rewritten hs [e1] whole, e2]) end))
    (* for numerals c, a, b, m: what code_step says of m, if a and b name the true numbers below m: |- holds(code_step, ...) <-> m true *)
    fun step_means env (hc_, ha, hb) (hm, agrees) =
      let val env = List.foldl (fn (p, env) => F.extended env p) env [(P.c_, hc_), (P.a_, ha), (P.b_, hb), (P.n_, hm)]
          val numbers = [hm, ha, hb]
      in andE2 (impEs (at_with [] (#s env :: List.map element numbers) D.rules_describe_true_numbers) [P.environment_for_step env numbers, agrees]) end

    (* ---- sets that agree with the true numbers up to n ---- *)
    fun right m (a, b) = iff (in_set m (a, b)) (true_number m)
    val () = define_form ("agreesUpTo", ["n", "a", "b"], all_in u numerals (imp (below vu vn) (right vu (va, vb))))
    fun agrees_up_to n (a, b) = sy "agreesUpTo" [n, a, b]
    fun agrees_below n (a, b) = sy "agreesBelow" [n, a, b]
    fun in_agreement h (hm, small) = impE (allInE (open_def_with [u, l] h) hm) small
    val agreement_below =              (* for m up to n the set agrees below m *)
      let
        val (h, hm) = (assume (agrees_up_to vn (va, vb)), number m)
        val (small, hr) = (assume (below vm vn), number u)
        val less = assume (O.less vu vm)
        val th = in_agreement h (hr, less_is_below (closed_all [hm, hn_]) (hr, vm, vn) less small)
      in allInI n numerals (allInI m numerals (allIs [a, b] (impIs [concl h, concl small]
           (close_def_with [u] (agrees_below vm (va, vb)) (allInI u numerals (impI (concl less) th)))))) end
    val agreement_spreads =            (* a set that is right about each m up to n if it is right below m, is right up to n *)
      let
        fun step m = imps [below m vn, agrees_below m (va, vb)] (right m (va, vb))
        val h = assume (all_in m numerals (step vm))
        val all_ = strong_induction (fn m => imp (below m vn) (right m (va, vb))) (fn (hm, ih) =>
          let
            val m = element hm
            val (small, hr) = (assume (below m vn), number u)
            val less = assume (O.less vu m)
            val smaller_ = members (open_def_with [fresh ()] less, fn (hl, e) => members (allInE E.closed_terms_have_values hl, fn (hv, e') =>
              let val hs = hl :: closed_all [hv, hr, hm]
              in exInI l (is (plus vu (succ vl)) m) hv (L.chain hs [L.symmetric hs (L.rewritten hs [e'] (plus vu (succ (element hl)))), e]) end))
            val th = impEs (allInE ih hr) [smaller_, less_is_below (closed_all [hm, hn_]) (hr, m, vn) less small]
            val agrees = close_def_with [u] (agrees_below m (va, vb)) (allInI u numerals (impI (concl less) th))
          in impI (concl small) (impEs (allInE h hm) [small, agrees]) end)
        val hu = number u
      in allInI n numerals (allIs [a, b] (impI (concl h) (close_def_with [u, l] (agrees_up_to vn (va, vb)) (allInI u numerals (allInE all_ hu))))) end
    val true_numbers_have_names =      (* for each numeral n, some numerals a and b agree up to n: finite_sets_have_names with numerals *)
      let
        val hm = number u
        val small = assume (below vu vn)
        val at_most_ = let val r = fresh () in close_def_with [r] (MKTDSArithmeticDivisibility.at_most vu vn) (members (small, fn (hr, e) => exInI r (is (plus vu (Var r)) vn) hr e)) end
        fun some_b a = ex_in b numerals (agrees_up_to vn (a, vb))
      in allInI n numerals (members (allInE (allE D.true_numbers MKTDSNamedSets.finite_sets_have_names) hn_, fn (ha0, th) => members (th, fn (hb0, names) =>
           members (allInE E.closed_terms_have_values ha0, fn (ha, ea) => members (allInE E.closed_terms_have_values hb0, fn (hb, eb) =>
             let
               val (a0, b0, a', b') = (element ha0, element hb0, element ha, element hb)
               val hs = [ha0, hb0] @ closed_all [hm, ha, hb]
               (* the set of a0 and b0 is that of their values *)
               fun way ((a, b), (a', b')) (ea, eb) = impI (in_set vu (a, b)) (members (open_def_with [fresh ()] (assume (in_set vu (a, b))), fn (hq, e) =>
                 let val hs = hq :: hs val q = element hq
                 in MKTDSArithmeticDivisibility.divides_intro hs (N.member_modulus vu b', a') q
                      (L.chain hs [L.symmetric hs (L.rewritten hs [eb] (times (N.member_modulus vu b) q)), e, ea]) end))
               val same = iffI (way ((a0, b0), (a', b')) (ea, eb)) (way ((a', b'), (a0, b0)) (L.symmetric hs ea, L.symmetric hs eb))
               val th = by [same, impE (allInE (open_def_with [fresh ()] names) hm) at_most_] (right vu (a', b'))
             in exInI a (some_b va) ha (exInI b (agrees_up_to vn (a', vb)) hb
                  (close_def_with [u, l] (agrees_up_to vn (a', b')) (allInI u numerals (impI (concl small) th)))) end))))) end

    (* What the formula says of a set: for each m up to c, a rule gives m from smaller members exactly if m is a member. This means that the set agrees with the
       true numbers up to c. correct: that statement about the numerals c, a and b in the environment env *)
    fun correct_means env (hc, ha, hb) correct = case correct of
        Node (_, [x], [_, Node (_, _, [small, both])]) =>
          let
            val (c, a, b) = (element hc, element ha, element hb)
            val hm = number x
            val hs = closed_all [hm, ha, hb]
            val m = Var x
            (* "m is a member" as it stands in the two halves of the statement, with different bound names *)
            val members_ = case both of Node (_, _, [Node (_, _, [_, p]), Node (_, _, [Node (_, _, [q]), _])]) => [p, q] | _ => raise MKTDS "correct_means"
            val as_formulas = List.map (fn q => iffI (impI (in_set m (a, b)) (member_in hs (m, a, b) q (assume (in_set m (a, b))))) (impI q (member_out hs (m, a, b) (assume q)))) members_
            fun step agrees = step_means env (hc, ha, hb) (hm, agrees)
            val (h, h_small) = (assume correct, assume (below m c))                       (* small is the same with another bound name *)
            val agrees = assume (agrees_below m (a, b))
            val spread = allInI x numerals (impIs [concl h_small, concl agrees] (by (impE (allInE h hm) (convert small h_small) :: step agrees :: as_formulas) (right m (a, b))))
            val out = impE (at_with [] [a, b] (allInE agreement_spreads hc)) (allInI (V "m") numerals (allInE spread (number (V "m"))))
            val up_to_c = assume (agrees_up_to c (a, b))
            val agrees = impEs (at_with [] [a, b] (allInE (allInE agreement_below hc) hm)) [up_to_c, h_small]
            val back = allInI x numerals (impI small (impE (impI (below m c) (by (in_agreement up_to_c (hm, h_small) :: step agrees :: as_formulas) both)) (convert (below m c) (assume small))))
          in iffI (impI correct out) (impI (concl up_to_c) back) end
      | _ => raise MKTDS "correct_means"

    (* a part of the pair (r, r') = t for numerals r and r': |- r + w = t, for the first and the second part *)
    fun first_part hs (hr, hr', e) = let val th = L.law_at O.first_below hs [element hr, element hr'] []
      in (case concl th of Node (_, _, [_, Node (_, _, [Node (_, _, [_, w]), _])]) => w | _ => raise MKTDS "first_part", L.chain hs [th, e]) end
    fun second_part hs (hr, hr', e) use = members (allInE (L.law_at O.second_below hs [element hr] []) hr', fn (hl, th) =>
      use (hl :: hs, succ (element hl), L.chain (hl :: hs) [th, e]))
    fun at_most hs (hr, n) (w, e) = G.below_by hs (hr, n) (L.closed hs w, e)
    (* ---- numbers of triples ---- *)
    fun triple (a, b, c) = code_pair a (code_pair b c)
    val triples_have_numbers =         (* some numeral m is (a, (b, c)), and a, b and c are at most m *)
      let
        val hs0 as [ha, hb, hc] = List.map number [a, b, c]
        fun says m = conjs [is m (pa_pair va (pa_pair vb vc)), below va m, below vb m, below vc m]
      in allInI a numerals (allInI b numerals (allInI c numerals (members (allInE E.closed_terms_have_values (L.closed (closed_all hs0) (code_pair vb vc)), fn (ht, et) =>
           members (allInE E.closed_terms_have_values (L.closed (closed_all [ha, ht]) (code_pair va (element ht))), fn (hy, ey) =>
             let
               val y = element hy
               val hs = closed_all (ht :: hy :: hs0)
               val e = opened_pairs (is y (pa_pair va (pa_pair vb vc))) (L.symmetric hs (L.chain hs [L.rewritten hs [et] (triple (va, vb, vc)), ey]))
               val a_small = at_most hs (ha, y) (first_part hs (ha, ht, ey))
               (* t = (b, c) is at most m, and so are its parts: r + w1 = t and t + w = m *)
               val th = second_part hs (ha, ht, ey) (fn (hs, w, e2) =>
                 let fun inner hs hr (w1, e1) =
                       let val r = element hr val whole = plus (plus r w1) w
                       in at_most hs (hr, y) (plus w1 w, L.chain hs [L.calculate hs (plus r (plus w1 w)) whole, L.rewritten hs [e1] whole, e2]) end
                 in andI2 (inner hs hb (first_part hs (hb, hc, et))) (second_part hs (hb, hc, et) (fn (hs, w1, e1) => inner hs hc (w1, e1))) end)
             in exInI m (says vm) hy (andIs [e, a_small, andE1 th, andE2 th]) end))))) end
    (* |- a = a', |- b = b' and |- c = c' for numerals, from two triples with one number m *)
    fun same_triple hs ((ha, hb, hc), e) ((ha', hb', hc'), e') =
      let
        val hs = closed_all [ha, hb, hc, ha', hb', hc'] @ hs
        val (a, b, c, a', b', c') = (element ha, element hb, element hc, element ha', element hb', element hc')
        fun plain (a, b, c) e = opened_pairs (is (left_of e) (triple (a, b, c))) e
        and left_of e = case concl e of Node (_, _, [_, Node (_, _, [m, _])]) => m | _ => raise MKTDS "same_triple"
        val (e1, e2) = same_parts hs (a, code_pair b c, a', code_pair b' c') (L.chain hs [L.symmetric hs (plain (a, b, c) e), plain (a', b', c') e'])
        val (e2, e3) = same_parts hs (b, c, b', c') e2
      in (M.same_numeral (ha, ha') e1, M.same_numeral (hb, hb') e2, M.same_numeral (hc, hc') e3) end

    (* |- c in true_numbers <-> the fact of the judgement about the trees ts, for |- c in numerals and |- isNumberOf(c, the judgement) *)
    fun fact_of (kind_, us) = conjs (#4 (kind kind_) us)
    fun judgement_is_true (judgement, ts) (hc_, no) =
      let
        val c = element hc_
        val fact = fact_of judgement
        val judged = says judgement
        val out = impI (true_number c) (D.out_numbers (assume (true_number c)) (fn (hj, no') =>
          let val same = impEs (at_with [] [c, c, element hj, judged] D.equal_trees) [no', no, L.reflexive [number_closed hc_] c]
          in List.last (true_facts (List.map A.member_set ts) (move (fn w => mem w truths) same hj)) end))
        val back = impI fact (D.into_numbers hc_ (state judgement (ts @ [assume fact])) no)
      in iffI out back end
  end
end;

(* What the theorem needs for a kind of judgement: the numerals that the variables of the formula get, a statement (fact) about them, and that a
   number c of the judgement is the number of a true one exactly if the fact holds. What it means that c is a number of the judgement is left to
   the instance: a theorem no. *)
signature MKTDS_JUDGEMENT_NUMBERS =
sig
  val numbers : (MKTDSLanguage.expr * MKTDSPedestal.thm) list                 (* the names, and |- a variable is a numeral *)
  val fact : MKTDSLanguage.expr
  type parts
  val with_parts : (parts -> MKTDSPedestal.thm) -> MKTDSPedestal.thm
  (* use gets |- c in numerals and no for some c *)
  val with_judgement : parts -> (MKTDSPedestal.thm * MKTDSPedestal.thm -> MKTDSPedestal.thm) -> MKTDSPedestal.thm
  (* from |- the named_form for the numeral c, and |- c in numerals: no; hs: |- the terms are closed *)
  val named_out : parts -> MKTDSPedestal.thm list -> MKTDSPedestal.thm * MKTDSPedestal.thm -> MKTDSPedestal.thm
  (* and back: the formula, |- c in numerals and no *)
  val named_in : parts -> MKTDSPedestal.thm list -> MKTDSLanguage.expr * MKTDSPedestal.thm * MKTDSPedestal.thm -> MKTDSPedestal.thm
  (* |- c in true_numbers <-> fact, from |- c in numerals and no *)
  val judgement_is_true : MKTDSPedestal.thm * MKTDSPedestal.thm -> MKTDSPedestal.thm
end;
signature MKTDS_JUDGEMENT_FORMULA =
sig
  val certificate_form : MKTDSLanguage.expr -> MKTDSArithmeticFormulas.form
  val folded : (MKTDSLanguage.expr -> MKTDSLanguage.expr) -> MKTDSLanguage.expr -> MKTDSPedestal.thm -> MKTDSPedestal.thm
  val parts_of : (MKTDSLanguage.expr * MKTDSArithmeticFormulas.form) list
  val r_code : MKTDSPedestal.thm
  val s_code : MKTDSPedestal.thm
  val q_code : MKTDSPedestal.thm
  val absent : MKTDSLanguage.expr -> MKTDSLanguage.expr * MKTDSArithmeticFormulas.form -> MKTDSPedestal.thm
  val least_certificate : MKTDSLanguage.expr
  val predicate : MKTDSLanguage.expr
  val least_is_set : MKTDSPedestal.thm list -> MKTDSLanguage.expr -> MKTDSPedestal.thm
  val names : {named : string, certificate : string, predicate : string}
end;

functor MKTDSJudgementPredicate (structure P0 : MKTDS_JUDGEMENT_FORMULA structure K : MKTDS_JUDGEMENT_NUMBERS) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    structure P = struct open MKTDSCertificates P0 end
    open MKTDSCertificateLaws
    open MKTDSPredicateWords
  in
    (* ---- environments: numerals for the inputs, and then j for y_ or u_ ----
       [WHY] not k and l: the statements about bounds bind them *)
    val hj = number j
    val (names_, hks) = (List.map #1 K.numbers, List.map #2 K.numbers)
    val env0 : F.environment =
      {s = zero, places = List.map (fn x => E.given [] (allE x (allI (V "y") W.empty_environment))) F.all_names, values = [], sets = [is_set [] zero], codes = [], absent = []}
    val env1 = List.foldl (fn (p, env) => F.extended env p) env0 K.numbers
    fun env_with y hj = F.extended env1 (y, hj)
    val s1 = #s env1
    (* a code in which x is not free keeps its closing in the longer environment *)
    fun longer_closing c absent (h, hx, hn) =
      let val sets = is_set [] c :: List.map A.member_set [hx, hn]
      in W.closes_more sets (h, hx, hn, E.given sets (MKTDSSelectorProofs.substitution_theorem_with ([absent], []) sets (element hx) (element hn) c)) end
    val step_closing1 = List.foldl (fn ((x, hk), h) => longer_closing P.code_step (P.step_absent x) (h, F.name_of x, hk))
                          (W.closes_nothing (is_set [] P.code_step)) K.numbers
    fun step_closing y hj = longer_closing P.code_step (P.step_absent y) (step_closing1, F.name_of y, hj)
    (* |- closes e c s for the code c of the formula in the environment for y and j *)
    fun closing y hj (c, form) =
      let val env = env_with y hj
          val h = W.closing_of (#places env) (#sets env) (step_closing y hj :: List.map #1 (#values env)) (F.code form)
          val (_, s, e) = W.ends h
      in P.folded (fn c => W.closes e c s) c h end

    (* ---- what the two formulas say ---- *)
    val env = env_with P.y_ hj
    val is_certificate_truth = F.truth_of env (P.certificate_form P.y_)
    val answer_truth = F.truth_of env P.answer_form
    val [certificate_says, answer_says] = List.map (fn th => #2 (F.sides (andE2 th))) [is_certificate_truth, answer_truth]      (* with j free *)
    val fact = K.fact

    (* If j is a certificate, the answer is yes exactly if the judgement is true. *)
    val h_certificate = assume certificate_says
    val answer_is_right = K.with_parts (fn known =>
      members (h_certificate, fn (hc_, th) => members (andE2 th, fn (ha', th') => members (andE2 th', fn (hb', th'') =>
        let
          val (c, a', b') = (element hc_, element ha', element hb')
          val belows = List.map andE1 [th, th', th'']
          val [e_j, named, correct] = parts 3 (andE2 th'')
          val hs = closed_all (hj :: hc_ :: ha' :: hb' :: hks)
          (* c is a number of the judgement *)
          val no = K.named_out known hs (named, hc_)
          val truth_ = K.judgement_is_true (hc_, no)
          (* the members of the set are the true numbers up to c *)
          val agrees = impE (iffE1 (correct_means env (hc_, ha', hb') (concl correct))) correct
          val right_c = in_agreement agrees (hc_, exInI l (is (plus c vl) c) E.zero_numeral (L.law_at L.plus_zero hs [c] []))
          (* the answer opens j as a triple again, which is the same one *)
          val out = impI answer_says (members (assume answer_says, fn (hc2, th) => members (andE2 th, fn (ha2, th) => members (andE2 th, fn (hb2, th) =>
            let
              val (e2, m2) = (andE1 (andE2 th), andE2 (andE2 th))
              val (ea, eb, ec) = same_triple hs ((ha2, hb2, hc2), e2) ((ha', hb', hc_), e_j)
              val th = member_out (closed_all [hc2, ha2, hb2] @ hs) (element hc2, element ha2, element hb2) m2
              val th = move (fn w => in_set c (a', w)) eb (move (fn w => in_set c (w, element hb2)) ea (move (fn w => in_set w (element ha2, element hb2)) ec th))
            in by [th, right_c, truth_] fact end))))
          val back = impI fact
            (let
               val g1 = some_body answer_says hc_
               val g2 = some_body g1 ha'
               val g3 = some_body g2 hb'
               val goal = case g3 of Node (_, _, [_, q]) => q | _ => raise MKTDS "back"
               val inside = member_in hs (c, a', b') goal (by [assume fact, right_c, truth_] (in_set c (a', b')))
             in some answer_says hc_ (andI2 (hd belows) (some g1 ha' (andI2 (List.nth (belows, 1)) (some g2 hb' (andI2 (List.last belows) (andI2 e_j inside)))))) end)
        in iffI out back end))))

    (* ---- some j is a certificate ---- *)
    val certificate_exists = K.with_parts (fn known => K.with_judgement known (fn (hc_, no) =>
      members (allInE true_numbers_have_names hc_, fn (ha', th) => members (th, fn (hb', agrees) =>
        members (allInE (allInE (allInE triples_have_numbers ha') hb') hc_, fn (hy, th) =>
          let
            val [e_y, a_small, b_small, c_small] = parts 4 th
            val says_y = put [] (element hy) j certificate_says
            val g1 = some_body says_y hc_
            val g2 = some_body g1 ha'
            val (named, correct) = (case some_body g2 hb' of Node (_, _, [_, Node (_, _, [q, r])]) => (q, r) | _ => raise MKTDS "certificate_exists")
            val named_ = K.named_in known (closed_all (hc_ :: ha' :: hb' :: hy :: hks)) (named, hc_, no)
            val correct_ = impE (iffE2 (correct_means (env_with P.y_ hy) (hc_, ha', hb') correct)) agrees
          in exInI j certificate_says hy (some says_y hc_ (andI2 c_small (some g1 ha' (andI2 a_small (some g2 hb' (andI2 b_small (andIs [e_y, named_, correct_]))))))) end)))))

    (* ---- the instances of the formula ---- *)
    val [r_part, s_part, q_part] = P.parts_of
    val [vr', vs', vq'] = List.map (fn _ => Var (fresh ())) [1, 2, 3]       (* the codes with i put for x_ *)
    val place1 = F.place env1
    (* |- c' in codes and |- closes c' c s1 *)
    val [r_facts, s_facts, q_facts] = List.map (fn (c', (c, _)) => (assume (mem c' MKTDSMetalemmaVerifier.codes), assume (W.closes c' c s1)))
                                        [(vr', r_part), (vs', s_part), (vq', q_part)]
    val sets1 = List.map (A.member_set o #1) [r_facts, s_facts, q_facts] @ #sets env1
    val able =       (* canSearch *)
      let
        fun absent x (c' : thm * thm, part) =
          let val (e, c) = (element (#1 c'), #1 part)
          in impEs (at_with (is_set [] c :: sets1) [c, e] (allInE (at_with [is_set [] P.y_, is_set [] x] [P.y_, x] W.closing_keeps_absence) (place1 P.y_))) [P.absent x part, #2 c'] end
        fun beside z y (part as ((h, _), _)) = close_def_with [] (sy "isAuxiliary" [z, y, element h]) (andIs [F.name_of y, F.name_of z, F.apart y z, h, absent z part])
        val (r_, s_, q_) = ((r_facts, r_part), (s_facts, s_part), (q_facts, q_part))
      in close_def_with [] (sy "canSearch" [P.y_, P.z_, P.u_, vr', vs', vq'])
           (andIs [beside P.z_ P.y_ r_, beside P.u_ P.y_ r_, beside P.z_ P.u_ s_, beside P.y_ P.u_ s_, beside P.z_ P.y_ q_, beside P.u_ P.y_ q_]) end
    (* for the numeral j: the code r_at of "j is a certificate for i" and q_at of the answer; both are results of substitutions *)
    val [r_closed, s_closed, q_closed] = [closing P.y_ hj r_part, closing P.u_ hj s_part, closing P.y_ hj q_part]
    val (r_code, q_code) = (#3 (W.ends r_closed), #3 (W.ends q_closed))
    fun put_for y h (e', h') =
      let val (c, _, e) = W.ends h val own = is_set [] c :: is_set sets1 s1 :: sets1
      in W.closed_by_more ([is_set [] y, A.member_set hj, is_set (A.member_set hj :: own) e] @ own) h (fn (h1, h2) =>
      let val sets = W.result_sets h2 @ own
          val same = T.one_value sets (place1 y) h1 h'
      in move (fn w => A.substitution e w y vj) same h2 end) end
    val both_put = andI2 (put_for P.y_ r_closed (vr', #2 r_facts)) (put_for P.u_ s_closed (vs', #2 s_facts))
    val answer_put = put_for P.y_ q_closed (vq', #2 q_facts)
    (* PA proves the code e if what the formula says is so, and else it refutes e *)
    fun truth_of_code h th ((c, form), says_) =
      let
        val s = #s env
        val th = P.folded (fn c => conj (sy "decided" [c, s]) (iff (holds c s) says_)) c th
        val e = #3 (W.ends h)
        val sets = #sets env
        val yes = impI says_ (T.at_value shows sets (hd (#places env)) h (impE (iffE2 (andE2 th)) (assume says_)))
        val shown = impI (shows e) (T.holds_by sets h (assume (shows e)))
        val decided_ = T.at_value T.undecided_ sets (hd (#places env)) h (andE1 th)
      in [yes, by [shown, decided_, andE2 th] (imp (neg says_) (shows (oneg e)))] end
    val r_truth = truth_of_code r_closed is_certificate_truth (r_part, certificate_says)
    val q_truth = truth_of_code q_closed answer_truth (q_part, answer_says)
    fun at_numeral hn th = allInE (allInI j numerals th) hn       (* th for the numeral n in place of j *)

    (* |- closes e predicate s1, with the code e written out *)
    val explicit_closing =
      let fun closed_ parts_ c = W.closing_of (#places env1) (#sets env1) (parts_ @ step_closing1 :: List.map #1 (#values env1)) c
          fun named (c, form) = let val h = closed_ [] (F.code form) val (_, s, e) = W.ends h in P.folded (fn c => W.closes e c s) c h end
          val h = closed_ (List.map named P.parts_of) P.least_certificate
          val (_, s, e) = W.ends h
      in up_to [#predicate P.names] (W.closes e P.predicate s) h end

    (* ---- the theorem ---- *)
    (* The least certificate n is found, and the answer at n decides the fact. The formula with the numeral codes vr', vs' and vq' for its parts: *)
    val least' = sy "code_least" [P.y_, P.z_, P.u_, vr', vs', vq']
    fun decides_fact e = conj (imp fact (shows e)) (imp (neg fact) (shows (oneg e)))
    val search_decides_fact = members (certificate_exists, fn certificate =>
      least_represented (fn n => put [] n j certificate_says) (P.y_, P.u_, vr', vs')
        (fn hk => fn use => use (put [] (element hk) j r_code, List.map (at_numeral hk) (both_put :: r_truth))) certificate (fn (hn, is_certificate, least) =>
          let
            val a' = case concl least of Node (_, _, _ :: a' :: _) => a' | _ => raise MKTDS "search_decides_fact"
            val th = impE (at_with [] [P.y_, P.z_, P.u_, vr', vs', vq'] MKTDSArithmeticSearch.least_is_decided) able
            val th = impEs (at_with [] [a', put [] (element hn) j q_code] (allInE th hn)) [least, at_numeral hn answer_put]
            val right = impE (at_numeral hn (impI certificate_says answer_is_right)) is_certificate
          in by (th :: right :: List.map (at_numeral hn) q_truth) (decides_fact least') end))
    (* the hypotheses are those of numbers and trees, and that e' is the formula with the numerals put for its variables *)
    val instance_is_decided =
      let
        val ve' = Var (V "e'")
        val se = assume (set ve')
        (* the instance is code_least of the closed parts *)
        val whole =
          let val sets = se :: sets1
              val s_open = W.closing_of (#places env1) sets (List.map #2 [r_facts, s_facts, q_facts]) P.least_certificate
              val own = up_to [#predicate P.names] (W.closes least' P.predicate s1) s_open
              val same = T.one_value (P.least_is_set sets least' :: sets) (place1 P.y_) own (assume (W.closes ve' P.predicate s1))
          in move decides_fact same search_decides_fact end
        (* the closed parts exist *)
        fun closed_part (c', (c, _), code) th =
          obtain (allInE (allInE (at_with [is_set [] P.y_] [P.y_] W.codes_are_closed) code) (place1 P.y_)) (fn (w, h) =>
            let val (Var x, body) = (c', conj (mem c' MKTDSMetalemmaVerifier.codes) (W.closes c' c s1))
            in impEs (allE (Var w) (allI x (impIs [mem c' MKTDSMetalemmaVerifier.codes, W.closes c' c s1] th))) [andE1 h, andE2 h] end)
      in closed_part (vr', r_part, P.r_code) (closed_part (vs', s_part, P.s_code) (closed_part (vq', q_part, P.q_code) whole)) end
  end
end;

(* the numeral i of the pair (u, a) for x_ *)
structure MKTDSProofNumbers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    open MKTDSPredicateWords
    open MKTDSCertificateLaws
    structure P = MKTDSCertificates
  in
    val hi = number i
    (* ---- the pair (u, a) with the number i ---- *)
    val sets_ua = List.map (assume o set) [vu, va]
    val h_name = assume (has (pair vu va) vi)
    val ht = #1 (M.numbered h_name)
    val (hu, ha) = let val th = impE (at_with sets_ua [vu, va] parts_are_trees) ht in (andE1 th, andE2 th) end
    val (judgement, trees) = (("says_proof", [vu, va]), [hu, ha])
    val judged = says judgement
    val fact = fact_of judgement
    val judgement_is_true = judgement_is_true (judgement, trees)
    (* use gets the numerals of u and a, and PA |- their pair is i *)
    fun with_parts use = O.with_number hu (fn pu => O.with_number ha (fn pa => O.with_pair (pu, pa) (fn (r, e) =>
      use (pu, pa, move (fn w => is (code_pair (element (#1 pu)) (element (#1 pa))) w) (sym (O.same_number (hi, h_name, ht) r)) e))))
    type parts = (thm * thm * thm) * (thm * thm * thm) * thm
    val numbers = [(P.x_, hi)]
    fun with_judgement _ use = O.with_number (M.tree trees judged) (fn pc => use (#1 pc, C.numeral_number pc))
    fun named_out (pu, pa, e_i) hs (named, hc_) =
      members (named, fn (hf, th) => members (andE2 th, fn (hg, th) =>
            let
              val (f, g, ku, ka) = (element hf, element hg, element (#1 pu), element (#1 pa))
              val hs = closed_all [hf, hg, #1 pu, #1 pa] @ hs
              val (e1, e2) = (andE1 (andE2 th), andE2 (andE2 th))
              val e1 = opened_pairs (is vi (code_pair f g)) e1
              val (ef, eg) = same_parts hs (f, g, ku, ka) (L.chain hs [L.symmetric hs e1, L.symmetric hs e_i])
              fun numbered h e pn = C.moved_number (number_closed h) e (C.numeral_number pn)
              val own = C.number_of [numbered hf ef pu, numbered hg eg pa] judged
            in C.moved_number (number_closed hc_) e2 own end))
    fun named_in (pu, pa, e_i) hs (named, hc_, no) =
      let
        val (hku, hka) = (#1 pu, #1 pa)
        val hs = closed_all [hku, hka] @ hs
        val own = C.number_of [C.numeral_number pu, C.numeral_number pa] judged
        val e1 = opened_pairs (is vi (pa_pair (element hku) (element hka))) (L.symmetric hs e_i)
        val e2 = impEs (at_with [] [element hc_, code_of own, judged] D.equal_numbers) [no, own]
        val u_small = at_most hs (hku, vi) (first_part hs (hku, hka, e_i))
      in some named hku (andI2 u_small (second_part hs (hku, hka, e_i) (fn (hs, w, e) =>
           some (some_body named hku) hka (andI2 (at_most hs (hka, vi) (w, e)) (andI2 e1 e2))))) end
    and code_of h = case concl h of Node (_, _, [code, _]) => code | _ => raise MKTDS "code_of"
  end
end;

structure MKTDSProofPredicate =
struct
  structure Instances = MKTDSJudgementPredicate (structure P0 = MKTDSProofFormula structure K = MKTDSProofNumbers)
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    open MKTDSPredicateWords
    open MKTDSProofNumbers
    structure P = MKTDSProofFormula
  in
    val proof_predicate = P.predicate
    val proof_predicate_of_arithmetic =
      let
        val e_ = V "e'"
        val ve' = Var e_
        val se = assume (set ve')
        val h_named = assume (mem (pair vi (pair vu va)) M.proof_names)
        val h_inst = assume (sy "isInstance" [ve', proof_predicate, vi])
        val sets_i = assume (set vi) :: sets_ua
        val number_of_pair = obtain (A.out_of h_named) (fn (_, th) => obtain th (fn (_, th) =>
          let val [sk, sy_, e, h] = parts 4 th
              val (e1, e2) = pair_parts (sk :: sy_ :: sets_i) e
              val (k', t') = case concl h of Node (_, _, [Node (_, _, [t', k']), _]) => (k', t') | _ => raise MKTDS "number_of_pair"
          in move (fn w => has (pair vu va) w) (sym e1) (move (fn w => has w k') (sym e2) h) end))
        val i_numeral = #2 (M.numbered h_name)
        val sets = se :: A.member_set hi :: sets_ua
        val closed_ = W.closes_more (is_set [] proof_predicate :: sets) (W.closes_nothing (is_set [] proof_predicate), F.name_of P.x_, hi, open_def_with [] h_inst)
        val th = impE (impI (concl closed_) (E.given sets Instances.instance_is_decided)) closed_
        val th = impE (impI (concl h_name) (E.given (A.member_set i_numeral :: [is_set sets_ua (pair vu va)]) (impE (impI (concl hi) th) i_numeral))) number_of_pair
      in close_def_with [i, u, a, e_] (sy "isProofPredicate" [proof_predicate, M.proof_names, A.pa])
           (allSetIs [i, u, a, e_] (impIs [concl h_named, concl h_inst] th)) end
    val pa = A.pa
    (* what a selector proof needs PA to know about its own proofs. So the theorems on selector proofs hold for PA without premises. *)
    val proofs_of_arithmetic = close_def_with [] (sy "isProofNotion" [proof_predicate, M.proof_names, A.numerals, pa])
          (andIs [A.arithmetic_is_theory, A.arithmetic_has_instances, proof_predicate_of_arithmetic])
    local
      val (s, f) = (V "s", V "f")
      val (vs, vf) = (Var s, Var f)
      fun for_arithmetic th =
        let val h = assume (sy "isSelectorProof" [vs, vu, vf, A.numerals, proof_predicate, M.proof_names, pa])
        in allIs [s, u, f] (impI (concl h) (impEs (at_with [] [vs, vu, vf, A.numerals, proof_predicate, M.proof_names, pa] (MKTDSArithmeticLaws.renamed th))
             [proofs_of_arithmetic, h, MKTDSArithmeticModel.arithmetic_is_consistent])) end
    in
      val arithmetic_selector_is_right = for_arithmetic (MKTDSTheoryFiles.theorem "consistent_selector_is_right")
      val no_arithmetic_selector_for_falsity = for_arithmetic (MKTDSTheoryFiles.theorem "no_selector_for_falsity")
    end
    (* the consistency scheme of PA, instance by instance: for each u with a number, PA proves "u is no proof of Bot" *)
    val consistency_instances_provable =
      impE (allSetE (impE (at_with [] [proof_predicate, M.proof_names, A.pa] (MKTDSTheoryFiles.theorem "unprovable_is_instance_provable")) proof_predicate_of_arithmetic)
        (is_set [] code_bot)) MKTDSArithmeticModel.falsity_is_not_proved
  end
end;
