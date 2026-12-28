(* program/mktds/mktds_arithmetic_sets.ML: a finite set of numerals is named by two numbers, by divisibility (Gödel's beta function).
   Load after mktds_arithmetic_laws.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md.

   The numbers a and b name the set of the numerals u for which 1 + (u + 1) * b divides a. "Divides" and "is invertible" are said
   about closed terms and what PA proves about them. *)
structure MKTDSArithmeticSets =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    val [e, i, k, m, n, p, q] = List.map V ["e", "i", "k", "m", "n", "p", "q"]
    val [ve, vi, vk, vm, vn, vp, vq] = List.map Var [e, i, k, m, n, p, q]
    val (succ, plus, times, equal, shows, closed_terms, numerals) = (A.succ, A.plus, A.times, A.equal, E.shows, E.closed_terms, A.numerals)
    val zero = A.pa_zero
    val one = succ zero
    fun is s t = shows (equal s t)
    fun closed_ x = assume (mem (Var x) closed_terms)
    fun number x = assume (mem (Var x) numerals)
    val number_closed = E.closed_numeral
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))      (* from "some x in t. p": the two facts about x *)
    fun contradiction hs no e = A.in_pa (List.map A.member_set hs) code_bot (App (Known no, Known e))    (* PA |- not p, PA |- p *)
    val inconsistent = shows code_bot
  in
    (* ---- calculation with numbers ---- *)
    val plus_cancels =       (* a + b = a + c gives b = c *)
      let
        val hs = [closed_ b, closed_ c]
        fun claim u = imp (is (plus u vb) (plus u vc)) (is vb vc)
        fun drop u = assume (is (plus u vb) (plus u vc))
        val use_zero = impI (concl (drop zero)) (L.chain hs [L.symmetric hs (L.law_at L.zero_plus hs [vb] []), drop zero, L.law_at L.zero_plus hs [vc] []])
        fun use_succ (hm, ih) =
          let
            val cm = number_closed hm
            val (m, hs) = (A.element hm, cm :: hs)
            val e = L.chain hs [L.symmetric hs (L.law_at L.succ_plus hs [m, vb] []), drop (succ m), L.law_at L.succ_plus hs [m, vc] []]
            val (s, t) = (plus m vb, plus m vc)
            val e' = A.in_pa (List.map A.member_set hs) (equal s t)
                       (App (Known (A.arithmetic ("successor_axioms", 1) (E.term_of (L.closed hs s)) (E.term_of (L.closed hs t))), Known e))
          in impI (concl (drop (succ m))) (impE ih e') end
        val all_ = E.numeral_induction (n, claim) use_zero use_succ
        val ha = closed_ a
        val th = members (allInE E.closed_terms_have_values ha, fn (hk, e1) =>
          let val hs = ha :: number_closed hk :: hs
          in impE (allInE all_ hk) (L.chain hs [L.symmetric hs (L.rewritten hs [e1] (plus va vb)), drop va, L.rewritten hs [e1] (plus va vc)]) end)
      in L.law [a, b, c] [concl (drop va)] th end
    (* S(a) = 0 is refuted *)
    val succ_not_zero = L.law [a] [is (succ va) zero]
      (contradiction [closed_ a] (A.arithmetic ("successor_axioms", 0) (E.term_of (closed_ a)) A.zero_term) (assume (is (succ va) zero)))
    fun numeral_cases x p use_zero use_succ = E.numeral_induction (x, p) use_zero (fn (h, _) => use_succ h)
    fun sum_is k r n = ex_in r numerals (is (plus k (Var r)) n)
    (* k <= n or n < k *)
    val numerals_compare =
      let
        fun q u v = disj (sum_is u y v) (sum_is v z (Var (V "w")))
        fun less u v = ex_in z numerals (is (plus u (succ vz)) v)
        fun q u v = disj (sum_is u y v) (less v u)              (* u + y = v, or v + S(z) = u *)
        val hk = number k
        fun into_sum u v h th = orI1 (less v u) (exInI y (is (plus u vy) v) h th)
        fun into_less u v h th = orI2 (sum_is u y v) (exInI z (is (plus v (succ vz)) u) h th)
        val use_zero = numeral_cases k (fn u => q u zero) (into_sum zero zero E.zero_numeral (L.law_at L.plus_zero [] [zero] []))
          (fn h => into_less (succ (A.element h)) zero h (L.law_at L.zero_plus [number_closed h] [succ (A.element h)] []))
        fun use_succ (hm, ih) =
          let
            val m = A.element hm
            val hs = [number_closed hm, number_closed hk]
            val here = allInE ih hk
            val left = members (assume (sum_is vk y m), fn (hr, e1) =>
              let val hs = number_closed hr :: hs val r = A.element hr
              in into_sum vk (succ m) (E.succ_numeral hr) (L.chain hs [L.law_at L.plus_succ hs [vk, r] [], L.rewritten hs [e1] (succ (plus vk r))]) end)
            val right = members (assume (less m vk), fn (hr, e1) =>
              let
                fun goal r = imp (is (plus m (succ r)) vk) (q vk (succ m))
                fun given r = assume (is (plus m (succ r)) vk)
                val th = numeral_cases p goal
                  (impI (concl (given zero)) (into_sum vk (succ m) E.zero_numeral (L.chain hs [L.law_at L.plus_zero hs [vk] [], L.symmetric hs (given zero),
                     L.calculate hs (plus m one) (succ m)])))
                  (fn h => let val r = A.element h val hs = number_closed h :: hs
                           in impI (concl (given (succ r))) (into_less vk (succ m) h
                             (L.chain hs [L.calculate hs (plus (succ m) (succ r)) (plus m (succ (succ r))), given (succ r)])) end)
              in impE (allInE th hr) e1 end)
          in allInI k numerals (orE2 here left right) end
      in E.numeral_induction (n, fn v => all_in k numerals (q vk v)) use_zero use_succ end

    (* ---- divisibility ---- *)
    val () = define_form ("divides", ["m", "a"], ex_in q closed_terms (is (times vm vq) va))
    val () = define_form ("isInvertible", ["a", "m"],
      ex_in x closed_terms (ex_in y closed_terms (ex_in z closed_terms (is (plus (times va vx) (times vm vy)) (plus (times vm vz) one)))))
    fun divides m a = sy "divides" [m, a]
    fun invertible a m = sy "isInvertible" [a, m]
    fun divides_intro hs (m, a) t e = close_def_with [q] (divides m a) (exInI q (is (times m vq) a) (L.closed hs t) e)
    fun invertible_intro hs (a, m) (r, s, t) e =
      let
        fun p3 (r, s) t = is (plus (times a r) (times m s)) (plus (times m t) one)
        fun p2 r s = ex_in z closed_terms (p3 (r, s) vz)
        fun p1 r = ex_in y closed_terms (p2 r vy)
      in close_def_with [x, y, z] (invertible a m) (exInI x (p1 vx) (L.closed hs r) (exInI y (p2 r vy) (L.closed hs s) (exInI z (p3 (r, s) vz) (L.closed hs t) e))) end
    fun with_inverse th k = members (open_def th, fn (h1, th) => members (th, fn (h2, th) => members (th, fn (h3, e) => k (h1, h2, h3, e))))
    val els = List.map A.element

    val product_is_invertible =        (* a and b invertible modulo m: a * b is *)
      let
        val hs = [closed_ m, closed_ a, closed_ b]
        val (p, q) = (invertible va vm, invertible vb vm)
        val th = with_inverse (assume p) (fn (h1, h2, h3, e1) => with_inverse (assume q) (fn (h4, h5, h6, e2) =>
          let
            val hs = h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: hs
            val [r, s, t, r', s', t'] = els [h1, h2, h3, h4, h5, h6]
            val (left, left') = (plus (times va r) (times vm s), plus (times vb r') (times vm s'))
            val (ar, br) = (times va r, times vb r')
            val y' = plus (plus (times s br) (times ar s')) (times s (times vm s'))
            val z' = plus (plus (times t (times vm t')) t) t'
          in invertible_intro hs (times va vb, vm) (times r r', y', z')
               (L.chain hs [L.calculate hs (plus (times (times va vb) (times r r')) (times vm y')) (times left left'),
                  L.rewritten hs [e1, e2] (times left left'),
                  L.calculate hs (times (plus (times vm t) one) (plus (times vm t') one)) (plus (times vm z') one)]) end))
      in L.law [a, b, m] [p, q] th end
    (* the numbers for the members: S(u * b), where u is not 0 *)
    fun modulus u b = succ (times u b)
    (* u * e = v * e + b makes the moduli of u and v invertible modulo each other *)
    val moduli_are_invertible =
      let
        val hs = [closed_ u, closed_ v, closed_ e, closed_ b]
        val h = assume (is (times vu ve) (plus (times vv ve) vb))
        val (mu, mv) = (modulus vu vb, modulus vv vb)
        val (ue, ve') = (times vu ve, plus (times vv ve) vb)
        (* mv * x + 1 = mu * w, so mv * x is -1 *)
        val x_ = times vu ue
        val w_ = succ (times vv ue)
        val rest = succ (times (times vv vb) (times vu (times ve vu)))
        val minus = L.chain hs [L.calculate hs (plus (times mv x_) one) (plus rest (times vu ue)),
                      L.rewritten hs [h] (plus rest (times vu ue)), L.calculate hs (plus rest (times vu ve')) (times mu w_)]
        val square = plus (times mv x_) one
        val second = invertible_intro hs (mv, mu) (times x_ (times mv x_), plus w_ w_, times w_ (times mu w_))
          let
            val (n1, n2) = (times mv x_, times mu w_)
            (* with n1 + 1 = n2: n1 * n1 + 2 * n2 = n2 * n2 + 1 *)
            val hs' = L.closed hs n1 :: L.closed hs mu :: L.closed hs w_ :: L.closed hs mv :: L.closed hs x_ :: hs
            fun f t = plus (times n1 n1) (plus t t)
          in L.chain hs [L.calculate (tl hs') (plus (times mv (times x_ n1)) (times mu (plus w_ w_))) (f n2),
               L.symmetric hs (L.rewritten hs [minus] (f square)), L.calculate [hd hs'] (f square) (plus (times square square) one),
               L.rewritten hs [minus] (plus (times square square) one), L.calculate (tl hs') (plus (times n2 n2) one) (plus (times mu (times w_ n2)) one)] end
        val (r, s, t) = (times vv (times vv ve), succ one, plus (times vv (times vv ve)) mv)
        val factor = times vb (times vv (times vv ve))
        val more = plus (times vv (times vv ve)) (plus s (plus (times vv vb) (times vv vb)))
        fun g u = plus (times (times vb (times vv vv)) u) more
        val first = invertible_intro hs (mu, mv) (r, s, t)
          (L.chain hs [L.calculate hs (plus (times mu r) (times mv s)) (g ue), L.rewritten hs [h] (g ue), L.calculate hs (g ve') (plus (times mv t) one)])
      in L.law [u, v, e, b] [concl h] (andI2 first second) end
    (* m = S(S(k)) does not divide a number that is invertible modulo m *)
    val divisor_is_not_invertible =
      let
        val hs = [closed_ k, closed_ a, closed_ m]
        val m' = succ (succ vk)
        val large_ = assume (is vm m')
        val (p, q) = (divides vm va, invertible va vm)
        val th = members (open_def (assume p), fn (h0, e0) => with_inverse (assume q) (fn (h1, h2, h3, e1) =>
          let
            val hs = h0 :: h1 :: h2 :: h3 :: hs
            val [d, r, s, t] = els [h0, h1, h2, h3]
            val w = plus (times d r) s
            (* m * w = m * t + 1; w and t have numerals as values *)
            val opened = plus (times (times vm d) r) (times vm s)
            val e2 = L.chain hs [L.symmetric hs (L.rewritten hs [large_] (times vm w)), L.calculate hs (times vm w) opened,
                       L.rewritten hs [e0] opened, e1, L.rewritten hs [large_] (plus (times vm t) one)]
          in members (allInE E.closed_terms_have_values (L.closed hs w), fn (hi, ei) => members (allInE E.closed_terms_have_values h3, fn (hj, ej) =>
               let
                 val hs = number_closed hi :: number_closed hj :: hs
                 val (i, j) = (A.element hi, A.element hj)
                 val e3 = L.chain hs [L.symmetric hs (L.law_at L.times_equal hs [m', m', w, i] [L.reflexive hs m', ei]), e2, L.rewritten hs [ej] (plus (times m' t) one)]
                 fun no hs r e = L.law_at succ_not_zero hs [r] [e]
                 fun cancel hs (r, s, t) e = L.law_at plus_cancels hs [r, s, t] [e]
                 val either = allInE (allInE numerals_compare hj) hi       (* i <= j or j < i *)
                 val (small, large) = case concl either of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "divisor"
                 val c1 = members (assume small, fn (hr, er) =>             (* i + r = j *)
                   let val hs = number_closed hr :: hs val r = A.element hr
                       val mr = times m' r
                   in no hs mr (L.symmetric hs (cancel hs (times m' i, zero, succ mr) (L.chain hs [L.law_at L.plus_zero hs [times m' i] [], e3,
                        L.symmetric hs (L.rewritten hs [er] (plus (times m' (plus i r)) one)), L.calculate hs (plus (times m' (plus i r)) one) (plus (times m' i) (succ mr))]))) end)
                 val c2 = members (assume large, fn (hr, er) =>             (* j + S(r) = i *)
                   let val hs = number_closed hr :: hs val r = A.element hr
                       val x' = plus vk (times m' r)
                       val e4 = cancel hs (plus (times m' j) one, succ x', zero) (L.chain hs [L.calculate hs (plus (plus (times m' j) one) (succ x')) (times m' (plus j (succ r))),
                                  L.rewritten hs [er] (times m' (plus j (succ r))), e3, L.symmetric hs (L.law_at L.plus_zero hs [plus (times m' j) one] [])])
                   in no hs x' e4 end)
               in orE2 either c1 c2 end)) end))
      in L.law [m, k, a] [concl large_, p, q] th end

    (* ---- finite sets ---- *)
    val hc = assume (consistent A.pa)
    fun absurd goal th = raa goal (notE (open_def hc) th)       (* PA |- falsity gives everything, since PA is consistent *)
    fun member_modulus u b = modulus (succ u) b
    (* all n in numerals. some S(b) is a multiple of 1, ..., n *)
    fun multiple d b = ex_in e closed_terms (is (times (succ d) ve) (succ b))
    fun multiples n b = all_in d numerals (all_in r numerals (imp (is (plus (succ vd) vr) n) (multiple vd b)))
    val common_multiples =
      let
        fun claim n = ex_in b closed_terms (multiples n vb)
        val (h1, h2) = (number d, number r)
        val hs = [number_closed h1, number_closed h2]
        fun prove n t hs th = exInI b (multiples n vb) (L.closed hs t) (allInI d numerals (allInI r numerals (impI (is (plus (succ vd) vr) n) th)))
        val use_zero = prove zero zero hs (absurd (multiple vd zero) (L.law_at succ_not_zero hs [plus vd vr]
          [L.chain hs [L.calculate hs (succ (plus vd vr)) (plus (succ vd) vr), assume (is (plus (succ vd) vr) zero)]]))
        fun use_succ (hm, ih) = members (ih, fn (hb, all_) =>
          let
            val m = A.element hm
            val s = A.element hb
            val hs = hb :: number_closed hm :: hs
            val b1 = plus (times s m) (plus s m)                       (* S(b1) = S(s) * S(m) *)
            val whole = L.calculate hs (times (succ s) (succ m)) (succ b1)
            fun goal r = imp (is (plus (succ vd) r) (succ m)) (multiple vd b1)
            fun given r = assume (is (plus (succ vd) r) (succ m))
            fun found hs t th = exInI e (is (times (succ vd) ve) (succ b1)) (L.closed hs t) th
            val last = impI (concl (given zero)) (found hs (succ s) (L.chain hs
                        [L.rewritten hs [L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [succ vd] []), given zero]] (times (succ vd) (succ s)),
                         L.calculate hs (times (succ m) (succ s)) (succ b1)]))
            fun earlier hr =
              let
                val r = A.element hr
                val hs = number_closed hr :: hs
                val before_ = L.law_at plus_cancels hs [one, plus (succ vd) r, m] [L.chain hs [L.calculate hs (plus one (plus (succ vd) r)) (plus (succ vd) (succ r)), given (succ r),
                                L.law_at L.succ_is_plus hs [m] []]]
              in impI (concl (given (succ r))) (members (impE (allInE (allInE all_ h1) hr) before_, fn (h, e1) =>
                   let val hs = h :: hs val t = A.element h
                   in found hs (times t (succ m)) (L.chain hs [L.calculate hs (times (succ vd) (times t (succ m))) (times (times (succ vd) t) (succ m)),
                        L.law_at L.times_equal hs [times (succ vd) t, succ s, succ m, succ m] [e1, L.reflexive hs (succ m)], whole]) end)) end
          in prove (succ m) b1 hs (impE (allInE (numeral_cases k goal last earlier) h2) (given vr)) end)
      in E.numeral_induction (n, claim) use_zero use_succ end

    (* u, v <= n, u and v different: the modulus of u is invertible modulo that of v *)
    val member_moduli_are_invertible =
      let
        val (hu, hv, hb) = (number u, number v, closed_ b)
        val facts = [assume (multiples vn vb), assume (sum_is vu y vn), assume (sum_is vv y vn), assume (neg (eq vu vv))]
        val [all_, u_small, v_small, apart] = facts
        val goal = invertible (member_modulus vu (succ vb)) (member_modulus vv (succ vb))
        val hs = [number_closed hu, number_closed hv, hb, number_closed (number n)]
        (* small + p = large, large <= n; the two theorems of moduli_are_invertible for large and small *)
        fun ordered (hs_, h_small, h_large, bound) use p e =
          let
            val (s, l) = (A.element h_small, A.element h_large)
            fun claim r = imp (is (plus s r) l) goal
            fun given r = assume (is (plus s r) l)
            val same =       (* s = l *)
              let val e = L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [s] []), given zero]
                  val no = fn _ => contradiction hs (assume (E.refutes s l)) e
                  val equal_ = fn th => raa goal (notE apart (if s = vu then th else sym th))
              in impI (concl (given zero)) (orE2 (allInE (allInE E.different_numerals_refuted h_small) h_large) (equal_ (assume (eq s l))) (absurd goal (no ()))) end
            fun next hr = impI (concl (given (succ (A.element hr)))) (members (bound, fn (hy, e2) =>
              let
                val (r, y) = (A.element hr, A.element hy)
                val hs = number_closed hr :: number_closed hy :: hs
                val sum = plus s y
              in members (allInE E.closed_terms_have_values (L.closed hs sum), fn (hw, e3) =>
                   let
                     val w = A.element hw
                     val hs = number_closed hw :: hs
                     (* S(r) + w = n *)
                     val e4 = L.chain hs [L.symmetric hs (L.law_at L.plus_equal hs [succ r, succ r, sum, w] [L.reflexive hs (succ r), e3]),
                                L.calculate hs (plus (succ r) sum) (plus (plus s (succ r)) y),
                                L.law_at L.plus_equal hs [plus s (succ r), l, y, y] [given (succ r), L.reflexive hs y], e2]
                   in members (impE (allInE (allInE all_ hr) hw) e4, fn (he, e5) =>
                        let
                          val e = A.element he
                          val hs = he :: hs
                          val u1 = times (succ (plus s (succ r))) e
                          val h = L.chain hs [L.symmetric hs (L.rewritten hs [given (succ r)] u1), L.calculate hs u1 (plus (times (succ s) e) (times (succ r) e)),
                                    L.law_at L.plus_equal hs [times (succ s) e, times (succ s) e, times (succ r) e, succ vb] [L.reflexive hs (times (succ s) e), e5]]
                        in use (L.law_at moduli_are_invertible hs [succ l, succ s, e, succ vb] [h]) end) end) end))
          in impE (allInE (numeral_cases q claim same next) p) e end
        val either = allInE (allInE numerals_compare hv) hu
        val (first, second) = case concl either of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "either"
        val c1 = members (assume first, fn (h, e) => ordered (hs, hu, hv, v_small) andE2 h e)
        val c2 = members (assume second, fn (h, e) => ordered (hs, hv, hu, u_small) andE1 (E.succ_numeral h) e)
      in allInI b closed_terms (allInI n numerals (impI (concl all_) (allInI u numerals (allInI v numerals (impIs (List.map concl (tl facts)) (orE2 either c1 c2)))))) end

    (* namesSet(a, b, n, s): of the numerals u up to n, the members of s are those for which S(S(u) * b) divides a *)
    val () = define_form ("isAtMost", ["u", "n"], sum_is vu y vn)
    fun at_most u n = sy "isAtMost" [u, n]
    fun member_divides u (a, b) = divides (member_modulus u b) a
    val () = define_form ("namesSet", ["a", "b", "n", "s"],
      all_in u numerals (imp (at_most vu vn) (iff (member_divides vu (va, vb)) (mem vu vs))))
    (* each finite set of numerals has such numbers. For i = 0, 1, ... the number a is the product of the moduli of the members
       below i; the moduli of the others stay invertible modulo a *)
    val finite_sets_have_names =
      let
        val a_ = V "a"
        val (hn, hb) = (number n, closed_ b)
        val all_ = assume (multiples vn vb)
        val b1 = succ vb
        val base = [number_closed hn, hb]
        fun modulus_of u = member_modulus u b1
        fun below u i = sum_is (succ u) y i
        fun chosen u i = conj (mem u vs) (below u i)
        fun state a u i = conj (imp (chosen u i) (divides (modulus_of u) a)) (imp (neg (chosen u i)) (invertible a (modulus_of u)))
        fun good a i = all_in u numerals (imp (at_most vu vn) (state a vu i))
        fun claim i = ex_in a closed_terms (good va i)
        val hu = number u
        val u_small = assume (at_most vu vn)
        val cu = number_closed hu
        val mu = modulus_of vu
        fun prove i t hs body = exInI a (good va i) (L.closed hs t) (allInI u numerals (impI (concl u_small) body))
        val use_zero =
          let
            val hs = cu :: base
            val none = notI (below vu zero) (members (assume (below vu zero), fn (hr, e) =>
              let val hs = number_closed hr :: hs val r = A.element hr
              in absurd (bot ()) (L.law_at succ_not_zero hs [plus vu r] [L.chain hs [L.calculate hs (succ (plus vu r)) (plus (succ vu) r), e]]) end))
            val inv = invertible_intro hs (one, mu) (one, zero, zero) (L.calculate hs (plus (times one one) (times mu zero)) (plus (times mu zero) one))
          in prove zero one hs (by [none, inv] (state one vu zero)) end
        fun use_succ (hi, ih) = members (ih, fn (ha, before_) =>
          let
            val (i, a) = (A.element hi, A.element ha)
            val hs = ha :: cu :: number_closed hi :: base
            val old = impE (allInE before_ hu) u_small
            (* below S(i): below i, or i itself *)
            val split =
              let
                fun goal r = imp (is (plus (succ vu) r) (succ i)) (disj (below vu i) (eq vu i))
                fun given r = assume (is (plus (succ vu) r) (succ i))
                fun less_one hs r = L.law_at plus_cancels hs [one, plus vu r, i]
                  [L.chain hs [L.calculate hs (plus one (plus vu r)) (plus (succ vu) r), given r, L.law_at L.succ_is_plus hs [i] []]]
                val same = impI (concl (given zero))
                  (let val e = L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vu] []), less_one hs zero]
                   in orI2 (below vu i) (orE2 (allInE (allInE E.different_numerals_refuted hu) hi) (assume (eq vu i))
                        (absurd (eq vu i) (contradiction hs (assume (E.refutes vu i)) e))) end)
                fun less hr =
                  let val r = A.element hr val hs = number_closed hr :: hs
                  in impI (concl (given (succ r))) (orI1 (eq vu i) (exInI y (is (plus (succ vu) vy) i) hr
                       (L.chain hs [L.calculate hs (plus (succ vu) r) (plus vu (succ r)), less_one hs (succ r)]))) end
                val th = numeral_cases k goal same less
              in impI (below vu (succ i)) (members (assume (below vu (succ i)), fn (hr, e) => impE (allInE th hr) e)) end
            val widen = impI (below vu i) (members (assume (below vu i), fn (hr, e) =>
              let val r = A.element hr val hs = number_closed hr :: hs
              in exInI y (is (plus (succ vu) vy) (succ i)) (E.succ_numeral hr) (L.chain hs [L.law_at L.plus_succ hs [succ vu, r] [], L.rewritten hs [e] (succ (plus (succ vu) r))]) end))
            (* what is said about u = i, and about i *)
            fun at_i f th = impI (eq vu i) (move f (sym (assume (eq vu i))) th)
            val i_in = conj (mem i vs) (at_most i vn)
            val same_member = impI (eq vu i) (impI (mem vu vs) (move (fn w => mem w vs) (assume (eq vu i)) (assume (mem vu vs))))
            val same_small = impI (eq vu i) (move (fn w => at_most w vn) (assume (eq vu i)) u_small)
            val i_below = at_i (fn w => below w (succ i)) (exInI y (is (plus (succ i) vy) (succ i)) E.zero_numeral (L.law_at L.plus_zero hs [succ i] []))
            val i_member = impI (mem i vs) (at_i (fn w => mem w vs) (assume (mem i vs)))
            val mi = modulus_of i
            val a' = times a mi
            val taken =
              let
                val now = at_i (fn w => divides (modulus_of w) a') (divides_intro hs (mi, a') a (L.calculate hs (times mi a) a'))
                val kept = impI (divides mu a) (members (open_def (assume (divides mu a)), fn (hq, e) =>
                  let val hs = hq :: hs val q = A.element hq
                  in divides_intro hs (mu, a') (times q mi) (L.chain hs [L.calculate hs (times mu (times q mi)) (times (times mu q) mi),
                       L.law_at L.times_equal hs [times mu q, a, mi, mi] [e, L.reflexive hs mi]]) end))
                val yes = assume i_in
                fun opened th = open_def_with [y] th
                val apart = assume (neg (eq vu i))
                val pair_ = List.foldl (fn (h, th) => case concl th of Node ("Imp", _, _) => impE th h | _ => raise MKTDS "pair_")
                              (allInE (allInE (impE (allInE (allInE member_moduli_are_invertible hb) hn) all_) hi) hu)
                              [opened (andE2 yes), opened u_small, notI (eq i vu) (notE apart (sym (assume (eq i vu))))]
                val other = impI (neg (eq vu i)) (impI (invertible a mu) (L.law_at product_is_invertible hs [a, mi, mu] [assume (invertible a mu), pair_]))
              in prove (succ i) a' hs (by [old, now, kept, other, split, widen, i_below, i_member, yes] (state a' vu (succ i))) end
            val left = prove (succ i) a hs (by [old, split, widen, same_member, same_small, assume (neg i_in)] (state a vu (succ i)))
          in orE2 (by [] (disj i_in (neg i_in))) taken left end)
        val whole = allInE (E.numeral_induction (i, claim) use_zero use_succ) (E.succ_numeral hn)
        val named = members (whole, fn (ha, h) =>
          let
            val a = A.element ha
            val hs = ha :: cu :: base
            val here = impE (allInE h hu) u_small
            val below_ = members (open_def u_small, fn (hr, e) =>
              let val r = A.element hr val hs = number_closed hr :: hs
              in exInI y (is (plus (succ vu) vy) (succ vn)) hr (L.chain hs [L.law_at L.succ_plus hs [vu, r] [], L.rewritten hs [e] (succ (plus vu r))]) end)
            val no = impI (invertible a mu) (notI (divides mu a) (absurd (bot ())
              (L.law_at divisor_is_not_invertible hs [mu, plus (times vu vb) (plus vu vb), a]
                 [L.calculate hs mu (succ (succ (plus (times vu vb) (plus vu vb)))), assume (divides mu a), assume (invertible a mu)])))
            val th = by [here, below_, no] (iff (member_divides vu (a, b1)) (mem vu vs))
            fun names a b = sy "namesSet" [a, b, vn, vs]
          in exInI a_ (ex_in b closed_terms (names (Var a_) vb)) ha (exInI b (names a vb) (E.succ_closed hb)
               (close_def_with [u] (names a b1) (allInI u numerals (impI (concl u_small) th)))) end)
        val th = members (allInE common_multiples hn, fn (h, m) => impE (allInE (allInI b closed_terms (impI (concl all_) named)) h) m)
      in impI (concl hc) (allI s (allInI n numerals th)) end
  end
end;
