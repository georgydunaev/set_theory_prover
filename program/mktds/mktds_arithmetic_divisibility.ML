(* program/mktds/mktds_arithmetic_divisibility.ML: laws of numbers for the sets of mktds_arithmetic_sets.ML: "divides" and "is invertible", said about closed terms and
   what PA proves about them. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_arithmetic_laws.ML";
structure MKTDSArithmeticDivisibility =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    val [e, i, k, m, n, p, q] = List.map V ["e", "i", "k", "m", "n", "p", "q"]
    val [ve, vi, vk, vm, vn, vp, vq] = List.map Var [e, i, k, m, n, p, q]
    open E.Numbers
    val zero = A.pa_zero
    val one = succ zero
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
    val () = define_form ("isAtMost", ["u", "n"], ex_in y numerals (is (plus vu vy) vn))
    fun at_most u n = sy "isAtMost" [u, n]
    fun less u v = ex_in z numerals (is (plus u (succ vz)) v)
    fun less_by (u, v) h e = exInI z (is (plus u (succ vz)) v) h e
    (* k <= n or n < k *)
    val numerals_compare =
      let
        fun q u v = disj (at_most u v) (less v u)
        val hk = number k
        fun into_sum u v h th = orI1 (less v u) (close_def_with [y] (at_most u v) (exInI y (is (plus u vy) v) h th))
        fun into_less u v h th = orI2 (at_most u v) (less_by (v, u) h th)
        val use_zero = numeral_cases k (fn u => q u zero) (into_sum zero zero E.zero_numeral (L.law_at L.plus_zero [] [zero] []))
          (fn h => into_less (succ (A.element h)) zero h (L.law_at L.zero_plus [number_closed h] [succ (A.element h)] []))
        fun use_succ (hm, ih) =
          let
            val m = A.element hm
            val hs = [number_closed hm, number_closed hk]
            val here = allInE ih hk
            val left = members (open_def_with [y] (assume (at_most vk m)), fn (hr, e1) =>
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
    val multiple_of_multiple =        (* m divides a, and a * c = b: m divides b *)
      let val hs = [closed_ m, closed_ a, closed_ c, closed_ b]
          val (h, e) = (assume (divides vm va), assume (is (times va vc) vb))
          val th = members (open_def h, fn (hq, e0) =>
            let val hs = hq :: hs val q = A.element hq
            in divides_intro hs (vm, vb) (times q vc) (L.chain hs [L.calculate hs (times vm (times q vc)) (times (times vm q) vc), L.rewritten hs [e0] (times (times vm q) vc), e]) end)
      in L.law [m, a, c, b] [concl h, concl e] th end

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
                 val c1 = members (open_def_with [y] (assume small), fn (hr, er) =>             (* i + r = j *)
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
  end
end;
