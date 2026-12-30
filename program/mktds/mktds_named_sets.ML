(* program/mktds/mktds_named_sets.ML: each finite set of numerals is named by two numbers (mktds_arithmetic_sets.ML). Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_arithmetic_sets.ML";
structure MKTDSNamedSets =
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
    fun contradiction hs no e = A.in_pa (List.map A.member_set hs) code_bot (App (Known no, Known e))    (* PA |- not p, PA |- p *)
    open MKTDSArithmeticDivisibility MKTDSArithmeticSets
  in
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
