(* program/mktds/mktds_named_sets.ML: each finite set of numerals is named by two numbers (mktds_arithmetic_sets.ML). Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_arithmetic_sets.ML";
structure MKTDSNamedSets =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure I = MKTDSSetInduction
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    val [e, i, k, m, n, p, q] = List.map V ["e", "i", "k", "m", "n", "p", "q"]
    val [ve, vi, vk, vm, vn, vp, vq] = List.map Var [e, i, k, m, n, p, q]
    open E.Numbers
    val zero = A.pa_zero
    val one = succ zero
    open MKTDSArithmeticDivisibility MKTDSArithmeticSets
  in
    local
      val (hn, hb, hu, hi) = (number n, closed_ b, number u, number i)
      val (cn, cu, ci) = (number_closed hn, number_closed hu, number_closed hi)
      val b1 = succ vb
      val u_small = assume (at_most vu vn)
      fun modulus_of u = member_modulus u b1
      val (mu, mi) = (modulus_of vu, modulus_of vi)
      fun separates a s = sy "separatesSet" [a, b1, vn, s]
      (* |- separates a s, from what it says of the numeral u up to n *)
      fun separates_intro a s th = close_def_with [u] (separates a s) (allInI u numerals (impI (concl u_small) th))
      fun at_u th = impE (allInE (open_def_with [u] th) hu) u_small
      fun state a s = conj (imp (mem vu s) (divides mu a)) (imp (neg (mem vu s)) (invertible a mu))
    in
    (* what a modulus divides is not invertible modulo it *)
    val separating_is_naming =
      let
        val ha = closed_ a
        val h = assume (separates va vs)
        val hs = [ha, hb, cu]
        val rest = plus (times vu vb) (plus vu vb)
        val no = impI (invertible va mu) (notI (divides mu va) (absurd (bot ())
          (L.law_at divisor_is_not_invertible hs [mu, rest, va] [L.calculate hs mu (succ (succ rest)), assume (divides mu va), assume (invertible va mu)])))
        val th = by [at_u h, no] (iff (member_divides vu (va, b1)) (mem vu vs))
      in allInI a closed_terms (allInI b closed_terms (allInI n numerals (allI s (impI (concl h)
           (close_def_with [u] (sy "namesSet" [va, b1, vn, vs]) (allInI u numerals (impI (concl u_small) th))))))) end
    (* If a separates s, then a * (the modulus of i) separates s with the further member i: a product is invertible if its factors are. *)
    val one_more_member =
      let
        val ha = closed_ a
        val hs = [ha, hb, cu, ci]
        val t = V "t"
        val vt = Var t
        val (all_, i_small, old) = (assume (common_multiple b1 vn), assume (at_most vi vn), assume (separates va vs))
        val added = assume (all_in u numerals (iff (mem vu vt) (disj (mem vu vs) (eq vu vi))))
        val a' = times va mi
        val now = impI (eq vu vi) (move (fn w => divides (modulus_of w) a') (sym (assume (eq vu vi)))
                    (divides_intro hs (mi, a') va (L.law_at L.times_commutes hs [mi, va] [])))
        val kept = impI (divides mu va) (L.law_at multiple_of_multiple hs [mu, va, mi, a'] [assume (divides mu va), L.reflexive hs a'])
        val apart = assume (neg (eq vu vi))
        val pair_ = impEs (allInE (allInE (impE (allInE (allInE member_moduli_are_invertible hb) hn) all_) hi) hu)
                      [i_small, u_small, notI (eq vi vu) (notE apart (sym (assume (eq vi vu))))]
        val other = impIs [concl apart, invertible va mu] (L.law_at product_is_invertible hs [va, mi, mu] [assume (invertible va mu), pair_])
        val th = by [at_u old, allInE added hu, now, kept, other] (state a' vt)
      in allInI b closed_terms (allInI n numerals (impI (concl all_) (allInI a closed_terms (allInI i numerals (allIs [s, t]
           (impIs (List.map concl [i_small, old, added]) (separates_intro a' vt th))))))) end
    (* Each finite set of numerals has such numbers. For i = 0, 1, ... the number a is the product of the moduli of the members below i. *)
    val finite_sets_have_names =
      let
        val a_ = V "a"
        val all_ = assume (common_multiple b1 vn)
        fun part i = class x (conj (mem vx vs) (less vx i))
        fun in_part h i = let val v = A.element h in
          iffI (impI (mem v (part i)) (I.out (assume (mem v (part i))))) (impI (conj (mem v vs) (less v i)) (I.into (v, part i) (A.member_set h) (fn p => assume p))) end
        fun claim i = ex_in a closed_terms (separates va (part i))
        val use_zero =
          let val inverse = invertible_intro [hb, cu] (one, mu) (one, zero, zero) (L.calculate [hb, cu] (plus (times one one) (times mu zero)) (plus (times mu zero) one))
          in exInI a (separates va (part zero)) (L.closed [] one)
               (separates_intro one (part zero) (by [inverse, in_part hu zero, allInE nothing_less_than_zero hu] (state one (part zero)))) end
        fun use_succ (hi, ih) = members (ih, fn (ha, old) =>
          let
            val (i, a0) = (A.element hi, A.element ha)
            val hs = [ha, hb, number_closed hi]
            fun found t th = exInI a (separates va (part (succ i))) (L.closed hs t) th
            val below_next = allInE (allInE less_than_next hu) hi
            fun with_i p = impI (eq vu i) (move (fn w => iff (p w) (p i)) (sym (assume (eq vu i))) (by [] (iff (p i) (p i))))
            val same = with_i (fn w => mem w vs)
            val new = conj (mem i vs) (at_most i vn)
            val added = allInI u numerals (by [in_part hu i, in_part hu (succ i), below_next, same, assume new] (iff (mem vu (part (succ i))) (disj (mem vu (part i)) (eq vu i))))
            val with_member = found (times a0 (modulus_of i)) (impEs (at [part i, part (succ i)] (allInE (allInE (impE (allInE (allInE (L.renamed one_more_member) hb) hn) all_) ha) hi))
                                [andE2 (assume new), old, added])
            val without = found a0 (separates_intro a0 (part (succ i)) (by [at_u old, in_part hu i, in_part hu (succ i), below_next, same, with_i (fn w => at_most w vn), u_small, assume (neg new)]
                            (state a0 (part (succ i)))))
          in two_cases new (fn _ => with_member) (fn _ => without) end)
        val whole = allInE (E.numeral_induction (i, claim) use_zero use_succ) (E.succ_numeral hn)
        fun names a b s = sy "namesSet" [a, b, vn, s]
        val named = members (whole, fn (ha, h) =>
          let
            val a0 = A.element ha
            val here = at_u (impE (allE (part (succ vn)) (allInE (allInE (allInE (L.renamed separating_is_naming) ha) hb) hn)) h)
            val below_next = impE (allInE (allInE at_most_is_less_than_next hu) hn) u_small
            val th = by [here, in_part hu (succ vn), below_next] (iff (member_divides vu (a0, b1)) (mem vu vs))
          in exInI a_ (ex_in b closed_terms (names (Var a_) vb vs)) ha (exInI b (names a0 vb vs) (E.succ_closed hb)
               (close_def_with [u] (names a0 b1 vs) (allInI u numerals (impI (concl u_small) th)))) end)
        val th = members (allInE common_multiples hn, fn (h, m) => impE (allInE (allInI b closed_terms (impI (concl all_) named)) h) m)
      in allI s (allInI n numerals th) end
    end
  end
end;
