(* program/mktds/mktds_arithmetic_sets.ML: a finite set of numerals is named by two numbers, by divisibility (Gödel's beta function).
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The numbers a and b name the set of the numerals u for which 1 + (u + 1) * b divides a. "Divides" is defined in
   mktds_arithmetic_divisibility.ML; that each finite set has such numbers is in mktds_named_sets.ML. *)
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_arithmetic_divisibility.ML";
structure MKTDSArithmeticSets =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    val [k, m, n, p, q] = List.map V ["k", "m", "n", "p", "q"]
    val [vk, vm, vn, vp, vq] = List.map Var [k, m, n, p, q]
    open E.Numbers
    val zero = A.pa_zero
    val one = succ zero
    open MKTDSArithmeticDivisibility
    (* two numerals k and n *)
    val (hk, hn) = (number k, number n)
    val hs = [number_closed hk, number_closed hn]
    fun for_numerals th = allInI k numerals (allInI n numerals th)
  in
    fun absurd goal th = raa goal (notE MKTDSArithmeticModel.falsity_is_not_proved th)       (* PA |- falsity gives everything, since PA is consistent *)

    (* ---- the order of the numerals ----
       PA is consistent, so what it proves about the order of two numerals fits with their being the same set. *)
    val numerals_are_different =      (* if PA proves k = n for numerals, then k = n *)
      let val e = assume (is vk vn)
      in for_numerals (impI (concl e) (orE2 (allInE (allInE E.different_numerals_refuted hk) hn) (assume (eq vk vn))
           (absurd (eq vk vn) (contradiction hs (assume (E.refutes vk vn)) e)))) end
    fun same_numeral (hk, hn) e = impE (allInE (allInE (L.renamed numerals_are_different) hk) hn) e
    fun without_rest hs k = L.symmetric hs (L.law_at L.plus_zero hs [k] [])             (* k = k + 0 *)
    val nothing_less_than_zero = allInI k numerals (notI (less vk zero) (members (assume (less vk zero), fn (hr, e) =>
      let val hs = number_closed hr :: hs val r = A.element hr
      in absurd (bot ()) (L.law_at succ_not_zero hs [plus vk r] [L.chain hs [L.symmetric hs (L.law_at L.plus_succ hs [vk, r] []), e]]) end)))
    val less_than_next =              (* k < S(n) exactly if k < n or k = n *)
      let
        val (h, goal) = (assume (less vk (succ vn)), disj (less vk vn) (eq vk vn))
        fun rest_is r = assume (is (plus vk (succ r)) (succ vn))
        fun rest_of hs r = L.law_at plus_cancels hs [one, plus vk r, vn]
          [L.chain hs [L.calculate hs (plus one (plus vk r)) (plus vk (succ r)), rest_is r, L.law_at L.succ_is_plus hs [vn] []]]
        val last = impI (concl (rest_is zero)) (orI2 (less vk vn) (same_numeral (hk, hn) (L.chain hs [without_rest hs vk, rest_of hs zero])))
        fun before_ hr = let val r = A.element hr
          in impI (concl (rest_is (succ r))) (orI1 (eq vk vn) (less_by (vk, vn) hr (rest_of (number_closed hr :: hs) (succ r)))) end
        val out = members (h, fn (hr, e) => impE (allInE (numeral_cases p (fn r => imp (concl (rest_is r)) goal) last before_) hr) e)
        val widen = members (assume (less vk vn), fn (hr, e) => let val r = A.element hr val hs = number_closed hr :: hs
          in less_by (vk, succ vn) (E.succ_numeral hr) (L.chain hs [L.law_at L.plus_succ hs [vk, succ r] [], L.rewritten hs [e] (succ (plus vk (succ r)))]) end)
        val self = move (fn w => less vk (succ w)) (assume (eq vk vn)) (less_by (vk, succ vk) E.zero_numeral (L.calculate hs (plus vk one) (succ vk)))
      in for_numerals (iffI (impI (concl h) out) (impI goal (orE2 (assume goal) widen self))) end
    val at_most_is_less_than_next =
      let
        val at_most_ = assume (at_most vk vn)
        val th = members (open_def_with [y] at_most_, fn (hr, e) =>      (* k + r = n, so k + S(r) = S(n) *)
          let val r = A.element hr val hs = number_closed hr :: hs
          in less_by (vk, succ vn) hr (L.chain hs [L.law_at L.plus_succ hs [vk, r] [], L.rewritten hs [e] (succ (plus vk r))]) end)
      in for_numerals (impI (concl at_most_) th) end
    val numerals_are_ordered =        (* k < n, k = n or n < k *)
      let
        val goal = Node ("Or", [], [less vk vn, eq vk vn, less vn vk])
      in for_numerals (by [allInE (allInE numerals_compare hn) hk, allInE (allInE at_most_is_less_than_next hk) hn, allInE (allInE less_than_next hk) hn] goal) end

    (* ---- the moduli of the members ---- *)
    fun member_modulus u b = modulus (succ u) b
    (* each of 1, ..., n divides m *)
    val () = define_form ("isCommonMultiple", ["m", "n"], all_in d numerals (imp (less vd vn) (divides (succ vd) vm)))
    fun common_multiple m n = sy "isCommonMultiple" [m, n]
    (* all n in numerals. some S(b) is a multiple of 1, ..., n: by induction, S(b) * S(n) is one of 1, ..., S(n) *)
    val common_multiples =
      let
        fun claim n = ex_in b closed_terms (common_multiple (succ vb) n)
        val hd_ = number d
        fun prove n t hs th = exInI b (common_multiple (succ vb) n) (L.closed hs t)
          (close_def_with [d, z] (common_multiple (succ t) n) (allInI d numerals (impI (less vd n) th)))
        val use_zero = prove zero zero [] (raa (divides (succ vd) one) (notE (allInE nothing_less_than_zero hd_) (assume (less vd zero))))
        fun use_succ (hm, ih) = members (ih, fn (hb, all_) =>
          let
            val (m, s) = (A.element hm, succ (A.element hb))
            val hs = [hb, number_closed hm, number_closed hd_]
            val b' = plus (times (A.element hb) m) (plus (A.element hb) m)                       (* S(b') = s * S(m) *)
            val product = L.calculate hs (times s (succ m)) (succ b')
            val earlier = L.law_at multiple_of_multiple hs [succ vd, s, succ m, succ b'] [impE (allInE (open_def_with [d, z] all_) hd_) (assume (less vd m)), product]
            val last = move (fn w => divides (succ w) (succ b')) (sym (assume (eq vd m)))
                         (divides_intro hs (succ m, succ b') s (L.chain hs [L.law_at L.times_commutes hs [succ m, s] [], product]))
          in prove (succ m) b' hs (orE2 (impE (iffE1 (allInE (allInE less_than_next hd_) hm)) (assume (less vd (succ m)))) earlier last) end)
      in E.numeral_induction (n, claim) use_zero use_succ end

    (* u, v <= n, u and v different: the modulus of u is invertible modulo that of v. If v + S(r) = u, then S(r) <= n divides S(b), so that
       S(r) * e = S(b) and S(u) * e = S(v) * e + S(b) for some e. *)
    val member_moduli_are_invertible =
      let
        val hb = closed_ b
        val b1 = succ vb
        val all_ = assume (common_multiple b1 vn)
        fun both u v = conj (invertible (member_modulus u b1) (member_modulus v b1)) (invertible (member_modulus v b1) (member_modulus u b1))
        fun ordered (hu, hv) =       (* less(v, u) and u <= n give both u v *)
          let val (u, v) = (A.element hu, A.element hv)
          in members (assume (less v u), fn (hr, e1) => members (open_def_with [y] (assume (at_most u vn)), fn (hy, e2) =>
               let val (r, y) = (A.element hr, A.element hy)
                   val hs = List.map number_closed [hr, hy, hu, hv, hn] @ [hb]
               in members (allInE E.closed_terms_have_values (L.closed hs (plus v y)), fn (hw, e3) =>
                    let
                      val w = A.element hw
                      val hs = number_closed hw :: hs
                      val r_less = less_by (r, vn) hw (L.chain hs [L.symmetric hs (L.rewritten hs [e3] (plus r (succ (plus v y)))),
                        L.calculate hs (plus r (succ (plus v y))) (plus (plus v (succ r)) y), L.rewritten hs [e1] (plus (plus v (succ r)) y), e2])
                    in members (open_def_with [q] (impE (allInE (open_def_with [d, z] all_) hr) r_less), fn (he, e4) =>
                         let
                           val e = A.element he
                           val hs = he :: hs
                           val sum = times (succ (plus v (succ r))) e
                           val h = L.chain hs [L.symmetric hs (L.rewritten hs [e1] sum), L.calculate hs sum (plus (times (succ v) e) (times (succ r) e)),
                                     L.law_at L.plus_equal hs [times (succ v) e, times (succ v) e, times (succ r) e, b1] [L.reflexive hs (times (succ v) e), e4]]
                         in L.law_at moduli_are_invertible hs [succ u, succ v, e, b1] [h] end) end) end)) end
        val (hu, hv) = (number u, number v)
        val facts = [at_most vu vn, at_most vv vn, neg (eq vu vv)]
        val th = by [allInE (allInE (MKTDSArithmeticLaws.renamed numerals_are_ordered) hu) hv, assume (List.nth (facts, 2)),
                     impI (less vv vu) (ordered (hu, hv)), impI (less vu vv) (ordered (hv, hu))] (invertible (member_modulus vu b1) (member_modulus vv b1))
      in allInI b closed_terms (allInI n numerals (impI (concl all_) (allInI u numerals (allInI v numerals (impIs facts th))))) end

    (* ---- finite sets ----
       namesSet(a, b, n, s): of the numerals u up to n, the members of s are those for which S(S(u) * b) divides a.
       separatesSet(a, b, n, s): the same, and a is invertible modulo the numbers for the others. *)
    fun member_divides u (a, b) = divides (member_modulus u b) a
    val () = List.app define_form
      [("namesSet", ["a", "b", "n", "s"], all_in u numerals (imp (at_most vu vn) (iff (member_divides vu (va, vb)) (mem vu vs)))),
       ("separatesSet", ["a", "b", "n", "s"], all_in u numerals (imp (at_most vu vn)
          (conj (imp (mem vu vs) (member_divides vu (va, vb))) (imp (neg (mem vu vs)) (invertible va (member_modulus vu vb))))))]
  end
end;
