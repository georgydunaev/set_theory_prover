(* program/mktds/mktds_arithmetic_sets.ML: a finite set of numerals is named by two numbers, by divisibility (Gödel's beta function).
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The numbers a and b name the set of the numerals u for which 1 + (u + 1) * b divides a. "Divides" is defined in
   mktds_arithmetic_divisibility.ML; that each finite set has such numbers is in mktds_named_sets.ML. *)
use "mktds/mktds_arithmetic_divisibility.ML";
structure MKTDSArithmeticSets =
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
    open MKTDSArithmeticDivisibility
  in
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
  end
end;
