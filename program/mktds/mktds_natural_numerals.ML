(* program/mktds/mktds_natural_numerals.ML: the numerals 0, S(0), S(S(0)), ... with S are a copy of omega with its successor.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md.

   So the usual primitive recursive functions of the numerals are those of omega: their definition uses 0 and S only. *)
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_number_programs.ML";
structure MKTDSNaturalNumerals =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure W = MKTDSTheoryTowers
    structure N = MKTDSArithmeticModel
    structure P = MKTDSNumberPrograms
    structure V' = MKTDSMetalemmaVerifier
    val (element, member_set, numerals, omega, succ, next) = (A.element, A.member_set, A.numerals, W.omega, A.succ, fn t => sy "successor" [t])
    val [m, n, k, l] = List.map V ["m", "n", "k", "l"]
    val [vm, vn, vk, vl] = List.map Var [m, n, k, l]
    fun wrong _ = raise MKTDS "natural_numerals"
  in
    val numeral_values = sy "numeral_values" []
    fun stands_in r m n = mem (pair m n) r
    val stands = stands_in numeral_values                     (* the numeral m stands for the number n *)
    val () = define_form ("isNumeralValueClosed", ["r"], conj (inr (pair A.pa_zero zero))
      (all_sets [m, n, k] (imps [mem vm numerals, mem vn omega, eq vk (next vn), stands_in vr vm vn] (inr (pair (succ vm) vk)))))
    val () = define_term ("numeral_values", [], least "isNumeralValueClosed")
    (* [WHY] k = n + 1 instead of n + 1 itself: the induction needs that each part of a pair is a set *)
    fun next_set hn = member_set (W.next_natural hn)
    val zero_stands = V'.clause numeral_values 0 (pair A.pa_zero zero) [] [] []
    fun succ_stands (hm, hn, h) = let val (m, n) = (element hm, element hn)
      in V'.clause numeral_values 1 (pair (succ m) (next n)) [member_set hm, member_set hn, next_set hn] [m, n, next n] [hm, hn, refl (next n), h] end
    val induction = V'.pair_induction ("isNumeralValueClosed", numeral_values)
    val hn = assume (mem vn omega)
    val each_numeral_has_a_value =          (* all m in numerals. some n in omega. m stands for n *)
      let fun claim u = ex_in n omega (stands u vn)
      in E.numeral_induction (m, claim) (exInI n (stands A.pa_zero vn) W.zero_natural zero_stands)
           (fn (hm, ih) => members (ih, fn (hn, h) => exInI n (stands (succ (element hm)) vn) (W.next_natural hn) (succ_stands (hm, hn, h)))) end
    val each_number_has_a_numeral =         (* all n in omega. some m in numerals. m stands for n *)
      let val x = V "x0" fun claim u = ex_in m numerals (stands vm u)
      in allInI n omega (W.natural_induction (x, claim (Var x)) (exInI m (stands vm zero) E.zero_numeral zero_stands)
           (fn hn => fn ih => members (ih, fn (hm, h) => exInI m (stands vm (next (element hn))) (E.succ_numeral hm) (succ_stands (hm, hn, h)))) hn) end
    (* numerals are equal exactly if their numbers are *)
    val numeral_values_are_unique =
      let
        fun says (a, b) (c, d) = iff (eq a c) (eq b d)
        fun whole q = all_sets [k, l] (imp (stands vk vl) (says q (vk, vl)))
        fun ends 0 _ = (A.pa_zero, zero) | ends _ [m, _, k] = (succ m, k) | ends _ _ = wrong ()
        fun not_zero hn e = notE (allSetE N.next_is_not_zero (member_set hn)) e              (* |- Bot from S(n) = 0 *)
        fun outer i (vs1, sets1, facts1) =
          let
            val (a, b) = ends i vs1
            fun inner j (vs2, sets2, facts2) =
              let
                val sets = sets1 @ sets2
                val (c, d) = ends j vs2
                val (e, e') = (assume (eq a c), assume (eq b d))
                fun fact facts i = #1 (List.nth (facts, i))
                fun both p q = by [notI (concl e) p, notI (concl e') q] (says (a, b) (c, d))
              in case (i, j) of
                  (0, 0) => by [refl a, refl b] (says (a, b) (c, d))
                | (0, _) => both (P.zero_is_no_next sets e) (not_zero (fact facts2 1) (trans (sym (fact facts2 2)) (sym e')))
                | (_, 0) => both (P.zero_is_no_next sets (sym e)) (not_zero (fact facts1 1) (trans (sym (fact facts1 2)) e'))
                | _ => let val (m', n') = (hd vs2, List.nth (vs2, 1))
                           val (e1, e2) = (fact facts1 2, fact facts2 2)
                           val ih = impE (at_with sets [m', n'] (valOf (#2 (List.nth (facts1, 3))))) (fact facts2 3)
                           val e_m = P.next_parts sets e
                           val e_n = impE (allInE (allInE N.next_is_injective (fact facts1 1)) (fact facts2 1)) (trans (sym e1) (trans e' e2))
                       in iffI (impI (concl e) (trans e1 (trans (cong next (impE (iffE1 ih) e_m)) (sym e2))))
                              (impI (concl e') (cong succ (impE (iffE2 ih) e_n))) end end
            val h = assume (stands vk vl)
          in allSetIs [k, l] (impI (concl h) (induction (k, l, says (a, b) (vk, vl)) (List.map inner [0, 1]) h)) end
        val h = assume (stands vm vn)
      in allSetIs [m, n] (impI (concl h) (induction (m, n, whole (vm, vn)) (List.map outer [0, 1]) h)) end
  end
end;
