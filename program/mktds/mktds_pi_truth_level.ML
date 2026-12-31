(* program/mktds/mktds_pi_truth_level.ML: the truth formula for Pi_n is itself a Pi_(n + 1) formula, for each n > 0. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_sigma_truth.ML";
structure MKTDSPiTruthLevel =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure L = MKTDSFormulaLevels
    structure Q = MKTDSQuantifierPrefix
    structure W = MKTDSTheoryTowers
    val next = MKTDSArithmeticModel.next
    val n = V "n'"
    val vn = Var n
    val n0 = V "n"
    val hn = assume (mem vn W.omega)
  in
    (* |- for all m, some_prefix(f, n) is Pi_(n + 2), from |- f is Sigma_1 and |- n in omega: some_prefix(f, n) is Sigma_(n + 1). [WHY] Only for n + 1
       quantifiers: all_prefix(f, 0) is f, which is Sigma_1. *)
    fun all_prefix_level hf hn =
      let
        val {all_goes_on, ...} = Q.prefixes (A.member_set hf)
        val inner = allInE (allInE Q.prefix_levels hf) hn
        val th = L.all_more (L.sigma (next (A.element hn))) (allInE Q.move_names_are_plain hn, L.from_all (L.sigma (next (A.element hn))) inner)
        val th = move (fn t => mem (A.element th) t) (sym (allInE L.pi_goes_on (W.next_natural hn))) th
      in move (fn w => mem w (L.pi (next (next (A.element hn))))) (sym (allInE all_goes_on hn)) th end
    val pi_truth_has_level =                              (* for each n, pi_truth(n + 1) is Pi_(n + 2) *)
      let
        val moves_ = andE2 (allInE Q.moves_are_plain_terms (W.next_natural hn))
        val th = all_prefix_level (allInE MKTDSEvaluationFormulas.true_after_is_sigma_one moves_) hn
        val th = move (fn w => mem w (L.pi (next (next vn)))) (sym (unfold [] (MKTDSSigmaTruth.pi_truth (next vn)))) th
      in allInI n0 W.omega (allInE (allInI n W.omega th) (assume (mem (Var n0) W.omega))) end
  end
end;
