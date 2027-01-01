(* program/mktds/mktds_truth_recursion_steps_statements.ML: the statements of section 1 of mktds_truth_recursion_statements.ML that have the proof w as an
   input, with the name s for it. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md.
   [WHY] "the program gives for the input a result w with q(w)" is "some w in trees. ...", so an input with the name w would be caught by this quantifier. *)
use "mktds/mktds_truth_recursion_statements.ML";
structure MKTDSTruthStepStatements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthProgramStatements MKTDSTruthRecursionStatements
    structure A = MKTDSArithmetic
    structure Ev = MKTDSEvaluationFormulas
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure S = MKTDSSigmaTruth
    val names_ = List.map (V o str) (String.explode "abcdefgiklmnpqrstuvxyz")
    val [va, vb, vc, vd, ve, vf, vg, vi, vk, vl, vm, vn, vp, vq, vr, vs, vt, vu, vv, vx, vy, vz] = List.map Var names_
    fun tuple us = MKTDSProgramSteps.tuple us
    val next = MKTDSArithmeticModel.next
    fun bounded_all_ (y, z, t, c) = sy MKTDSArithmeticFormulas.bounded_all [y, z, t, c]
  in
    val (vw, tw) = (vs, in_ (V "s") M.trees)
    fun of_two premise goal = some_program [tg, ea, eb, tv, tw] (premise va vv @ premise vb vw) (tuple [vg, quoted va, quoted vb, vv, vw]) goal
    val value_of_sum = of_two of_term (value_proof vg (A.plus va vb))
    val value_of_product = of_two of_term (value_proof vg (A.times va vb))
    val decision_of_equation = of_two of_term (decision vg (A.equal va vb))
    val decision_of_implication = of_two (fn c => fn w => [decision vg c w]) (decision vg (oimp va vb))
    (* u: the bound, with the proof v; a: the formula, with the proof w *)
    val decision_of_bounded_all = some_program [tx, hl, tg, ti, ny, tr, nz, eu, ea, tv, tw]
          (in_context @ [decodes vi vy, decodes vr vz, mem vu (L.bounds_for vy vz), value_proof vg vu vv, decision vg va vw])
          (tuple [context, reading (vi, vy), reading (vr, vz), quoted vu, quoted va, vv, vw]) (decision vg (bounded_all_ (vy, vz, vu, va)))
    (* the truth formulas: w is the proof for the level before, or for the formula after the quantifier; v: that c does not begin with it *)
    fun at_zero f = some_program [tg, ec, tw] [decision vg vc vw] (tuple [vg, quoted vc, vw]) (equivalence vg (f zero) vc)
    val (sigma_at_zero, pi_at_zero) = (at_zero S.sigma_truth, at_zero S.pi_truth)
    fun does_not_begin s c v = proves_ (oneg (Ev.code_begins s (quotation c))) v
    fun without (f, f', s) = some_program [tg, hm, hn, ec, tv, tw] [stands vm vn, does_not_begin s vc vv, equivalence vg (f' vn) vc vw]
          (tuple [vg, vm, quoted vc, vv, vw]) (equivalence vg (f (next vn)) vc)
    val (sigma_without_some, pi_without_all) = (without (S.sigma_truth, S.pi_truth, "some"), without (S.pi_truth, S.sigma_truth, "all"))
    fun with_quantifier (f, bind) = some_program [tx, hl, tg, hm, hn, ti, ny, ed, tw]
          (in_context @ [stands vm vn, decodes vi vy, equivalence vg (f (next vn)) vd vw])
          (tuple [context, vm, reading (vi, vy), quoted vd, vw]) (equivalence vg (f (next vn)) (bind vy vd))
    val (sigma_of_some, pi_of_all) = (with_quantifier (S.sigma_truth, R.exists), with_quantifier (S.pi_truth, A.forall))
  end
end;
