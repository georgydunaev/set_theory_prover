(* program/mktds/mktds_code_recursion_steps.ML: recursion along a code, where each value is stored together with the values of all parts. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_code_recursion.ML.dev.md. *)
use "mktds/mktds_truth_program_statements.ML";
use "mktds/mktds_code_recursion_cases.ML";
structure MKTDSCodeSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSCodeCases
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeEncodings
    structure D = MKTDSDecisionPrograms
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSTreePrograms
    structure T = MKTDSTruthProgramStatements
    val (element, member_set, trees, programs) = (A.element, A.member_set, M.trees, P.programs)
    val [j, p, s, t, w1, w2] = List.map V ["j", "p", "s", "t", "w1", "w2"]
    val [vj, vp, vs, vt, vw1, vw2] = List.map Var [j, p, s, t, w1, w2]
    val h0 = M.tree [] zero
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
  in
    (* ---- the values of all parts ----
       isStoredRecursion(j, p): for the parameter u, the result of p at a pair (s, t) is (v, (w1, w2)), where w1 and w2 are its results at s and t, and v is
       what j gives for u, the pair and these results. *)
    val stored_input = fn (u, s, t, w1, w2) => pair (pair u (pair s t)) (pair w1 w2)
    val () = define_form ("isStoredRecursion", ["j", "p"], all_in u trees (all_in s trees (all_in t trees (all_in w1 trees (all_in w2 trees (all_in v trees
          (imps [computes vp (pair vu vs) vw1, computes vp (pair vu vt) vw2, computes vj (stored_input (vu, vs, vt, vw1, vw2)) vv]
             (computes vp (pair vu (pair vs vt)) (pair vv (pair vw1 vw2))))))))))
    fun stored j p = sy "isStoredRecursion" [j, p]
    val values_can_be_stored =          (* all j in programs. some p in programs. isStoredRecursion(j, p) *)
      let
        val hj = assume (is_program vj)
        val hs as [hu, hs_, ht, h1, h2, hv] = List.map (assume o is_tree) [vu, vs, vt, vw1, vw2, vv]
        val facts as [_, _, cj] = [computes vp (pair vu vs) vw1, computes vp (pair vu vt) vw2, computes vj (stored_input (vu, vs, vt, vw1, vw2)) vv]
        val (h_ust, h_12) = (two (hu, two (hs_, ht)), two (h1, h2))
        val hw = two (h_ust, h_12)
        val step = both hw {program = hj, result = hv, computes = assume cj} (right hw (input hw) (h_ust, h_12))
        val (first, second) = (P.program 0 [h0], #program step)
        val rec_ = P.program 6 [first, second]
        val facts = List.map (fn f => put [] (element rec_) p f) facts
        val [c1, c2, _] = List.map assume facts
        val th = recursion_at_pair (first, second) (hu, hs_, ht) (h1, c1) (h2, c2) (#result step, #computes step)
        val th = MKTDSProofContexts.all_trees hs (impIs facts th)
        val law = close_def_with [u, s, t, w1, w2, v] (stored vj (element rec_)) th
      in allInI j programs (exInI p (stored vj vp) rec_ law) end

    (* ---- the reading of a code: the code, the tree and its quotation ---- *)
    val program_of_reading =
      members (C.quotation_program, fn (hq, q_law) =>
        let
          val (hx, hc) = (assume (is_tree vx), assume (is_tree vc))
          val h = assume (decodes vx vc)
          val law = MKTDSArithmeticLaws.renamed q_law
        in D.exists_program [hx, hc] [concl h] vx (eq (T.reading (vx, vc))) (fn (hi, _) => fn done =>
             let
               val rx = input hi
               fun with_zero r = both hi (constant hi h0) r
               val rc = after hi (with_zero rx) (C.decoder_is_program, hc, h)
             in members (impE (at_typed law [hx, hc]) h, fn (hw, k) =>
                  let val rw = after hi (with_zero rx) (hq, hw, andE1 k)
                      val code = andE2 k
                      val rq = after hi (with_zero rw) (C.decoder_is_program, C.value_tree code, C.decodes_to code)
                      val r = tuple_run hi [rx, rc, rq]
                  in done (r, refl (result_of r)) end) end) end)
  end
end;
