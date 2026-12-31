(* program/mktds/mktds_list_programs_terms.ML: programs that give the term of a list of names, and the formula that says its values. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md. *)
use "mktds/mktds_list_programs_recursion.ML";
structure MKTDSListTerms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSListMembers
         MKTDSListRecursion
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure S = MKTDSTruthProgramStatements
    structure TE = MKTDSTreeEncodings
    val (element, set_of, trees, quotation, variable) = (A.element, A.member_set, M.trees, S.quotation, A.variable)
    val h0 = M.tree [] zero
    val hx = assume (is_tree vx) val hy = assume (is_tree vy)
    val hl = assume (mem (Var (V "l")) S.name_lists)
    val vl = element hl
    val decoded_x = assume (S.decodes vx vl)
  in
    (* ---- names and their quotations ---- *)
    val quotation_of_variable =          (* all y in trees. the quotation of the variable y is (0, the quotation of y) *)
      let val e0 = MKTDSQuotationSizes.quotation_equation h0 MKTDSJudgements.quotation_of_zero
          val e = trans (cong quotation (unfold [] (variable vy))) (TE.quoted_pair (h0, hy))
      in allInI y trees (trans e (cong (fn w => F.pa_pair w (quotation vy)) e0)) end
    (* the run of what a code decodes to: from |- t in trees and |- the code e with the run r decodes to t *)
    fun decoded_run hi (r : run) (ht, h) = after hi (both hi (constant hi h0) r) (TE.decoder_is_program, ht, h)
    (* use gets a function from the run of a code of a name, and |- the name is a tree, |- it decodes to it, to the runs of the name and of its quotation *)
    type name_runs = {name : run, quoted : run}
    fun with_quotations use = members (TE.quotation_program, fn (hq, law) =>
      use (fn hi => fn (rz : run, ty, dz) => fn (go : name_runs -> thm) =>
        members (all_law law [#result rz, ty] [dz], fn (hw, h) =>
          let val coded = andE2 h
              val r = after hi (both hi (constant hi h0) rz) (hq, hw, andE1 h)
          in go {name = decoded_run hi rz (ty, dz), quoted = decoded_run hi r (TE.value_tree coded, TE.decodes_to coded)} end)))
    (* a run for the term u, whose symbols f are replaced by their definitions: e: |- u = u' *)
    fun run_by_definition hi known e = renamed_result (sym e) (run_for hi known [] (right_side e))
    fun variable_run hi ({name, ...} : name_runs) = run_for hi [name] [] (variable (result_of name))
    fun variable_quotation_run hi (runs as {name, quoted} : name_runs) = run_by_definition hi [quoted] (allInE quotation_of_variable (#result name))

    (* ---- the term ---- *)
    fun longer_run hi (runs : name_runs) rt =
      run_by_definition hi [#name runs, #quoted runs, rt] (unfold [] (MKTDSVariableLists.longer_list (result_of (#name runs)) (result_of rt)))
    val term_is_given =
      let fun phi l w = S.is_term_of (l, w)
      in with_quotations (fn quotations => members (list_program ([], []) [] phi
           (fn (hi, _) => fn done => done (constant hi (M.tree [] A.pa_zero), member_base term_relation))
           (fn (hi, _, (rz, _, rv)) => fn done => quotations hi (rz, name_tree hy2, decoded_z) (fn runs =>
                done (longer_run hi runs rv, member_more term_relation hy2 (set_of hl2, set_of hv2) (assume (phi vl2 vv2))))),
         fn program => program_on [hx, hl] [hx] [concl decoded_x] vx (phi vl) (fn (hi, _) => fn done =>
           D.run_program hi program (both hi (constant hi h0) (input hi)) [hx, hl] [decoded_x] done))) end

    (* ---- the formula ---- *)
    fun truth_term_tree hs = let val (h, _, _) = terms_parts hs in M.code_tree (MKTDSExtensionPoints.term_code h) end        (* |- s in trees *)
    val entry_tree = M.code_tree (R.plain_is_code entry_code)
    (* the run of value_of (x, e, v), from the runs of the three terms *)
    fun value_run hi (rx, re, rv) =
      run_by_definition hi [constant hi entry_tree, rx, re, rv] (unfold [] (S.value_of (result_of rx, result_of re, result_of rv)))
    fun known_values_run hi runs rs rg =
      let val r = value_run hi (variable_quotation_run hi runs, rs, variable_run hi runs)
      in run_for hi [r, rg] [] (sy "code_and" [result_of r, result_of rg]) end
    val hs = assume (mem vs S.terms_)
    val ts = truth_term_tree hs
    val known_values_are_given =
      let
        fun phi l w = S.knows vs (l, w)
        val rel = known_relation (set_of hs)
      in with_quotations (fn quotations => members (list_program ([(hs, ts)], []) [] phi
           (fn (hi, _) => fn done => done (constant hi (M.tree [] (#base rel)), member_base rel))
           (fn (hi, rqs, (rz, _, rv)) => fn done => quotations hi (rz, name_tree hy2, decoded_z) (fn runs =>
                done (known_values_run hi runs (hd rqs) rv, member_more rel hy2 (set_of hl2, set_of hv2) (assume (phi vl2 vv2))))),
         fn program => program_on [hx, hl, hs] [hx, ts] [concl decoded_x] (pair vx vs) (phi vl) (fn (hi, rs) => fn done =>
           D.run_program hi program (both hi (List.last rs) (hd rs)) [hs, hx, hl] [decoded_x] done))) end
  end
end;
