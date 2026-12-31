(* program/mktds/mktds_listed_consistency.ML: if PA with the axioms that a program p lists is consistent, it does not prove its own consistency as one
   formula. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_listed_provability.ML";
structure MKTDSListedConsistency =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure AA = MKTDSAddedAxioms
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure OP = MKTDSOpenProvability
    structure PC = MKTDSProvabilityConditions
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure LP = MKTDSListedProvability
    structure LX = MKTDSExtensionListedProofs
    structure PR = MKTDSProgramRuns
    structure TP = MKTDSTreeProofs
    open MKTDSExtensionReflection MKTDSExtensionArithmetic MKTDSExtensionTrees MKTDSExtensionProvability
    val pa = A.pa
    val k = V "k" val vk = Var k
    val (hr, hs) = (hd R.closed_variables, List.nth (R.closed_variables, 2))
    val [r, s] = List.map A.element [hr, hs]
    val p = V "p" val vp = Var p
    val hprog = assume (mem vp MKTDSTreePrograms.programs)
    val tp = allInE PR.programs_are_trees hprog
    val assumptions = AA.conjunctions (PR.listed_axioms vp)
    val hbot = M.tree [] code_bot
  in
    val hk = assume (mem vk assumptions)
    val listed_ = allInE (allInE PR.conjunctions_have_listings hprog) hk          (* k is a tree, and some tree v lists it *)
    val tk = andE1 listed_
    val absurd_tree = M.tree [tk] (oimp vk code_bot)
    val sf = is_set [A.member_set hk] (oimp vk code_bot)
    val box = Pr.box
    (* k a conjunction of axioms that p lists. PA proves: if k --> falsity is provable in PA, falsity is provable from the axioms that p lists *)
    val passes_on =
      let
        val i = oimp vk code_bot
        val pi = box_is_plain sf
        val ps = R.over [] (LP.code_listed_provable (s, r))
        val e' = trans (cong (tree_point) (TP.is_part absurd_tree)) (point_of_tree_term [tk] i)
        val th = holds_by_implication (pi, ps) (fn h =>
          let
            val th = move provable_point e' (impE (iffE1 (box_meaning sf)) h)
            val th = members (andE2 listed_, fn (hv, hl) =>
              let
                val hs = List.map tree_point_in [tk, tp, hv]
                val ka = truth [hv, tp, tk] ("says_listed", List.map A.element [hv, tp, tk]) [hl]
                val bot_ = MKTDSExtensionProofs.true_tree hs [] MKTDSExtensionSmaller.p_bot
              in LX.from_listing hs (bot_ :: List.map OP.is_tree [tk, tp, hv]) (tree_point (A.element hv), tree_point vp, tree_point vk, MKTDSExtensionSmaller.p_bot) ka th end)
            val e = trans (OP.point_of_quotation (r, hbot)) (point_of_tree_term [] code_bot)
            val th = move (fn w => LX.listed_provable (tree_point vp, w)) (sym e) th
            val th = move (fn w => LX.listed_provable (w, MKTDSExtensionPoints.point r)) (sym (OP.point_of_quotation (s, tp))) th
            val reading_ = R.reading (R.environment_of []) (LP.code_listed_provable (s, r))
          in impE (iffE2 reading_) (renamed_to (#2 (F.sides reading_)) th) end)
        val th = (proved_by_completeness (plain_implication (pi, ps)) th)
      in OP.at_quotations (OP.for_closed [hr, hs] (impIs [OP.own (r, code_bot), OP.own (s, vp)] th)) [hbot, tp] end
    val inconsistency = LP.code_listed_provable (Pr.quotation vp, Pr.quotation code_bot)              (* "falsity is provable from the axioms that p lists" *)
    val inconsistency_is_set =
      A.member_set (allInE (allInE (OP.for_closed [hs, hr] (R.over [] (LP.code_listed_provable (s, r)))) (closed_number (quotation_number tp))) (closed_number (quotation_number hbot)))
    val listed_theory_does_not_prove_consistency =     (* p in programs, if the theory is consistent *)
      let val h = assume (consistent (PR.listed_theory vp))
      in allInI (V "p") MKTDSTreePrograms.programs (impI (concl h)
           (PC.second_incompleteness_over_arithmetic {theory = PR.listed_theory vp, assumptions = assumptions, inconsistency = inconsistency}
              {consistent = h, inconsistency_is_set = inconsistency_is_set, proved_from = PR.proved_from_listed_axioms, k = k, h_k = hk, passes_on = passes_on})) end
  end
end;
