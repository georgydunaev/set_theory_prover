(* program/mktds/mktds_set_consistency.ML: if ZF with the numbers of PA, set_theory, is consistent, it does not prove its own consistency as one formula.
   The argument. Set_theory proves a formula only if PA proves it from one conjunction k of the axioms for sets. If set_theory proved its consistency, PA
   would prove k --> "k is not refutable in PA", since PA proves that set_theory refutes what k refutes; so by the theorem of Loeb PA would refute k, and
   set_theory would prove falsity (generated_consistency_unprovable in mktds_provability_logic.mktds).
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_set_theory.ML.dev.md. *)
use "mktds/mktds_set_provability.ML";
structure MKTDSSetConsistency =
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
    structure SP = MKTDSSetProvability
    structure SX = MKTDSExtensionSetProofs
    structure ST = MKTDSSetTheory
    structure TP = MKTDSTreeProofs
    open MKTDSExtensionReflection MKTDSExtensionArithmetic MKTDSExtensionTrees MKTDSExtensionProvability
    val pa = A.pa
    val k = V "k" val vk = Var k
    val hr = hd R.closed_variables val r = A.element hr
    val hbot = MKTDSJudgements.falsity_tree
  in
    val assumptions_are_trees =          (* each conjunction of axioms for sets is a tree *)
      let val tr = fn u => mem u M.trees
      in allE ST.coded_axioms (allI (V "z") (impI (sub (Var (V "z")) M.trees) (let val h = assume (sub (Var (V "z")) M.trees) in
           AA.conjunction_induction tr (M.tree [] AA.code_true, fn m => allInE (open_def h) m, fn (_, ta) => fn (_, tb) => M.tree [ta, tb] (AA.both (A.element ta) (A.element tb))) end))) end
    val hk = assume (mem vk ST.assumptions)
    val tk = allInE (impE assumptions_are_trees (close_def_with [x] (sub ST.coded_axioms M.trees) (allInI x ST.coded_axioms (andE1 (A.out_of (assume (mem vx ST.coded_axioms))))))) hk
    val absurd_tree = M.tree [tk] (oimp vk code_bot)
    val sf = is_set [A.member_set hk] (oimp vk code_bot)
    val box = Pr.box
    (* k a conjunction of axioms for sets. PA proves: if k --> falsity is provable in PA, falsity is provable in set_theory *)
    val passes_on =
      let
        val i = oimp vk code_bot
        val pi = box_is_plain sf
        val ps = R.over [] (SP.code_set_provable r)
        val e' = trans (cong (tree_point) (TP.is_part absurd_tree)) (point_of_tree_term [tk] i)
        val th = holds_by_implication (pi, ps) (fn h =>
          let
            val th = move provable_point e' (impE (iffE1 (box_meaning sf)) h)
            val hs = [tree_point_in tk]
            val ka = truth [tk] ("says_assumption", [vk]) [hk]
            val bot_ = MKTDSExtensionProofs.true_tree hs [] MKTDSExtensionSmaller.p_bot
            val th = SX.from_assumption hs [OP.is_tree tk, bot_] (tree_point vk, MKTDSExtensionSmaller.p_bot) ka th
            val e = trans (OP.point_of_quotation (r, hbot)) (point_of_tree_term [] code_bot)
            val reading_ = R.reading (R.environment_of []) (SP.code_set_provable r)
          in impE (iffE2 reading_) (renamed_to (#2 (F.sides reading_)) (move SX.set_provable (sym e) th)) end)
        val th = proved_by_completeness (plain_implication (pi, ps)) th
      in OP.at_quotations (OP.for_closed [hr] (impI (OP.own (r, code_bot)) th)) [hbot] end
    val inconsistency = SP.code_set_provable (Pr.quotation code_bot)                                (* "falsity is provable in set_theory" *)
    val inconsistency_is_set = A.member_set (allInE (OP.for_closed [hr] (R.over [] (SP.code_set_provable r))) (closed_number (quotation_number hbot)))
    val set_theory_does_not_prove_consistency =     (* if set_theory is consistent *)
      let val h = assume (consistent ST.set_theory)
      in impI (concl h) (PC.second_incompleteness_over_arithmetic {theory = ST.set_theory, assumptions = ST.assumptions, inconsistency = inconsistency}
           {consistent = h, inconsistency_is_set = inconsistency_is_set, proved_from = ST.proved_from_assumptions, k = k, h_k = hk, passes_on = passes_on}) end
  end
end;
