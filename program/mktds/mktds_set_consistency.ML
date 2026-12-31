(* program/mktds/mktds_set_consistency.ML: if ZF with the numbers of PA, set_theory, is consistent, it does not prove its own consistency as one formula.
   The argument. Set_theory proves a formula only if PA proves it from one conjunction k of the axioms for sets. PA with k is consistent, since it proves only
   theorems of set_theory. PA proves: if set_theory is consistent, so is PA with k. So PA with k does not prove that set_theory is consistent: it would
   prove its own consistency, against the second incompleteness theorem.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_set_theory.ML.dev.md. *)
use "mktds/mktds_set_provability.ML";
use "mktds/mktds_arithmetic_extensions.ML";
structure MKTDSSetConsistency =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure AA = MKTDSAddedAxioms
    structure AX = MKTDSAddedAxiom
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure OP = MKTDSOpenProvability
    structure OW = MKTDSOperatorWithAxiom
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
    val consistency_of_assumption =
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
    val consistency = oneg (SP.code_set_provable (Pr.quotation code_bot))                            (* "falsity is not provable in set_theory" *)
    fun value_at_falsity () =
      let val (b, d, c) = (V "b", V "d", V "a")
          val value_ = allIs [b, d] (impI (concl OW.h_operator) (allSetI c OW.value_is))
      in at_with [is_set [] code_bot] [code_bot] (at_with [A.member_set hk] [vk] (impE (at_with [] [PC.operator, pa] value_) PC.provability_is_operator)) end
    val [sk, s_bot] = [A.member_set hk, is_set [] code_bot]
    val s_provable = A.member_set (allInE (OP.for_closed [hr] (R.over [] (SP.code_set_provable r))) (closed_number (quotation_number hbot)))
    val si = is_set [sk] (oimp vk code_bot)
    val extension = AX.with_axiom pa vk
    (* for |- c is a set: |- PA with k proves c <-> PA proves k --> c *)
    fun in_extension sc = case concl sc of
        Node (_, _, [c]) => at_with [sk, sc] [vk, c] (impE (allE pa AX.deduction_theorem) A.arithmetic_is_theory) | _ => raise MKTDS "in_extension"
    val h_consistent = assume (consistent ST.set_theory)
    val assumptions_are_consistent =     (* if set_theory is consistent, PA with k is consistent *)
      let
        val bad = assume (proves extension code_bot)
        val back = iffE2 (allSetE ST.proved_from_assumptions s_bot)                                  (* some k. PA proves k --> falsity, gives: set_theory proves falsity *)
        val (x, q) = (case concl back of Node (_, _, [Node (_, [x], [_, q]), _]) => (x, q) | _ => raise MKTDS "assumptions_are_consistent")
        val falsity = impE back (exInI x q hk (impE (iffE1 (in_extension s_bot)) bad))
      in impI (concl h_consistent) (allInI k ST.assumptions
           (close_def_with [] (consistent extension) (notI (concl bad) (notE (open_def h_consistent) falsity)))) end
    val assumptions_do_not_prove_consistency =      (* if set_theory is consistent, PA does not prove k --> "falsity is not provable in set_theory" *)
      let
        val box_i = box (oimp vk code_bot)          (* "PA with k proves falsity" *)
        val sb = A.member_set (box_is_plain si)
        val given_ = assume (proves pa (oimp vk consistency))
        val th = A.in_pa [sk, s_provable, sb] (oimp vk (oneg box_i)) (Lam (vk, Lam (box_i, App (App (Known given_, Hyp vk), App (Known consistency_of_assumption, Hyp box_i)))))
        val own_consistency = impE (iffE2 (in_extension (is_set [sb] (oneg box_i)))) th
        val no = impE (allSetE MKTDSArithmeticExtensions.extension_does_not_prove_consistency sk) (allInE (impE assumptions_are_consistent h_consistent) hk)
        val formula = (case concl no of Node (_, _, [Node (_, _, [_, q])]) => q | _ => raise MKTDS "assumptions_do_not_prove_consistency")
        val e = trans (unfold [] formula) (cong oneg (trans (value_at_falsity ()) (allSetE PC.arithmetic_provability_value si)))
      in impI (concl h_consistent) (allInI k ST.assumptions (notI (concl given_) (notE no (move (proves extension) (sym e) own_consistency)))) end
    val set_theory_does_not_prove_consistency =     (* if set_theory is consistent *)
      let
        val said = assume (proves ST.set_theory consistency)
        val th = members (impE (iffE1 (allSetE ST.proved_from_assumptions (is_set [s_provable] consistency))) said, fn (hk', th) =>
          notE (allInE (impE assumptions_do_not_prove_consistency h_consistent) hk') th)
      in impI (concl h_consistent) (notI (concl said) th) end
  end
end;
