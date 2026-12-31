(* program/mktds/mktds_listed_consistency.ML: if PA with the axioms that a program p lists is consistent, it does not prove its own consistency as one
   formula. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_listed_provability.ML";
use "mktds/mktds_arithmetic_extensions.ML";
structure MKTDSListedConsistency =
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
    val consistency_of_assumption =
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
        val th = shown (proved_by_completeness (plain_implication (pi, ps)) th)
      in OP.at_quotations (OP.for_closed [hr, hs] (impIs [OP.own (r, code_bot), OP.own (s, vp)] th)) [hbot, tp] end
    val inconsistency = LP.code_listed_provable (Pr.quotation vp, Pr.quotation code_bot)
    val consistency = oneg inconsistency                     (* "falsity is not provable from the axioms that p lists" *)
    fun value_at_falsity () =
      let val (b, d, c) = (V "b", V "d", V "a")
          val value_ = allIs [b, d] (impI (concl OW.h_operator) (allSetI c OW.value_is))
      in at_with [is_set [] code_bot] [code_bot] (at_with [A.member_set hk] [vk] (impE (at_with [] [PC.operator, pa] value_) PC.provability_is_operator)) end
    val listed_theory_does_not_prove_consistency =     (* p in programs, if the theory is consistent *)
      let
        val T = PR.listed_theory vp
        val (i, p) = (oimp vk code_bot, inconsistency)
        val box_i = box i
        val sk = A.member_set hk
        val si = is_set [sk] i
        val s_bot = is_set [] code_bot
        val sp = A.member_set (allInE (allInE (OP.for_closed [hs, hr] (R.over [] (LP.code_listed_provable (s, r)))) (closed_number (quotation_number tp))) (closed_number (quotation_number hbot)))
        val sb = A.member_set (box_is_plain si)
        val law = impE (allE (PR.listed_axioms vp) (allE pa AA.deduction_theorem)) A.arithmetic_is_theory         (* for each set c: T proves c <-> some conjunction .. *)
        fun of_set su = case concl su of Node (_, _, [u]) => u | _ => raise MKTDS "listed_consistency"
        fun at_T u q = move (fn w => iff (proves w u) q) (sym (unfold [] T))
        fun law_at su = let val th = allSetE law su in at_T (of_set su) (#2 (F.sides th)) th end
        val extension = AX.with_axiom pa vk
        val law_k = impE (allE pa AX.deduction_theorem) A.arithmetic_is_theory
        fun in_extension su = at_with [sk, su] [vk, of_set su] law_k                                 (* PA with k proves c <-> PA proves k --> c *)
        val h = assume (consistent T)
        val no_falsity = open_def h
        val from_k =                     (* PA does not prove k --> "falsity is not provable from the axioms" *)
          let
            val given_ = assume (proves pa (oimp vk consistency))
            val th = A.in_pa [sk, sp, sb] (oimp vk (oneg box_i)) (Lam (vk, Lam (box_i, App (App (Known given_, Hyp vk), App (Known consistency_of_assumption, Hyp box_i)))))
            val th = impE (iffE2 (in_extension (is_set [sb] (oneg box_i)))) th
            val con = close_def_with [] (consistent extension)
                  (let val bad = assume (proves extension code_bot)
                       val th = impE (iffE1 (in_extension s_bot)) bad
                       val back = iffE2 (law_at s_bot)
                       val some = (case concl back of Node (_, _, [q, _]) => q | _ => raise MKTDS "listed_consistency")
                       val falsity = impE back (case some of Node (_, [x], [_, q]) => exInI x q hk th | _ => raise MKTDS "listed_consistency")
                   in notI (concl bad) (notE no_falsity falsity) end)
            val no = impE (allSetE MKTDSArithmeticExtensions.extension_does_not_prove_consistency sk) con
            val formula = (case concl no of Node (_, _, [Node (_, _, [_, q])]) => q | _ => raise MKTDS "listed_consistency")
            val e = trans (unfold [] formula) (cong oneg (trans (value_at_falsity ()) (allSetE PC.arithmetic_provability_value si)))
          in allInI k assumptions (impI (concl given_) (notE no (move (proves extension) (sym e) th))) end
        val said = assume (proves T consistency)
        val th = members (impE (iffE1 (law_at (is_set [sp] consistency))) said, fn (hk', th) => impE (allInE from_k hk') th)
      in allInI (V "p") MKTDSTreePrograms.programs (impI (concl h) (notI (concl said) th)) end
  end
end;
