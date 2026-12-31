(* program/mktds/mktds_contentual_proofs.ML: a proof of falsity is excluded by truth: Section 3 of S. Artemov, arXiv:2403.12272, for a given proof u.
   Peano arithmetic proves that what u proves is true, in the sense of a truth definition, and that falsity is not. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md. *)
use "mktds/mktds_partial_truth.ML";
use "mktds/mktds_extension_conclusions.ML";
structure MKTDSContentualProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure W = MKTDSTheoryTowers
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionNumerals MKTDSExtensionOpenFormulas MKTDSExtensionAssignments
         MKTDSExtensionMatching MKTDSExtensionSentences MKTDSTruthDefinitions MKTDSExtensionTruthClauses MKTDSExtensionDefinableTruth MKTDSPartialTruth
    val (c, n, r, t, u) = (V "c", V "n", V "r", V "t", V "u")
    val [vc, vn, vr, vt, vu] = List.map Var [c, n, r, t, u]
    val omega = W.omega
    val y_ = F.y_
    val shown = MKTDSFreshNames.given_consistency
  in
    (* "each formula of which r is a proof is true, by the formula t" *)
    val () = define_term ("code_proves_truth", ["t", "r"],
      A.forall y_ (oimp (code_is_proof_of (vr, A.variable y_)) (sy "code_says_true" [vt, A.variable y_])))
    val () = constructors := !constructors @ ["code_proves_truth"]
    fun proves_truth t u = sy "code_proves_truth" [t, Pr.quotation u]
    val proves_truth_is_plain =          (* t a formula, r a closed term *)
      let val ht = assume (mem vt R.plain_codes)
      in allInI t R.plain_codes (allInI r E.closed_terms (E.given [A.member_set (assume (mem vr E.closed_terms))] (R.over [ht] (sy "code_proves_truth" [vt, vr])))) end
    fun truth_formula hn hu = allInE (allInE proves_truth_is_plain (allInE truth_definitions_are_plain hn)) (closed_number (quotation_number hu))
    (* |- PA proves c, from |- c in plain_codes and |- c holds in h *)
    fun proved hc th = shown (by_completeness (R.plain_is_code hc) (impE (iffE1 (R.holds_is_member (R.plain_is_code hc))) th))
    (* |- c holds in h, from |- PA proves c *)
    fun held hc th = impE (iffE2 (R.holds_is_member (R.plain_is_code hc))) (P.theorem_in (R.plain_is_code hc) th)
    (* what a formula c says in h, if the numbers of the trees hs are put for its closed terms rs *)
    val [hr, hr'] = List.take (R.closed_variables, 2)
    val r' = element hr'
    fun reading_at c rs hs =
      let val i = E.given (List.map A.member_set rs) (R.reading (R.environment_of []) c)
          fun name h = case element h of Var x => x | _ => raise MKTDS "reading_at"
          val th = List.foldl (fn (ht, th) => allInE th (closed_number (quotation_number ht))) (List.foldr (fn (hr, th) => allInI (name hr) E.closed_terms th) i rs) hs
          (* the point of a tree instead of the point of its quotation *)
          fun with_point old w q = if q = old then w else case q of Node (f, xs, qs) => Node (f, xs, List.map (with_point old w) qs) | _ => q
          fun pointed (ht, th) = let val t = element ht in move (fn w => with_point (P.point (Pr.quotation t)) w (concl th)) (sym (is_tree_point t)) th end
      in List.foldl pointed th hs end
    fun truth_meaning hn hu =            (* in h: truth_definition(n) is true of each formula that u proves, as a statement about points *)
      let val i = reading_at (sy "code_proves_truth" [vt, element hr]) [hr] [hu]
          val i = allInE (allInI t R.plain_codes (impI (concl h_uniform) i)) (allInE truth_definitions_are_plain hn)
      in impE i (andE1 (allInE truth_is_defined hn)) end
    fun truth_at hn tc =                 (* in h: what "the tree c is true" says about points *)
      allInE (impE (allInE says_true_meaning (allInE truth_definitions_are_plain hn)) (andE1 (allInE truth_is_defined hn))) tc
    fun true_point hn w = holds_at (truth_definition (element hn)) (R.point_pair w nothing_assigned)

    (* The proof of the paper: the formula c that u proves holds, so truth_definition(n) says that it is true; and u proves no other formula. *)
    val what_a_proof_proves_is_true =
      let
        val (hn, hu, hc) = (assume (mem vn omega), assume (mem vu M.trees), assume (mem vc (level vn)))
        val (h_sentence, hp) = (assume (sentence vc), assume (proof vu vc A.pa))
        val code_ = R.plain_is_code (allInE (open_def (allInE levels_are_plain hn)) hc)
        val tc = M.code_tree code_
        val meaning = truth_meaning hn hu
        val true_ = impE (iffE2 (impE (allInE (allInE truth_in_extensions hn) hc) h_sentence)) (impE (iffE2 (R.holds_is_member code_)) (P.theorem_in code_ (proves_intro hp)))
        val true_ = impE (iffE1 (truth_at hn tc)) true_
        val j = ("says_proof", [vu, vc])
        val own = move is_true (point_of_tree_term [hu, tc] (J.says j)) (allInE truths_are_true (J.state j [hu, tc, hp]))
        val one = impE (at_points MKTDSExtensionConclusions.proof_has_one_conclusion [tree_point_in hu, tree_point_in tc]) own
        val th = impE (iffE2 meaning) (let val z = fresh () val hz = point_of (Var z)
              val h = assume (proves_point (tree_point vu, Var z))
              val e = impE (at_points one [hz]) h
            in renamed_to (right_side_of meaning) (allInI z points (impI (concl h) (move (true_point hn) (sym e) true_))) end)
      in allInI n omega (allInI c (level vn) (allInI u M.trees (impIs [concl h_sentence, concl hp] (proved (truth_formula hn hu) th)))) end
    (* "u is no proof of falsity": falsity is not true, so u, which proves only what is true, does not prove it *)
    val hbot = M.tree [] code_bot
    fun no_proof_of_falsity u = oneg (code_is_proof_of (Pr.quotation u, Pr.quotation code_bot))
    val truth_excludes_falsity =
      let
        val (hn, hu) = (assume (mem vn omega), assume (mem vu M.trees))
        val h_true = assume (proves A.pa (proves_truth (truth_definition vn) vu))
        val c = oneg (code_is_proof_of (element hr, r'))
        val all_true = impE (iffE1 (truth_meaning hn hu)) (held (truth_formula hn hu) h_true)
        val hp = assume (proves_point (tree_point vu, tree_point code_bot))
        val bot_true = impE (iffE2 (truth_at hn hbot)) (impE (allInE all_true (tree_point_in hbot)) hp)
        val bot_formula = said_plain hn (allInE falsity_has_each_level hn)
        val no = impE (iffE1 (impE (allE zero (allInE R.holds_negation (R.plain_is_code bot_formula))) R.none_for_all))
              (held (R.over [bot_formula] (oneg (element bot_formula))) (allInE falsity_is_never_true hn))
        val th = impE (iffE2 (reading_at c [hr, hr'] [hu, hbot])) (notI (concl hp) (notE no bot_true))
        val quoted = List.map (fn h => closed_number (quotation_number h)) [hu, hbot]
        val plain_ = List.foldl (fn (h, th) => allInE th h)
              (allInI (V "r") E.closed_terms (allInI (case r' of Var x => x | _ => raise MKTDS "r'") E.closed_terms (E.given (List.map A.member_set [hr, hr']) (R.over [] c)))) quoted
      in allInI n omega (allInI u M.trees (impI (concl h_true) (proved plain_ th))) end
    val proof_is_no_proof_of_falsity =     (* the selector: from u a proof in PA that u is no proof of falsity *)
      let
        val (hn, hu, hc) = (assume (mem vn omega), assume (mem vu M.trees), assume (mem vc (level vn)))
        val hs = [assume (sentence vc), assume (proof vu vc A.pa)]
        val true_ = impEs (allInE (allInE (allInE what_a_proof_proves_is_true hn) hc) hu) hs
      in allInI n omega (allInI c (level vn) (allInI u M.trees (impIs (List.map concl hs) (impE (allInE (allInE truth_excludes_falsity hn) hu) true_)))) end
  end
end;
