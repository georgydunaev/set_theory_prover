(* program/mktds/mktds_partial_truth.ML: Peano arithmetic proves for each sentence c of level n: truth_definition(n) says of the number of c what c says.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md. *)
use "mktds/mktds_extension_definable_truth.ML";
structure MKTDSPartialTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure W = MKTDSTheoryTowers
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSExtensionAssignments MKTDSExtensionMatching
         MKTDSExtensionSentences MKTDSTruthDefinitions MKTDSExtensionTruthClauses MKTDSExtensionDefinableTruth
    val (c, n, r, t) = (V "c", V "n", V "r", V "t")
    val [vc, vn, vr, vt] = List.map Var [c, n, r, t]
    val omega = W.omega
    val shown = MKTDSFreshNames.given_consistency
    fun by_completeness hc th = MKTDSExtensionProvability.by_completeness hc th
  in
    (* The assignment without entries. It gives 0 to each variable. *)
    val () = define_term ("no_assignment", [], F.pa_pair (A.succ A.pa_zero) (F.pa_pair (A.succ A.pa_zero) A.pa_zero))
    val () = define_term ("code_says_true", ["t", "r"], sy "code_true_at" [vt, F.pa_pair vr (sy "no_assignment" [])])
    val () = constructors := !constructors @ ["no_assignment", "code_says_true"]
    fun says_true t c = sy "code_says_true" [t, Pr.quotation c]
    val says_true_is_plain =          (* t a formula, r a closed term *)
      let val ht = assume (mem vt R.plain_codes)
      in allInI t R.plain_codes (allInI r E.closed_terms (E.given [A.member_set (assume (mem vr E.closed_terms))] (R.over [ht] (sy "code_says_true" [vt, vr])))) end
    val says_true_meaning =           (* in h, for a tree c: says_true(t, c) holds <-> t holds at the pair of the number of c and no assignment *)
      let
        val ht = assume (mem vt R.plain_codes)
        val hc = assume (mem vc M.trees)
        val i = R.reading (R.environment_of []) (sy "code_says_true" [vt, vr])
        val r_closed = assume (mem vr E.closed_terms)
        val i = E.given [A.member_set r_closed] i
        val q = closed_number (quotation_number hc)
        val th = allInE (allInI r E.closed_terms i) q
      in allInI t R.plain_codes (impI (concl h_uniform) (allInI c M.trees
           (move (fn w => iff (R.holds (says_true vt vc) zero) (holds_at vt (R.point_pair w nothing_assigned))) (sym (is_tree_point vc)) th))) end
    val truth_in_extensions =         (* in h: truth_definition(n) says of a sentence c of level n what c says *)
      let
        val hn = assume (mem vn omega)
        val hc = assume (mem vc (level vn))
        val h_sentence = assume (sentence vc)
        val code_ = R.plain_is_code (allInE (open_def (allInE levels_are_plain hn)) hc)
        val both = allInE truth_is_defined hn
        val i1 = allInE (impE (allInE says_true_meaning (allInE truth_definitions_are_plain hn)) (andE1 both)) (M.code_tree code_)
        val i2 = truth_of (andE2 both) hc all_zero_is_given (point [] nothing_assigned)
        val i3 = impE (allInE sentences_hold code_) h_sentence
        val i4 = R.holds_is_member code_
        val i = F.iff_trans (F.iff_trans i1 i2) (F.iff_trans i3 (iffI (iffE2 i4) (iffE1 i4)))
      in allInI n omega (allInI c (level vn) (impI (concl h_sentence) i)) end

    (* ---- in Peano arithmetic ---- *)
    fun said_plain hn hc = allInE (allInE says_true_is_plain (allInE truth_definitions_are_plain hn))
          (closed_number (quotation_number (M.code_tree (R.plain_is_code (allInE (open_def (allInE levels_are_plain hn)) hc)))))
    (* |- PA proves c, from |- c in plain_codes and |- c holds in h *)
    fun proved hc th = by_completeness (R.plain_is_code hc) (impE (iffE1 (R.holds_is_member (R.plain_is_code hc))) th)
    (* what a connective says, for formulas over the plain names *)
    fun meaning th hs = impE (allE zero (List.foldl (fn (h, th) => allInE th (R.plain_is_code h)) th hs)) R.none_for_all
    val truth_definition_is_correct =               (* PA proves: c is true <-> c, for each sentence c of level n *)
      let
        val hn = assume (mem vn omega)
        val hc = assume (mem vc (level vn))
        val h_sentence = assume (sentence vc)
        val (ha, hb) = (said_plain hn hc, allInE (open_def (allInE levels_are_plain hn)) hc)
        val (a, b) = (element ha, element hb)
        val (p, q) = (oimp a b, oimp b a)
        fun plain_ u = R.over [ha, hb] u
        val i = impE (allInE (allInE truth_in_extensions hn) hc) h_sentence
        val th = by [meaning R.holds_conjunction [plain_ p, plain_ q], meaning R.holds_implication [ha, hb], meaning R.holds_implication [hb, ha], i]
              (R.holds (sy "code_and" [p, q]) zero)
        val c' = code_iff a b
        val th = proved (plain_ c') (move (fn w => R.holds w zero) (sym (R.definition c')) th)
      in shown (allInI n omega (allInI c (level vn) (impI (concl h_sentence) th))) end
    val falsity_has_each_level =
      let val plain_bot = R.over [] code_bot
          val atom = A.into_class (code_bot, sy "atomic_formulas" []) (A.member_set plain_bot) (fn goal => case goal of
                Node (_, _, [_, Node (_, _, [_, q])]) => andI2 plain_bot (orI1 q (refl code_bot)) | _ => raise MKTDS "falsity_has_each_level")
          fun step hn h = allInE (open_def (allInE levels_grow hn)) h
      in allInI n omega (W.natural_induction (n, mem code_bot (level vn)) (move (mem code_bot) (sym levels_begin) atom) step (assume (mem vn omega))) end
    val falsity_is_a_sentence =
      let val y = V "y" val hy = assume (mem (Var y) A.names)
      in close_def_with [y] (sentence code_bot) (allInI y A.names (F.absent_of [A.member_set hy] [] (Var y) code_bot)) end
    val falsity_is_never_true =                     (* PA proves for each n: falsity is not true *)
      let
        val hn = assume (mem vn omega)
        val hc = allInE falsity_has_each_level hn
        val ha = said_plain hn hc
        val i = impE (allInE (allInE truth_in_extensions hn) hc) falsity_is_a_sentence
        val c' = oneg (element ha)
        val no = impE (allE zero R.holds_falsity) R.none_for_all
        val th = proved (R.over [ha] c') (by [meaning R.holds_negation [ha], i, no] (R.holds c' zero))
      in shown (allInI n omega th) end
  end
end;
