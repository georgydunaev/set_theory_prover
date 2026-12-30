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
    fun arithmetic_proves c = E.shows c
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
    (* |- a <-> b in h, for formulas a and b with |- (a holds <-> b holds) *)
    fun iff_in (ha, hb) i =
      let val c = code_iff (element ha) (element hb)
          val (ca, cb) = (R.plain_is_code ha, R.plain_is_code hb)
          val none = R.none_for_all
          fun use th hs = impE (allE zero (List.foldl (fn (h, th) => allInE th h) th hs)) none
          fun code_ u = R.plain_is_code (R.over [ha, hb] u)
          val (p, q) = (oimp (element ha) (element hb), oimp (element hb) (element ha))
          val th = by [use R.holds_conjunction [code_ p, code_ q], use R.holds_implication [ca, cb], use R.holds_implication [cb, ca], i] (R.holds c zero)
      in impE (iffE1 (R.holds_is_member (code_ c))) th end
    val truth_definition_is_correct =
      let
        val hn = assume (mem vn omega)
        val hc = assume (mem vc (level vn))
        val h_sentence = assume (sentence vc)
        val plain_ = allInE (open_def (allInE levels_are_plain hn)) hc
        val code_ = R.plain_is_code plain_
        val tree_ = M.code_tree code_
        val ht = allInE truth_definitions_are_plain hn
        val both = allInE truth_is_defined hn
        val q = closed_number (quotation_number tree_)
        val said_plain = allInE (allInE says_true_is_plain ht) q
        val i1 = allInE (impE (allInE says_true_meaning ht) (andE1 both)) tree_
        val i2 = truth_of (andE2 both) hc all_zero_is_given (point [] nothing_assigned)
        val i3 = impE (allInE sentences_hold code_) h_sentence
        val i4 = R.holds_is_member code_
        val i = F.iff_trans (F.iff_trans i1 i2) (F.iff_trans i3 (iffI (iffE2 i4) (iffE1 i4)))
        val formula = code_iff (element said_plain) vc
        val th = by_completeness (R.plain_is_code (R.over [said_plain, plain_] formula)) (iff_in (said_plain, plain_) i)
      in shown (allInI n omega (allInI c (level vn) (impI (concl h_sentence) th))) end
  end
end;
