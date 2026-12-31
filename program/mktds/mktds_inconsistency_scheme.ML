(* program/mktds/mktds_inconsistency_scheme.ML: Proposition 3 (i) of S. Artemov, arXiv:2403.12272, for Peano arithmetic itself, PA, without hypotheses:
   PA proves each instance of "n is no proof that falsity is provable", but not the scheme. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md, "The scheme that has only instances". *)
use "mktds/mktds_consistency_selector.ML";
use "mktds/mktds_numeral_sentences.ML";
use "mktds/mktds_sentence_programs.ML";
use "mktds/mktds_recursive_selector.ML";
use "mktds/mktds_true_provability.ML";
structure MKTDSInconsistencyScheme =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumeralPrograms MKTDSTruthSentences MKTDSFunctionPrograms MKTDSTruthPrograms
         MKTDSNumeralSentences MKTDSSentencePrograms MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure CS = MKTDSConsistencySelector
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticModel
    structure OP = MKTDSOpenProvability
    structure PC = MKTDSProvabilityConditions
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure SP = MKTDSSelectorProofs
    structure TP = MKTDSTreeProofs
    structure Y = MKTDSExtensionNumeralSums
    open MKTDSDecisionPrograms MKTDSExtensionArithmetic MKTDSExtensionProofs MKTDSExtensionReflection MKTDSExtensionProvability MKTDSExtensionTrees MKTDSExtensionOpenFormulas
    open MKTDSExtensionTuples.Words
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    val shows = E.shows
    fun wrong _ = raise MKTDS "inconsistency_scheme"
    val [hr, hr'] = List.take (R.closed_variables, 2)
    val [r, r'] = List.map element [hr, hr']
    fun quotation ht = Pr.quotation (element ht)
    fun closed_quotation ht = closed_number (quotation_number ht)
    val hbot = M.tree [] code_bot
    val (falsity_statement, no_proof_of_falsity) = (MKTDSRecursiveSelector.falsity_statement, MKTDSRecursiveSelector.no_proof_of_falsity)
  in
    (* ---- PA is right about provability: if it proves "a is provable", it proves a ---- *)
    val proved_provability_is_right =
      let
        val ha = assume (mem va trees)
        val h = assume (shows (Pr.provable (quotation ha)))
        val said = Pr.provable (quotation ha)
        val true_ = impE (allE zero (impE (allE said N.arithmetic_is_sound) h)) N.empty_assignment
        val law = impE (allE zero MKTDSTrueProvability.true_provability_is_proved) N.empty_assignment
      in allInI a trees (impI (concl h) (impE (allInE law ha) true_)) end
    val falsity_is_not_provable =        (* PA does not prove "falsity is provable" *)
      let val h = assume (shows (Pr.provable (quotation hbot)))
      in notI (concl h) (notE (open_def_with [] N.arithmetic_is_consistent) (impE (allInE proved_provability_is_right hbot) h)) end

    (* ---- the instances ----
       n is a numeral. [WHY] "for all x, if x = n, x is no proof": the numeral stands in an equation only, as in mktds_truth_sentences.ML *)
    val () = define_term ("code_no_proof_at", ["n", "r"], A.forall MKTDSArithmeticFormulas.n_ (oimp (A.equal xn (Var (V "n"))) (oneg (code_is_proof_of (xn, vr)))))
    fun no_proof_at n s = sy "code_no_proof_at" [n, s]
    val [xw, xt] = List.map A.variable (first_names 2)
    val a_true_number_is_a_proof = by_values 2 (oimp (value_is [xw] falsity_statement xt) (oimp (is_true xt) (Pr.provable r')))
          (fn (hn :: _, [e, h]) => (fn q => renamed_to q (provable_by hn (move MKTDSExtensionTruths.is_true (sym e) h))) | _ => wrong)
    val unprovable_is_instance_provable_in_arithmetic =       (* a tree a that PA does not prove: for each numeral n, PA proves "n is no proof of a" *)
      let
        val ha = assume (mem va trees)
        val no = assume (neg (shows va))
        val hn = assume (mem vn numerals)
        val hi = allInE MKTDSTreePrograms.numerals_are_trees hn
        val whole = no_proof_at vn r'
        val goal = shows whole
        val own_ = assume (eq r' (quotation ha))
        fun named th = move shows (sym (unfold (body_variables whole) whole)) th
        val th = members (function_program [hn] falsity_statement, fn f_ => members (numbers_are_decided, fn decides =>
              with_function hi f_ falsity_statement [(input hi, hn)] (fn ((rt, ht), value_) => run_program hi decides rt [ht] [] (fn (rw, w) =>
                let fun law th f k = shown_instance th (List.map E.closed_numeral [hn, ht]) [value_, shown_at_nothing [ht] (f (element ht)) k]
                in by_choice hi rw w
                     (fn (_, _, _, k) => raa goal (notE no (impE (allInE proved_provability_is_right ha)
                           (move (fn w => shows (Pr.provable w)) own_ (law a_true_number_is_a_proof is_true k)))))
                     (fn (_, _, _, k) => named (law no_proof_of_falsity is_untrue k)) end))))
        val th = OP.for_closed R.closed_variables (impI (concl own_) (E.given [member_set (R.over [] (Pr.provable r'))] th))
        val zero_ = E.closed_numeral E.zero_numeral                  (* the other closed terms do not occur *)
        val th = List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) [zero_, closed_quotation ha, zero_, zero_]
      in allInI a trees (impI (concl no) (allInI n numerals (impE th (refl (quotation ha))))) end

    (* ---- the scheme ---- *)
    val provable_falsity = Pr.provable (quotation hbot)          (* "falsity is provable" *)
    val hB = plain_tree (allInE (OP.for_closed [hr] (R.over [] (Pr.provable r))) (closed_quotation hbot))
    (* If PA proves "n_ is a proof of B" --> "falsity is provable at the numeral of n_", it proves "B is provable" --> "falsity is provable" *)
    val from_each_proof =
      let
        val h = assume (shows (oimp (code_proof_of r') (code_provable_at r)))
        val own_ = assume (eq r (quotation hbot))
        val (_, th) = Y.by_points (oimp (Pr.provable r') (Pr.provable r)) (fn q => case q of
              Node (_, _, [p1, p2]) => impI p1 (with_proof (assume p1) (fn (hf, p) =>
                let val th = impE (says_of_point (oimp (code_proof_of r') (code_provable_at r)) h hf) p
                    val e = OP.point_of_quotation (r, hbot)
                    val th = impE (at_points CS.falsity_everywhere [hf]) (move (fn w => provable_at w (element hf)) e th)
                in renamed_to p2 (move provable_point (sym e) th) end)) | _ => wrong ())
      in OP.for_closed [hr, hr'] (impIs [concl own_, concl h] th) end
    val B = element hB
    val no_proof = oneg (CS.formula_of hB)                        (* "n_ is no proof of B" *)
    val inconsistency_scheme = CS.value_box no_proof
    val inconsistency_scheme_not_provable_in_arithmetic =     (* PA does not prove: for each n, "n is no proof that falsity is provable" is provable *)
      let
        val h = assume (shows inconsistency_scheme)
        val b = CS.b
        val pe = CS.plain_formula hB
        val te = plain_tree pe
        val e = CS.formula_of hB
        val se = member_set pe
        val known_ = CS.boxed_ te (fn w => shows (oimp e w)) (OP.at_quotations (allInE CS.proofs_are_recognised hB) [hB, te])
        val both = at_with [se, is_set [] code_bot] [e, code_bot] (List.nth (parts 4 (open_def OP.open_provability_is_operator), 2))
        val fs = [CS.value_box no_proof, CS.value_box e, CS.value_box code_bot]
        val sets = [is_set [se] no_proof, se] @ List.map (fn c => allSetE (hd (parts 4 (open_def OP.open_provability_is_operator))) (is_set [se] c)) [no_proof, oimp e code_bot, e, code_bot]
        val both = up_to ["code_neg"] (shows (oimp (hd fs) (oimp (List.nth (fs, 1)) (List.nth (fs, 2))))) both
        val th = A.in_pa sets (oimp e (List.nth (fs, 2))) (Lam (e, App (App (Known both, Known h), App (Known known_, Hyp e))))
        val th = move (fn w => shows (oimp e w)) (CS.value_of_tree hbot) th
        val th = impEs (List.foldl (fn (h, th) => allInE th h) from_each_proof [closed_quotation hbot, closed_quotation hB]) [refl (quotation hbot), th]
        (* the theorem of Loeb for B *)
        val box_ = Pr.box B
        val e_box = trans (unfold (body_variables box_) box_) (cong (fn w => Pr.provable (Pr.quotation w)) (TP.is_part hB))
        val th = impE (allSetE PC.loeb_for_arithmetic (member_set hB)) (move (fn w => shows (oimp w B)) (sym e_box) th)
      in notI (concl h) (notE falsity_is_not_provable th) end
    val inconsistency_scheme_only_instances_in_arithmetic =
      andI2 inconsistency_scheme_not_provable_in_arithmetic (impE (allInE unprovable_is_instance_provable_in_arithmetic hB) falsity_is_not_provable)
  end
end;
