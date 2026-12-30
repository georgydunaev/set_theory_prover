(* program/mktds/mktds_proof_bounds.ML: PA has a proof of a at the numeral of n that is at most b, for proofs that are known as trees.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_truth_sentences.ML";
use "mktds/mktds_closed_instances.ML";
use "mktds/mktds_search_sentences.ML";
structure MKTDSProofBounds =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProofContexts
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionReflection MKTDSExtensionTrees MKTDSExtensionProvability MKTDSOpenProvability MKTDSTruthSentences MKTDSSearchSentences MKTDSClosedInstances
    val (element, member_set) = (A.element, A.member_set)
    fun wrong _ = raise MKTDS "proof_bounds"
  in
    val shows = E.shows
    val ha = assume (mem va M.trees)
    val hu = assume (mem vu M.trees)
    val hm = assume (mem r' A.numerals)           (* the numeral n; its name is r', which the theorems about points know as a closed term *)
    val tm = allInE MKTDSTreePrograms.numerals_are_trees hm
    fun at_name a n = sy "code_for_term" [a, n]
    (* a, u in trees, n a numeral, r and s the quotations of a and u. if u is a proof of a at n, PA proves this *)
    val real_proof =
      let
        val p = assume (proof vu (at_name va r') A.pa)
        val said_ = truth [hu, ha, tm] ("says_proof", [vu, at_name va r']) [p]
        val e1 = point_of_quotation (s, hu) val e2 = point_of_quotation (r, ha)
        val (_, th) = MKTDSExtensionNumeralSums.by_points (proof_is same r' s) (fn q => intro_at q (fn q => case q of
              Node (_, [x], [_, p]) =>
                let val hq = tree_point_in tm
                    val th = move (fn w => proves_point (tree_point vu, symbol "code_for_term" [w, tree_point r'])) (sym e2) said_
                    val th = move (fn w => proves_point (w, symbol "code_for_term" [P.point r, tree_point r'])) (sym e1) th
                in renamed_to q (exInI x p hq (renamed_to (put [] (tree_point r') x p) (andI2 (allInE numeral_of_number hm) th))) end
            | _ => wrong ()))
      in th end
    (* ---- instances of theorems of PA, as theorems ----
       th: |- PA proves "for all y1 ... yn, if p1, ..., then c"; hs: |- the terms for the yi are closed; given_: |- PA proves p1, ... for these terms *)
    fun in_pa_known sets q parts_ = A.in_pa sets q (List.foldl (fn (h, t) => App (t, Known h)) (Known (hd parts_)) (tl parts_))
    val closed_sets = List.map member_set R.closed_variables
    fun conclusion_of h = case concl h of Node (_, _, [_, c]) => c | _ => wrong ()
    fun shown_instance (_, th) hs given_ =
      let
        val sets = List.map member_set hs @ closed_sets
        fun modus h1 h2 = case conclusion_of h1 of Node ("code_imp", _, [_, b]) => in_pa_known sets b [h1, h2] | _ => wrong ()
        fun shown_ (Ax h) = impE (at_with [is_set sets (case concl h of Node (_, _, [q, _]) => q | _ => wrong ())] [A.pa, case concl h of Node (_, _, [q, _]) => q | _ => wrong ()] proves_axiom) h
          | shown_ (Mp (s, t)) = modus (shown_ s) (shown_ t)
          | shown_ (Th (_, _, h)) = h
          | shown_ _ = wrong ()
        val h = shown_ (closed_instance [] (Th (th, th, th), conclusion_of th) hs)
      in List.foldl (fn (g, h) => modus h g) h given_ end
  end
end;
