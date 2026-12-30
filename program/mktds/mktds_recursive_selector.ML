(* program/mktds/mktds_recursive_selector.ML: the selector for the consistency of PA is primitive recursive: one program gives for each numeral n the least
   proof in PA of "n is no proof of falsity". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_search_programs.ML";
structure MKTDSRecursiveSelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSSearchSentences MKTDSClosedInstances MKTDSProofBounds MKTDSSearchPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    val (succ, zero_) = (A.succ, A.pa_zero)
    fun wrong _ = raise MKTDS "recursive_selector"
    val [n', t', y1, y2] = List.map V ["n1", "t1", "y1", "y2"]
    val [vn, vt, v1, v2] = List.map Var [n', t', y1, y2]
    val [hn, ht, h1, h2] = List.map (fn v => assume (mem v numerals)) [vn, vt, v1, v2]
    val [hx, ha, hb, hu] = List.map (assume o is_tree) [vx, va, vb, vu]
    fun tree_of h = allInE T.numerals_are_trees h
    val h0 = M.tree [] zero
    val closed = E.closed_numeral
    val quotation = Pr.quotation
    val quotation_closed = fn h => MKTDSExtensionTrees.closed_number (MKTDSExtensionTrees.quotation_number h)
  in
    (* ---- a bound for the quotation of a tree ----
       [WHY] The number of a pair grows with the numbers of its parts, so the bound is calculated along the tree. *)
    fun quotation_equation hc h = case concl h of           (* |- quotation(c) = q, from |- (q, c) in tree_quotations *)
        Node (_, _, [Node (_, _, [q, c]), _]) =>
          let val both_ = allInE Pr.quotation_of_tree hc
          in impE (at_with [andE1 both_] [quotation c] (impE (at_with [is_set (closed_sets_of hc) q, member_set hc] [q, c] Pr.quotation_is_unique) h)) (andE2 both_) end
      | _ => wrong ()
    and closed_sets_of hc = [member_set hc]
    val quotation_of_pair =
      let val (qa, qb) = (allInE Pr.quotation_of_tree ha, allInE Pr.quotation_of_tree hb)
          val sets = [member_set ha, member_set hb, andE1 qa, andE1 qb]
          val h = MKTDSJudgements.quotation_of_pair sets (andE2 qa, andE2 qb)
          val hc = M.tree [ha, hb] (pair va vb) val both_ = allInE Pr.quotation_of_tree hc
          val q = case concl h of Node (_, _, [Node (_, _, [q, _]), _]) => q | _ => wrong ()
      in impE (at_with [andE1 both_] [quotation (pair va vb)] (impE (at_with (List.map (is_set sets) [q, pair va vb]) [q, pair va vb] Pr.quotation_is_unique) h)) (andE2 both_) end
    val one_ = succ zero_
    val h_one = tree_of (E.succ_numeral E.zero_numeral)
    fun has_size t w = conj (mem w numerals) (shows (sy "code_at_most" [quotation t, w]))
    val leaf_sizes =
      let val xw = A.variable (hd (first_names 1))
          val itself = sentence 1 (sy "code_at_most" [xw, xw]) (fn (hs, _) => fn q => MKTDSExtensionArithmetic.renamed_to q (MKTDSExtensionArithmetic.at_points MKTDSExtensionOrder.most_itself hs))
          val first = sentence 1 (sy "code_at_most" [zero_, xw]) (fn (hs, _) => fn q => MKTDSExtensionArithmetic.renamed_to q (MKTDSExtensionArithmetic.at_points MKTDSExtensionOrder.zero_is_most hs))
          val c1 = closed (E.succ_numeral E.zero_numeral)
          fun leaf (hc, member_, th) = (hc, move (fn w => shows (sy "code_at_most" [w, one_])) (sym (quotation_equation hc member_)) (shown_instance th [c1] []))
      in [leaf (h0, MKTDSJudgements.quotation_of_zero, first), leaf (M.tree [] (one zero), MKTDSJudgements.quotation_of_one, itself)] end
  end
end;
