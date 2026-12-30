(* program/mktds/mktds_quotation_sizes.ML: a program gives a bound for the size of the quotation of a tree. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_search_programs.ML";
structure MKTDSQuotationSizes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTableContexts MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSSearchSentences MKTDSClosedInstances MKTDSProofBounds MKTDSSearchPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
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
          in impE (at_with [andE1 both_] [quotation c] (impE (at_with [is_set [] q, member_set hc] [q, c] Pr.quotation_is_unique) h)) (andE2 both_) end
      | _ => wrong ()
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
    val sizes =                     (* one program gives for (∅, u) a numeral that PA proves to be at least the quotation of u *)
      members (function_program [h1, h2] pair_term, fn pair_program =>
      members (exists_program [hx, ha, hb, h1, h2] [concl (assume (shows (sy "code_at_most" [quotation va, v1]))), concl (assume (shows (sy "code_at_most" [quotation vb, v2])))]
                 (pair (pair vx (pair va vb)) (pair v1 v2)) (has_size (pair va vb)) (fn (hi, [_, _, _, r1, r2]) => (fn done =>
                   with_function hi pair_program pair_term [(r1, h1), (r2, h2)] (fn ((rw, hw), e) =>
                     let val th = shown_instance pair_is_bounded [quotation_closed ha, closed h1, quotation_closed hb, closed h2, closed hw]
                                    [assume (shows (sy "code_at_most" [quotation va, v1])), assume (shows (sy "code_at_most" [quotation vb, v2])), e]
                     in done (rw, andI2 hw (move (fn w => shows (sy "code_at_most" [w, element hw])) (sym quotation_of_pair) th)) end)) | _ => wrong), fn (hk, k_law) =>
        let
          val first = constant h0 h_one
          val both_ = (#program first, hk)
          val hp = T.program 6 [#program first, hk]
          val p = element hp
          fun claim t = gives_w p (pair zero t) (has_size t)
          fun leaf (hc, size) l =
            let val c = #computes (constant (M.tree [h0, hc] (pair zero (element hc))) h_one)
            in gives_result p (pair zero (element hc)) (has_size (element hc))
                 (h_one, recursion_at_leaf both_ (h0, hc) l (h_one, c), andI2 (E.succ_numeral E.zero_numeral) size) end
          fun node (hs, k1) (ht, k2) = members (k1, fn (hy1, c1) => members (k2, fn (hy2, c2) =>
            let val (n1, n2) = (andE1 (andE2 c1), andE1 (andE2 c2))
                val t = pair (element hs) (element ht)
            in members (all_law k_law [h0, hs, ht, n1, n2] [andE2 (andE2 c1), andE2 (andE2 c2)], fn (hw, c) =>
                 gives_result p (pair zero t) (has_size t) (hw, recursion_at_pair both_ (h0, hs, ht) (hy1, andE1 c1) (hy2, andE1 c2) (hw, andE1 c), andE2 c)) end))
          val [leaf0, leaf1] = leaf_sizes
          fun fact (h, SOME k) = (h, k) | fact _ = wrong ()
          val th = E.induction ("isTreeClosed", trees, u, claim)
                [(0, fn _ => M.tree [] zero, fn _ => leaf leaf0 T.zero_leaf), (0, fn _ => M.tree [] (one zero), fn _ => leaf leaf1 T.one_leaf),
                 (2, fn hs => M.tree hs (pair (element (hd hs)) (element (List.last hs))), fn ps => node (hd ps) (List.last ps))]
        in exInI (V "k") (all_in u trees (gives_w (Var (V "k")) (pair zero vu) (has_size vu))) hp th end))
  end
end;
