(* program/mktds/mktds_recursive_selector.ML: the selector for the consistency of PA is primitive recursive: one program gives for each numeral n the least
   proof in PA of "n is no proof of falsity". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_least_proof_bounds.ML";
structure MKTDSRecursiveSelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTableContexts MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSSearchSentences MKTDSClosedInstances MKTDSProofBounds MKTDSSearchPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure SP = MKTDSSelectorProofs
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    fun wrong _ = raise MKTDS "recursive_selector"
    val [n', t', y1, y2] = List.map V ["n1", "t1", "y1", "y2"]
    val [vn, vt, v1, v2] = List.map Var [n', t', y1, y2]
    val [hn, ht, h1, h2] = List.map (fn v => assume (mem v numerals)) [vn, vt, v1, v2]
    val [hx, ha, hb, hu] = List.map (assume o is_tree) [vx, va, vb, vu]
    fun tree_of h = allInE T.numerals_are_trees h
    val closed = E.closed_numeral
    val quotation = Pr.quotation
    val quotation_closed = MKTDSExtensionTrees.quotation_closed
    open MKTDSQuotationSizes MKTDSLeastProofBounds
  in
    (* ---- the least proof ---- *)
    fun is_least_proof n t = conj (mem t numerals) (shows (least_is n t))
    val least_proofs =
      members (bounds, fn bounds_ => members (search, fn search_ =>
        exists_program [hn] [] vn (is_least_proof vn) (fn (hi, [rn]) => (fn done =>
          run_program hi bounds_ rn [hn] [] (fn (rb, b_) =>
            let val (rs, hs') = succ_run hi (rb, andE1 b_)
            in run_program hi search_ (both hi rn rs) [hn, hs'] [] (fn (rv, state) => members (state, fn (hd', h) =>
                 let fun last e flag = right hi (renamed_result e rv) (flag, tree_of hd')
                 in cases_ h (fn yes_ => done (last (andE1 yes_) hyes, andI2 hd' (andE2 yes_)))
                      (fn no_ =>            (* PA is consistent *)
                         let val r = last (andE1 no_) hno
                             val falsity = shown_instance some_below (List.map closed [hn, andE1 b_]) [andE2 no_, andE2 b_]
                         in raa (gives_w (program_of r) vn (is_least_proof vn)) (notE (open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent) falsity) end) end)) end)) | _ => wrong)))

    (* ---- the selector, without assumptions ----
       least_consistency_proof(n, t): the formula "t is the least proof of the consistency statement at n". The selector is the class of the pairs (n, t)
       for which PA proves it. *)
    val r'_value = quotation code_bot
    val r_value = quotation (oneg (MKTDSExtensionOpenFormulas.code_proof_of r'_value))
    fun with_values u = put [] r'_value (V "r'") (put [] r_value (V "r") u)
    val _ = define_term ("least_consistency_proof", ["n1", "t1"], with_values (least_is vn vt))
    fun least_proof n t = sy "least_consistency_proof" [n, t]
    val (x', y') = (V "@x", V "@y")                  (* [WHY] unusual names, so that no term put for a variable is caught *)
    val rule_ = (x', y', conjs [mem (Var x') numerals, mem (Var y') numerals, shows (least_proof (Var x') (Var y'))])
    val _ = define_term ("least_proof_selector", [], let val (x, y, p) = rule_ in pairs_with x y p end)
    val selector = sy "least_proof_selector" []
    (* |- th with the quotations for r and r'; the other closed variables are not used, and get 0 *)
    fun for_quotations th =
      let val zero_term = closed E.zero_numeral
          val tb = quotation_closed bot_tree
          val t_statement = allInE (MKTDSOpenProvability.for_closed [hr'] statement_tree) tb
          val th = MKTDSOpenProvability.for_closed MKTDSExtensionTruth.closed_variables (impIs given_quotations th)
      in impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) [quotation_closed t_statement, tb, zero_term, zero_term]) [refl r_value, refl r'_value] end
    fun as_symbol p n t th = move p (sym (unfold (body_variables (least_proof n t)) (least_proof n t))) th
    val least_proof_is_unique =     (* n, t, w numerals: PA proves both t and w to be the least proof at n, so t = w *)
      let val hw = assume (mem vw numerals)
          val hts = [assume (shows (least_is vn vt)), assume (shows (least_is vn vw))]
          val same_ = shown_instance least_is_unique (List.map closed [hn, ht, hw]) hts
          val e = eq vt vw
          val no = assume (E.shows (oneg (A.equal vt vw)))
          val th = orE2 (allInE (allInE (MKTDSArithmeticLaws.renamed E.different_numerals_refuted) ht) hw) (assume e)
                     (contradiction e [member_set (sentence_tree [ht, hw] (A.equal vt vw))] same_ no)
      in allInI n' numerals (allInI t' numerals (allInI w numerals (impIs (List.map concl hts) th))) end
    (* for the program hp of least_proofs: |- t = selector(n) is a numeral, PA proves it to be the least proof at n, and the program computes it *)
    val law_ = for_quotations least_proofs
    val unique_ = for_quotations least_proof_is_unique
    fun with_value_at law use = members (allInE (MKTDSArithmeticLaws.renamed law) hn, fn (hw, h) =>
      let
        val t = element hw val (c, h) = (andE1 h, andE2 h)
        val hs_ = [member_set hn, member_set hw]
        fun shown_at u th = as_symbol shows vn u th
        val e = SP.value_of_pairs hs_ rule_ (vn, t) (andIs [hn, andE1 h, shown_at t (andE2 h)]) (fn u => fn h' =>
              let val [_, hu, k] = parts 3 h'
                  val k = move shows (unfold (body_variables (least_proof vn u)) (least_proof vn u)) k
              in sym (impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed unique_) [hn, andE1 h, hu]) [andE2 h, k]) end)
        val e = move (fn w => eq (sy "value" [w, vn]) t) (sym (unfold (MKTDSArithmeticModel.own_names selector) selector)) e
      in use (sym e, c, andI2 (andE1 h) (shown_at t (andE2 h))) end)
    fun value_ n = sy "value" [selector, n]
    val least_consistency_proof_is_unique =     (* n, t, w numerals: if PA proves t and w to be the least proof at n, t = w *)
      let val hw = assume (mem vw numerals)
          val hts = [assume (shows (least_proof vn vt)), assume (shows (least_proof vn vw))]
          fun opened_ u h = move shows (unfold (body_variables (least_proof vn u)) (least_proof vn u)) h
          val th = impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed unique_) [hn, ht, hw]) (ListPair.map (fn (u, h) => opened_ u h) ([vt, vw], hts))
      in allInI n' numerals (allInI t' numerals (allInI w numerals (impIs (List.map concl hts) th))) end
    val selector_is_primitive_recursive =
      let val (j, n) = (V "j", V "n1")
          fun goal p = all_in n numerals (computes p (Var n) (value_ (Var n)))
      in close_def_with [j, n] (sy "isPrimitiveRecursive" [selector, numerals])
           (members (law_, fn (hp, law) => exInI j (goal (Var j)) hp (allInI n numerals (with_value_at law (fn (e, c, _) => move (computes (element hp) vn) e c))))) end
    val selector_gives_least_proofs =   (* n in numerals: the selector gives a numeral, and PA proves it to be the least proof at n *)
      members (law_, fn (_, law) => allInI n' numerals (with_value_at law (fn (e, _, h) => move (fn w => conj (mem w numerals) (shows (least_proof vn w))) e h)))
  end
end;
