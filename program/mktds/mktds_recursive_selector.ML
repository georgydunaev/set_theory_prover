(* program/mktds/mktds_recursive_selector.ML: the selector for the consistency of PA is primitive recursive: one program gives for each numeral n the least
   proof in PA of "n is no proof of falsity". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_truth_sentences.ML";
use "mktds/mktds_truth_tables.ML";
use "mktds/mktds_truth_programs.ML";
use "mktds/mktds_function_programs.ML";
use "mktds/mktds_search_sentences.ML";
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
    structure SP = MKTDSSelectorProofs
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

    (* ---- a bound for the least proof ----
       r' is the quotation of falsity, and r that of the tree a = "n_ is no proof of falsity". *)
    val bot_tree = M.tree [] code_bot
    fun own (r, a) = eq r (quotation a)
    val [hr, hr', hs] = R.closed_variables
    val statement_tree = constant_tree no_falsity                  (* needs only |- r' in closed_terms *)
    val given_quotations = [own (r, no_falsity), own (r', code_bot)]
    fun proof_below n b = shows (proof_up_to n b)
    (* no proof of falsity: u is a proof in PA of a at n, and the number of u is at most t *)
    val real_law =
      let val given_ = [own (r, va), own (s, vu), mem r' numerals, proof vu (at_name va r') A.pa]
      in allInI a trees (allInI u trees (MKTDSOpenProvability.for_closed [hr, hr', hs] (impIs given_ real_proof))) end
    val small_law =
      let val hts = [assume (shows (sy "code_at_most" [s, vt])), assume (shows (proof_is same vn s))]
      in allInI n' numerals (allInI t' numerals (MKTDSOpenProvability.for_closed [hs] (impIs (List.map concl hts) (shown_instance proof_is_bounded [closed hn, closed ht] hts)))) end
    fun at_ th hs facts = impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) hs) facts
    fun bounded_by_tree hn hu hb p size =         (* |- PA proves: some proof of a at n is at most b *)
      let val qu = quotation_closed hu val e = refl (quotation (element hu))
          val real_ = at_ real_law [statement_tree, hu, hr, closed hn, qu] [assume (hd given_quotations), e, hn, p]
      in at_ small_law [hn, hb, qu] [size, real_] end
    (* a proof t of falsity: the proof of a at n that is made from it is the bound *)
    val falsity_law = impE (allInE (allInI a trees (impI (own (r, va)) (#2 falsity_gives_proof))) statement_tree) (assume (hd given_quotations))
    fun is_bound n b = conj (mem b numerals) (proof_below n b)

    (* the program for the case that n is no proof of falsity: a proof in PA of a at n *)
    val no_proof_rule =
      let
        val q = is_no_proof vn
        val ps = [value_is [vn] falsity_statement vt, is_untrue vt]
        val (_, th) = no_proof_of_falsity
        val c0 = case concl th of Node (_, _, [_, c]) => c | _ => wrong ()
        fun instance s = closed_instance [] (s, c0) [closed hn, closed ht]
        val parts_ = derivation_parts (q :: ps, instance (Th (th, th, th)))
      in open_context context0 (fn opened => with_sentence opened no_proof_of_falsity (fn (s, _) =>
           rule_with opened [hn, ht] parts_ ps q (fn js => detached (instance s) js))) end
    fun with_function_proof hi p f (ns : (run * thm) list) use =       (* as with_function, with the run of the proof *)
      let val hns = List.map #2 ns
      in run_program hi p (tuple_run hi (List.map #1 ns)) hns [] (fn (r, h) => with_found hi r h use) end
    val bounds =                    (* one program gives for each numeral n a bound for a proof of a at n *)
      members (numeral_numbers, fn numbers_ => members (function_program [hn] falsity_statement, fn falsity_ => members (numbers_are_decided, fn decides =>
      members (function_program [hn, ht] from_falsity_term, fn from_ => members (no_proof_rule, fn rule_ => members (sizes, fn sizes_ =>
        exists_program [hn] [] vn (is_bound vn) (fn (hi, [rn]) => (fn done =>
          let val r0 = constant hi h0
          in run_program hi numbers_ (both hi r0 rn) [h0, hn] [] (fn (rq, q_) =>
             with_function hi from_ from_falsity_term [(rn, hn), (rq, andE1 q_)] (fn ((ry, hy), from_value) =>
             with_function_proof hi falsity_ falsity_statement [(rn, hn)] (fn ((rt, ht'), (rp, value_)) =>
             run_program hi decides rt [ht'] [] (fn (rw, w) =>
               let
                 val value_shown = shown_at_nothing [hn, ht'] (value_is [vn] falsity_statement (element ht')) value_
                 val ns = [(rn, hn), (rt, ht')]
                 fun of_tree ru = both hi r0 ru
               in by_choice hi rw w
                    (fn (flag, side, ru, k) =>
                       let val rb = guessed hi (of_tree (guessed hi (rule_input hi r0 ns [rp, ru]) (#1 rule_))) (#1 sizes_)
                           val yes_ = shown_at_nothing [ht'] (is_true (element ht')) k
                       in done (choose hi flag (ry, rb) side,
                            andI2 hy (shown_instance (#1 falsity_gives_proof, falsity_law) (List.map closed [andE1 q_, hn, ht', hy]) [andE2 q_, value_shown, yes_, from_value])) end)
                    (fn (flag, side, ru, k) => use_rule_with hi rule_ r0 ns [rp, ru] [value_, k] (fn (rproof, h) =>
                       let val hu = #result rproof
                           val p = up_to ["code_for_term"] (proof (element hu) (at_name no_falsity vn) A.pa) (nothing_out h0 (sentence_tree [hn] (is_no_proof vn)) h)
                       in run_program hi sizes_ (of_tree rproof) [hu] [] (fn (rb, size) =>
                            done (choose hi flag (ry, rb) side, andI2 (andE1 size) (bounded_by_tree hn hu (andE1 size) p (andE2 size)))) end)) end)))) end) | _ => wrong)))))))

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
    (* |- th with the quotations for r and r'; r'' is not used, and gets 0 *)
    fun for_quotations th =
      let val zero_term = closed E.zero_numeral
          val tb = quotation_closed bot_tree
          val t_statement = allInE (MKTDSOpenProvability.for_closed [hr'] statement_tree) tb
          val th = MKTDSOpenProvability.for_closed [hr, hr', hs] (impIs given_quotations th)
      in impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) [quotation_closed t_statement, tb, zero_term]) [refl r_value, refl r'_value] end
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
