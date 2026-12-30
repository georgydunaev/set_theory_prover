(* program/mktds/mktds_least_proof_bounds.ML: a program gives a bound for the least proof in PA of "n is no proof of falsity". Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_quotation_sizes.ML";
structure MKTDSLeastProofBounds =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTableContexts MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSSearchSentences MKTDSClosedInstances MKTDSProofBounds MKTDSSearchPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    fun wrong _ = raise MKTDS "recursive_selector"
    val [n', t', y1, y2] = List.map V ["n1", "t1", "y1", "y2"]
    val [vn, vt, v1, v2] = List.map Var [n', t', y1, y2]
    val [hn, ht, h1, h2] = List.map (fn v => assume (mem v numerals)) [vn, vt, v1, v2]
    val [hx, ha, hb, hu] = List.map (assume o is_tree) [vx, va, vb, vu]
    val h0 = M.tree [] zero
    val closed = E.closed_numeral
    val quotation = Pr.quotation
    val quotation_closed = fn h => MKTDSExtensionTrees.closed_number (MKTDSExtensionTrees.quotation_number h)
    open MKTDSQuotationSizes
  in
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
  end
end;
