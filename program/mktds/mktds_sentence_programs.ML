(* program/mktds/mktds_sentence_programs.ML: programs that give numerals and what PA proves of them: the value of a term, and the number of a numeral.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   [WHY] The programs give numbers and flags only. That PA proves something of them is a fact about the result, so its proofs are not calculated. *)
use "mktds/mktds_truth_programs.ML";
use "mktds/mktds_numeral_sentences.ML";
structure MKTDSSentencePrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTableContexts MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSNumeralSentences MKTDSClosedInstances
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    val (element, numerals) = (A.element, A.numerals)
    val (succ, zero_) = (A.succ, A.pa_zero)
    fun wrong _ = raise MKTDS "sentence_programs"
    val [n', q'] = List.map V ["n1", "q1"]
    val [vn, vq] = List.map Var [n', q']
    val hn = assume (mem vn numerals)
    fun tree_of h = allInE MKTDSTreePrograms.numerals_are_trees h
    val closed = E.closed_numeral
    val shows = E.shows
  in
    (* |- the formula c is a tree, for numerals hs *)
    fun sentence_tree hs c = M.tree (List.map tree_of hs @ constant_parts c) c
    fun shown_at_nothing hs c h = shown_ (sentence_tree hs c) h
    (* use gets the run of the value f(ns) and |- PA proves that this is the value *)
    fun with_function hi p f (ns : (run * thm) list) use =
      let val hns = List.map #2 ns
      in run_program hi p (tuple_run hi (List.map #1 ns)) hns [] (fn (r, h) => with_numeral hi r h (fn ((rq, hq), (_, h)) =>
           use ((rq, hq), shown_at_nothing (hq :: hns) (value_is (List.map element hns) f (element hq)) h))) end

    (* ---- the number of the numeral of n ---- *)
    fun is_number_of n q = conj (mem q numerals) (shows (numeral_is q n))
    val numeral_numbers =           (* one program gives for (x, n) the number of the numeral of n *)
      let
        val hx = assume (is_tree vx)
        val (hm, hv) = (assume (mem (Var (V "m'")) numerals), assume (is_tree (Var (V "v'"))))
        val ih = assume (is_number_of (element hm) (element hv))
      in members (function_program [hn] MKTDSExtensionNumerals.zero_numeral, fn p0 => members (function_program [hn] next_numeral_, fn p1 =>
           loop [hx] [] is_number_of
             (exists_program [hx] [] vx (is_number_of zero_) (fn (hi, _) => fn done =>
                with_function hi p0 MKTDSExtensionNumerals.zero_numeral [(constant hi (tree_of E.zero_numeral), E.zero_numeral)] (fn ((rq, hq), e) =>
                  done (rq, andI2 hq (shown_instance first_numeral [closed hq, closed E.zero_numeral] [e])))))
             (exists_program [hx, hm, hv] [concl ih] (step_input [hx]) (is_number_of (succ (element hm))) (fn (hi, [_, _, rv]) => (fn done =>
                with_function hi p1 next_numeral_ [(rv, andE1 ih)] (fn ((rq, hq), e) =>
                  done (rq, andI2 hq (shown_instance next_number (List.map closed [andE1 ih, hm, hq]) [andE2 ih, e])))) | _ => wrong)))) end

    fun with_function_proof hi p f (ns : (run * thm) list) use =       (* as with_function, with the run of the proof *)
      let val hns = List.map #2 ns
      in run_program hi p (tuple_run hi (List.map #1 ns)) hns [] (fn (r, h) => with_numeral hi r h use) end
    (* the two cases of a disjunction p or q *)
    fun cases_ h f g = let val (p, q) = case concl h of Node (_, _, [p, q]) => (p, q) | _ => wrong () in orE2 h (f (assume p)) (g (assume q)) end
  end
end;
