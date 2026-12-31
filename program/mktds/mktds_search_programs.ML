(* program/mktds/mktds_search_programs.ML: programs for the search for the least proof: the number of a numeral, "t is a proof at n", and the least proof below
   a given number. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   [WHY] The programs give numbers and flags only. That PA proves something of them is a fact about the result, so its proofs are not calculated. *)
use "mktds/mktds_truth_sentences.ML";
use "mktds/mktds_truth_tables.ML";
use "mktds/mktds_truth_programs.ML";
use "mktds/mktds_function_programs.ML";
use "mktds/mktds_search_sentences.ML";
use "mktds/mktds_proof_bounds.ML";
structure MKTDSSearchPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTableContexts MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSSearchSentences MKTDSClosedInstances MKTDSProofBounds
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    val (succ, zero_) = (A.succ, A.pa_zero)
    fun wrong _ = raise MKTDS "search_programs"
    val [n', t', d', q', v'] = List.map V ["n1", "t1", "d1", "q1", "v1"]
    val [vn, vt, vd, vq, vv] = List.map Var [n', t', d', q', v']
    val [hn, ht, hd_, hq] = List.map (fn v => assume (mem v numerals)) [vn, vt, vd, vq]
    val h0 = M.tree [] zero
    val closed = E.closed_numeral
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

    (* ---- "t is a proof at n" ---- *)
    fun flagged w p q = disj (conj (eq w yes) p) (conj (eq w no) q)
    val statement_parts = (statement_term, function_program [hq, ht] statement_term)
    fun proof_answer n t w = flagged w (shows (proof_is same n t)) (shows (proof_is oneg n t))
    (* |- flagged w p q, for w the first or the second flag *)
    fun is_flagged p q = (fn h => orI1 (conj (eq yes no) q) (andI2 (refl yes) h), fn h => orI2 (conj (eq no yes) p) (andI2 (refl no) h))
    val proofs_are_decided =
      members (numeral_numbers, fn p0 => members (#2 statement_parts, fn p1 => members (numbers_are_decided, fn p2 =>
        exists_program [hn, ht] [] (pair vn vt) (proof_answer vn vt) (fn (hi, [rn, rt]) => (fn done =>
          run_program hi p0 (both hi (constant hi h0) rn) [h0, hn] [] (fn (rq, h) =>
            with_function hi p1 statement_term [(rq, andE1 h), (rt, ht)] (fn ((ry, hy), e) =>
              run_program hi p2 ry [hy] [] (fn (rw, w) =>
                let val hq = andE1 h
                    fun case_ law f into = fn (flag, _, _, k) =>
                      done (flag, into (shown_instance law (List.map closed [hq, hn, ht, hy]) [andE2 h, e, shown_at_nothing [hy] (answer f (element hy)) k]))
                    val (into_yes, into_no) = is_flagged (shows (proof_is same vn vt)) (shows (proof_is oneg vn vt))
                in by_choice hi rw w (case_ proof_yes same into_yes) (case_ proof_no oneg into_no) end)))) | _ => wrong))))

    (* ---- the search ----
       The state after m steps is (flag, d): d is the least proof at n, or no number below m is a proof at n *)
    fun state_at n m v d = disj (conj (eq v (pair yes d)) (shows (least_is n d))) (conj (eq v (pair no d)) (shows (none_below n m)))
    fun state_ n m v = ex_in d' numerals (state_at n m v vd)
    fun in_state flag side n m d h =
      let val v = pair flag (element d)
          val (p, q) = case state_at n m v (element d) of Node (_, _, [p, q]) => (p, q) | _ => wrong ()
      in exInI d' (state_at n m v vd) d (side (p, q) (andI2 (refl v) h)) end
    val (found_state, open_state) = (in_state yes (fn (_, q) => orI1 q), in_state no (fn (p, _) => orI2 p))
    (* the two cases of a disjunction p or q *)
    fun cases_ h f g = let val (p, q) = case concl h of Node (_, _, [p, q]) => (p, q) | _ => wrong () in orE2 h (f (assume p)) (g (assume q)) end
    val search =                    (* one program gives for (n, m) the state after m steps *)
      let
        val (hm, hv) = (assume (mem (Var (V "m'")) numerals), assume (is_tree (Var (V "v'"))))
        val ih = assume (state_ vn (element hm) (element hv))
        val h_zero = tree_of E.zero_numeral
        fun law th hs given_ = shown_instance th (List.map closed hs) given_
      in members (proofs_are_decided, fn p =>
           loop [hn] [] (state_ vn)
             (exists_program [hn] [] vn (state_ vn zero_) (fn (hi, _) => fn done =>
                done (both hi (constant hi hno) (constant hi h_zero), open_state vn zero_ E.zero_numeral (law none_below_zero [hn] []))))
             (exists_program [hn, hm, hv] [concl ih] (step_input [hn]) (state_ vn (succ (element hm))) (fn (hi, [rn, rm, rv]) => (fn done =>
                run_program hi p (both hi rn rm) [hn, hm] [] (fn (rf, h) => members (ih, fn (hd', state) => cases_ state
                  (fn old =>                    (* the least proof was found before *)
                    let val rv' = renamed_result (andE1 old) rv val flag = left hi rv' (hyes, tree_of hd')
                    in done (choose hi flag (rv', both hi rf rm) zero_side, found_state vn (succ (element hm)) hd' (andE2 old)) end)
                  (fn old =>
                    let val rv' = renamed_result (andE1 old) rv val flag = left hi rv' (hno, tree_of hd')
                        fun next make = fn new => let val rf' = renamed_result (andE1 new) rf
                          in done (choose hi flag (rv', both hi rf' rm) no_side, make new) end
                    in cases_ h (next (fn new => found_state vn (succ (element hm)) hm (law least_found [hn, hm] [andE2 old, andE2 new])))
                                (next (fn new => open_state vn (succ (element hm)) hm (law none_below_next [hn, hm] [andE2 old, andE2 new]))) end)))) | _ => wrong))) end
  end
end;
