(* program/mktds/mktds_truth_recursion_steps_levels.ML: one program gives for the numeral of n the truth formulas for Sigma_n and Pi_n; and programs that
   go from the values of a bounded formula to its truth at the level 0, and from the level n to the level n + 1 for a formula without a quantifier at its
   beginning. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md. *)
use "mktds/mktds_truth_recursion_steps_tools.ML";
structure MKTDSTruthStepLevels =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSTruthStepTools
    structure A = MKTDSArithmetic
    structure AE = MKTDSArithmeticEquations
    structure C = MKTDSTruthConnectives
    structure D = MKTDSDecisionPrograms
    structure LM = MKTDSListMembers
    structure M = MKTDSArithmeticNumbers
    structure NN = MKTDSNaturalNumerals
    structure P = MKTDSTruthPrefixLoops
    structure PN = MKTDSTruthPrefixNames
    structure PP = MKTDSTruthPrefixPrograms
    structure Q = MKTDSQuantifierPrefix
    structure R = MKTDSExtensionTruth
    structure RS = MKTDSTruthRecursionStatements
    structure RU = MKTDSTruthRules
    structure S = MKTDSTruthProgramStatements
    structure ST = MKTDSTruthStepStatements
    structure Si = MKTDSSigmaTruth
    structure Sy = MKTDSSymbolPrograms
    structure V' = MKTDSMetalemmaVerifier
    structure W = MKTDSTheoryTowers
    val (element, set_of, trees, next, quotation, list_) = (A.element, A.member_set, M.trees, MKTDSArithmeticModel.next, S.quotation, S.list_)
    val [vc, vg, vm, vn, vs, vv] = List.map (Var o V) ["c", "g", "m", "n", "s", "v"]
    val n0 = V "n0"
    fun wrong s = raise MKTDS ("truth step levels: " ^ s)
    val code_true_after = MKTDSEvaluationFormulas.code_true_after
  in
    (* ---- the truth formulas for the numeral of n ----
       First a recursion that puts n quantifiers before one formula c: the row for n has the first name for the next step, and c with n quantifiers that
       begin with "for some" and with "for all" *)
    fun row_of_prefixes n = tuple [Q.move_name n, Q.some_prefix vc n, Q.all_prefix vc n]
    val () = define_form ("isRowOfPrefixes", ["c", "m", "v"], P.for_number vm (fn n => eq vv (row_of_prefixes n)))
    fun prefixes_row m v = sy "isRowOfPrefixes" [vc, m, v]
    val code_c = assume (mem vc V'.codes)
    val prefixes_loop =
      let
        val inputs = [assume (is_tree vc)]
        val premises = [mem vc V'.codes]
        fun finish done (runs, sets, hn, st, m, hi) =
          let val r = tuple_run hi runs val w = result_of r
          in done (r, P.row_result sets hn st (prefixes_row m) w (fn n => eq w (row_of_prefixes n)) (refl w)) end
        val {some_begins, all_begins, some_goes_on, all_goes_on} = P.begun code_c
        val base = D.exists_program inputs premises vc (prefixes_row A.pa_zero) (fn (hi, rs) => fn done =>
              finish done ([P.named Q.names_begin (P.run_ hi [] Q.first_move_name), P.named some_begins (hd rs), P.named all_begins (hd rs)],
                [P.zero_set], W.zero_natural, NN.zero_stands, A.pa_zero, hi))
        val (hm, hv) = (D.hm', D.hv')
        val (m', v') = (element hm, element hv)
        val old = prefixes_row m' v'
        val step = D.exists_program (inputs @ [hm, hv]) (premises @ [old]) (D.step_input inputs) (prefixes_row (A.succ m')) (fn (hi, rs) => fn done =>
              members (allInE NN.each_numeral_has_a_value hm, fn (hn, st) =>
                let
                  val e = impE (allInE (open_def_with [n0] (assume old)) hn) st
                  val n' = element hn
                  val (some_, all_) = (Q.some_prefix vc n', Q.all_prefix vc n')
                  val known = leaves hi (M.name_tree (Q.move_is_name hn) :: List.map M.code_tree (P.prefix_codes code_c hn))
                        (renamed_result e (run_for hi rs [] v'))
                  fun new e u = P.named (allInE e hn) (P.run_ hi known u)
                in finish done ([new Q.names_go_on (bit0 (Q.move_name n')), new some_goes_on (R.exists (Q.move_name n') all_),
                     new all_goes_on (A.forall (Q.move_name n') some_)], [set_of hm, P.next_set hm], W.next_natural hn, NN.succ_stands (hm, hn, st),
                     A.succ m', hi) end))
      in D.loop inputs premises prefixes_row base step end
    (* |- sigma_truth(n) in trees, |- pi_truth(n) in trees *)
    fun truth_trees hn =
      let val th = allInE Si.truths_are_plain hn fun tree h = M.code_tree (R.plain_is_code h)
      in (tree (andE1 th), tree (andE2 th)) end
    fun truths n = pair (Si.sigma_truth n) (Si.pi_truth n)
    val truths_are_given =               (* some k in programs. for m, n: if m is the numeral of n, k gives for m the truth formulas for Sigma_n and Pi_n *)
      let
        val (hm, hn) = (RS.hm, RS.hn)
        val stands_ = assume (S.stands vm vn)
        val tm = MKTDSRulePrograms.as_tree hm
      in MKTDSQuantifierRules.with_rules [P.moves_loop, prefixes_loop] (fn rules =>
           MKTDSListRecursion.program_on [hm, hn] [tm] [concl stands_] vm (eq (truths vn)) (fn (hi, rs) => fn done =>
           D.run_program hi (hd rules) (both hi (Sy.run_for hi rs [] zero) (hd rs)) [hm] [] (fn (r, row) =>
             let
               val known = leaves hi (P.move_trees hn) (renamed_result (impE (allInE (open_def_with [n0] row) hn) stands_) r)
               (* the run of one truth formula: own: which of the two kinds *)
               fun one (own, moves, truth) use =
                 let val matrix = allInE PN.matrix_is_code (PN.term_moves own hn)
                     val t_matrix = M.code_tree matrix
                     val r_matrix = Sy.run_for hi known [] (code_true_after (moves vn))
                 in D.run_program hi (List.nth (rules, 1)) (both hi r_matrix (hd rs)) [t_matrix, hm] [matrix] (fn (r, row) =>
                      let val two = P.prefix_codes matrix hn
                          val parts_ = leaves hi (M.name_tree (Q.move_is_name hn) :: List.map M.code_tree two)
                                (renamed_result (impE (allInE (open_def_with [n0] row) hn) stands_) r)
                          val u = element (own (andI2 (hd two) (List.last two)))
                          val r = case List.find (fn r => result_of r = u) parts_ of SOME r => r | NONE => wrong "one"
                      in use (renamed_result (sym (unfold [] (truth vn))) r) end) end
             in one (andE1, Q.some_moves, Si.sigma_truth) (fn r1 => one (andE2, Q.all_moves, Si.pi_truth) (fn r2 =>
                  let val r = both hi r1 r2 in done (r, refl (result_of r)) end)) end))) end

    (* ---- levels ----
       A level is (|- m in numerals, |- n in omega, |- m stands for n). more_truths gives the tools with the runs of the two truth formulas of this level *)
    type level = thm * thm * thm
    val this_level : level = (RS.hm, RS.hn, assume (S.stands vm vn))
    fun next_level ((hm, hn, st) : level) : level = (AE.succ_numeral hm, W.next_natural hn, NN.succ_stands (hm, hn, st))
    fun more_truths (t as {hi, run, ...} : tools) rule (hm, hn, st) use =
      D.run_program hi rule (run (element hm)) [hm, hn] [st] (fn (r, e) =>
        let val (h1, h2) = truth_trees hn
            val r = renamed_result (sym e) r
        in use (with_runs t [left hi r (h1, h2), right hi r (h1, h2)]) end)
    (* a program for each level: its law is "for all m in numerals, n in omega. if m stands for n, then for all inputs: ..." *)
    fun at_level ({hi, run, ...} : tools) (hk, law) ((hm, hn, st) : level) hs use =
      let val th = impE (at_typed law [hm, hn]) st
      in members (at_typed th hs, fn (hw, h) => use (after hi (run (tuple (element hm :: List.map element hs))) (hk, hw, andE1 h), andE2 h)) end

    (* ---- the level 0 ---- *)
    val tc = expression_tree RS.ec
    val (cq, qc) = (closed_quotation tc, quotation_tree tc)
    val list_tree = allInE MKTDSProgramInstances.truth_terms_are_trees LM.list_is_truth_term
    val m_tree = MKTDSRulePrograms.as_tree RS.hm
    fun of_c x = (x, list_)
    fun truth_ f = S.truth_at f (of_c (quotation vc))
    fun given_proof run v p : made = (run v, open_def (assume p))
    fun at_zero statement truth entry =
      let
        val (one_, zero_) = (S.value_of (quotation vc, list_, S.one_), S.value_of (quotation vc, list_, S.zero_))
        val premise = RS.decision vg vc vs
        val (h1, h2) = truth_trees W.zero_natural
        val constant_ = List.filter (fn h => element h = truth zero) [h1, h2]
        val whole = truth_ (truth zero)
      in program statement [RS.tg, RS.ec, ST.tw] [RS.tg, tc, qc, ST.tw] [] (list_tree :: constant_) [premise] (tuple [vg, RS.quoted vc, vs])
           (RS.equivalence vg (truth zero) vc) [entry, RU.first_part, RU.iff_left] (fn {apply, tree, run, ...} => fn rules => fn done =>
           apply (hd rules) [cq] [] [] [] (fn p => apply (List.nth (rules, 1)) [RS.tg, tree (S.iff_ (one_, vc)), tree (S.iff_ (zero_, oneg vc))] [] []
             [given_proof run vs premise] (fn p1 => apply (List.nth (rules, 2)) [RS.tg, tree whole, tree one_, tc] [] [] [p1, p] done))) end
    val sigma_at_zero = at_zero ST.sigma_at_zero Si.sigma_truth C.no_level
    val pi_at_zero = at_zero ST.pi_at_zero Si.pi_truth C.no_level_of_pi

    (* ---- a formula that does not begin with the quantifier of the level ---- *)
    fun without statement (truth, other, begins) passes =
      let
        val no = oneg (MKTDSEvaluationFormulas.code_begins begins (quotation vc))
        val premise = RS.equivalence vg (other vn) vc vs
        val (t1, t0) = (truth_ (truth (next vn)), truth_ (other vn))
        val same = S.iff_ (t1, t0)
        val no_v = S.proves_ no vv
      in program statement [RS.tg, RS.hm, RS.hn, RS.ec, RS.tv, ST.tw] [RS.tg, m_tree, tc, qc, RS.tv, ST.tw] [] [list_tree] [S.stands vm vn, no_v, premise]
           (tuple [vg, vm, RS.quoted vc, vv, vs]) (RS.equivalence vg (truth (next vn)) vc) [truths_are_given, passes, RU.detached, RU.iff_left]
           (fn t => fn rules => fn done =>
             more_truths t (hd rules) this_level (fn t => more_truths t (hd rules) (next_level this_level) (fn t as {apply, tree, run, ...} =>
             at_level t (List.nth (rules, 1)) this_level [cq] (fn p => apply (List.nth (rules, 2)) [tree no, tree same] [] [] [p, (run vv, assume no_v)]
               (fn p => apply (List.nth (rules, 3)) [RS.tg, tree t1, tree t0, tc] [] [] [given_proof run vs premise, p] done))))) end
    val sigma_without_some = without ST.sigma_without_some (Si.sigma_truth, Si.pi_truth, "some") PP.sigma_passes
    val pi_without_all = without ST.pi_without_all (Si.pi_truth, Si.sigma_truth, "all") PP.pi_passes
  end
end;
