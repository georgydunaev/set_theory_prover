(* program/mktds/mktds_truth_recursion_tables_levels.ML: programs that make the table of the proofs that the truth formulas of the levels 0, ..., n say c of a
   formula c: for a formula without a first quantifier, and for "for some y, d" and "for all y, d" from the table for d. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md. *)
use "mktds/mktds_truth_recursion_tables_along.ML";
use "mktds/mktds_truth_recursion_steps_tools.ML";
use "mktds/mktds_truth_recursion_parts.ML";
structure MKTDSLevelTables =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSRecursionTables MKTDSTablePrograms
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSFormulaLevels
    structure LR = MKTDSListRecursion
    structure M = MKTDSArithmeticNumbers
    structure NN = MKTDSNaturalNumerals
    structure P = MKTDSTruthRecursionParts
    structure R = MKTDSExtensionTruth
    structure RS = MKTDSTruthRecursionStatements
    structure S = MKTDSSigmaTruth
    structure Sy = MKTDSSymbolPrograms
    structure TE = MKTDSTreeEncodings
    structure Tools = MKTDSTruthStepTools
    structure TS = MKTDSTruthProgramStatements
    structure W = MKTDSTheoryTowers
    val (element, set_of, next, trees, stands) = (A.element, A.member_set, MKTDSArithmeticModel.next, M.trees, NN.stands)
    val (quotation, quoted, equivalence, levels_of, numbered) = (TS.quotation, RS.quoted, RS.equivalence, RS.levels_of, RS.numbered)
    val (V_n1, V_v1, V_e1) = (V "n1", V "v1", V "e1")
    val [hn1, hv1, he1] = List.map assume [mem (Var V_n1) W.omega, mem (Var V_v1) trees, mem (Var V_e1) trees]
    val n1 = element hn1
    fun exactly q th = if concl th = q then th else raise MKTDS "level_tables: not the statement"
    (* [UNFINISHED] the theorems of the part "steps" that are not proved yet, as assumptions *)
    structure ST =
    struct
      local structure X = MKTDSTruthStepStatements in
        val (sigma_at_zero, pi_at_zero) = (assume X.sigma_at_zero, assume X.pi_at_zero)
        val (sigma_without_some, pi_without_all) = (assume X.sigma_without_some, assume X.pi_without_all)
        val (sigma_of_some, pi_of_all) = (assume X.sigma_of_some, assume X.pi_of_all)
      end
    end
  in
    (* ---- the programs for one level ----
       A rule has a result for each input, and its result w has the property q w under the condition c; facts gives the premises of the rule from |- c.
       [WHY] The formula is of the level k or not, and no program has to know it: the entry says something only in the one case. *)
    fun conditional hi (hk, law) r hs c facts q use = with_total hk (#result r) (fn (hw, comp) =>
      let val th = members (impEs (at_typed law hs) (facts (assume c)), fn (hw', h) =>
            move q (unique (List.map set_of [hk, #result r, hw, hw']) (andE1 h, comp)) (andE2 h))
      in use (after hi r (hk, hw, comp), impI c th) end)

    (* ---- the entries ----
       (m, (a, b)) for the level k: m stands for k, and under the conditions "c is in sigma k", "c is in pi k" a and b are the proofs *)
    type parts = {hm : thm, ha : thm, hb : thm, stands_ : thm, same : thm, sigma_ : thm, pi_ : thm}
    fun entry_made (g, c) (hk, st) (rm : run, hm) (ra, fa) (rb, fb) hi =
      let
        val r = both hi rm (both hi ra rb)
        val u = result_of r
        val whole = level_entry (g, c) (element hk, u)
        val ys = body_variables whole
        val th = close_def_with ys whole (give [hm, #result ra, #result rb, st, refl u, fa, fb] [element hm, result_of ra, result_of rb]
              (definiens (unfold ys whole)))
      in (r, impE (at_typed (alls [g, c] level_entry_in) [hk, #result r]) th) end
    fun entry_parts (g, c) (hk, he) h use =
      members (open_def (impE (at_typed (alls [g, c] level_entry_out) [hk, he]) h), fn (hm, th) => members (th, fn (ha, th) => members (th, fn (hb, th) =>
        case parts 4 th of
            [st, e, fa, fb] => use ({hm = hm, ha = ha, hb = hb, stands_ = st, same = e, sigma_ = fa, pi_ = fb} : parts)
          | _ => raise MKTDS "entry_parts")))
    fun entry_runs hi rs he ({hm, ha, hb, same, ...} : parts) =
      leaves hi [tree_of hm, ha, hb] (renamed_result same (run_for hi rs [] (element he)))

    (* ---- a new table ----
       The inputs typed, with the trees ts as parts of the input q, have g, c with its quotation, and b: a proof for c, if c is bounded.
       start: the entry 0; formula: |- g, b in trees, |- c is an expression, |- if c is bounded, b is its proof *)
    type formula = {tg : thm, hc : thm, tb : thm, if_b : thm}
    val (zero_sigma, zero_pi) = (ST.sigma_at_zero, ST.pi_at_zero)
    fun start inputs premises given ({tg, hc, tb, if_b} : formula) =
      let val (g, c, b) = (element tg, element hc, element tb)
      in members (zero_sigma, fn rule1 => members (zero_pi, fn rule2 =>
           base_program inputs premises (given, levels_of g c) (fn (hi, rs) => fn done =>
             let
               val r = run_for hi rs [] (tuple [g, quoted c, b])
               fun half rule (level, truth, begins) use = conditional hi rule r [tg, hc, tb] (mem c (level zero))
                     (fn h => [impE if_b (move (mem c) begins h)]) (equivalence g (truth zero) c) use
               val hz = E.zero_numeral
             in half rule1 (L.sigma, S.sigma_truth, L.sigma_begins) (fn sigma_ => half rule2 (L.pi, S.pi_truth, L.pi_begins) (fn pi_ =>
                  done (entry_made (g, c) (W.zero_natural, NN.zero_stands) (constant hi (tree_of hz), hz) sigma_ pi_ hi))) end))) end
    (* one of the two proofs for the level n1 + 1. own, its: the last entry of the new table, and the next one of the given table. A half gets these, the
       run of each term, and the function for its result *)
    type half = thm -> (expr -> run) -> parts * parts option -> (run * thm -> thm) -> thm
    fun own_proof truth ({ha, hb, sigma_, pi_, ...} : parts) = if truth = "sigma" then (ha, sigma_) else (hb, pi_)
    (* c does not begin with the quantifier of this kind, by the proof tu: then the proof of the other kind for the level n1 is taken *)
    fun passing (level, truth, lower_, other) ({tg, hc, ...} : formula) (tu, begins, no) rule : half = fn hi => fn run => fn (own, _) => fn use =>
      let val (g, c) = (element tg, element hc) val (hw, known) = own_proof other own
      in conditional hi rule (run (tuple [g, element (#hm own), quoted c, element tu, element hw])) [tg, #hm own, hn1, hc, tu, hw] (mem c (level (next n1)))
           (fn h => [#stands_ own, begins, impE known (impE (at_typed lower_ [hn1, h]) no)]) (equivalence g (truth (next n1)) c) use end
    val sigma_passing = passing (L.sigma, S.sigma_truth, P.sigma_is_pi, "pi")
    val pi_passing = passing (L.pi, S.pi_truth, P.pi_is_sigma, "sigma")
    (* the program of a step, with the halves for sigma and pi; given_form: what the next entry of the given table says, if it is used *)
    fun continued inputs premises (given, given_form) ({tg, hc, ...} : formula) (half1 : half, half2 : half) =
      let val (g, c) = (element tg, element hc)
      in step_program inputs premises (given, levels_of g c) (fn (hi, rs) => fn done =>
           entry_parts (g, c) (hn1, hv1) (assume (entry (levels_of g c) n1 (Var V_v1))) (fn own =>
             let
               val rs = rs @ entry_runs hi rs hv1 own
               val (hm1, st1) = (E.succ_numeral (#hm own), NN.succ_stands (#hm own, hn1, #stands_ own))
               fun finish rs its =
                 let fun run u = run_for hi rs [] u
                 in half1 hi run (own, its) (fn sigma_ => half2 hi run (own, its) (fn pi_ =>
                      done (entry_made (g, c) (W.next_natural hn1, st1) (run (A.succ (element (#hm own))), hm1) sigma_ pi_ hi))) end
             in case given_form of
                 NONE => finish rs NONE
               | SOME d => entry_parts (g, d) (W.next_natural hn1, he1) (assume (entry given (next n1) (Var V_e1))) (fn its =>
                    finish (rs @ entry_runs hi rs he1 its) (SOME its))
             end)) end

    (* ---- the statements ----
       order: |- x in A for the inputs as the statement has them, and typed for the rule, without n and t; input_ and q: the inputs of the two; runs: the runs
       of the parts of q that are not in input_ *)
    val [tx, hl, tg, hn, ti, ny, ed, ec, tu, tv, tb, tt] = [RS.tx, RS.hl, RS.tg, RS.hn, RS.ti, RS.ny, RS.ed, RS.ec, RS.tu, RS.tv, RS.tb, RS.tt]
    val [l, g, n, i, y, d, u, v, b, t] = List.map element [hl, tg, hn, ti, ny, ed, tu, tv, tb, tt]
    fun finished statement order typed ts (input_, q) runs premises c given table_ =
      let val h = assume (RS.table n t given)
      in exactly statement (members (table_, fn rule =>
           LR.program_on order (ts @ [tt]) (premises @ [concl h]) input_ (fn w => RS.table n w (levels_of g c)) (fn (hi, rs) => fn done =>
             D.run_program hi rule (Sy.run_for hi (rs @ runs hi rs) [] (pair q t)) (typed @ [hn, tt]) (List.map assume (premises @ [concl h])) done))) end
    fun if_bounded (g, c, b) = RS.if_bounded g c b
    fun formula_of c hc : formula = {tg = tg, hc = hc, tb = tb, if_b = assume (if_bounded (g, c, b))}
    (* the trees of a formula and of its quotation *)
    fun formula_trees hc = let val tc = MKTDSCodeNames.expression_tree hc in [tc, TE.quotation_tree tc] end

    val table_without_quantifier =
      let
        val c = element ec
        val not_begun as [no_some, no_all, by_u, by_v] =
          List.map assume [neg (L.some_formula c), neg (L.all_formula c), RS.does_not_begin "some" c u, RS.does_not_begin "all" c v]
        val premises = List.map concl not_begun @ [if_bounded (g, c, b)]
        val (typed, ts, q) = ([tg, ec, tu, tv, tb], tg :: formula_trees ec @ [tu, tv, tb], tuple [g, quoted c, u, v, b])
        val formula = formula_of c ec
        val inputs = (typed, ts, q)
        val table_ = members (ST.sigma_without_some, fn rule1 => members (ST.pi_without_all, fn rule2 =>
              along_tables inputs premises (numbered, levels_of g c) (start inputs premises numbered formula)
                (continued inputs premises (numbered, NONE) formula (sigma_passing formula (tu, by_u, no_some) rule1,
                  pi_passing formula (tv, by_v, no_all) rule2))))
      in finished RS.table_without_quantifier [tg, hn, ec, tu, tv, tb, tt] typed ts (tuple [g, quoted c, u, v, b, t], q)
           (fn _ => fn _ => []) premises c numbered table_ end

    (* c = for some y, d, or for all y, d: this half comes from the next entry of the table for d *)
    val in_context = List.map assume RS.in_context
    val decoded = assume (TS.decodes i y)
    val (ty, td) = (MKTDSListMembers.name_tree ny, formula_trees ed)
    fun quantified (level, truth, after_, kind) hc rule : half = fn hi => fn run => fn (own, its) => fn use =>
      let
        val its = valOf its
        val (hw, known) = own_proof kind its
        val inner = at_with [set_of ny, set_of ed] [y, d] (allInE after_ hn1)
      in conditional hi rule (run (tuple [RS.context, element (#hm own), TS.reading (i, y), quoted d, element hw])) [tx, hl, tg, #hm own, hn1, ti, ny, ed, hw]
           (mem (element hc) (level (next n1))) (fn h => in_context @ [#stands_ own, decoded, impE known (impE inner h)])
           (equivalence g (truth (next n1)) (element hc)) use end
    fun table_with statement (bind, other, no_other) halves (rule1, rule2) =
      let
        val c = bind y d
        val hc = assume (mem c TS.expressions)
        val by_v = assume (RS.does_not_begin other c v)
        val premises = List.map concl (in_context @ [decoded, hc, by_v]) @ [if_bounded (g, c, b)]
        val (typed, tc) = ([tx, hl, tg, ti, ny, ed, tv, tb], formula_trees hc)
        val ts = [tx, tg, ti, ty, TE.quotation_tree ty] @ td @ [tv, tb]
        val q = tuple [RS.context, TS.reading (i, y), quoted d, quoted c, v, b]
        val formula = formula_of c hc
        val inputs = (typed, ts @ tc, q)
        val given = levels_of g d
        val table_ = members (rule1, fn rule1 => members (rule2, fn rule2 =>
              along_tables inputs premises (given, levels_of g c) (start inputs premises given formula)
                (continued inputs premises (given, SOME d) formula (halves hc formula (tv, by_v, no_other) (rule1, rule2)))))
        (* the quotation of c, from those of y and d *)
        fun runs hi rs = let val e = Tools.number_is_quotation [ty, hd td] c in [renamed_result e (Sy.run_for hi rs [] (left_side e))] end
      in finished statement [tx, hl, tg, hn, ti, ny, ed, tv, tb, tt] typed ts (tuple [RS.context, TS.reading (i, y), quoted d, v, b, t], q) runs
           premises c given table_ end
    val sets = [set_of ny, set_of ed]
    val table_of_some = table_with RS.table_of_some (R.exists, "all", L.clash sets (L.all_formula (R.exists y d)))
          (fn hc => fn formula => fn other => fn (rule1, rule2) =>
             (quantified (L.sigma, S.sigma_truth, P.sigma_after_some, "sigma") hc rule1, pi_passing formula other rule2))
          (ST.sigma_of_some, ST.pi_without_all)
    val table_of_all = table_with RS.table_of_all (A.forall, "some", L.clash sets (L.some_formula (A.forall y d)))
          (fn hc => fn formula => fn other => fn (rule1, rule2) =>
             (sigma_passing formula other rule1, quantified (L.pi, S.pi_truth, P.pi_after_all, "pi") hc rule2))
          (ST.sigma_without_some, ST.pi_of_all)
  end
end;
