(* program/mktds/mktds_table_comparisons.ML: "less than n and in the set" is decided for a number k that is not less than n. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_table_contexts.ML";
structure MKTDSTableComparisons =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSTruthSentences
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure G = MKTDSRuleFormulas
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs, numerals) = (A.element, A.member_set, M.trees, T.programs, A.numerals)
    val (plus, succ, equal, zero_) = (A.plus, A.succ, A.equal, A.pa_zero)
    fun wrong _ = raise MKTDS "truth_tables"
    val [g, n, k, d', r, w] = List.map V ["g", "n", "j", "d'", "r", "w"]
    val [vg, vn, vk, vd', vr, vw] = List.map Var [g, n, k, d', r, w]
    open MKTDSTableContexts
  in
    (* ---- "less than n and in the set", for one number k ----
       by the comparison of n and k; g is the program that looks into a table *)
    val checked = G.code_checked
    fun decided x k = choice_under whole x (checked k) (oneg (checked k))
    fun absent_outer hs c =          (* |- n_, a_ and b_ are not free in c, which has the numerals of hs *)
      List.map (fn x => MKTDSClosedInstances.absent_with (List.map E.closed_numeral hs) x c) outer
    fun rule_from_in ctx th ns args ps q use = open_context ctx (fn opened => with_sentence opened th (fn s =>
          let val s = at_numerals_ ns s args
          in members (rule_with opened ns (MKTDSClosedInstances.derivation_parts (q :: ps, s)) ps q (detached s), use) end))
    val rule_from = rule_from_in context3
    val at_input = (whole, given_input, checked vk, oneg (checked vk))
    (* the proof u of c, with the numerals ns, in the context; the first run is that of the input of the program p *)
    type numeral_run = run * thm
    fun lift_input_ hi ((rn, _) : numeral_run, rv : run) (ns : numeral_run list) c ru = pair_run hi [rn, rv, run_for hi (List.map #1 ns) constants c, ru]
    fun lifted_proof hi p (n as (_, hn), rv) ns c (ru : run, h) use =
      run_program hi p (lift_input_ hi (n, rv) ns c ru) [hn, #result rv, formula_tree (List.map (tree_of o #2) ns) c, #result ru] (absent_outer (List.map #2 ns) c @ [h]) use
    fun input_of hi (rn, rv) = input_run hi (rn, rv)
    (* n + t = k, where t is 0 or S(d): not checked *)
    fun larger more t ht =
      let val c = equal (plus vn t) vk
          val h = assume (under base zero c vu)
          val all_ = [hn, hk] @ more
      in rule_from larger_is_unchecked all_ [hk, ht, hn] [c, given_ vn] (oneg (checked vk)) (fn r =>
           with_opened [given_is_proved, proofs_are_lifted] (fn [g_, p] =>
             exists_program ([hn, hv, hk] @ more @ [hu]) [concl h] (tuple (List.map element ([hn, hv, hk] @ more @ [hu]))) (decided given_input vk) (fn (hi, rn :: rv :: rk :: rest) => (fn done =>
               let val ru = List.last rest
                   val ns = [(rn, hn), (rk, hk)] @ ListPair.zip (rest, more)
               in run_program hi g_ (both hi rn rv) [hn, hv] [] (fn (rg, hg) => lifted_proof hi p ((rn, hn), rv) ns c (ru, h) (fn (re, he) =>
                    use_rule_with hi r (input_of hi (rn, rv)) ns [re, rg] [he, hg] (fn (r, holds) => done (choice_run hi hno r, second_of at_input (r, holds))))) end) | _ => wrong) | _ => wrong ())) end
    val equal_is_decided = larger [] zero_ E.zero_numeral
    val larger_is_decided = larger [hd_] (succ vd') (E.succ_numeral hd_)
  end
end;
