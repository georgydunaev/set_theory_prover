(* program/mktds/mktds_table_members.ML: "less than n and in the set" is decided for a number k below n: by the table. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_table_comparisons.ML";
structure MKTDSTableMembers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSTruthSentences
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs, numerals) = (A.element, A.member_set, M.trees, T.programs, A.numerals)
    fun wrong _ = raise MKTDS "truth_tables"
    val [g, n, k, d', r, w] = List.map V ["g", "n", "j", "d'", "r", "w"]
    val [vg, vn, vk, vd', vr, vw] = List.map Var [g, n, k, d', r, w]
    open MKTDSTableContexts MKTDSTableComparisons
  in
    (* k + S(d) = n: by the table *)
    val hg = assume (mem vg programs)
    val h_table = assume (is_table vg vn vv)
    val smaller_is_decided =
      let val c = below vk vd' vn
          val h = assume (under base zero c vu)
          val all_ = [hn, hk, hd_]
          fun rule_ th f g_ = rule_from th all_ [hk, hd_, hn] [c, given_ vn, f vk] (g_ (checked vk))
      in rule_ smaller_is_true is_true same (fn r1 => rule_ smaller_is_untrue is_untrue oneg (fn r2 =>
           with_opened [given_is_proved, proofs_are_lifted] (fn [g_, p] =>
             exists_program ([hn, hv, hk, hd_, hu]) [concl h_table, concl h] (tuple [vn, vv, vk, vd', vu]) (decided given_input vk) (fn (hi, [rn, rv, rk, rd, ru]) => (fn done =>
               let val ns = [(rn, hn), (rk, hk), (rd, hd_)]
                   val ri = input_of hi (rn, rv)
                   val law = MKTDSArithmeticLaws.renamed (open_def h_table)
               in run_program hi g_ (both hi rn rv) [hn, hv] [] (fn (rg, hg') => lifted_proof hi p ((rn, hn), rv) ns c (ru, h) (fn (re, he) =>
                  members (impE (allInE (allInE (allInE law hk) hd_) hu) h, fn (hw, a) =>
                    let val rw = after hi (both hi rv rd) (hg, hw, andE1 a)
                    in members (andE2 a, fn (ha, a) => members (a, fn (hr, a) =>
                         let
                           val ra = left hi (renamed_result (andE1 a) rw) (ha, hr)
                           fun by r f is =
                             through (fn ru => guessed hi (lift_input_ hi ((rn, hn), rv) [(rk, hk)] (f vk) ru) (#1 p), lifted_proof hi p ((rn, hn), rv) [(rk, hk)] (f vk))
                               (by_rule hi ri r ns [(re, he), (rg, hg')] is)
                           val (is_yes, is_no) = answers (whole, given_input, checked vk)
                         in two_ways hi ra (andE2 a) (by r1 is_true is_yes, by r2 is_untrue is_no) done end)) end))) end) | _ => wrong) | _ => wrong ()))) end
  end
end;
