(* program/mktds/mktds_equation_programs.ML: equations between terms with values are decided, by the comparison of the values (mktds_comparison_programs.ML). Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_comparison_programs.ML";
structure MKTDSEquationPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    val [m, n, k, d', w, t'] = List.map V ["m", "n", "k", "d'", "w", "t'"]
    val [vm, vn, vk, vd', vw, vt'] = List.map Var [m, n, k, d', w, t']
    open MKTDSComparisonPrograms
  in
    (* ---- equations between terms with values ---- *)
    val x_domain = assume (mem vx vd) val h_domain = assume (sub vd trees)
    val tx = allInE (open_def h_domain) x_domain
    val [s1, s2] = List.map V ["s1", "s2"] val [vs1, vs2] = List.map Var [s1, s2]
    val [h1, h2] = List.map (assume o inner_term) [vs1, vs2]
    val [e1, e2] = List.map (assume o evaluable vm vd) [vs1, vs2]
    val by_equal = fn q => fn p => oimp (equal xw xu) (oimp (equal xt xy) (oimp p q))
    val [equal_values, less_values, more_values] =
      [sentence 4 (by_equal (equal xw xt) (equal (plus xu zero_) xy)) (fn (hs, [a, b, c]) => (fn q => Y.ring_goal hs [a, sym b, c] q) | _ => wrong),
       sentence 5 (by_equal (oneg (equal xw xt)) (equal (plus xu (succ xx)) xy)) (fn (hs, eqs) => (fn q => Y.not_ q (fn e =>
         (case (hs, eqs) of ([_, _, _, _, hx], [a, b, c]) => X.absurd (bot ()) hs [(X.one_, a), (X.one_, sym b), (X.one_, c), (X.one_, sym e)] (element hx) | _ => wrong ())))),
       sentence 5 (by_equal (oneg (equal xw xt)) (equal (plus xy (succ xx)) xu)) (fn (hs, eqs) => (fn q => Y.not_ q (fn e =>
         (case (hs, eqs) of ([_, _, _, _, hx], [a, b, c]) => X.absurd (bot ()) hs [(X.one_, sym a), (X.one_, b), (X.one_, c), (X.one_, e)] (element hx) | _ => wrong ()))))]
    val equation_is_decidable =
      let
        val q = equal vs1 vs2
        val ts = [term_tree h1, term_tree h2]
        val th = open_context h_context (fn opened =>
          with_sentence opened equal_values (fn l1 => with_sentence opened less_values (fn l2 => with_sentence opened more_values (fn l3 =>
          members (impE (allE vm comparison_program) h_context, fn (hc, c_law) =>
          members (open_def e1, fn e1 => members (open_def e2, fn e2 =>
          let fun rule_ hs p q s = rule_with opened ([hn, hm'] @ hs) ts [equal vs1 vm', equal vs2 vn, p] q
                    (fn js => detached (instantiated s ([term_argument h1, term_argument h2] @ arguments ([hm', hn] @ hs))) js)
          in members (rule_ [] (at_most_form (vm', vn) zero_) q l1, fn r1 =>
             members (rule_ [hd_] (at_most_form (vm', vn) (succ vd')) (oneg q) l2, fn r2 =>
             members (rule_ [hd_] (more_form (vm', vn) vd') (oneg q) l3, fn r3 =>
             some_decision q (fn hi => fn done =>
               let val rx = input hi
               in evaluate hi rx e1 (fn (n1, u1) => evaluate hi rx e2 (fn (n2, u2) =>
                    run_program hi (hc, c_law) (both hi (both hi rx (#1 n2)) (#1 n1)) [tx, #2 n2, #2 n1] [] (fn (r, h) =>
                      let
                        val at_ = (vm, vx, q, oneg q)
                        fun numbers more = [n2, n1] @ more
                        (* the two values come before the proof of the comparison *)
                        fun outcome_ (rl as (hk, _) : thm * thm) more flag result_ : outcome =
                          {other = fn rd => fn ru => choice_run hi flag (guessed hi (rule_input hi rx (numbers (more (rd, refl zero))) [#1 u1, #1 u2, ru]) hk),
                           real = fn d => fn (ru, h) => fn use => use_rule_with hi rl rx (numbers (more d)) [#1 u1, #1 u2, ru] [#2 u1, #2 u2, h] (fn (r, holds) =>
                             use (choice_run hi flag r, result_ at_ (r, holds)))}
                      in three_ways hi r h (outcome_ r1 (fn _ => []) hyes first_of, outcome_ r2 (fn d => [d]) hno second_of, outcome_ r3 (fn d => [d]) hno second_of) done end))) end))))
          end)))))))
      in allI m (allI d (impIs [concl h_context, concl h_domain] (allIs [s1, s2] (impIs (List.map concl [h1, h2, e1, e2]) th)))) end
  end
end;
