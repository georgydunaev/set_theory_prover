(* program/mktds/mktds_quantifier_programs.ML: a program that decides "for all y up to t, p" and "for some y up to t, p", from a program that decides p for a
   numeral y. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_bounded_quantifiers.ML";
structure MKTDSQuantifierPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSEquationPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure V' = MKTDSMetalemmaVerifier
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    open MKTDSBoundedQuantifiers
  in
    (* ---- the program ----
       two_ways: a program with an outcome for each case of |- isChoiceUnder(m, x, a, b, w), where r is the run of w *)
    type outcome1 = {other : run -> run, real : run * thm -> (run * thm -> thm) -> thm}
    fun two_ways hi (r : run) h (o1 : outcome1, o2 : outcome1) done =
      by_choice hi r h (fn (f, side, ru, p) => #real o1 (ru, p) (fn (r1, fact) => done (choose hi f (r1, #other o2 ru) side, fact)))
                       (fn (f, side, ru, p) => #real o2 (ru, p) (fn (r2, fact) => done (choose hi f (#other o1 ru, r2) side, fact)))
    (* the rule r with the numerals ns; more: the proofs before the last one, with their facts; result_: from the run of the proof *)
    fun by_rule hi rx (r as (hk, _) : thm * thm) ns more (flag, result_) : outcome1 =
      {other = fn ru => choice_run hi flag (guessed hi (rule_input hi rx ns (List.map #1 more @ [ru])) hk),
       real = fn (ru, p) => fn use => use_rule_with hi r rx ns (List.map #1 more @ [ru]) (List.map #2 more @ [p]) (fn (r, h) => use (choice_run hi flag r, result_ (r, h)))}
    val h_context = assume (context vm)
    val m' = layer vm vy
    val hm = hd (parts 4 (open_def h_context))
    val tp = M.code_tree hp val tt = term_tree h_term
    val ts = [ty, tp, tt]
    val decided_ = assume (decidable m' (value_layer vd vy) vp)
    val evaluable_ = assume (evaluable vm vd vt')
    val hm' = assume (mem (Var (V "m'")) numerals) val vm' = element hm'
    val hv' = assume (is_tree (Var (V "v'")))
    fun full_argument hn : argument = let val cn = E.closed_numeral hn
      in {term = E.term_of cn, absent = E.not_free_in (hd sets) cn :: List.map (fn u => E.not_free_in (is_set [] u) cn) used_names, sets = [member_set hn]} end
    (* parts: for the variables in the term of arg.
       from a derivation of "for all c_, c" in a context: c with the numeral n *)
    fun at_numeral_of parts (s, c) (arg : argument) = case c of
        Node ("code_forall", _, [x, c]) => Mp (Ax (A.instantiation_member (name_member x) (#term arg) (#put_ (tools (arg_t :: arg :: parts)) (put_code x (element (#term arg)) c, c, x, element (#term arg)))), s)
      | _ => wrong ()
    val at_numeral = at_numeral_of []
    fun bounded_all y t p = sy "bounded_all" [y, F.z_, t, p]
    fun with_theorems opened [] use = use []
      | with_theorems opened (th :: ths) use =
          let val c = case concl th of Node (_, _, [_, c]) => c | _ => wrong ()
          in with_prover opened (M.tree ts c, th) (fn prover => with_theorems opened ths (fn ps => use ((Th prover, c) :: ps))) end
    fun with_rules [] use = use [] | with_rules (r :: rs) use = members (r, fn r => with_rules rs (fn rs => use (r :: rs)))
    val bounded_all_is_decidable =
      let
        val general = A.generalised (name_member c_)
        val zero_arg = arg_zero
        fun S u = succ u
        fun phi x' k = choice_under vm x' (every k) (oneg (every k))
        val q = every vt'
        val th = open_context h_context (fn opened =>
          with_theorems opened (every_zero :: List.map general [every_next, not_every_next, not_every, every_bound, not_every_bound]) (fn [t0, t1, t2, t3, t4, t5] =>
            let
              fun rule_ hs ps q s = rule_with opened hs ts ps q (fn js => detached s js)
              val arg_m = full_argument hm'
            in with_rules
                 [rule_ [] [each_at zero_ vp] (every zero_) (#1 t0),
                  rule_ [] [each_at zero_ p_no] (oneg (every zero_)) (at_numeral t3 (full_argument E.zero_numeral)),
                  rule_ [hm'] [every vm', each_at (S vm') vp] (every (S vm')) (at_numeral t1 arg_m),
                  rule_ [hm'] [oneg (every vm')] (oneg (every (S vm'))) (at_numeral t2 arg_m),
                  rule_ [hm'] [each_at (S vm') p_no] (oneg (every (S vm'))) (at_numeral_of [arg_m] t3 (full_argument (E.succ_numeral hm'))),
                  rule_ [hm'] [equal vt' vm', every vm'] q (at_numeral t4 arg_m),
                  rule_ [hm'] [equal vt' vm', oneg (every vm')] (oneg q) (at_numeral t5 arg_m)] (fn [r0, r0', r1, r2, r3, r4, r5] =>
               members (open_def decided_, fn (hj, j_law) => members (open_def evaluable_, fn (he, e_law) =>
               let
                 val j_law = open_def_with [fresh (), fresh ()] j_law
                 (* the answer for p at y = n: for all y, if y = n, then p, or the same with "not p" *)
                 fun answer hi rx (rn : run) hn use =
                   let val hh = assumption_tree hn
                       val x' = pair vx (is_value (element hn))
                       val r = run_for hi [rx, rn] [ty] x'
                       fun turned_ c hc h = out_of_layer [hm, ty, tx, hh, hc] h
                   in run_program hi (hj, j_law) r [in_value_layer hxd hn] [] (fn (rw, h) => use (rw, h, fn no => fn h =>
                        turned_ vp (M.tree [tp] (if no then p_no else vp)) h)) end
                 (* the outcome of that answer *)
                 fun after_answer out no (o_ : outcome1) : outcome1 = {other = #other o_, real = fn (ru, h) => #real o_ (ru, out no h)}
                 fun firsts k = (hyes, first_of (vm, vx, every k, oneg (every k)))
                 fun seconds k = (hno, second_of (vm, vx, every k, oneg (every k)))
                 val base = exists_program [hxd] [] vx (phi vx zero_) (fn (hi, _) => fn done =>
                       let val rx = input hi
                       in answer hi rx (constant hi (M.tree [] zero_)) E.zero_numeral (fn (rw, h, out) =>
                            two_ways hi rw h (after_answer out false (by_rule hi rx r0 [] [] (firsts zero_)), after_answer out true (by_rule hi rx r0' [] [] (seconds zero_))) done) end)
                 val ih = assume (phi vx vm' (element hv'))
                 val step = exists_program [hxd, hm', hv'] [concl ih] (step_input [hxd]) (phi vx (S vm')) (fn (hi, [rx, rm, rv]) => (fn done =>
                       let val rs = run_for hi [rm] [] (S vm') val k = S vm'
                       in answer hi rx rs (E.succ_numeral hm') (fn (rw, h, out) =>
                            let fun inner more = (after_answer out false (by_rule hi rx r1 [(rm, hm')] more (firsts k)), after_answer out true (by_rule hi rx r3 [(rm, hm')] [] (seconds k)))
                                val unknown = refl zero_
                                (* the program of the inner choice, in the case where its first premise fails: any proof of the right shape *)
                                fun other_inner ru = let val r_ = ref NONE
                                                         val _ = two_ways hi rw h (inner_other ru) (fn (r, _) => (r_ := SOME r; refl zero_)) in valOf (!r_) end
                                and inner_other ru = let val (a, b) = inner [(ru, unknown)] in ({other = #other a, real = fn (r, _) => fn use => use (#other a r, unknown)}, {other = #other b, real = fn (r, _) => fn use => use (#other b r, unknown)}) end
                            in by_choice hi rv ih
                                 (fn (f, side, ru, p) => two_ways hi rw h (inner [(ru, p)]) (fn (r, fact) => done (choose hi f (r, #other (by_rule hi rx r2 [(rm, hm')] [] (seconds k)) ru) side, fact)))
                                 (fn (f, side, ru, p) => #real (by_rule hi rx r2 [(rm, hm')] [] (seconds k)) (ru, p) (fn (r2_, fact) =>
                                     two_ways hi rw h (inner_other ru) (fn (r, _) => done (choose hi f (r, r2_) side, fact)))) end) end) | _ => wrong)
               in members (loop [hxd] [] (fn k => phi vx k) base step, fn p_ =>
                    some_decision q (fn hi => fn done =>
                      let val rx = input hi
                      in evaluate hi rx (he, e_law) (fn (n1, u1) => run_program hi p_ (both hi rx (#1 n1)) [hxd, #2 n1] [] (fn (r, h) =>
                           two_ways hi r h (by_rule hi rx r4 [n1] [u1] (hyes, first_of (vm, vx, q, oneg q)), by_rule hi rx r5 [n1] [u1] (hno, second_of (vm, vx, q, oneg q))) done)) end)) end))
               | _ => wrong ()) end | _ => wrong ()))
        val th = up_to ["bounded_all"] (decidable vm vd (bounded_all vy vt' vp)) th
      in allIs [m, d] (impIs [concl h_context, concl h_domain] (allIs [y, p, t'] (impIs (List.map concl ([h_name, h_formula, h_term] @ bound_absent @ [evaluable_, decided_])) th))) end
  end
end;
