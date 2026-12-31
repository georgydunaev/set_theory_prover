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
    val m' = layer vm vy
    val hm = program_of_context h_context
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
        val S = succ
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
               members (open_def decided_, fn p_program => members (open_def evaluable_, fn t_program =>
               let
                 (* use gets the program's answer for p at y = n, with its run. In the context vm the answer says "for all y, if y = n, then p", or the
                    same with "not p"; so outside turns an outcome for this into one for the answer *)
                 fun answer hi rx (rn : run, hn) use =
                   let val hh = assumption_tree hn
                       val r = run_for hi [rx, rn] [ty] (pair vx (is_value (element hn)))
                       fun outside hc = restated (out_of_layer [hm, ty, tx, hh, hc])
                   in run_program hi p_program r [into_value_layer vd hy hxd hn] [] (fn (rw, h) => use (rw, h, fn (yes_, no_) => (outside tp yes_, outside (M.tree [tp] p_no) no_))) end
                 fun answers_up_to k = answers (vm, vx, every k)
                 val base = exists_program [hxd] [] vx (phi vx zero_) (fn (hi, _) => fn done =>
                   let val rx = input hi
                       val (is_yes, is_no) = answers_up_to zero_
                   in answer hi rx (constant hi (M.tree [] zero_), E.zero_numeral) (fn (rw, h, outcomes) =>
                        two_ways hi rw h (outcomes (by_rule hi rx r0 [] [] is_yes, by_rule hi rx r0' [] [] is_no)) done) end)
                 (* p holds up to S(m) if it holds up to m and at S(m) *)
                 val ih = assume (phi vx vm' (element hv'))
                 val step = exists_program [hxd, hm', hv'] [concl ih] (step_input [hxd]) (phi vx (S vm')) (fn (hi, [rx, rm, rv]) => (fn done =>
                   let val (is_yes, is_no) = answers_up_to (S vm')
                       fun by r more is = by_rule hi rx r [(rm, hm')] more is
                   in answer hi rx (succ_run hi (rm, hm')) (fn (rw, h, outcomes) =>
                        two_ways hi rv ih (further hi rw h (fn below => outcomes (by r1 [below] is_yes, by r3 [] is_no)), by r2 [] is_no) done) end) | _ => wrong)
               in members (loop [hxd] [] (fn k => phi vx k) base step, fn p_ =>
                    some_decision q (fn hi => fn done =>
                      let val rx = input hi
                          val (is_yes, is_no) = answers (vm, vx, q)
                      in evaluate hi rx t_program (fn (n1, u1) => run_program hi p_ (both hi rx (#1 n1)) [hxd, #2 n1] [] (fn (r, h) =>
                           two_ways hi r h (by_rule hi rx r4 [n1] [u1] is_yes, by_rule hi rx r5 [n1] [u1] is_no) done)) end)) end))
               | _ => wrong ()) end | _ => wrong ()))
        val th = up_to ["bounded_all"] (decidable vm vd (bounded_all vy vt' vp)) th
      in for_settings [y, p, t'] ([h_name, h_formula, h_term] @ bound_absent @ [evaluable_, decided_]) th end
  end
end;
