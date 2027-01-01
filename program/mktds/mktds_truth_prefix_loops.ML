(* program/mktds/mktds_truth_prefix_loops.ML: two recursions on the numeral of n: the program that makes the lists of moves, and the program that puts n
   quantifiers
   on both sides of a proved implication. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_prefix_facts.ML.dev.md. *)
use "mktds/mktds_truth_prefix_names.ML";
structure MKTDSTruthPrefixLoops =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticModel
    structure NN = MKTDSNaturalNumerals
    structure PN = MKTDSTruthPrefixNames
    structure Q = MKTDSQuantifierPrefix
    structure QR = MKTDSQuantifierRules
    structure R = MKTDSExtensionTruth
    structure RP = MKTDSRulePrograms
    structure Sy = MKTDSSymbolPrograms
    structure TR = MKTDSTruthPrefixRules
    structure V' = MKTDSMetalemmaVerifier
    structure W = MKTDSTheoryTowers
    val (element, set_of, omega, next, trees) = (A.element, A.member_set, W.omega, N.next, M.trees)
    val [a, b, h, m, n, u, v, x, u1, u2] = List.map V ["a", "b", "h", "m", "n0", "u", "v", "x0", "w1", "w2"]
    val [va, vb, vh, vm, vn, vu, vv, vx, vu1, vu2] = List.map Var [a, b, h, m, n, u, v, x, u1, u2]
    val stands = NN.stands
    fun proves c w = proof w c A.pa
  in
    (* ---- what a loop says of its result for the numeral m ----
       It says for each n: if m stands for n, then p(n). For one n with this property it is enough to prove p(n) *)
    fun for_number m p = all_in n omega (imp (stands m vn) (p vn))
    fun number_is sets h h' = case (concl h, concl h') of       (* |- k = n, from |- m stands for k and |- m stands for n *)
        (Node (_, _, [Node (_, _, [m, k]), _]), Node (_, _, [Node (_, _, [_, n]), _])) =>
          impE (iffE1 (impE (at_with sets [m, n] (impE (at_with sets [m, k] NN.numeral_values_are_unique) h)) h')) (refl m)
      | _ => raise MKTDS "number_is"
    fun at_number sets hn st p th =
      let val hk = assume (mem vn omega) val st' = assume (stands (#1 (case concl st of Node (_, _, [Node (_, _, [m, n]), _]) => (m, n) | _ => raise MKTDS
         "at_number")) vn)
      in allInI n omega (impI (concl st') (move p (number_is (set_of hn :: set_of hk :: sets) st st') th)) end

    (* ---- the lists of moves ---- *)
    fun row_of_moves n = tuple [Q.move_name n, Q.some_moves n, Q.all_moves n]
    val () = define_form ("isRowOfMoves", ["m", "v"], for_number vm (fn n => eq vv (row_of_moves n)))
    fun moves_row m v = sy "isRowOfMoves" [m, v]
    val zero_set = set_of MKTDSArithmeticEquations.zero_numeral
    fun next_set hm = set_of (MKTDSArithmeticEquations.succ_numeral hm)
    fun name_tree_ hn = M.name_tree (Q.move_is_name hn)
    fun move_trees hn = [name_tree_ hn, allInE RP.terms_are_trees (PN.term_moves andE1 hn), allInE RP.terms_are_trees (PN.term_moves andE2 hn)]
    fun run_ hi known u = Sy.run_for hi known [] u
    (* |- the run r has the result u, as u = w is known by e: |- w = u *)
    fun named e r = renamed_result (sym e) r
    fun row_result sets hn st say w (p : expr -> expr) th = close_def_with [n] (say w) (at_number sets hn st p th)
    val moves_loop =
      let
        fun finish done (runs, sets, hn, st, m, hi) =
          let val r = tuple_run hi runs val w = result_of r
          in done (r, row_result sets hn st (moves_row m) w (fn n => eq w (row_of_moves n)) (refl w)) end
        val base = D.exists_program [] [] (tuple []) (moves_row A.pa_zero) (fn (hi, _) => fn done =>
              finish done ([named Q.names_begin (run_ hi [] Q.first_move_name), named (#some_begins Q.moves) (run_ hi [] A.pa_zero),
                named (#all_begins Q.moves) (run_ hi [] A.pa_zero)], [zero_set], W.zero_natural, NN.zero_stands, A.pa_zero, hi))
        val (hm, hv) = (D.hm', D.hv')
        val (m', v') = (element hm, element hv)
        val step = D.exists_program [hm, hv] [moves_row m' v'] (D.step_input []) (moves_row (A.succ m')) (fn (hi, rs) => fn done =>
              members (allInE NN.each_numeral_has_a_value hm, fn (hn, st) =>
                let
                  val e = impE (allInE (open_def_with [n] (assume (moves_row m' v'))) hn) st
                  val n' = element hn
                  val known = leaves hi (move_trees hn) (renamed_result e (run_for hi rs [] v'))
                  fun new e u = named (allInE e hn) (run_ hi known u)
                in finish done ([new Q.names_go_on (bit0 (Q.move_name n')), new (#some_goes_on Q.moves) (Q.moved (Q.some_sign, n', Q.all_moves n')),
                     new (#all_goes_on Q.moves) (Q.moved (Q.all_sign, n', Q.some_moves n'))], [set_of hm, next_set hm], W.next_natural hn, NN.succ_stands
                        (hm, hn, st), A.succ m', hi) end))
      in D.loop [] [] moves_row base step end

    (* ---- quantifiers on both sides of an implication ----
       u proves h --> (a --> b). The row for n has the first name for the next step, the formulas a and b with n quantifiers, which begin with "for some" or
       "for all", and proofs of h --> (the one --> the other) for the two kinds.
       [WHY] The row has its trees in each case, but the proofs are proofs only if no earlier move is free in h: the rule needs this at each step, and the
       condition depends on n, so it cannot be a premise of the recursion. *)
    fun without_moves n = all_in x (Q.earlier n) (not_free vx vh)
    fun says_some n = oimp vh (oimp (Q.some_prefix va n) (Q.some_prefix vb n))
    fun says_all n = oimp vh (oimp (Q.all_prefix va n) (Q.all_prefix vb n))
    fun row_of_proofs n (w1, w2) = tuple [Q.move_name n, Q.some_prefix va n, Q.all_prefix va n, Q.some_prefix vb n, Q.all_prefix vb n, w1, w2]
    fun both_proved n (w1, w2) = imp (without_moves n) (conj (proves (says_some n) w1) (proves (says_all n) w2))
    fun some_row v n = ex_in u1 trees (ex_in u2 trees (conj (eq v (row_of_proofs n (vu1, vu2))) (both_proved n (vu1, vu2))))
    val () = define_form ("isRowOfProofs", ["h", "a", "b", "m", "v"], for_number vm (some_row vv))
    fun proofs_row m v = sy "isRowOfProofs" [vh, va, vb, m, v]
    val loop_inputs as [hh, ha, hb, hu] = List.map (fn v => assume (mem v trees)) [vh, va, vb, vu]
    val loop_premises = [mem vh V'.codes, mem va V'.codes, mem vb V'.codes, proves (oimp vh (oimp va vb)) vu]
    val [ch, ca, cb, pu] = List.map assume loop_premises
    fun code_tree h = M.code_tree h
    (* |- some_prefix(c, n), all_prefix(c, n) in codes *)
    fun prefix_codes hc hn = let val th = at_typed PN.prefixes_are_codes [hc, hn] in [andE1 th, andE2 th] end
    (* the run of a rule whose side conditions hold only under the condition c: |- its result is one tree, and |- c --> this is a proof.
       facts gives the side conditions and the premises from |- c *)
    fun conditional hi (rule_ as (hk, law)) rs hs c facts conclusion use =
      let val r = tuple_run hi rs
      in with_total hk (#result r) (fn (hw, comp) =>
           let val th = members (impEs (at_typed law hs) (facts (assume c)), fn (hw', h) =>
                     move (proves conclusion) (unique (List.map set_of [hk, #result r, hw, hw']) (andE1 h, comp)) (andE2 h))
           in use (after hi r (hk, hw, comp), impI c th) end) end
    (* the equations of MKTDSQuantifierPrefix.prefixes for a formula. [WHY] They are proved for the variable f, as a and b are bound in their proofs *)
    val begun =
      let val f = V "f" val sf = assume (set (Var f))
          val {some_begins, all_begins, some_goes_on, all_goes_on} = Q.prefixes sf
          val [l1, l2, l3, l4] = List.map (allSetI f o MKTDSArithmeticLaws.renamed) [some_begins, all_begins, some_goes_on, all_goes_on]
      in fn hc => let val s = set_of hc in {some_begins = allSetE l1 s, all_begins = allSetE l2 s, some_goes_on = allSetE l3 s, all_goes_on = allSetE l4 s}
         end end
    val proofs_loop =
      let
        fun finish done (runs, (r1 : run, r2 : run), fact, sets, hn, st, m, hi) =
          let val r = tuple_run hi (runs @ [r1, r2])
              val w = result_of r val n' = element hn
              val (w1, w2) = (result_of r1, result_of r2)
              fun inner w1 w2 = conj (eq w (row_of_proofs n' (w1, w2))) (both_proved n' (w1, w2))
              val th = exInI u1 (ex_in u2 trees (inner vu1 vu2)) (#result r1) (exInI u2 (inner w1 vu2) (#result r2) (andI2 (refl w) fact))
              val th = at_number sets hn st (some_row w) th
          in done (r, close_def_with [n, u1, u2, x] (proofs_row m w) th) end
        val base = D.exists_program loop_inputs loop_premises (tuple (List.map element loop_inputs)) (proofs_row A.pa_zero) (fn (hi, [_, ra, rb, ru]) =>
           (fn done =>
              let
                val (za, zb) = (begun ca, begun cb)
                fun both (e1, e2) = move (fn w => proves (oimp vh (oimp (left_side e1) w)) vu) (sym e2) (move (fn w => proves (oimp vh (oimp w vb)) vu)
                   (sym e1) pu)
                val fact = impI (without_moves zero) (andI2 (both (#some_begins za, #some_begins zb)) (both (#all_begins za, #all_begins zb)))
              in finish done ([named Q.names_begin (run_ hi [] Q.first_move_name), named (#some_begins za) ra, named (#all_begins za) ra, named
                 (#some_begins zb) rb,
                   named (#all_begins zb) rb], (ru, ru), fact, [zero_set], W.zero_natural, NN.zero_stands, A.pa_zero, hi) end)
              | _ => raise MKTDS "proofs_loop")
        val (hm, hv) = (D.hm', D.hv')
        val (m', v') = (element hm, element hv)
        val old = proofs_row m' v'
        val step = QR.with_rules [TR.some_step, TR.all_step] (fn rules =>
          D.exists_program (loop_inputs @ [hm, hv]) (loop_premises @ [old]) (D.step_input loop_inputs) (proofs_row (A.succ m')) (fn (hi, rs) => fn done =>
            members (allInE NN.each_numeral_has_a_value hm, fn (hn, st) =>
            members (impE (allInE (open_def_with [n, u1, u2, x] (assume old)) hn) st, fn (h1, rest) => members (rest, fn (h2, both) =>
              let
                val (e, n') = (andE1 both, element hn)
                val (some_rule, all_rule) = (hd rules, List.last rules)
                val [sa, aa] = prefix_codes ca hn val [sb, ab] = prefix_codes cb hn
                val hp = Q.move_is_name hn
                val known = leaves hi (M.name_tree hp :: List.map code_tree [sa, aa, sb, ab] @ [h1, h2]) (renamed_result e (run_for hi rs [] v'))
                val run = run_ hi (rs @ known)
                fun new e u = named (allInE e hn) (run u)
                val (za, zb) = (begun ca, begun cb)
                val p = element hp
                val later = without_moves (next n')
                (* |- p is not free in h, and |- no move before it is *)
                fun absent c = allInE c (Q.last_is_earlier hn)
                fun earlier c = let val hx = assume (mem vx (Q.earlier n')) in allInI x (Q.earlier n') (allInE c (Q.stays_earlier (hn, hx))) end
                (* rule: for the formulas with n quantifiers c --> d, and the proof w of this, own its part of the induction hypothesis *)
                fun one rule (make, hc, hd_, hw, own, e1, e2) use =
                  let val (c, d) = (element hc, element hd_)
                      val goal = oimp vh (oimp (make p c) (make p d))
                  in conditional hi rule (List.map run [p, vh, c, d, element hw]) [hp, ch, hc, hd_, hw] later
                       (fn c => [absent c, own (impE (andE2 both) (earlier c))]) goal (fn (r, th) =>
                       let val th = impE th (assume later)
                           val (e1, e2) = (allInE e1 hn, allInE e2 hn)
                           val th = move (fn w => proves (oimp vh (oimp w (make p d))) (result_of r)) (sym e1) th
                           val th = move (fn w => proves (oimp vh (oimp (left_side e1) w)) (result_of r)) (sym e2) th
                       in use (r, th) end) end
              in one some_rule (R.exists, aa, ab, h2, andE2, #some_goes_on za, #some_goes_on zb) (fn (r1, th1) =>
                 one all_rule (A.forall, sa, sb, h1, andE1, #all_goes_on za, #all_goes_on zb) (fn (r2, th2) =>
                   finish done ([new Q.names_go_on (bit0 p), new (#some_goes_on za) (R.exists p (element aa)), new (#all_goes_on za) (A.forall p (element sa)),
                       new (#some_goes_on zb) (R.exists p (element ab)), new (#all_goes_on zb) (A.forall p (element sb))], (r1, r2), impI later (andI2 th1 th2),
                     [set_of hm, next_set hm], W.next_natural hn, NN.succ_stands (hm, hn, st), A.succ m', hi))) end)))))
      in D.loop loop_inputs loop_premises proofs_row base step end
  end
end;
