(* program/mktds/mktds_truth_prefix_programs.ML: for each n, how the truth formulas of the level n + 1 treat quantifiers: programs that prove this in PA
   from the
   numeral of n. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_prefix_facts.ML.dev.md.

   The statements are in section 2 of mktds_truth_program_statements.ML. *)
use "mktds/mktds_truth_prefix_loops.ML";
structure MKTDSTruthPrefixPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSTruthPrefixInstances MKTDSTruthPrefixLoops
    structure A = MKTDSArithmetic
    structure C = MKTDSArithmeticSearch
    structure D = MKTDSDecisionPrograms
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticModel
    structure PC = MKTDSProofContexts
    structure PF = MKTDSTruthPrefixFacts
    structure PI = MKTDSProgramInstances
    structure PM = MKTDSTruthPrefixMoved
    structure PN = MKTDSTruthPrefixNames
    structure Q = MKTDSQuantifierPrefix
    structure R = MKTDSExtensionTruth
    structure RN = MKTDSTruthPrefixRenaming
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure ST = MKTDSSigmaTruth
    structure Sy = MKTDSSymbolPrograms
    structure W = MKTDSTheoryTowers
    val (element, set_of, next, n_, pair_) = (A.element, A.member_set, N.next, F.n_, F.pa_pair)
    val (v_, k_) = (MKTDSTruthPrefixLevels.v_, MKTDSTruthPrefixLevels.k_)
    val code_true_after = MKTDSEvaluationFormulas.code_true_after
    val [k, p, q, t, x, z] = List.map V ["k", "p", "q", "t", "x", "z0"]
    val [vp, vq, vt, vx, vz] = List.map Var [p, q, t, x, z]
    fun wrong s = raise MKTDS ("prefix programs: " ^ s)
    fun proves c w = proof w c A.pa
    val iff_ = S.iff_
    val closed_codes = allInE C.closed_terms_are_codes
    val list_code = PM.code_of_term (term_of [] S.list_)
  in
    (* ---- the formulas before the quantifiers ----
       whole_(sign, p, t): for the move p and the moves t after it; part_: for the part of the formula at the longer list, with the parameters v_ and k_ *)
    fun whole_ sign (p, t) = code_true_after (PF.first (sign, A.variable p, t))
    fun part_ sign (t, q, x) = PF.after_moves (PF.first (sign, A.variable k_, t)) (pair_ x (S.longer (q, A.variable v_, S.list_)))
    fun implication c = case c of Node ("code_imp", _, [g, Node ("code_imp", _, [a, b])]) => (g, a, b) | _ => wrong "implication"
    fun turned_around h = case concl h of
        Node (_, _, [Node (_, _, [u, v])]) => notI (eq v u) (notE h (sym (assume (eq v u)))) | _ => wrong "turned_around"
    val variables = [hp, ht, cq, cx]
    val args = [PI.closed_argument cq, PI.closed_argument cx]
    fun absent sides z u = PI.under_sets (List.map set_of variables) (PI.absent_from (sides @ List.map set_of variables, args) z u)
    (* which names are not free in them: for all p, t, q, x, if p is not free in t and the sides hold *)
    val part_sides = move_side vp @ moves_side vt @ [not_free vp vt, not_free v_ vt, not_free k_ vt]
    fun absences sign =
      let val sides = List.map assume part_sides
          val sides = sides @ List.map turned_around (List.take (sides, length fixed_names))
          (* |- z is not free in code_true_after(u), for the name z of hz and a list of moves u *)
          fun matrix hz u = impEs (at_typed PN.absent_from_matrix [hz, term_of variables u])
                [let val q = neg (eq (element hz) n_) in case List.find (fn th => concl th = q) sides of SOME th => th | NONE => F.apart (element hz) n_ end,
                 absent sides (element hz) u]
          val (move_, later) = (PF.first (sign, A.variable vp, vt), PF.first (sign, A.variable k_, vt))
          val c = part_ sign (vt, vq, vx)
          val no_n = let val e = R.definition c in move (not_free n_) (sym e) (absent sides n_ (definiens e)) end
      in PC.all_trees variables (impIs part_sides (andIs
           [absent (matrix hp later :: sides) vp c, no_n, matrix (PI.name_theorem v_) move_, matrix (PI.name_theorem k_) move_])) end
    (* z is not p and no name of fixed_names: z is not free in the formula g *)
    val hz = assume (mem vz A.names)
    val apart_sides = neg (eq vz vp) :: List.map (is_not vz) fixed_names
    fun absence g =
      let val sides = List.map assume apart_sides
          val th = MKTDSArithmeticEquations.given [set_of hz] (absent (set_of hz :: sides @ List.map turned_around sides) vz g)
      in PC.all_trees [hz, hp, cq, cx] (impIs apart_sides th) end

    (* ---- programs for each n ----
       the inputs are the numeral m of n and ts. body gets the input, the runs of its parts, the opened programs, |- n in omega, |- m stands for n, and the
       function for the end *)
    val (hm, hn) = (S.hm, S.hn)
    val stands_ = assume (S.stands (element hm) (element hn))
    fun at_level statement ts c programs_ body =
      let
        val (k, text) = (case statement of Node ("ExIn", [k], [_, q]) => (k, q) | _ => wrong "at_level")
        val hs = List.map RP.as_tree (hm :: ts)
        val hi = M.tree hs (tuple (List.map element (hm :: ts)))
      in PI.exactly statement (MKTDSQuantifierRules.with_rules programs_ (fn rules =>
           let val run_ = ref NONE
               val th = body hi (leaves hi hs (input hi)) rules (fn (r, h) => (run_ := SOME r; PC.result_is hi r (proves c) h))
               val th = PC.all_trees [hm, hn] (impI (concl stands_) (PC.all_trees ts th))
           in exInI k text (#program (valOf (!run_))) th end)) end

    (* what is known at the level n: the runs of m_n and of the moves, and what these trees are. own: which of the two lists of moves *)
    val hp' = Q.move_is_name hn
    val p' = element hp'
    val p_sides = PN.apart_parts (allInE PN.moves_are_apart hn)
    fun t_term own = PN.term_moves own hn
    fun t_sides own = List.map own (PN.fixed_absent hn)
    fun no_p own = own (impE (at_typed PN.absent_from_moves [hp', hn]) (allInE Q.move_is_new hn))
    (* the side conditions ps, from |- each of them somewhere in facts *)
    fun picked facts ps = List.map (fn p => case List.find (fn th => concl th = p) facts of SOME th => th | NONE => wrong "picked") ps
    fun with_moves hi rs rule use =
      D.run_program hi rule (both hi (Sy.run_for hi rs [] zero) (hd rs)) [hm] [] (fn (r, row) =>
        let val e = impE (allInE (open_def_with [V "n0"] row) hn) stands_
        in use (rs @ leaves hi (move_trees hn) (renamed_result e r)) end)
    (* |- no earlier move is free in g, from absence g for the variables; cq: |- q in closed_terms, for a term q *)
    fun no_earlier_moves cq law =
      let val x0 = V "x0"
          val h = assume (mem (Var x0) (Q.earlier (element hn)))
          val name_ = Q.of_earlier hn (fn w => mem w A.names) Q.move_names_are_names h
          val apart = PN.apart_parts (Q.of_earlier hn PN.says_apart PN.moves_are_apart h)
          val e = assume (eq (Var x0) p')
          val new = notI (concl e) (notE (allInE Q.move_is_new hn) (move (fn w => mem w (Q.earlier (element hn))) e h))
      in allInI x0 (Q.earlier (element hn)) (impEs (at_typed law [name_, hp', cq, cx]) (new :: apart)) end
    (* n quantifiers on both sides: w: the run of a proof of g --> (a --> b) with |- it is one. use gets the run of the proof of g --> (the longer a -->
       the longer b), for the kind own of
       quantifiers, |- it is one, and the runs of the row *)
    fun with_quantifiers hi known rule (own, code) clear (w : run, h) use =
      let
        val (g, a, b) = implication (#2 (RP.proof_facts h))
        val cs = List.map code [g, a, b]
        val run = Sy.run_for hi known []
      in D.run_program hi rule (both hi (tuple_run hi (List.map run [g, a, b] @ [w])) (hd known)) (List.map M.code_tree cs @ [#result w, hm]) (cs @ [h])
         (fn (r, row) =>
           members (impE (allInE (open_def_with [V "n0", V "w1", V "w2", V "x0"] row) hn) stands_, fn (h1, rest) => members (rest, fn (h2, both_) =>
             let val [_, ca, cb] = cs
                 val trees_ = List.map M.code_tree (List.concat (List.map (fn c => prefix_codes c hn) [ca, cb]))
                 val row_ = leaves hi (M.name_tree hp' :: trees_ @ [h1, h2]) (renamed_result (andE1 both_) r)
                 val proofs_ = impE (andE2 both_) clear
                 val w' = List.nth (row_, if own = "some" then 5 else 6)
             in use ((w', (if own = "some" then andE1 else andE2) proofs_), List.take (row_, 5)) end))) end

    (* ---- truth(n + 1) is a quantifier with the variable m_n before the prefix of the other kind ----
       sign: the sign of the first move; make: the quantifier; own: the part for this kind of truths, lists and prefixes in a pair "for some, for all" *)
    type kind = {truth : expr -> expr, moves : expr -> expr, sign : expr, make : expr -> expr -> expr, own : thm -> thm, goes_on : thm -> thm, moves_on : thm}
    val some_kind : kind = {truth = ST.sigma_truth, moves = Q.some_moves, sign = PF.some_sign, make = R.exists, own = andE1,
          goes_on = fn hc => #some_goes_on (begun hc), moves_on = #some_goes_on Q.moves}
    val all_kind : kind = {truth = ST.pi_truth, moves = Q.all_moves, sign = PF.all_sign, make = A.forall, own = andE2,
          goes_on = fn hc => #all_goes_on (begun hc), moves_on = #all_goes_on Q.moves}
    val n' = element hn
    val hn1 = W.next_natural hn
    (* of the kind: |- its truth(n + 1) = the quantifier before the other prefix; the other kind, its name, and its list of moves *)
    fun opened_truth ({truth, moves, goes_on, moves_on, own, ...} : kind) =
      let val u = truth (next n')
          val hc = allInE PN.matrix_is_code (PN.term_moves own hn1)
          val e = trans (unfold [] u) (allInE (goes_on hc) hn)
          val m = moves (next n')
          fun replaced w u = if u = m then w else case u of Node (f, xs, us) => Node (f, xs, List.map (replaced w) us) | _ => u
      in trans e (cong (fn w => replaced w (definiens e)) (allInE moves_on hn)) end
    fun other_of ({sign, ...} : kind) = if sign = PF.some_sign then ("all", andE2, Q.all_prefix, Q.all_moves) else ("some", andE1, Q.some_prefix, Q.some_moves)
    fun instance_of_prefix (own, hz, hc) no =          (* |- z is not free in the prefix before the code of hc, from |- it is not free in this *)
      let val (z, c) = (element hz, element hc)
      in own (impE (at_typed PN.absent_from_prefixes [hz, hc, hn]) (orI2 (mem z (Q.earlier n')) no)) end
    fun run_rule hi known rule hs facts ps use =
      RP.use_rule hi rule (List.map (Sy.run_for hi known [] o element) hs @ List.map #1 ps) (hs @ List.map (fn (r : run, _) => #result r) ps)
        (facts @ List.map #2 ps) use

    (* ---- a formula that begins with a quantifier ---- *)
    val (ny, name_y) = (S.ny, MKTDSVariableLists.name_of_listed S.ny)
    fun quantified statement (kind : kind) signs programs_ moved_ =
      let
        val {truth, sign, make, own, ...} = kind
        val (other, pick, prefix_, moves_) = other_of kind
        val laws = List.map (fn c => no_earlier_moves cq (absence (#1 (implication c)))) (quantified_at signs (vp, vt, vq, vx))
        val absent_law = absences sign
        val ht' = t_term pick
        val t' = element ht'
        val (T, e_T) = (truth (next n'), opened_truth kind)
        val code = PM.code [hp', name_y, allInE C.terms_are_codes ht', list_code, closed_codes cx, closed_codes cq]
        val (hc, hd_) = (code (whole_ sign (p', t')), code (part_ sign (t', vq, vx)))
        val (ha, hd') = (pick (at_typed PN.prefixes_are_codes [hc, hn]), pick (at_typed PN.prefixes_are_codes [hd_, hn]))
        val (whole, longer_) = (pair_ (MKTDSExtensionProofs.number (#2 signs) [vq, vx]) S.list_, pair_ vx (S.longer (vq, A.variable vy, S.list_)))
        val said = iff_ (S.truth_at T (MKTDSExtensionProofs.number (#2 signs) [vq, vx], S.list_), make vy (S.truth_at T (vx, S.longer (vq, A.variable vy,
           S.list_))))
        val sides = p_sides @ t_sides pick @ [no_p pick]
        val [no_p_part, no_n_part, no_v, no_k] = parts 4 (impEs (at_typed absent_law [hp', ht', cq, cx])
              (picked sides (move_side p' @ moves_side t' @ [not_free p' t', not_free v_ t', not_free k_ t'])))
        val not_in_truth = own (impE (at_typed PN.absent_from_truth [name_y, hn1]) (#2 (MKTDSVariableLists.listed_parts ny)))
        fun under hz hc no = instance_of_prefix (pick, hz, hc) no
        val moved_sides = picked sides (move_side p') @ [under hp' hd_ no_p_part, under (PI.name_theorem v_) hc no_v, under (PI.name_theorem k_) hc no_k,
              under (PI.name_theorem n_) hd_ no_n_part, move (not_free vy) e_T not_in_truth]
        fun closed_up th =
          let val at_ = MKTDSExtensionReflection.for_term
              fun says w1 w2 = iff_ (w1, make vy w2)
              fun all_ p = A.forall n_ (oimp (PF.known_as p) T)
              val w = #1 (RP.proof_facts th)
              val th = move (fn c => proves (iff_ (A.forall n_ (oimp (PF.known_as whole) c), make vy (A.forall n_ (oimp (PF.known_as longer_) c)))) w) (sym
                 e_T) th
              val th = move (fn c => proves (says c (all_ longer_)) w) (sym (R.definition (sy "code_for_term" [T, whole]))) th
          in move (fn c => proves (says (sy "code_for_term" [T, whole]) c) w) (sym (R.definition (sy "code_for_term" [T, longer_]))) th end
      in at_level statement [ny, cq, cx] said ([moves_loop, proofs_loop, moved_] @ programs_) (fn hi => fn rs => fn rules => fn done =>
        case rules of
          moves_rule :: loop_rule :: moved_rule :: more =>
            with_moves hi rs moves_rule (fn known =>
              let
                fun each [] _ known ws = run_rule hi known moved_rule [hp', ny, cq, cx, ha, hd'] moved_sides (rev ws) (fn (r, th) => done (r, closed_up th))
                  | each (rule :: more) laws known ws =
                      run_rule hi known rule [hp', ht', cq, cx] (picked sides (move_side p' @ moves_side t')) [] (fn w =>
                        with_quantifiers hi known loop_rule (other, code) (hd laws) w (fn (w', row) => each more (tl laws) (known @ row) (w' :: ws)))
              in each more laws known [] end)
        | _ => wrong "quantified") end
    val some_at_level = quantified S.some_at_level some_kind some_signs quantified_some PM.moved_some
    val all_at_level = quantified S.all_at_level all_kind all_signs quantified_all PM.moved_all

    (* ---- a formula that begins with another symbol ----
       The first move does nothing for it, and the truth of the other kind for the level n says the same *)
    fun passed statement (kind : kind) (sign, begins) programs_ passing =
      let
        val {truth, make, ...} = kind
        val (other, pick, prefix_, moves_) = other_of kind
        val other_truth = if other = "all" then ST.pi_truth else ST.sigma_truth
        val (T, e_T) = (truth (next n'), opened_truth kind)
        val (U, e_U) = (other_truth n', unfold [] (other_truth n'))
        val (h, g) = (PF.known_as (pair_ vx S.list_), oneg (MKTDSEvaluationFormulas.code_begins begins vx))
        val law = no_earlier_moves cx (absence (#1 (implication (hd (passed_at (sign, begins) (vp, vt, vx))))))
        val absent_law =
          let val sides = move_side vp val facts = List.map assume sides val facts = facts @ List.map turned_around facts
          in PC.all_trees [hp, cx] (impIs sides (andIs [absent facts vp h, absent facts vp g, absent facts n_ g])) end
        val ht' = t_term pick
        val t' = element ht'
        val code = PM.code [hp', allInE C.terms_are_codes ht', list_code, closed_codes cx]
        val (hc, hc') = (code (whole_ sign (p', t')), code (code_true_after t'))
        val (ha, hb) = (pick (at_typed PN.prefixes_are_codes [hc, hn]), pick (at_typed PN.prefixes_are_codes [hc', hn]))
        val sides = p_sides @ t_sides pick
        val not_in_matrix = impEs (at_typed PN.absent_from_matrix [hp', ht']) (picked sides [neg (eq p' n_)] @ [no_p pick])
        val [no_1, no_2, no_3] = parts 3 (impEs (at_typed absent_law [hp', cx]) (picked sides (move_side p')))
        val whole = pair_ vx S.list_
        val said = oimp g (iff_ (S.truth_at T (vx, S.list_), S.truth_at U (vx, S.list_)))
        fun closed_up th =
          let val w = #1 (RP.proof_facts th)
              fun all_ c = A.forall n_ (oimp h c)
              fun says c d = proves (oimp g (iff_ (c, d))) w
              val (b, for_) = (element hb, fn c => sy "code_for_term" [c, whole])
              val th = move (fn c => says (all_ c) (all_ b)) (sym e_T) th
              val th = move (fn c => says (all_ T) (all_ c)) (sym e_U) th
              val th = move (fn c => says c (all_ U)) (sym (R.definition (for_ T))) th
          in move (fn c => says (for_ T) c) (sym (R.definition (for_ U))) th end
      in at_level statement [cx] said ([moves_loop, proofs_loop, passing] @ programs_) (fn hi => fn rs => fn rules => fn done =>
        case rules of
          [moves_rule, loop_rule, passing_rule, rule1, rule2] =>
            with_moves hi rs moves_rule (fn known =>
              let fun one rule known use = run_rule hi known rule [hp', ht', cx] (picked sides (move_side p' @ moves_side t')) [] (fn w =>
                        with_quantifiers hi known loop_rule (other, code) law w (fn (w', row) => use (w', known @ row)))
              in one rule1 known (fn (w1, known) => one rule2 known (fn (w2, known) =>
                   run_rule hi known passing_rule [hp', code h, code g, ha, hb] [no_1, no_2, instance_of_prefix (pick, hp', hc') not_in_matrix, no_3] [w1, w2]
                     (fn (r, th) => done (r, closed_up th)))) end)
        | _ => wrong "passed") end
    val sigma_passes = passed S.sigma_passes some_kind (PF.some_sign, "some") passed_some RN.passing_for_some
    val pi_passes = passed S.pi_passes all_kind (PF.all_sign, "all") passed_all RN.passing_for_all
  end
end;
