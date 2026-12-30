(* program/mktds/mktds_layer_programs.ML: what programs give in a context, they give under one more assumption y = n too. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_quantifier_programs.ML";
use "mktds/mktds_rule_formulas.ML";
structure MKTDSLayerPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSEquationPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure G = MKTDSRuleFormulas
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    fun no_ x c = sy "NotFreeIn" [x, c]
    val [m, k, n, w, t'] = List.map V ["m", "k", "n", "w", "t'"]
    val [vm, vk, vn, vw, vt'] = List.map Var [m, k, n, w, t']
  in
    (* ---- the assumption y = n as a pair ---- *)
    fun equation_parts (s, t) =       (* |- (s = t) = (the tag, (f, t)) *)
      let val e = unfold [] (equal s t) val e' = unfold [] (definiens e) in trans e e' end
    val d_layer = value_layer vd vy
    val m_layer = layer vm vy
    val layer_domain = impEs (at_with [] [vd, vy] value_layer_is_domain) [h_domain, h_name]
    (* the parts of the input z of the layer: use gets x in d with its run, n in numerals with its run, the run and the tree of the assumption, and |- z = ... *)
    fun with_layer hi (rz : run) hz use = of_value_layer hz (fn (hx, hn, e) =>
      let
        val tx = allInE (open_def h_domain) hx
        val hh = assumption_tree hn
        val r = renamed_result e rz
        val (rx, rh) = (left hi r (tx, hh), right hi r (tx, hh))
        val e2 = equation_parts (y_, element hn)
        val (tag, f, tn) = case definiens e2 of Node (_, _, [a, Node (_, _, [b, _])]) => (M.tree [] a, M.tree [ty] b, tree_of hn) | _ => wrong ()
        val rh' = renamed_result e2 rh
        val rn = right hi (right hi rh' (tag, M.tree [f, tn] (pair (element f) (element tn)))) (f, tn)
      in use {hx = hx, tx = tx, rx = rx, hn = hn, rn = rn, hh = hh, rh = rh, e = e} end)
    (* a fact about (x, y = n) is one about z *)
    fun about_z q e th = move q (sym e) th
    val lift_program = impE (allE vm (allInE (MKTDSArithmeticLaws.renamed lifts) hy)) h_context
    val new_program = impE (allE vm (allInE (MKTDSArithmeticLaws.renamed assumption_provers) hy)) h_context
    fun opened_program (hk, h) = (hk, open_def_with (List.map (fn _ => fresh ()) (body_variables (concl h))) h)
    fun layer_theorem xs hs th = allIs ([m, d, y] @ xs) (impIs (List.map concl ([h_context, h_domain, h_name] @ hs)) (impE (impI (concl layer_domain) th) layer_domain))
    val z' = V "x" val vz' = Var z'
    val h_x = assume (mem vz' d_layer)
    fun under_layer_program t body =
      close_def_with [k, x, w] (evaluable m_layer d_layer t) (exists_program [h_x] [] vz' (value_under m_layer vz' t) body)
    fun pair_run hi [r] = r | pair_run hi (r :: rs) = both hi r (pair_run hi rs) | pair_run _ [] = wrong ()
    fun absent_from facts sets_ x u = E.given sets_ (up_to formula_names (no_ x u) (#not_free (MKTDSSideConditions.prover (facts @ sets_)) x (raw_code u)))
    (* a proof of c under x gives one under z: c and |- it is a tree, |- y is not free in it, and the run and the fact of the proof *)
    fun lifted hi lift_ l (tc, rc, no) (ru, hu) use =
      let val {tx, rx, hh, rh, e, ...} = l
      in run_program hi lift_ (pair_run hi [rx, rh, rc, ru]) [tx, hh, tc, #result ru] [no, hu] (fn (r, h) =>
           use (r, about_z (fn w => under m_layer w (element tc) (result_of r)) e h)) end
    (* y has the value n *)
    val new_value =
      layer_theorem [] [] (members (new_program, fn p => let val p = opened_program p in under_layer_program y_ (fn (hi, _) => fn done =>
        with_layer hi (input hi) h_x (fn {tx, rx, hn, rn, hh, rh, e, ...} =>
          run_program hi p (both hi rx rh) [tx, hh] [] (fn (r, h) =>
            done (value_result hi (m_layer, vz', y_) (rn, hn) (r, about_z (fn w => under m_layer w (element hh) (result_of r)) e h))))) end))
    (* the value of a term without y *)
    val no_y = assume (no_ vy vt')
    val lifted_value =
      layer_theorem [t'] [h_term, no_y, evaluable_] (members (lift_program, fn p => let val p = opened_program p in members (open_def evaluable_, fn (he, e_law) =>
        under_layer_program vt' (fn (hi, _) => fn done => with_layer hi (input hi) h_x (fn l =>
          run_program hi (he, e_law) (#rx l) [#hx l] [] (fn (r, h) => with_value hi r h (fn ((rv, hv), u) =>
            let val c = equal vt' (element hv) val tv = tree_of hv
                val no = absent_from [no_y, E.not_free_in (member_set hy) (E.closed_numeral hv)] (member_set hy :: List.map member_set [hv, tt]) vy c
            in lifted hi p l (M.tree [tt, tv] c, run_for hi [rv] [tt] c, no) u (fn u => done (value_result hi (m_layer, vz', vt') (rv, hv) u)) end)))))  end))

    (* ---- the table of the smaller numbers ----
       isLookup(m, d): one program decides code_checked(n), under each x in d, for each numeral n *)
    val () = define_form ("isLookup", ["m", "d"], ex_in k programs (all_in x vd (all_in n numerals (gives_w vk (pair vx vn) (choice_under vm vx (G.code_checked vn) (oneg (G.code_checked vn)))))))
    fun lookup m d = sy "isLookup" [m, d]
    val h_lookup = assume (lookup vm vd)
    val checked_names = ["code_checked", "bounded_ex", "bounded_all"]
    val lifted_lookup =
      let val c = G.code_checked vn
          val sets_ = [member_set hy, member_set hn]
          val no = E.given sets_ (up_to ("pa_pair" :: checked_names @ formula_names) (no_ vy c)
            (#not_free (MKTDSSideConditions.prover (E.not_free_in (member_set hy) (E.closed_numeral hn) :: name_facts @ sets_)) vy
              (case #1 (opened ("pa_pair" :: checked_names @ formula_names) (eq c c)) of Node (_, _, [_, v]) => v | _ => wrong ())))
          val no' = absent_from [no] (member_set (M.tree [tree_of hn] c) :: sets_) vy (oneg c)
          val tn = tree_of hn
          fun known no c = (M.tree [tn] c, no, c)
      in layer_theorem [] [h_lookup] (members (lift_program, fn p => let val p = opened_program p in members (open_def h_lookup, fn (hl, l_law) =>
           close_def_with [k, x, n, w] (lookup m_layer d_layer) (exists_program [h_x, hn] [] (pair vz' vn) (choice_under m_layer vz' c (oneg c)) (fn (hi, [rz, rn]) => (fn done =>
             with_layer hi rz h_x (fn l => run_program hi (hl, l_law) (both hi (#rx l) rn) [#hx l, hn] [] (fn (r, h) =>
               let
                 fun outcome_ no c (flag, result_) : outcome1 =
                   let val tc = M.tree [tn] c val rc = run_for hi [rn] [] c
                   in {other = fn ru => choice_run hi flag (guessed hi (pair_run hi [#rx l, #rh l, rc, ru]) (#1 p)),
                       real = fn u => fn use => lifted hi p l (tc, rc, no) u (fn u => use (choice_run hi flag (#1 u), result_ u))} end
                 val at_ = (m_layer, vz', c, oneg c)
               in two_ways hi r h (outcome_ no c (hyes, first_of at_), outcome_ no' (oneg c) (hno, second_of at_)) done end))) | _ => wrong))) end)) end
  end
end;
