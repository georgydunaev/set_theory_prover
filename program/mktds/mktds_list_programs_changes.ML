(* program/mktds/mktds_list_programs_changes.ML: a longer list still gives the names of a list their values, and a program gives the proofs. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md. *)
use "mktds/mktds_list_programs_rules.ML";
use "mktds/mktds_code_recursion_values.ML";
use "mktds/mktds_truth_connectives.ML";
structure MKTDSListChanges =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSListMembers
         MKTDSListRecursion MKTDSListTerms MKTDSListRules
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure M = MKTDSArithmeticNumbers
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure VL = MKTDSVariableLists
    val (element, set_of, trees, quotation, variable) = (A.element, A.member_set, M.trees, S.quotation, A.variable)
    fun wrong s = raise MKTDS ("list_changes: " ^ s)
    val h0 = M.tree [] zero
    val zero_side = Leaf MKTDSTreePrograms.zero_leaf
    val truth = oimp code_bot code_bot
    fun of_program (th : thm) use = members (th, use)
  in
    (* ---- the theorems of the other parts, with the formulas as they stand here ---- *)
    val (entry_of_first, entry_of_other) = (MKTDSTruthConnectives.entry_of_first, MKTDSTruthConnectives.entry_of_other)
    val names_are_compared = MKTDSCodeValues.names_are_compared
    fun number_equation ty =             (* |- the number of the variable y = the quotation of the variable y *)
      trans (unfold [] (S.variable_number (quotation (element ty)))) (sym (allInE quotation_of_variable ty))
    (* |- the formula (x, e, v) with x = the number of the variable h and the longer list as entry_of_first writes them, as value_formula: ty: |- h in trees *)
    fun restated f (ty, y, s) th =       (* f (x, e): the formula *)
      let val e = unfold [] (VL.longer_list y s)
          val th = move (fn w => f (w, definiens e)) (number_equation ty) th
      in move (fn w => f (quotation (variable (element ty)), w)) (sym e) th end
    (* the run of w, for |- w = (t1, (t2, t3)) and |- t1, t2, t3 in trees: the runs of the three *)
    fun three_runs hi (r : run) e (h1, h2, h3) =
      let val r = renamed_result e r
          val h23 = M.tree [h2, h3] (pair (element h2) (element h3))
          val rest = right hi r (h1, h23)
      in (left hi r (h1, h23), left hi rest (h2, h3), right hi rest (h2, h3)) end

    (* ---- the longer list ----
       For the list l of names, let g say that s gives them their values, and f that the longer list (y, y)s does. The program gives (g, (f, u)) with a
       proof u of "g --> f", or of "g --> for all y, f". It takes s and a code of y, and goes along l. *)
    val [g1, f1, u1] = List.map V ["g1", "f1", "u1"]
    val [vg1, vf1, vu1] = List.map Var [g1, f1, u1]
    fun result_form P w = ex_in g1 trees (ex_in f1 trees (ex_in u1 trees (conj (eq w (tuple [vg1, vf1, vu1])) (P (vg1, vf1, vu1)))))
    fun result_intro P (h1, h2, h3) facts =
      let val (g, f, u) = (element h1, element h2, element h3) val w = tuple [g, f, u]
          fun q (g, f, u) = conj (eq w (tuple [g, f, u])) (P (g, f, u))
      in exInI g1 (ex_in f1 trees (ex_in u1 trees (q (vg1, vf1, vu1)))) h1 (exInI f1 (ex_in u1 trees (q (g, vf1, vu1))) h2
           (exInI u1 (q (g, f, vu1)) h3 (andI2 (refl w) facts))) end
    fun with_result th use = members (th, fn (h1, th) => members (th, fn (h2, th) => members (th, fn (h3, th) => use ((h1, h2, h3), andE1 th, andE2 th))))
    val hs = assume (mem vs S.terms_) val ts = truth_term_tree hs
    val vz = Var (V "z") val hz = assume (is_tree vz) val hy = assume (mem vy S.object_names)
    val dz = assume (S.decodes vz vy)
    val (ty, ss) = (name_tree hy, set_of hs)
    val s_long = VL.longer_list vy vs
    val ss_long = VL.set_of_longer (hy, ss)
    val (own, longer) = (known_relation ss, known_relation ss_long)
    fun keeps_values (kind : kind) =
      let
        val sides = #side kind (vy, vs)
        fun says l (g, f, u) = conjs [S.knows vs (l, g), S.knows s_long (l, f), S.proves_ (#goal kind (vy, g, f)) u]
        fun phi l w = result_form (says l) w
        val y_name = VL.name_of_listed hy
        val inputs = ([(hs, ts), (hz, hz)], [hy])
        val premises = concl dz :: sides
        fun base quotations start = base_program inputs premises phi (fn (hi, rqs) => fn done =>
          quotations hi (List.nth (rqs, 1), ty, dz) (fn runs : name_runs =>
            RP.use_rule hi start [#name runs] [y_name] [] (fn (ru, h) =>
              let val rt = constant hi (M.tree [] truth)
              in done (both hi rt (both hi rt ru), result_intro (says zero) (#result rt, #result rt, #result ru)
                  (andIs [member_base own, member_base longer, h])) end)))
        fun step quotations (first, other, compare, same_rule, other_rule) = step_program inputs premises phi (fn (hi, rqs, (rh, _, rv)) => fn done =>
          quotations hi (rh, name_tree hy2, decoded_z) (fn h_runs : name_runs => quotations hi (List.nth (rqs, 1), ty, dz) (fn y_runs : name_runs =>
          with_result (assume (phi vl2 vv2)) (fn (trees3 as (tg, tf, _), e, facts) =>
            let
              val (kg, kf, proof_) = case parts 3 facts of [a, b, c] => (a, b, c) | _ => wrong "step"
              val (rg, rf, ru) = three_runs hi rv e trees3
              val th = #result (#name h_runs)
              val rs = hd rqs
              val r_long = longer_run hi y_runs rs
              val (ry, rh') = (variable_run hi y_runs, variable_run hi h_runs)
              val q_h = variable_quotation_run hi h_runs
              val (ra, rb) = (value_run hi (q_h, rs, rh'), value_run hi (q_h, r_long, rh'))
              fun joined (r, r') = run_for hi [r, r'] [] (sy "code_and" [result_of r, result_of r'])
              val (rg', rf') = (joined (ra, rg), joined (rb, rf))
              val apart_ = oneg (A.equal (quotation vy2) (quotation vy))
              val rn = run_for hi [#quoted h_runs, #quoted y_runs] [] apart_
              val (qh_term, qy_term) = (quotation_is_truth_term (name_tree hy2), quotation_is_truth_term ty)
              val (h_term, y_term) = (variable_is_truth_term hy2, variable_is_truth_term hy)
            in RP.use_rule hi first [#quoted y_runs, rs, ry] [qy_term, hs, y_term] [] (fn (r1, first_) =>
               RP.use_rule hi other [#quoted h_runs, #quoted y_runs, rs, rh', ry] [qh_term, qy_term, hs, h_term, y_term] [] (fn (r2, other_) =>
               D.run_program hi compare (both hi rh (List.nth (rqs, 1))) [hz2, hz, name_tree hy2, ty] [decoded_z, dz] (fn (rw, answer_) =>
                 let
                   val u_first = result_of r1 val u_other = result_of r2
                   val (a, b) = (result_of ra, result_of rb)
                   val first_ = restated (fn (x, e) => S.proves_ (S.value_of (x, e, variable vy)) u_first) (ty, vy, vs) first_
                   (* the formula of entry_of_other has the number of h twice, once with s *)
                   val other_ = move (fn w => S.proves_ (oimp apart_ (oimp (S.value_of (w, vs, variable vy2))
                         (S.value_of (w, definiens (unfold [] s_long), variable vy2)))) u_other) (number_equation (name_tree hy2)) other_
                   val other_ = move (fn w => S.proves_ (oimp apart_ (oimp a (S.value_of (quotation (variable vy2), w, variable vy2)))) u_other)
                         (sym (unfold [] s_long)) other_
                   val rule_runs = [#name y_runs, ra, rb, rg, rf, rn]
                   val rule_types = y_name :: List.map #result (tl rule_runs)
                   fun guess (hk, _) rs = guessed hi (tuple_run hi rs) hk
                   fun finish (r, h) = done (both hi rg' (both hi rf' r),
                         result_intro (says (pair vy2 vl2)) (#result rg', #result rf', #result r)
                           (andIs [member_more own hy2 (set_of hl2, set_of tg) kg, member_more longer hy2 (set_of hl2, set_of tf) kf, h]))
                   val (p, q) = case concl answer_ of Node (_, _, [p, q]) => (p, q) | _ => wrong "answer"
                   val right_ = MKTDSTreePrograms.program 3 []
                   fun other_run ru' = rule_runs @ [ru', r2, ru]
                   val same_case =
                     let val k = assume p val (e, ew) = (andE1 k, andE2 k)
                         val rw = renamed_result ew rw
                         val b_ = move (fn w => S.proves_ (value_formula (s_long, w)) u_first) (sym e) first_
                         val runs = rule_runs @ [r1, ru]
                     in RP.use_rule hi same_rule runs (rule_types @ List.map #result [r1, ru]) [b_, proof_] (fn (r, h) =>
                          finish (choose hi rw (r, guess other_rule (other_run (guessed hi rw right_))) zero_side, h)) end
                   val other_case =
                     let val k = assume q val no = andE1 k
                     in members (andE2 k, fn (hu, k) =>
                          let val ew = andE1 k
                              val h00 = M.tree [] (pair zero zero)
                              val rw = renamed_result ew rw
                              val ru' = right hi rw (h00, hu)
                              val runs = other_run ru'
                              val side_ = #side_facts kind (hy, hy2) ss (turned no, List.map assume sides)
                          in RP.use_rule hi other_rule runs (rule_types @ List.map #result [ru', r2, ru]) (side_ @ [andE2 k, other_, proof_]) (fn (r, h) =>
                               finish (choose hi rw (guess same_rule (rule_runs @ [r1, ru]), r) (Pair (h00, hu)), h)) end) end
                 in orE2 answer_ same_case other_case end))) end))))
      in with_quotations (fn quotations => members (#start kind, fn start => members (entry_of_first, fn first => members (entry_of_other, fn other =>
         members (names_are_compared, fn compare => members (#same kind, fn same_rule => members (#other kind, fn other_rule =>
           along_lists inputs premises phi (base quotations start) (step quotations (first, other, compare, same_rule, other_rule))))))))) end
    val plain_program = keeps_values plain_kind
    val general_program = keeps_values general_kind
  end
end;
