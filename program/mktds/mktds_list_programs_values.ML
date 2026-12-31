(* program/mktds/mktds_list_programs_values.ML: programs for proofs about the values that a list gives to its names. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md. *)
use "mktds/mktds_list_programs_changes.ML";
structure MKTDSListValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSListMembers
         MKTDSListRecursion MKTDSListTerms MKTDSListRules MKTDSListChanges
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure M = MKTDSArithmeticNumbers
    structure QR = MKTDSQuantifierRules
    structure R = MKTDSExtensionTruth
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure VL = MKTDSVariableLists
    val (element, set_of, trees, quotation, variable) = (A.element, A.member_set, M.trees, S.quotation, A.variable)
    fun wrong s = raise MKTDS ("list_values: " ^ s)
    val h0 = M.tree [] zero
    val [vf, vg, vl, vt, vz] = List.map (Var o V) ["f", "g", "l", "t", "z"]
    val [hx, hz, hf, hg, ht] = List.map (assume o is_tree) [vx, vz, vf, vg, vt]
    val hl = assume (mem vl S.name_lists)
    val hy = assume (mem vy S.object_names)
    val (dx, dz) = (assume (S.decodes vx vl), assume (S.decodes vz vy))
    val (ty, sl) = (name_tree hy, set_of hl)
    val truth = oimp code_bot code_bot
    val list_ = S.list_
    val list_set_ = set_of list_is_truth_term
    val own = known_relation list_set_
    fun three th = case parts 3 th of [a, b, c] => (a, b, c) | _ => wrong "three"
  in
    val binding_keeps_values =
      let
        val e = unfold [] (VL.longer_list vy list_)                      (* the longer list as the statement writes it *)
        val (h1, h2) = (assume (S.knows list_ (vl, vg)), assume (S.knows (S.one_longer vy) (vl, vf)))
        val h2' = move (fn w => S.knows w (vl, vf)) (sym e) h2
        val longer = known_relation (VL.set_of_longer (hy, list_set_))
        val apart_ = notI (eq vy S.list_name) (notE (#2 (R.plain_name (#1 (VL.listed_parts hy))))
              (move (fn w => mem w MKTDSFreshNames.parameters) (sym (assume (eq vy S.list_name))) list_name_is_parameter))
        val no = MKTDSArithmeticEquations.given [set_of hy] (#not_free (MKTDSSideConditions.prover [apart_, set_of hy]) vy list_)
        val claim = S.proves_ (oimp vg (A.forall vy vf))
      in members (general_program, fn program =>
           program_on [hx, hl, hz, hy, hg, hf] [hx, hz] (List.map concl [dx, dz, h1, h2]) (pair vx vz) claim (fn (hi, rs) => fn done =>
             let val rl = constant hi (M.tree [] list_)
             in D.run_program hi program (both hi (both hi rl (List.nth (rs, 1))) (hd rs)) [list_is_truth_term, hz, hy, hx, hl] [dz, no, dx] (fn (rw, h) =>
                  with_result h (fn (ts as (tg, tf, _), e, facts) =>
                    let val (kg, kf, p) = three facts
                        val (_, _, ru) = three_runs hi rw e ts
                        val e1 = same_value own hl (set_of tg, kg) (set_of hg, h1)
                        val e2 = same_value longer hl (set_of tf, kf) (set_of hf, h2')
                        val p = move (fn w => S.proves_ (oimp w (A.forall vy (element tf))) (result_of ru)) e1 p
                    in done (ru, move (fn w => S.proves_ (oimp vg (A.forall vy w)) (result_of ru)) e2 p) end)) end)) end

    (* ---- the value of a name in the list ----
       Along the list l the program gives (g, (c, u)): g says that list_ gives the names in l their values, u proves "g --> c", and c is what list_
       gives to y, if y is in l. [WHY] c is there for each y, so that each step has a proof. *)
    val [va', vc'] = List.map (Var o V) ["a", "c"]
    val [ha', hc'] = List.map (assume o is_tree) [va', vc']
    fun and_ (p, q) = sy "code_and" [p, q]
    val pair_formula = and_ (va', vg)
    val first_rule = RP.proof_rule [ha', hg] [] [] (oimp pair_formula va') (RP.Lam (pair_formula, QR.and_first (va', vg) (RP.Assumed pair_formula)))
    val rest_rule = RP.proof_rule [ha', hg, hc'] [] [oimp vg vc'] (oimp pair_formula vc')
          (RP.Lam (pair_formula, RP.App (RP.Premise 1, QR.and_second (va', vg) (RP.Assumed pair_formula))))
    val value_ = value_formula (list_, vy)
    val value_program = members (first_rule, fn first => members (rest_rule, fn rest => members (names_are_compared, fn compare =>
      members (#start plain_kind, fn start =>
      with_quotations (fn quotations =>
        let
          fun listed l c = imp (mem vy (S.names_in l)) (eq c value_)
          fun says l (g, c, u) = conjs [S.knows list_ (l, g), S.proves_ (oimp g c) u, listed l c]
          fun phi l w = result_form (says l) w
          val premises = [concl dz]
          val base = fn (hi, rqs) => fn done => quotations hi (hd rqs, ty, dz) (fn runs : name_runs =>
                RP.use_rule hi start [#name runs] [VL.name_of_listed hy] [] (fn (ru, h) =>
                  let val rt = constant hi (M.tree [] truth)
                      val k = assume (mem vy (S.names_in zero))
                      val none = impI (concl k) (raa (eq truth value_) (no_name_in_empty k))
                  in done (both hi rt (both hi rt ru), result_intro (says zero) (#result rt, #result rt, #result ru) (andIs [member_base own, h, none])) end))
          val step = fn (hi, rqs, (rh, _, rv)) => fn done => quotations hi (rh, name_tree hy2, decoded_z) (fn runs : name_runs =>
                with_result (assume (phi vl2 vv2)) (fn (ts as (tg, tc, _), e, facts) =>
                  let
                    val (kg, p, in_rest) = three facts
                    val (rg, rc, ru) = three_runs hi rv e ts
                    val ra = value_run hi (variable_quotation_run hi runs, constant hi (M.tree [] list_), variable_run hi runs)
                    val rg' = run_for hi [ra, rg] [] (and_ (result_of ra, result_of rg))
                    val l' = pair vy2 vl2
                    val kg' = member_more own hy2 (set_of hl2, set_of tg) kg
                    val here = assume (mem vy (S.names_in l'))
                    val where_ = name_in_longer (hy2, set_of hl2) here
                  in RP.use_rule hi first [ra, rg] [#result ra, tg] [] (fn (r1, p1) =>
                     RP.use_rule hi rest [ra, rg, rc, ru] [#result ra, tg, tc, #result ru] [p] (fn (r2, p2) =>
                     D.run_program hi compare (both hi rh (hd rqs)) [hz2, hz, name_tree hy2, ty] [decoded_z, dz] (fn (rw, answer_) =>
                       let
                         fun finish rw side (rc', r', p', e') =
                           let val chosen = choose hi rw (both hi ra r1, both hi rc r2) side
                           in done (both hi rg' chosen, result_intro (says l') (#result rg', #result rc', #result r')
                                (andIs [kg', p', impI (concl here) e'])) end
                         val (p, q) = case concl answer_ of Node (_, _, [p, q]) => (p, q) | _ => wrong "answer"
                         val same_case = let val k = assume p in finish (renamed_result (andE2 k) rw) (Leaf MKTDSTreePrograms.zero_leaf)
                               (ra, r1, p1, cong (fn w => value_formula (list_, w)) (andE1 k)) end
                         val other_case = let val k = assume q in members (andE2 k, fn (hu, k') =>
                               let val h_first = notE (andE1 k) (sym (assume (eq vy vy2)))
                                   val e' = orE2 where_ (raa (eq (element tc) value_) h_first) (impE in_rest (assume (mem vy (S.names_in vl2))))
                               in finish (renamed_result (andE1 k') rw) (Pair (M.tree [] (pair zero zero), hu)) (rc, r2, p2, e') end) end
                       in orE2 answer_ same_case other_case end))) end))
        in list_program ([(hz, hz)], [hy]) premises phi base step end)))))
    val listed_value_is_known =
      let
        val h = assume (S.knows list_ (vl, vg)) val hn = assume (mem vy (S.names_in vl))
        val hy = name_is_listed sl hn
      in members (value_program, fn program => program_on [hx, hl, hz, hn, hg] [hx, hz] (List.map concl [dx, dz, h]) (pair vx vz)
           (S.proves_ (oimp vg value_)) (fn (hi, rs) => fn done =>
           D.run_program hi program (both hi (List.nth (rs, 1)) (hd rs)) [hz, hy, hx, hl] [dz, dx] (fn (rw, h') =>
             with_result h' (fn (ts as (tg, _, _), e, facts) =>
             let val (kg, p, listed) = three facts
                 val (_, _, ru) = three_runs hi rw e ts
                 val p = move (fn w => S.proves_ (oimp (element tg) w) (result_of ru)) (impE listed hn) p
             in done (ru, move (fn w => S.proves_ (oimp w value_) (result_of ru)) (same_value own hl (set_of tg, kg) (set_of hg, h)) p) end)))) end

    (* ---- the term of a list gives the names in the list their values ----
       Along the list l the program gives (t, (g, u)): t is the term of l, g says that t gives the names in l their values, and u proves g. *)
    val truth_rule = RP.proof_rule [] [] [] truth (RP.Lam (code_bot, RP.Assumed code_bot))
    val joined_rule = RP.proof_rule [ha', hg, hf] [] [va', oimp vg vf, vg] (and_ (va', vf))
          (QR.and_intro (va', vf) (RP.Premise 1) (RP.App (RP.Premise 2, RP.Premise 3)))
    val all_values_program = members (truth_rule, fn truth_rule => members (joined_rule, fn joined =>
      members (plain_program, fn plain => members (entry_of_first, fn first =>
      with_quotations (fn quotations =>
        let
          fun says l (t, g, u) = conjs [S.is_term_of (l, t), S.knows t (l, g), S.proves_ g u]
          fun phi l w = result_form (says l) w
          val base = fn (hi, _) => fn done => D.run_program hi truth_rule (constant hi h0) [] [] (fn (ru, h) =>
                let val rel = known_relation (is_set [] A.pa_zero)
                    val (rt, rg) = (constant hi (M.tree [] A.pa_zero), constant hi (M.tree [] truth))
                in done (both hi rt (both hi rg ru), result_intro (says zero) (#result rt, #result rg, #result ru)
                     (andIs [member_base term_relation, member_base rel, h])) end)
          val step = fn (hi, _, (rh, rx, rv)) => fn done => quotations hi (rh, name_tree hy2, decoded_z) (fn runs : name_runs =>
                with_result (assume (phi vl2 vv2)) (fn (ts as (tt, tg, _), e, facts) =>
                  let
                    val (is_term, kg, p) = three facts
                    val (rt, rg, ru) = three_runs hi rv e ts
                    val t = element tt
                    val ht = andE2 (impE (at_all terms_of_lists [hl2, set_of tt]) is_term)                     (* |- t in truth_terms *)
                    val rt' = longer_run hi runs rt
                    val t' = result_of rt'
                    val (st, st') = (set_of tt, VL.set_of_longer (hy2, set_of tt))
                    val rh' = variable_run hi runs
                    val ra = value_run hi (variable_quotation_run hi runs, rt', rh')
                  in D.run_program hi plain (both hi (both hi rt rh) rx) [ht, hz2, hy2, hx2, hl2] [decoded_z, decoded_x] (fn (rw, h) =>
                     with_result h (fn (ts' as (tg1, tf, _), e', facts') =>
                     RP.use_rule hi first [#quoted runs, rt, rh'] [quotation_is_truth_term (name_tree hy2), ht, variable_is_truth_term hy2]
                       [] (fn (r1, first_) =>
                       let
                         val (kg1, kf, p1) = three facts'
                         val (_, rf, r2) = three_runs hi rw e' ts'
                         val first_ = restated (fn (x, e) => S.proves_ (S.value_of (x, e, variable vy2)) (result_of r1)) (name_tree hy2, vy2, t) first_
                         val same = same_value (known_relation st) hl2 (set_of tg1, kg1) (set_of tg, kg)
                         val p1 = move (fn w => S.proves_ (oimp w (element tf)) (result_of r2)) same p1
                       in RP.use_rule hi joined [ra, rg, rf, r1, r2, ru] [#result ra, tg, tf, #result r1, #result r2, #result ru]
                              [first_, p1, p] (fn (r3, p3) =>
                            let val l' = pair vy2 vl2
                                val rf' = run_for hi [ra, rf] [] (and_ (result_of ra, result_of rf))
                                val facts = andIs [member_more term_relation hy2 (set_of hl2, st) is_term,
                                    member_more (known_relation st') hy2 (set_of hl2, set_of tf) kf, p3]
                            in done (both hi rt' (both hi rf' r3), result_intro (says l') (#result rt', #result rf', #result r3) facts) end) end))) end))
        in list_program ([], []) [] phi base step end)))))
    val list_knows_its_values =
      let
        val (h1, h2) = (assume (S.is_term_of (vl, vt)), assume (S.knows vt (vl, vg)))
      in members (all_values_program, fn program => program_on [hx, hl, ht, hg] [hx] (List.map concl [dx, h1, h2]) vx (S.proves_ vg) (fn (hi, _) => fn done =>
           D.run_program hi program (both hi (constant hi h0) (input hi)) [hx, hl] [dx] (fn (rw, h) => with_result h (fn (ts as (tt, tg, _), e, facts) =>
             let val (is_term, kg, p) = three facts
                 val (_, _, ru) = three_runs hi rw e ts
                 val same_term = same_value term_relation hl (set_of tt, is_term) (set_of ht, h1)
                 val kg = move (fn w => S.knows w (vl, element tg)) same_term kg
                 val same = same_value (known_relation (set_of ht)) hl (set_of tg, kg) (set_of hg, h2)
             in done (ru, move (fn w => S.proves_ w (result_of ru)) same p) end)))) end
  end
end;
