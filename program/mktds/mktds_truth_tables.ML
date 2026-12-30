(* program/mktds/mktds_truth_tables.ML: a table with proofs of "k is a true number" or of its negation, for the numbers k below n, lets one program decide
   "less than n and in the set", under the assumption that n_ = n and that the set is correct up to n_. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   The context has a layer for each of the variables n_, a_ and b_. Its inputs are (((n, v), nothing), nothing), given(n)), where v is a table for n. *)
use "mktds/mktds_truth_sentences.ML";
structure MKTDSTruthTables =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSTruthSentences
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSRuleFormulas
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs, numerals) = (A.element, A.member_set, M.trees, T.programs, A.numerals)
    val (plus, succ, equal, zero_) = (A.plus, A.succ, A.equal, A.pa_zero)
    fun no_ x c = sy "NotFreeIn" [x, c]
    fun wrong _ = raise MKTDS "truth_tables"
    val plain_tree = MKTDSExtensionReflection.plain_tree
    val [g, n, k, d', r, w] = List.map V ["g", "n", "j", "d'", "r", "w"]
    val [vg, vn, vk, vd', vr, vw] = List.map Var [g, n, k, d', r, w]
    val (a', r') = (V "a'", V "r'") val (va', vr') = (Var a', Var r')          (* [WHY] an answer w may contain a and r *)
    val (n', v') = (V "n'", V "v'") val (vn', vv') = (Var n', Var v')
    val [n_, a_, b_] = outer
    val truth = MKTDSExtensionTruths.code_truth (A.variable n_)
  in
    (* ---- the context ---- *)
    val base = identity_context
    val [context0, context1, context2, context3] =
      let fun next (y, h) = impE (allE (case concl h of Node (_, _, [m]) => m | _ => wrong ()) (allInE (MKTDSArithmeticLaws.renamed layer_is_context) (F.name_of y))) h
          val c1 = next (n_, identity_is_context) val c2 = next (a_, c1)
      in [identity_is_context, c1, c2, next (b_, c2)] end
    fun context_of h = case concl h of Node (_, _, [m]) => m | _ => wrong ()
    val [layer1, layer2, whole] = List.map context_of [context1, context2, context3]
    fun program_of_context h = hd (parts 4 (open_def h))

    (* ---- facts about the formulas ----
       [WHY] code_step is opened nowhere: it has all rules in it *)
    val deep_names = ["code_truth", "code_in_set", "code_is_correct", "bounded_all", "bounded_ex", "pa_pair", "code_at_most", "code_divides", "code_exists"] @ formula_names
    fun raw_deep u = case #1 (opened deep_names (eq u u)) of Node (_, _, [_, v]) => v | _ => wrong ()
    val step = MKTDSTrueNumbers.code_step
    val step_set = A.member_set (R.over [] step)
    fun without_step v u = if u = step then v else case u of Node (f, ys, us) => Node (f, ys, List.map (without_step v) us) | _ => u
    (* |- x is not free in u; a variable takes the place of code_step, which is a set *)
    fun absent_deep facts sets_ x u =
      let val q = fresh ()
          val th = #not_free (MKTDSSideConditions.prover (facts @ sets_)) x (without_step (Var q) (raw_deep u))
      in E.given sets_ (up_to deep_names (no_ x u) (allSetE (allSetI q th) step_set)) end
    (* for a name x that is not free in code_step *)
    fun absent_with_step x u = up_to deep_names (no_ x u) (#not_free (MKTDSSideConditions.prover [MKTDSProofFormula.step_absent x]) x (raw_deep u))
    val (truth_tree, given_tree_, step_tree) = (plain_tree (R.over [] truth), plain_tree (R.over [] set_is_correct), plain_tree (R.over [] MKTDSTrueNumbers.code_step))
    val constants = [truth_tree, given_tree_, step_tree]
    val () = shared_trees := constants @ !shared_trees
    fun formula_tree ts u = M.tree (ts @ constants) u
    val sentence_facts = List.concat (List.map (fn x => MKTDSProofFormula.step_absent x :: List.map (absent_with_step x) [truth, MKTDSExtensionCertificates.code_correct]) (first_names 3))
    fun full_argument hn : argument = let val {term, absent, sets} = numeral_argument hn in
          {term = term, absent = absent @ List.map (fn x => E.not_free_in (is_set [] x) (E.closed_numeral hn)) (F.z_ :: outer_names), sets = sets} end
    fun put_deep (args : argument list) (e, c, y, t) = put_atom (sentence_facts @ List.concat (List.map #absent args)) (List.concat (List.map #sets args)) (e, c, y, t)
    (* a derivation of a sentence with numerals for its outer quantifiers *)
    fun at_numerals_ ns (s, c) hs =            (* ns: the numerals in those of hs *)
      let val args = List.map full_argument hs val known = List.map full_argument (ns @ hs)
          fun go s _ [] = s
            | go s (Node ("code_forall", _, [y, body])) ({term, ...} :: more) = let val t = element term val e = put_code y t body
                in go (Mp (Ax (A.instantiation_member (F.name_of y) term (put_deep known (e, body, y, t))), s)) e more end
            | go _ _ _ = wrong ()
      in go s c args end

    (* ---- the inputs ---- *)
    val nothing_tree = M.tree [] nothing
    fun start_ n v = pair n v
    fun input_ n v = pair (pair (pair (pair n v) nothing) nothing) (given_ n)
    fun below k d n = equal (plus k (succ d)) n
    fun choice_at a k = choice_under base zero (is_true k) (is_untrue k) a
    fun is_answer k w = ex_in a' trees (ex_in r' trees (conj (eq w (pair va' vr')) (choice_at va' k)))
    val V_v = V "v" val vv = Var V_v
    val () = define_form ("isTruthTable", ["g", "n", "v"], all_in k numerals (all_in d' numerals (all_in u trees
               (imp (under base zero (below vk vd' vn) vu) (gives_w vg (pair vv vd') (is_answer vk))))))
    fun is_table g n v = sy "isTruthTable" [g, n, v]
    val () = define_term ("truth_inputs", ["g"], class z (ex_in n' numerals (ex_in v' trees (conj (is_table vg vn' vv') (eq vz (input_ vn' vv'))))))
    fun inputs g = sy "truth_inputs" [g]

    (* ---- proofs of PA, and the assumption, in the context ---- *)
    val [hn, hk, hd_] = List.map (fn v => assume (mem v numerals)) [vn, vk, vd']
    val [hv, hc, hu] = List.map (assume o is_tree) [vv, vc, vu]
    fun tree_of h = allInE T.numerals_are_trees h
    val tn = tree_of hn
    val h0 = M.tree [] zero
    fun given_tree hn = formula_tree [tree_of hn] (given_ (element hn))
    fun program_at th m y = impE (allE m (allInE (MKTDSArithmeticLaws.renamed th) (F.name_of y)))
    val (lift1, lift2, lift3) = (program_at lifts base n_ context0, program_at lifts layer1 a_ context1, program_at lifts layer2 b_ context2)
    val assumption_ = program_at assumption_provers layer2 b_ context2
    fun opened_if (p as (_, h)) = case concl h of Node ("AllIn", _, _) => p | _ => opened_program p
    fun with_opened [] use = use [] | with_opened (th :: ths) use = members (th, fn p => with_opened ths (fn ps => use (opened_if p :: ps)))
    val given_input = input_ vn vv
    fun input_run hi (rn, rv) = run_for hi [rn, rv] [nothing_tree, truth_tree, given_tree_] (input_ (result_of rn) (result_of rv))
    val start_tree = M.tree [tn, hv] (pair vn vv)
    val given_is_proved =            (* one program proves given(n) in the context, for all n and v *)
      with_opened [assumption_] (fn [p] =>
        exists_program [hn, hv] [] (pair vn vv) (under whole given_input (given_ vn)) (fn (hi, [rn, rv]) => (fn done =>
          let val r = input_run hi (rn, rv)
              val hx = M.tree [tn, hv, nothing_tree] (pair (pair (pair vn vv) nothing) nothing)
          in run_program hi p r [hx, given_tree hn] [] done end) | _ => wrong) | _ => wrong ())
    fun absences c = List.map (fn x => no_ x c) outer
    val proofs_are_lifted =         (* one program gives a proof in the context, for all n, v and proofs u in PA of c without the variables n_, a_, b_ *)
      let val nos = List.map assume (absences vc) val h = assume (under base zero vc vu)
      in with_opened [lift1, lift2, lift3] (fn [p1, p2, p3] =>
        exists_program [hn, hv, hc, hu] (List.map concl (nos @ [h])) (tuple [vn, vv, vc, vu]) (under whole given_input vc) (fn (hi, [rn, rv, rc, ru]) => (fn done =>
          let
            val r0 = both hi rn rv
            val x0 = start_tree
            val [no1, no2, no3] = nos
            val constant_ = constant hi nothing_tree
            val rh = run_for hi [rn] constants (given_ vn)
            fun next p (rx, hx) (rh, hh) no (ru, h) use =
              run_program hi p (pair_run hi [rx, rh, rc, ru]) [hx, hh, hc, #result ru] [no, h] (fn u =>
                use (both hi rx rh, M.tree [hx, hh] (pair (element hx) (element hh))) u)
          in next p1 (r0, x0) (constant_, nothing_tree) no1 (ru, nothing_in x0 hc (nothing_out h0 hc h)) (fn x1 => fn u1 =>
             next p2 x1 (constant_, nothing_tree) no2 u1 (fn x2 => fn u2 =>
             next p3 x2 (rh, given_tree hn) no3 u2 (fn _ => done))) end) | _ => wrong) | _ => wrong ()) end

    (* ---- "less than n and in the set", for one number k ----
       by the comparison of n and k; g is the program that looks into a table *)
    val checked = G.code_checked
    fun decided x k = choice_under whole x (checked k) (oneg (checked k))
    fun absent_outer hs c =          (* |- n_, a_ and b_ are not free in c, which has the numerals of hs *)
      let val facts = List.concat (List.map (fn h => List.map (fn x => E.not_free_in (is_set [] x) (E.closed_numeral h)) outer) hs)
      in List.map (fn x => absent_deep facts (List.map member_set hs) x c) outer end
    fun rule_from_in ctx th ns args ps q use = open_context ctx (fn opened => with_sentence opened th (fn s =>
          members (rule_with opened ns constants ps q (fn js => detached (at_numerals_ ns s args) js), use)))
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
                           fun outcome_ r f flag result_ : outcome1 =
                             {other = fn ru => choice_run hi flag (guessed hi (rule_input hi ri ns [re, rg, guessed hi (lift_input_ hi ((rn, hn), rv) [(rk, hk)] (f vk) ru) (#1 p)]) (#1 r)),
                              real = fn u => fn use => lifted_proof hi p ((rn, hn), rv) [(rk, hk)] (f vk) u (fn (ru, h) =>
                                use_rule_with hi r ri ns [re, rg, ru] [he, hg', h] (fn (r, holds) => use (choice_run hi flag r, result_ at_input (r, holds))))}
                         in two_ways hi ra (andE2 a) (outcome_ r1 is_true hyes first_of, outcome_ r2 is_untrue hno second_of) done end)) end))) end) | _ => wrong) | _ => wrong ()))) end

    (* ---- the class of inputs ---- *)
    val z' = V "x" val vz' = Var z'
    val h_x = assume (mem vz' (inputs vg))
    fun with_parts h use = members (A.out_of h, fn (hn, h) => members (h, fn (hv, h) => use (hn, hv, andE1 h, andE2 h)))
    fun input_tree hn hv = M.tree [tree_of hn, hv, nothing_tree, given_tree hn] (input_ (element hn) (element hv))
    val inputs_are_trees =
      let val h = assume (mem vz (inputs vg))
      in close_def_with [z] (sub (inputs vg) trees) (allInI z (inputs vg) (with_parts h (fn (hn, hv, _, e) => move is_tree (sym e) (input_tree hn hv)))) end
    fun is_input hn hv h =
      let val (n0, v0) = (element hn, element hv) val u = input_ n0 v0
      in A.into_class (u, inputs vg) (member_set (input_tree hn hv)) (fn goal => case goal of
           Node (_, [a], [_, q]) => (case q of Node (_, [b], _) => exInI a q hn (case put [] n0 a q of Node (_, _, [_, q']) => exInI b q' hv (andI2 h (refl u)) | _ => wrong ()) | _ => wrong ())
         | _ => wrong ()) end
    fun given_domain th = impE (impI (concl (assume (sub (inputs vg) trees))) th) inputs_are_trees
    (* the runs of n and v, for an input x of the class *)
    fun parts_run hi rx e hn hv = case leaves hi [tree_of hn, hv, nothing_tree, given_tree hn] (renamed_result e rx) of rn :: rv :: _ => (rn, rv) | _ => wrong ()
    val table_is_lookup =
      let
        fun q x = choice_under whole x (checked vn) (oneg (checked vn))
        val compare = impE (allE base (MKTDSArithmeticLaws.renamed comparison_program)) context0
        val th = with_opened [compare, equal_is_decided, larger_is_decided, smaller_is_decided] (fn [pc, p1, p2, p3] =>
          exists_program [h_x, hn] [] (pair vz' vn) (q vz') (fn (hi, [rx, rq]) => (fn done =>
            with_parts h_x (fn (hn0, hv0, table_, e) =>
              let
                val (rn, rv) = parts_run hi rx e hn0 hv0
                fun outcome_ p with_d facts : outcome =
                  let fun inp rd ru = pair_run hi ([rn, rv, rq] @ (if with_d then [rd] else []) @ [ru])
                  in {other = fn rd => fn ru => guessed hi (inp rd ru) (#1 p),
                      real = fn (rd, hd_) => fn (ru, h) => fn use => run_program hi p (inp rd ru) ([hn0, hv0, hn] @ (if with_d then [hd_] else []) @ [#result ru]) (facts @ [h])
                        (fn (r, h) => use (r, move (fn x => q x (result_of r)) (sym e) h))} end
              in run_program hi pc (pair_run hi [both hi (constant hi h0) rq, rn]) [h0, hn, hn0] [] (fn (r, h) =>
                   three_ways hi r h (outcome_ p1 false [], outcome_ p2 true [], outcome_ p3 true [table_]) done) end)) | _ => wrong) | _ => wrong ())
      in close_def_with [V "k", z', n, w] (sy "isLookup" [whole, inputs vg]) (given_domain th) end
    val number_has_value =
      let val v_ = A.variable n_
          fun q x = value_under whole x v_
          val th = rule_from number_is_given [hn] [hn] [given_ vn] (equal v_ vn) (fn r => with_opened [given_is_proved] (fn [g_] =>
            exists_program [h_x] [] vz' (q vz') (fn (hi, [rx]) => (fn done => with_parts h_x (fn (hn0, hv0, _, e) =>
              let val (rn, rv) = parts_run hi rx e hn0 hv0
              in run_program hi g_ (both hi rn rv) [hn0, hv0] [] (fn (rg, hg) => use_rule_with hi r (input_run hi (rn, rv)) [(rn, hn0)] [rg] [hg] (fn (r, h) =>
                   let val (r, h) = value_result hi (whole, input_ (element hn0) (element hv0), v_) (rn, hn0) (r, h) in done (r, move (fn x => q x (result_of r)) (sym e) h) end)) end)) | _ => wrong) | _ => wrong ()))
      in close_def_with [V "k", z', w] (evaluable whole (inputs vg) v_) (given_domain th) end
    val step_is_decided_ =           (* for a table: a program decides "a rule leads to n_" in the context *)
      impEs (at_with [] [whole, inputs vg] MKTDSStepPrograms.step_is_decidable) [context3, inputs_are_trees, table_is_lookup, number_has_value]
  end
end;
