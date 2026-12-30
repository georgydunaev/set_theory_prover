(* program/mktds/mktds_table_contexts.ML: the context and the inputs of the program of mktds_truth_tables.ML, which looks into a table.

   The context has a layer for each of the variables n_, a_ and b_. Its inputs are (((n, v), nothing), nothing), given(n)), where v is a table for n. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_truth_sentences.ML";
use "mktds/mktds_closed_instances.ML";
structure MKTDSTableContexts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSTruthSentences
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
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
    val (truth_tree, given_tree_, step_tree) = (plain_tree (R.over [] truth), plain_tree (R.over [] set_is_correct), plain_tree (R.over [] MKTDSTrueNumbers.code_step))
    val constants = [truth_tree, given_tree_, step_tree]
    val () = shared_trees := constants @ !shared_trees
    fun formula_tree ts u = M.tree (ts @ constants) u
    (* a derivation of a sentence with numerals for its outer quantifiers; ns: the numerals in those of hs *)
    fun at_numerals_ ns (s, c) hs = MKTDSClosedInstances.closed_instance (List.map E.closed_numeral ns) (s, c) (List.map E.closed_numeral hs)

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
  end
end;
