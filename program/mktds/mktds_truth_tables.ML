(* program/mktds/mktds_truth_tables.ML: a table with proofs of "k is a true number" or of its negation, for the numbers k below n, lets one program decide
   "less than n and in the set", under the assumption that n_ = n and that the set is correct up to n_. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   The context is in mktds_table_contexts.ML, and the decision for one number k in mktds_table_comparisons.ML and mktds_table_members.ML. *)
use "mktds/mktds_table_members.ML";
structure MKTDSTruthTables =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSTruthSentences
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs, numerals) = (A.element, A.member_set, M.trees, T.programs, A.numerals)
    val (plus, succ, equal, zero_) = (A.plus, A.succ, A.equal, A.pa_zero)
    fun wrong _ = raise MKTDS "truth_tables"
    val [g, n, k, d', r, w] = List.map V ["g", "n", "j", "d'", "r", "w"]
    val [vg, vn, vk, vd', vr, vw] = List.map Var [g, n, k, d', r, w]
    val [n_, a_, b_] = outer
    open MKTDSTableContexts MKTDSTableComparisons MKTDSTableMembers
  in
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
