(* program/mktds/mktds_truth_recursion_steps.ML: one program for each symbol of terms and bounded formulas: from the proofs for the parts it makes the proof
   that the evaluations give a term its value, and that the values 1 and 0 of a formula say what it says. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md. *)
use "mktds/mktds_truth_recursion_steps_tools.ML";
structure MKTDSTruthSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthStepTools
    structure A = MKTDSArithmetic
    structure C = MKTDSTruthConnectives
    structure Cl = MKTDSTruthClauses
    structure LM = MKTDSListMembers
    structure RS = MKTDSTruthRecursionStatements
    structure RU = MKTDSTruthRules
    structure S = MKTDSTruthProgramStatements
    structure ST = MKTDSTruthStepStatements
    val (element, quotation, list_) = (A.element, S.quotation, S.list_)
    val [va, vb, vg, vi, vl, vv, vw, vx, vy] = List.map (Var o V) ["a", "b", "g", "i", "l", "v", "s", "x", "y"]
    val (ta, tb) = (expression_tree RS.ea, expression_tree RS.eb)
    val (qa, qb) = (quotation_tree ta, quotation_tree tb)
    fun wrong s = raise MKTDS ("truth steps: " ^ s)
    val list_term = LM.list_is_truth_term
    val list_tree = allInE MKTDSProgramInstances.truth_terms_are_trees list_term
    fun value_ (x, v) = S.value_of (x, list_, v)
  in
    (* ---- variables ---- *)
    val value_of_variable =
      let val hy = RS.ny
          val ty = LM.name_tree hy
          val sides = RS.in_context @ [S.decodes vi vy, mem vy (S.names_in vl)]
          val (dx, kg, di, hn) = case List.map assume sides of [dx, kg, di, hn] => (dx, kg, di, hn) | _ => wrong "variable"
      in program RS.value_of_variable [RS.tx, RS.hl, RS.tg, RS.ti, hy] [RS.tx, RS.tg, RS.ti, ty, quotation_tree ty] [] [] sides
           (pair RS.context (S.reading (vi, vy))) (RS.value_proof vg (A.variable vy)) [MKTDSListValues.listed_value_is_known]
           (fn {hi, run, ...} => fn rules => fn done =>
             MKTDSDecisionPrograms.run_program hi (hd rules) (run (pair vx vi)) [RS.tx, RS.hl, RS.ti, hn, RS.tg] [dx, di, kg] done) end

    (* ---- terms ----
       fact (q, v): the formula about the value v of the term with the quotation q *)
    val constant_ = [list_tree]
    (* for a symbol without parts: entry proves c without the assumption g *)
    fun without_parts statement q entry u c =
      program statement [RS.tg] [RS.tg] [] constant_ [] vg q [entry, RU.weakened] (fn {apply, tree, ...} => fn rules => fn done =>
        apply (hd rules) [list_term] [] [] [] (fn p => apply (List.nth (rules, 1)) [RS.tg, tree (c (number_of u))] [] [] [p]
          (done o rewritten (fn w => oimp vg (c w)) (number_is_quotation [] u))))
    and number_of u = left_side (number_is_quotation [ta, tb] u)
    val value_of_zero = without_parts RS.value_of_zero (RS.value_proof vg S.zero_) Cl.entry_of_zero S.zero_ (fn w => value_ (w, S.zero_))
    val decision_of_falsity = without_parts RS.decision_of_falsity (RS.decision vg code_bot) Cl.decided_falsity code_bot
          (fn w => S.decides (w, list_) code_bot)
    fun with_value (c, w) = [mem c A.terms, RS.value_proof vg c w]
    (* the input v of the program, a proof of the premise p *)
    fun given_proof run v p : made = (run v, open_def (assume p))
    fun of_class t v = assume (mem v t)
    val (term_a, term_b) = (term_expression RS.ea (of_class A.terms va), term_expression RS.eb (of_class A.terms vb))
    val value_of_next =
      let val u = A.succ va
          val (val_a, c) = (value_ (quotation va, va), fn w => value_ (w, u))
      in program RS.value_of_next [RS.tg, RS.ea, RS.tv] [RS.tg, ta, qa, RS.tv] [] constant_ (with_value (va, vv))
           (MKTDSProgramSteps.tuple [vg, RS.quoted va, vv]) (RS.value_proof vg u) [Cl.entry_of_next, RU.chained]
           (fn {apply, tree, run, ...} => fn rules => fn done =>
           apply (hd rules) [LM.quotation_is_truth_term ta, list_term, term_a] [] [] [] (fn p =>
             apply (List.nth (rules, 1)) [RS.tg, tree val_a, tree (c (number_of u))] [] [] [given_proof run vv (RS.value_proof vg va vv), p]
               (done o rewritten (fn w => oimp vg (c w)) (number_is_quotation [ta] u)))) end
    val two_inputs = [RS.tg, RS.ea, RS.eb, RS.tv, ST.tw]
    val two_trees = [RS.tg, ta, qa, tb, qb, RS.tv, ST.tw]
    val two_tuple = MKTDSProgramSteps.tuple [vg, RS.quoted va, RS.quoted vb, vv, vw]
    fun of_terms statement q entry u c =
      program statement two_inputs two_trees [] constant_ (with_value (va, vv) @ with_value (vb, vw)) two_tuple q [entry, RU.chained_two]
        (fn {apply, tree, run, ...} => fn rules => fn done =>
          apply (hd rules) [LM.quotation_is_truth_term ta, LM.quotation_is_truth_term tb, list_term, term_a, term_b] [] [] [] (fn p =>
            apply (List.nth (rules, 1)) [RS.tg, tree (value_ (quotation va, va)), tree (value_ (quotation vb, vb)), tree (c (number_of u))] [] []
              [given_proof run vv (RS.value_proof vg va vv), given_proof run vw (RS.value_proof vg vb vw), p]
              (done o rewritten (fn w => oimp vg (c w)) (number_is_quotation [ta, tb] u))))
    fun of_sum_or_product statement entry u = of_terms statement (RS.value_proof vg u) entry u (fn w => value_ (w, u))
    val value_of_sum = of_sum_or_product ST.value_of_sum Cl.entry_of_sum (A.plus va vb)
    val value_of_product = of_sum_or_product ST.value_of_product Cl.entry_of_product (A.times va vb)
    val decision_of_equation =
      let val u = A.equal va vb in of_terms ST.decision_of_equation (RS.decision vg u) C.decided_equation u (fn w => S.decides (w, list_) u) end

    (* ---- implication ---- *)
    val decision_of_implication =
      let
        val u = oimp va vb
        fun values (x, c) = [value_ (x, S.one_), value_ (x, S.zero_), c]
        fun given_ (c, w) = RS.decision vg c w
        fun c w = S.decides (w, list_) u
        val number = number_of u
      in program ST.decision_of_implication two_inputs two_trees [] constant_ [given_ (va, vv), given_ (vb, vw)] two_tuple (RS.decision vg u)
           [C.entries_of_implication, RU.decided_implication] (fn {apply, tree, run, ...} => fn rules => fn done =>
           apply (hd rules) [LM.quotation_is_truth_term ta, LM.quotation_is_truth_term tb, list_term] [] [] [] (fn p =>
             apply (List.nth (rules, 1)) (RS.tg :: List.map tree (values (quotation va, va) @ values (quotation vb, vb) @ [value_ (number, S.one_),
                 value_ (number, S.zero_)])) [] [] [given_proof run vv (given_ (va, vv)), given_proof run vw (given_ (vb, vw)), p]
               (done o rewritten (fn w => oimp vg (c w)) (number_is_quotation [ta, tb] u)))) end
  end
end;
