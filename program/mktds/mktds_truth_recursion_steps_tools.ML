(* program/mktds/mktds_truth_recursion_steps_tools.ML: tools for the programs that prove, symbol by symbol, what the truth formulas say of a formula: facts
   about object expressions, the quotation of a term or formula from the quotations of its parts, and the use of rules. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md. *)
use "mktds/mktds_truth_recursion_steps_statements.ML";
use "mktds/mktds_truth_prefix_programs.ML";
use "mktds/mktds_list_programs_values.ML";
use "mktds/mktds_code_recursion_names.ML";
use "mktds/mktds_truth_rules.ML";
structure MKTDSTruthStepTools =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure LM = MKTDSListMembers
    structure M = MKTDSArithmeticNumbers
    structure PI = MKTDSProgramInstances
    structure QS = MKTDSQuotationSizes
    structure R = MKTDSExtensionTruth
    structure RP = MKTDSRulePrograms
    structure RS = MKTDSTruthRecursionStatements
    structure S = MKTDSTruthProgramStatements
    structure Sy = MKTDSSymbolPrograms
    structure TC = MKTDSTreeCodes
    structure TE = MKTDSTreeEncodings
    structure VL = MKTDSVariableLists
    val (element, set_of, trees, quotation, variable) = (A.element, A.member_set, M.trees, S.quotation, A.variable)
    fun wrong s = raise MKTDS ("truth step tools: " ^ s)
  in
    (* ---- the quotation of a term or formula ----
       quoted_as hs u: |- the quotation of u = the term of PA for u, made of the quotations of its variables; hs: |- these are trees.
       One lemma for each symbol *)
    val quotation_lemmas = ref [] : ((string * int) * thm) list ref
    fun term_for u = TC.tree_code quotation u
    fun quoted_as hs u = case u of
        Var _ => refl (quotation u)
      | Node ("empty_class", _, _) => QS.quotation_equation (M.tree [] zero) J.quotation_of_zero
      | Node ("singleton", _, [Node ("empty_class", _, _)]) => QS.quotation_equation (M.tree [] (one zero)) J.quotation_of_one
      | Node ("singleton", _, [Node ("singleton", _, [t])]) => trans (cong quotation (sym (M.doubled t))) (quoted_as hs (pair t t))
      | Node ("pair", _, [s, t]) =>
          let val (e1, e2) = (quoted_as hs s, quoted_as hs t)
          in trans (TE.quoted_pair (Sy.tree hs s, Sy.tree hs t)) (trans (cong (fn w => F.pa_pair w (quotation t)) e1)
               (cong (F.pa_pair (right_side e1)) e2)) end
      | Node (f, [], us) =>
          let
            val th = List.foldl (fn (u, th) => allInE th (Sy.tree hs u)) (MKTDSArithmeticLaws.renamed (quotation_lemma (f, length us))) us
            fun go done [] th = th
              | go done (u :: more) th =
                  let val e = quoted_as hs u
                  in go (done @ [right_side e]) more (trans th (cong (fn w => sy ("number_" ^ f) (done @ w :: List.map quotation more)) e)) end
          in go [] us th end
      | _ => wrong "quoted_as"
    and quotation_lemma (f, n) = case List.find (fn (k, _) => k = (f, n)) (!quotation_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let
            val xs = List.take (argument_names, n)
            val hs = List.map (fn x => assume (is_tree (Var x))) xs
            val u = Node (f, [], List.map Var xs)
            val (e, number) = (Sy.definition u, term_for u)
            val inner = trans (cong quotation e) (quoted_as hs (definiens e))
            val e' = unfold (body_variables number) number
            val () = if definiens e' = right_side inner then () else wrong ("quotation_lemma: " ^ f)
            val th = List.foldr (fn (x, th) => allInI x trees th) (trans inner (sym e')) xs
          in (quotation_lemmas := ((f, n), th) :: !quotation_lemmas; th) end
    (* |- the term of PA for f(us) at the quotations of the us = the quotation of f(us) *)
    fun number_is_quotation hs u = case u of
        Node (f, _, us) => sym (List.foldl (fn (v, th) => allInE th (Sy.tree hs v)) (MKTDSArithmeticLaws.renamed (quotation_lemma (f, length us))) us)
      | _ => wrong "number_is_quotation"

    (* ---- object expressions ---- *)
    val n_ = F.n_
    fun expression_facts c = conjs [is_tree c, mem c R.plain_codes, not_free n_ c]
    val facts_of_expressions =
      let
        fun facts3 h = case parts 3 h of [a, b, c] => (a, b, c) | _ => wrong "expressions"
        fun case_ u (names : thm list, ps : thm list) =
          let
            val ps = List.map facts3 ps
            val plain_ = List.map (#1 o VL.listed_parts) names
            val apart_ = List.concat (List.map (fn hy => let val no = #2 (VL.listed_parts hy) in [no, LM.turned no] end) names)
            val ts = List.map LM.name_tree names @ List.map #1 ps
            val sets = List.map set_of ts
          in andIs [Sy.tree ts u, R.over (plain_ @ List.map L.plain_variable plain_ @ List.map #2 ps) u,
              PI.under_sets sets (PI.absent_from (apart_ @ List.map #3 ps @ sets, []) n_ u)] end
        fun two_ f [(ha, SOME p), (hb, SOME q)] = case_ (sy f [element ha, element hb]) ([], [p, q]) | two_ _ _ = wrong "expressions"
      in K.least_induction ("isObjectExpressionClosed", S.expressions) expression_facts
           ([fn [(hy, _)] => case_ (variable (element hy)) ([hy], []) | _ => wrong "variable", fn _ => case_ A.pa_zero ([], []),
             fn _ => case_ code_bot ([], []),
             fn [(ha, SOME p)] => case_ (A.succ (element ha)) ([], [p]) | _ => wrong "S"] @ List.map (fn (_, f) => two_ f) S.two_symbols @
            [fn [(hy, _), (ha, SOME p)] => case_ (A.forall (element hy) (element ha)) ([hy], [p]) | _ => wrong "for all"]) end
    fun expression_parts h = case parts 3 (allInE facts_of_expressions h) of [a, b, c] => (a, b, c) | _ => wrong "expression_parts"
    fun expression_tree h = #1 (expression_parts h)
    fun closed_quotation ht = MKTDSExtensionTrees.quotation_closed ht
    fun closed_tree h = allInE PI.closed_terms_are_trees h
    fun quotation_tree ht = closed_tree (closed_quotation ht)
    (* |- a in truth_terms, from |- a in object_expressions and |- a in pa_terms *)
    fun term_expression h ht = let val (_, h_plain, no) = expression_parts h in LM.into_terms (ht, h_plain, no) end

    (* ---- programs ----
       program statement hs ts premises input_ q body: |- statement, for some k in programs. for all hs, if premises, k gives for input_ a w with q w.
       ts: |- the leaves of the input are trees. others: |- other trees that the formulas are made of, with constants for those that the program has as
       constants. body gets the tools, the opened rules, and the function for the last made proof. [WHY] The statements have forms such as isValueProof(g, c, w)
       for "w proves g --> ...": the last function closes them. *)
    type made = run * thm
    type tools = {hi : thm, rs : run list, constants : thm list, ts : thm list, run : expr -> run, tree : expr -> thm,
                  apply : thm * thm -> thm list -> thm list -> thm list -> made list -> (made -> thm) -> thm}
    fun tools_for hi rs constants ts : tools =
      let
        fun run u = Sy.run_for hi rs constants u
        fun tree u = Sy.tree (ts @ constants) u
        (* rule inputs silent facts ps use: inputs: |- x in A, for the inputs of the rule; silent: the same for what only its statement has *)
        fun apply rule inputs silent facts ps use =
          RP.use_rule hi rule (List.map (run o element) inputs @ List.map #1 ps) (inputs @ silent @ List.map (fn (r : run, _) => #result r) ps)
            (facts @ List.map #2 ps) use
      in {hi = hi, rs = rs, constants = constants, ts = ts, run = run, tree = tree, apply = apply} end
    (* the tools with more runs, whose results are parts of formulas *)
    fun with_runs ({hi, rs, constants, ts, ...} : tools) (more : run list) = tools_for hi (rs @ more) constants (ts @ List.map #result more)
    fun program statement hs ts others constants premises input_ q rules body =
      PI.exactly statement (MKTDSQuantifierRules.with_rules rules (fn opened =>
        MKTDSListRecursion.program_on hs ts premises input_ q (fn (hi, rs) => fn done =>
          body (tools_for hi rs constants (ts @ others)) opened (fn (r, th) =>
            let val said = q (result_of r) in done (r, close_def_with (body_variables said) said th) end))))
    fun proof_of th = #1 (RP.proof_facts th)
    fun rewritten (f : expr -> expr) e (r, th) : made = (r, move (fn w => S.proves_ (f w) (proof_of th)) e th)
  end
end;
