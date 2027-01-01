(* program/mktds/mktds_truth_program.ML: one primitive recursive function gives, from the numeral of n and a code of a Sigma_n formula c, a list t of the
   variables of c and a proof in Peano arithmetic of "the truth formula for Sigma_n says c of c and t, exactly if c"; and another one for Pi_n. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_claim.ML";
use "mktds/mktds_truth_recursion_steps_quantifiers.ML";
use "mktds/mktds_list_programs_values.ML";
structure MKTDSTruthProgram =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSTruthRecords
         MKTDSTruthShapes MKTDSTruthCalls MKTDSTruthNineSteps
    structure A = MKTDSArithmetic
    structure CR = MKTDSCodeRecursion
    structure D = MKTDSDecisionPrograms
    structure L = MKTDSFormulaLevels
    structure LM = MKTDSListMembers
    structure LT = MKTDSLevelTables
    structure M = MKTDSArithmeticNumbers
    structure PI = MKTDSProgramInstances
    structure RS = MKTDSTruthRecursionStatements
    structure RU = MKTDSTruthRules
    structure S = MKTDSSigmaTruth
    structure SL = MKTDSTruthStepLevels
    structure ST = MKTDSTruthStepTools
    structure T = MKTDSTruthProgramStatements
    structure W = MKTDSTheoryTowers
    val (element, set_of, trees) = (A.element, A.member_set, M.trees)
    fun wrong s = raise MKTDS ("truth_program: " ^ s)
    val [c, m, n, p, x] = List.map V ["c", "m", "n", "p", "x"]
    val [vc, vm, vn, vx] = List.map Var [c, m, n, x]
    val (s1, e1) = (V "s1", V "e1")
  in
    (* |- t = (s, e) for trees s and e such that (n, e) is in r, from |- t is a table for n with entries in r *)
    fun last_entry (hn, ht) h =
      let
        val r = case concl h of Node (_, _, [_, Node (_, _, [r])]) => r | _ => wrong "last_entry"
        fun claim (n, t) = ex_in s1 trees (ex_in e1 trees (conj (eq t (pair (Var s1) (Var e1))) (mem (pair n (Var e1)) r)))
        fun made n hs he h = CR.some_members (claim (n, pair (element hs) (element he))) [hs, he] (fn _ => andI2 (refl (pair (element hs) (element he))) h)
      in MKTDSRecursionTables.table_induction claim (fn (he, h) => made zero h0 he h, fn (hk, hs, he, _, h, _) => made (MKTDSArithmeticModel.next
            (element hk)) hs he h)
           (hn, ht) h end

    val (hm, hn, hx) = (assume (mem vm A.numerals), assume (mem vn W.omega), assume (mem vx trees))
    val list_tree = allInE PI.truth_terms_are_trees LM.list_is_truth_term
    val name_e = PI.name_theorem T.list_name
    val programs_ = [MKTDSCodeNames.names_are_listed, MKTDSListTerms.known_values_are_given, MKTDSRecursionTables.first_table, MKTDSTruthClaim.record_program,
          MKTDSCodeSteps.program_of_reading, SL.truths_are_given, MKTDSListTerms.term_is_given, MKTDSListValues.list_knows_its_values, RU.implication_at_term,
          RU.detached]
    (* kind: the truth formulas and the class of formulas for n; in_level: |- c is
          in one of the two classes; own: the one of two things that is for this kind *)
    fun program_for statement (truth, level) in_level (own : thm * thm -> thm, own_run : run * run -> run) entry_fact = with_programs programs_ (fn rules =>
      let
        val rule = fn i => List.nth (rules, i)
        val (st, hc, d, h_codes) = (assume (T.stands vm vn), assume (mem vc (level vn)), assume (T.decodes vx vc), assume (mem vc T.object_codes))
        val tm = MKTDSRulePrograms.as_tree hm
        val hi = M.tree [tm, hx] (pair vm vx)
        val (rm, rx) = case leaves hi [tm, hx] (input hi) of [a, b] => (a, b) | _ => wrong "input"
        val run = D.run_program hi
        val h_expression = impE (at_typed MKTDSCodeExpressions.formulas_are_expressions [hn, h_codes]) (in_level hc)
        val tc = expression_tree h_expression
        val f = truth vn
        fun says e = T.iff_ (T.truth_at f (T.quotation vc, e), vc)
        val h_truth = own (SL.truth_trees hn)
        (* the last formula of the statement: |- "some w in trees. p computes (m, x) w, and w is such a pair", from w *)
        val (p', whole) = case statement of Node (_, [p], [_, q]) => (p, q) | _ => wrong "statement"
        fun last_formula q = case q of Node ("AllIn", _, [_, q]) => last_formula q | Node ("Imp", _, [_, q]) => last_formula q | _ => q
        val run_ = ref NONE
        fun finish (r : run, h) = (run_ := SOME r; case last_formula (put [] (program_of r) p' whole) of
              Node ("ExIn", [w], [_, q]) => exInI w q (#result r) (andI2 (#computes r) h) | _ => wrong "statement")
        val th =
          run (rule 0) rx [hx, h_expression] [d] (fn (r_l, h) => opened 1 (open_def h) (fn ([hl], h) =>
          let
            val (dl, over) = (andE1 h, andE2 h) val h_xl = #result r_l
          in run (rule 1) (both hi r_l (constant hi list_tree)) [h_xl, hl, LM.list_is_truth_term] [dl] (fn (rg, known_g) =>
             run (rule 2) rm [hm, hn] [st] (fn (rs, table_s) =>
             let
               val hg = #result rg val (l, g) = (element hl, element hg)
               val ru = both hi (both hi r_l rg) rs
               val own_setting = CR.defined_ (setting (result_of ru, l, g, vn)) (fn q => CR.conj_of [hl, hg, hn] q (fn q =>
                     CR.some_members q [h_xl, #result rs] (fn _ => andIs [refl (result_of ru), dl, known_g, table_s])))
               val (hk, record_law) = rule 3
             in members (at_law record_law [#result ru, hx] [l, g, vn, vc] [own_setting, listed_intro (h_expression, over), d], fn (hv, h') =>
                opened 4 (open_def (andE2 h')) (fn ([ht, hb, hs, hq], h) =>
                let
                  val (e_v, table_) = case parts 4 h of [e, _, _, k] => (e, k) | _ => wrong "record"
                  val rv = after hi (both hi ru rx) (hk, hv, andE1 h')
                  val r_table = List.nth (split hi [ht, hb, hs, hq] e_v rv, 2)
                in opened 2 (last_entry (hn, hs) table_) (fn ([hs', he], h) =>
                LT.entry_parts (g, vc) (hn, he) (andE2 h) (fn entry_ =>
                let
                  val r_entry = List.last (split hi [hs', he] (andE1 h) r_table)
                  val (ra, rb) = case LT.entry_runs hi [r_entry] he entry_ of [_, a, b] => (a, b) | _ => wrong "entry"
                  val proof_ = open_def (impE (entry_fact entry_) hc)                       (* |- PA proves g --> (the truth of c at list_ <-> c) *)
                in run (rule 4) rx [hx, tc] [d] (fn (r_c, e_c) =>
                   run (rule 5) rm [hm, hn] [st] (fn (r_f, e_f) =>
                   run (rule 6) r_l [h_xl, hl] [dl] (fn (rt, is_term) =>
                   let
                     val parts_c = split hi [hx, tc, quotation_tree tc] (sym e_c) r_c
                     val parts_f = split hi [#1 (SL.truth_trees hn), #2 (SL.truth_trees hn)] (sym e_f) r_f
                     val t = result_of rt
                     val t_facts = impE (LM.at_all LM.terms_of_lists [hl, set_of (#result rt)]) is_term
                     val (t_list, t_truth) = (andE1 t_facts, andE2 t_facts)
                   in run (rule 1) (both hi r_l rt) [h_xl, hl, t_truth] [dl] (fn (rg', known_g') =>
                      run (rule 7) r_l [h_xl, hl, #result rt, #result rg'] [dl, is_term, known_g'] (fn (r_known, known_) =>
                      let
                        val closed_c = ST.closed_quotation tc
                        val truth_argument : PI.argument = {term = h_truth, absent = fn y => if y <> T.list_name then wrong "truth_argument" else
                              own (let val th = impE (at_typed MKTDSTruthPrefixNames.absent_from_truth [name_e, hn])
                                                  (PI.differ [] T.list_name MKTDSArithmeticFormulas.n_) in (andE1 th, andE2 th) end)}
                        val sets = List.map set_of [h_expression, tc, quotation_tree tc, h_truth, t_truth]
                        val put_ = MKTDSArithmeticEquations.given sets (PI.put_for (sets, [truth_argument, PI.closed_argument closed_c,
                              MKTDSTruthStepQuantifiers.expression_argument h_expression]) T.list_name (PI.free_argument t_truth) (says T.list_))
                        val put_g = impEs (LM.at_all LM.known_values_by_substitution [hl, t_truth, set_of hg, set_of (#result rg')]) [known_g, known_g']
                        val (term_t, _, _) = LM.terms_parts t_truth
                        val runs = [rg, rg', rt] @ parts_c @ parts_f
                        val {tree, apply, ...} = ST.tools_for hi runs [list_tree] (List.map #result runs)
                        val g' = result_of rg'
                      in apply (rule 8) [name_e, hg, tree (says T.list_), #result rg', tree (says t)] [term_t] [put_g, put_] [(own_run (ra, rb), proof_)]
                            (fn p =>
                         apply (rule 9) [#result rg', tree (says t)] [] [] [p, (r_known, known_)] (fn (ru, h_u) =>
                           let
                             val covers_ = impEs (LM.at_all LM.terms_have_the_names [hl, set_of (#result rt), set_of tc]) [is_term, over]
                             val r = both hi rt ru
                             val pair_ = CR.defined_ (sy "isTruthProof" [f, vc, result_of r]) (fn q => CR.some_members q [t_list, #result ru] (fn _ =>
                                   andIs [covers_, refl (result_of r), h_u]))
                           in finish (r, pair_) end)) end)) end))) end)
                  | _ => wrong "last entry") end | _ => wrong "record")) end)) end | _ => wrong "list"))
        val program_ = #program (valOf (!run_))
        val stated = allInI m A.numerals (allInI n W.omega (impI (concl st) (allInI x trees (allInI c (level vn) (impIs [concl d, concl h_codes] th)))))
      in exInI p' whole program_ stated end)
    fun in_sigma h = orI1 (mem vc (L.pi vn)) h
    fun in_pi h = orI2 (mem vc (L.sigma vn)) h
    val program_for_sigma = program_for T.program_for_sigma (S.sigma_truth, L.sigma) in_sigma (#1, #1) #sigma_
    val program_for_pi = program_for T.program_for_pi (S.pi_truth, L.pi) in_pi (#2, #2) #pi_
  end
end;
