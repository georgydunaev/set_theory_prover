(* program/mktds/mktds_truth_recursion_steps_quantifiers.ML: programs that go from a formula d to "for some y, d" and "for all y, d": from a proof that the
   truth formula of a level says of d what d says, for a list of values, a proof of the same for the formula with the quantifier. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md.

   The proof for d is there for each list, since the list is a variable. So the longer list, with the value y for the name of y, can be put for it. *)
use "mktds/mktds_truth_recursion_steps_levels.ML";
structure MKTDSTruthStepQuantifiers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSTruthStepTools MKTDSTruthStepLevels
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure LM = MKTDSListMembers
    structure PI = MKTDSProgramInstances
    structure PN = MKTDSTruthPrefixNames
    structure PP = MKTDSTruthPrefixPrograms
    structure QR = MKTDSQuantifierRules
    structure R = MKTDSExtensionTruth
    structure RS = MKTDSTruthRecursionStatements
    structure RU = MKTDSTruthRules
    structure S = MKTDSTruthProgramStatements
    structure ST = MKTDSTruthStepStatements
    structure Si = MKTDSSigmaTruth
    structure VL = MKTDSVariableLists
    val (element, set_of, quotation, list_, list_name) = (A.element, A.member_set, S.quotation, S.list_, S.list_name)
    val next = MKTDSArithmeticModel.next
    val [p, u, v] = List.map V ["p", "u", "v"]
    val [vd, vg, vi, vl, vm, vn, vp, vs, vu, vv, vx, vy] = List.map (Var o V) ["d", "g", "i", "l", "m", "n", "p", "s", "u", "v", "x", "y"]
    fun wrong s = raise MKTDS ("truth step quantifiers: " ^ s)
  in
    (* ---- longer lists are terms that can be put for a variable ---- *)
    val pairs_are_truth_terms =
      let
        val (hu, hv) = (S.in_ u S.terms_, S.in_ v S.terms_)
        val (tu, no_u, all_u) = LM.terms_parts hu
        val (tv, no_v, all_v) = LM.terms_parts hv
        val w = F.pa_pair vu vv
        val sets = [set_of hu, set_of hv]
        fun absent hz z facts = PI.under_sets (set_of hz :: sets) (PI.absent_from (facts @ sets, []) z w)
        val hp = assume (mem vp Fr.parameters)
        val (first, other) = (eq vp list_name, not_free vp w)
        val (cu, cv) = (allInE all_u hp, allInE all_v hp)
        val no = assume (neg first)
        fun by_cases c = by [c, no] (case concl c of Node (_, _, [_, q]) => q | _ => wrong "pairs_are_truth_terms")
        val th = two_cases first (fn e => orI1 other e) (fn no => orI2 first (absent hp vp [set_of hp, by_cases cu, by_cases cv]))
        val t = MKTDSTruthPrefixInstances.term_of [tu, tv] w
      in allInI u S.terms_ (allInI v S.terms_ (A.into_class (w, S.terms_) (is_set sets w) (fn goal =>
           andIs [t, absent (F.name_of F.n_) F.n_ [no_u, no_v],
             MKTDSExtensionArithmetic.renamed_to (List.nth (conjuncts goal, 2)) (allInI p Fr.parameters th)]))) end
    fun pair_term (h1, h2) = allInE (allInE (MKTDSArithmeticLaws.renamed pairs_are_truth_terms) h1) h2
    (* |- the list e with the value y for y is a term, from |- y in object_names and |- e in truth_terms *)
    fun longer_term hy he = pair_term (pair_term (LM.quotation_is_truth_term (LM.name_tree hy), LM.variable_is_truth_term hy), he)

    (* ---- a proof for each list is a proof for the longer list ----
       For a list l of names with the code x, let g say that the variable list_ gives them their values. From a proof of g --> c this makes a proof of
       g --> for all y, c', where c' is c with the longer list for list_; put_: |- this. The longer list gives the names in l their values, if g holds.
       rules: the programs for the formula f, "the longer list gives the names their values", for g --> for all y, f, and for the last step *)
    val longer_rules = [MKTDSListTerms.known_values_are_given, MKTDSListValues.binding_keeps_values, QR.passed_to]
    val (dx, known_g) = case List.map assume RS.in_context of [dx, k] => (dx, k) | _ => wrong "in_context"
    val name_e = PI.name_theorem list_name
    fun for_longer_list (t as {hi, run, ...} : tools) rules (hy, h_code, decoded) put_ (made_ : made) use =
      let
        val s_ = S.one_longer (element hy)
        val hs = longer_term hy LM.list_is_truth_term
        val (c, c') = case concl put_ of Node (_, _, [c', c, _, _]) => (c, c') | _ => wrong "for_longer_list"
        val (given_, binding, passed) = case rules of [a, b, c] => (a, b, c) | _ => wrong "rules"
      in D.run_program hi given_ (run (pair vx s_)) [RS.tx, RS.hl, hs] [dx] (fn (rf, known_f) =>
         D.run_program hi binding (run (pair vx (element h_code))) [RS.tx, RS.hl, h_code, hy, RS.tg, #result rf] [dx, decoded, known_g, known_f] (fn keeps =>
           let
             val {apply, tree, ...} = with_runs t [rf]
             val put_g = impEs (LM.at_all LM.known_values_by_substitution [RS.hl, hs, set_of RS.tg, set_of (#result rf)]) [known_g, known_f]
             val (t_s, _, _) = LM.terms_parts hs
           in apply passed [VL.name_of_listed hy, name_e, RS.tg, tree c, #result rf, tree c'] [t_s] [put_g, put_] [made_, keeps] use end)) end
    (* |- list_ is not free in an object expression, for an argument of put_for *)
    fun expression_argument hc : PI.argument =
      {term = hc, absent = fn x => if x = list_name then LM.no_parameter LM.list_name_is_parameter (#2 (expression_parts hc)) else wrong "expression_argument"}

    (* ---- quantifiers at the level n + 1 ---- *)
    val td = expression_tree RS.ed
    val (cd, qd) = (closed_quotation td, quotation_tree td)
    val ty = LM.name_tree RS.ny
    val qy = quotation_tree ty
    val decoded_y = assume (S.decodes vi vy)
    val n' = next vn
    fun with_quantifier statement (truth, bind, own) at_level_ under =
      let
        val T = truth n'
        val premise = RS.equivalence vg T vd vs
        fun says e = S.iff_ (S.truth_at T (quotation vd, e), vd)
        val s_ = S.one_longer vy
        val hn' = MKTDSTheoryTowers.next_natural RS.hn
        val truth_argument : PI.argument =
          {term = own (truth_trees hn'), absent = fn x => if x <> list_name then wrong "truth_argument" else
             let val th = impE (at_typed PN.absent_from_truth [name_e, hn']) (PI.differ [] list_name F.n_) in own (andE1 th, andE2 th) end}
        val sets = List.map set_of [RS.ny, RS.ed, qy, qd, #term truth_argument]
        val put_ = MKTDSArithmeticEquations.given sets (PI.put_for (sets, [truth_argument, PI.closed_argument cd, expression_argument RS.ed]) list_name
              (PI.free_argument (longer_term RS.ny LM.list_is_truth_term)) (says list_))
        val (c, whole) = (bind vy vd, fn q => S.truth_at T (q, list_))
        val number = number_is_quotation [ty, td] c
        val inside = S.truth_at T (quotation vd, s_)
      in program statement [RS.tx, RS.hl, RS.tg, RS.hm, RS.hn, RS.ti, RS.ny, RS.ed, ST.tw] [RS.tx, RS.tg, m_tree, RS.ti, ty, qy, td, qd, ST.tw] [] [list_tree]
           (RS.in_context @ [S.stands vm vn, S.decodes vi vy, premise]) (tuple [RS.context, vm, S.reading (vi, vy), RS.quoted vd, vs])
           (RS.equivalence vg T c) ([truths_are_given, at_level_, under, RU.iff_left] @ longer_rules) (fn t => fn rules => fn done =>
             let val (at_level_, under, left_) = (List.nth (rules, 1), List.nth (rules, 2), List.nth (rules, 3))
             in more_truths t (hd rules) (next_level this_level) (fn t as {run, tree, apply, ...} =>
                for_longer_list t (List.drop (rules, 4)) (RS.ny, RS.ti, decoded_y) put_ (given_proof run vs premise) (fn p =>
                apply under [VL.name_of_listed RS.ny, tree inside, td, RS.tg] [] [] [p] (fn p =>
                at_level t at_level_ this_level [RS.ny, closed_quotation ty, cd] (fn e =>
                apply left_ [RS.tg, tree (whole (left_side number)), tree (bind vy inside), tree c] [] [] [p, e]
                  (done o rewritten (fn w => oimp vg (S.iff_ (whole w, c))) number))))) end) end
    val sigma_of_some = with_quantifier ST.sigma_of_some (Si.sigma_truth, R.exists, #1) PP.some_at_level QR.under_some
    val pi_of_all = with_quantifier ST.pi_of_all (Si.pi_truth, A.forall, #2) PP.all_at_level QR.under_all
  end
end;
