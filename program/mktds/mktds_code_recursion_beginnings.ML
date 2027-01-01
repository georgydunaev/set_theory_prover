(* program/mktds/mktds_code_recursion_beginnings.ML: one program says of a code of a tree if the tree is a formula "for some y, a", or "for all y, a",
    and proves in PA
   that its quotation is not the number of such a formula if it is none. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_truth_program.ML.dev.md. *)
use "mktds/mktds_code_recursion.ML";
use "mktds/mktds_code_recursion_values.ML";
use "mktds/mktds_evaluation_levels.ML";
structure MKTDSCodeBeginnings =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
         MKTDSClosedInstances MKTDSBoundedQuantifiers MKTDSLayerPrograms MKTDSStepPrograms MKTDSTableContexts MKTDSCodeValues
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeEncodings
    structure E = MKTDSArithmeticEquations
    structure Ev = MKTDSEvaluationFormulas
    structure F = MKTDSArithmeticFormulas
    structure FP = MKTDSFunctionPrograms
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure NS = MKTDSNumeralSentences
    structure OP = MKTDSOpenProvability
    structure T = MKTDSTruthProgramStatements
    structure Tr = MKTDSExtensionTrees
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    val (element, member_set, trees, numerals, closed_terms) = (A.element, A.member_set, M.trees, A.numerals, E.closed_terms)
    val (equal, variable, quotation) = (A.equal, A.variable, T.quotation)
    fun wrong s = raise MKTDS ("code_beginnings: " ^ s)
    val h0 = M.tree [] zero
    val (p0, p1, p2) = case F.places of p0 :: p1 :: p2 :: _ => (p0, p1, p2) | _ => wrong "places"
    val hn = assume (mem (Var (V "n")) numerals)
    val vn = element hn
  in
    (* [WHY] the parts of a formula "for some y up to t" are its names too, and these are no formulas *)
    val () = constant_trees := List.map (fn y => (y, M.tree [] y)) [F.y_, F.w_, F.z_, p1, p2] @ !constant_trees
    (* begins_with f names t: t is the number of f(y, a) for some y and a up to t, where names are the names of y and a *)
    fun begins_with f (y, a) t = sy F.bounded_ex [y, F.z_, t, sy F.bounded_ex [a, F.z_, t, equal t (MKTDSExtensionProofs.number f [variable y, variable a])]]
    (* from |- c is decidable for the value n of the first place: |- some k in programs. for all numerals n, k gives a proof of c at n, or of "not c" at n *)
    fun decision_at c =
      let
        val start = setting_intro context0 FP.all_trees_
        val (c0, inner_, decided_) = decide (List.map (fn l => (l, refl zero)) (tl (levels_after {setting = start, values = []} [p0, p1, p2]))) c
        val hc = M.code_tree (hd (formula_facts inner_))
        val hno_ = M.tree [hc] (oneg c0)
        val (yes_, no_) = (FP.at_values [vn] c0, FP.at_values [vn] (oneg c0))
        val u = FP.input_at [vn]
        val h_in = into_value_layer trees (F.name_of p0) (M.tree [] zero) hn
        val names_ = [M.name_tree (F.name_of p0)]
        val out_ = FP.out_of_values [context0] names_ [hn]
        val (is_yes, is_no) = answers_of (base, zero, yes_, no_)
      in (c0, members (open_def decided_, fn p =>
           exists_program [hn] [] vn (choice_under base zero yes_ no_) (fn (hi, rs) => fn done =>
             run_program hi p (run_for hi rs names_ u) [h_in] [] (fn (r, h) =>
               two_ways hi r h (restated (out_ hc) (answered hi is_yes), restated (out_ hno_) (answered hi is_no)) done)))) end
    (* PA proves for closed terms w and t with w = t: if (not) begins at t, then (not) begins at w *)
    val (u_, t_) = (F.u_, F.t_)
    val (xu, xt) = (variable u_, variable t_)
    fun own_sentence ys c prove =
      let val c = forall_all ys c
          val (hc, th) = Y.by_points c (fn q => Y.walk (length ys) q (fn hs => fn p => Y.given_premises p (fn eqs => fn q => prove (hs, eqs) q)))
      in (MKTDSExtensionReflection.plain_tree hc, th) end
    fun moved_sentence f sign =
      own_sentence [u_, t_] (oimp (equal xu xt) (oimp (FP.at_values [xt] (sign (begins_with f (p1, p2) (variable p0)))) (sign (begins_with f (F.y_, F.w_) xu))))
        (fn (hs, [e, h]) => (fn q =>
           let val h = NS.elim_at (hs @ List.map MKTDSExtensionProvability.point_theorem MKTDSExtensionTruth.closed_variables) h
               val t = case element (List.nth (hs, 1)) of Var t => t | _ => wrong "moved_sentence"
           in X.renamed_to q (move (fn w => put [] w t (concl h)) (sym e) h) end) | _ => wrong "moved_sentence")

    (* ---- parts of trees ---- *)
    val parts_are_trees =        (* x in trees. for all sets a, b: if x = (a, b), then a and b are trees *)
      let val [sa, sb] = List.map (assume o set) [va, vb]
          val goal = conj (is_tree va) (is_tree vb)
          fun claim x = all_sets [a, b] (imp (eq x (pair va vb)) goal)
          fun with_ x use = let val e = assume (eq x (pair va vb)) in allSetIs [a, b] (impI (concl e) (use e)) end
          fun leaf l = let val x = case concl l of Node (_, _, [x]) => x | _ => wrong "leaf" in with_ x (fn e => raa goal (MKTDSTreePrograms.leaf_is_no_pair
              [sa, sb] l e)) end
          val hx = assume (is_tree vx)
      in allInI x trees (MKTDSTreePrograms.by_tree_cases claim hx leaf (fn (hs, ht) => with_ (pair (element hs) (element ht)) (fn e =>
           let val (e1, e2) = pair_parts (sa :: sb :: List.map member_set [hs, ht]) e in andI2 (move is_tree e1 hs) (move is_tree e2 ht) end))) end
    fun parts_of_tree sets hc =          (* |- s and t are trees, for the parts of the tree c, whose definitions are opened *)
      let val c = element hc val e = MKTDSCodeRecursion.pair_equation c
          val (s, t) = case right_side e of Node (_, _, [s, t]) => (s, t) | _ => wrong "parts_of_tree"
          val th = impE (at_with [is_set sets s, is_set sets t] [s, t] (allInE (MKTDSArithmeticLaws.renamed parts_are_trees) hc)) e
      in (andE1 th, andE2 th) end
    fun tree_parts_at sets hc =     (* the same for each part of c that is a variable; sets: |- the variables are sets *)
      case MKTDSCodeRecursion.kind_of (element hc) of
          MKTDSCodeRecursion.Open => [hc]
        | MKTDSCodeRecursion.Pair_ _ => let val (h1, h2) = parts_of_tree sets hc in tree_parts_at sets h1 @ tree_parts_at sets h2 end
        | _ => []

    (* ---- the form of a tree and what PA proves of its quotation ----
       short: the name of "x is the number of such a formula" for the points of a complete extension *)
    val hr = MKTDSExtensionTruth.closed_variable val r = element hr
    val [hc, hy, hd_] = List.map (assume o is_tree o Var o V) ["c", "y", "d"]
    fun at_quotation begins hc sign fact =          (* |- PA proves sign (begins at the quotation of c), from fact: |- sign (the number of c begins so) *)
      let val c = sign (Ev.code_begins begins r) val short = valOf (Option.map #3 (List.find (fn (s, _, _) => s = begins) Ev.beginnings))
          val (_, th) = Y.by_points c (fn goal => X.renamed_to goal (move (fn w => (if sign vx = vx then fn p => p
              else neg) (MKTDSEvaluationSteps.begins short w))
                (sym (OP.point_of_quotation (r, hc))) fact))
      in OP.at_quotations (OP.for_closed [hr] (impI (concl (assume (OP.own (r, element hc)))) th)) [hc] end
    fun other_form begins form kept =     (* all c in trees. if c has not the form, PA refutes that its quotation begins so *)
      let val no = assume (neg (form (element hc)))
      in allInI (V "c") trees (impI (concl no) (at_quotation begins hc oneg (impE (allInE kept hc) no))) end
    fun own_form (f, begins, short) make =       (* y, d in trees: PA proves this of the quotation of make(y, d) *)
      let
        val c = make (element hy) (element hd_)
        val tc = M.tree [hy, hd_] c
        val p = MKTDSEvaluationSteps.begins short (Tr.tree_point c)
        val ys = body_variables p
        fun some_points [] q th = th
          | some_points (h :: hs) q th = (case q of Node ("ExIn", [x], [_, q]) => let val q' = put [] (element h) x q in exInI x q h (some_points hs q' th)
              end | _ => wrong "own_form")
        val th = some_points (List.map Tr.tree_point_in [hy, hd_]) (definiens (unfold ys p)) (Tr.point_of_tree_term [hy, hd_] c)
      in allInI (V "y") trees (allInI (V "d") trees (at_quotation begins tc (fn c => c) (close_def_with ys p th))) end

    (* ---- the programs ---- *)
    (* [WHY] the instances of sentences of PA mention the variables for closed terms that no formula here has *)
    fun without_closed_variables th = List.foldl (fn (h, th) => case element h of
          Var x => allInE (allInI x closed_terms th) E.zero_closed | _ => wrong "closed variables") th MKTDSExtensionTruth.closed_variables
    fun recognised ((f, begins, short), form, make, kept) =
      let
        val name = "code_begins_" ^ begins
        val (c0, decides) = decision_at (F.Some (p1, p0, F.Some (p2, p0, F.Equal (variable p0, MKTDSExtensionProofs.number f [variable p1, variable p2]))))
        val (yes_law, no_law) = (moved_sentence f (fn c => c), moved_sentence f oneg)
        val ht = assume (mem vt closed_terms) val hts = [ht, E.closed_numeral hn]
        val at_t = begins_with f (F.y_, F.w_) vt
        val no_rule = rule_for no_law [ht, hn] hts [equal vt vn, FP.at_values [vn] (oneg c0)] (oneg at_t)
      in members (quotation_values, fn values_ => members (decides, fn decides_ => members (no_rule, fn rule_ =>
           let
             val (hx, hc) = (assume (is_tree vx), assume (is_tree vc)) val hs = [hx, hc]
             val d = assume (C.decodes vx vc)
             val q = quotation vc
             val cq = quotation_closed hc
             val tq = allInE MKTDSJudgements.terms_are_trees (E.term_of cq)
             val no = oneg (Ev.code_begins begins q)
             val parts_ = (form vc, neg (form vc), no)
             val named_ = up_to [name]
             val opened_ = begins_with f (F.y_, F.w_) q
             val t_no' = M.tree (tq :: constant_parts opened_) (oneg opened_)
             val t_no = named_ (is_tree no) t_no'
             fun refuted_ no_form = impE (allInE (MKTDSArithmeticLaws.renamed (other_form begins form kept)) hc) no_form       (* |- PA proves "not begins" *)
             fun contradiction_ yes no_ = notE MKTDSArithmeticModel.falsity_is_not_proved (A.in_pa [member_set t_no] code_bot (App (Known no_, Known yes)))
             (* a proof of "not begins" shows that c has another form *)
             fun has_no_form proved_ = notI (form vc) (obtain (open_def (assume (form vc))) (fn (_, h) => obtain h (fn (_, h) =>
                   let val (sy_, sd, e) = case parts 3 h of [sy_, sd, e] => (sy_, sd, e) | _ => wrong "has_no_form"
                       val whole = move is_tree e hc
                       val (y0, d0) = (set_name sy_, set_name sd)
                       val (hy, hd_) = case tree_parts_at [sy_, sd] whole of [h1, h2] => (h1, h2) | _ => wrong "has_no_form"
                       val yes = allInE (allInE (MKTDSArithmeticLaws.renamed (own_form (f, begins, short) make)) hy) hd_
                   in contradiction_ (move (fn w => E.shows (Ev.code_begins begins (quotation w))) (sym e) yes) proved_ end)))
           in exists_program hs [concl d] vx (fn w => T.answer w (form vc) (neg (form vc)) no) (fn (hi, rs) => fn done =>
                with_quotation hi values_ (hd rs) (hc, d) (fn {q = q1, n = m1, u = u1, holds = h1} =>
                run_program hi decides_ (#1 m1) [#2 m1] [] (fn (rw, w) => 
                  let
                    val m = element (#2 m1)
                    val (yes_n, no_n) = (FP.at_values [m] c0, FP.at_values [m] (oneg c0))
                    val at_n = tree_of (#2 m1) :: constant_parts yes_n @ constant_parts no_n
                    val closed_ = [cq, E.closed_numeral (#2 m1)]
                    val value_ = shown_by (M.tree [tq, tree_of (#2 m1)] (equal q m)) h1
                  in by_choice hi rw w
                       (fn (flag, side, ru, k) =>
                          let val yes = named_ (E.shows (Ev.code_begins begins q)) (NS.shown_instance yes_law closed_ [value_, shown_by (M.tree at_n yes_n) k])
                              val has_form = E.given [member_set cq] (raa_not (form vc) (contradiction_ yes (refuted_ (assume (neg (form vc))))))
                              val (r1, is) = answer_yes hi parts_ has_form
                          in done (choose hi flag (r1, no_answer hi (guessed hi (tuple_run hi [#1 q1, #1 m1, #1 u1, ru]) (#1 rule_))) side, is) end)
                       (fn (flag, side, ru, k) => use_rule_for hi rule_ [q1, m1, u1, (ru, #result ru)] [h1, k] (fn (rp, h) =>
                          let val h = named_ (proof (result_of rp) no A.pa) (nothing_out h0 t_no' h)
                              val (r2, is) = answer_no hi parts_ (E.given [member_set cq] (has_no_form (proves_intro h))) (rp, h)
                          in done (choose hi flag (constant hi h0, r2) side, is) end)) end))) end))) end
    val some_is_recognised = without_closed_variables (recognised (("code_exists", "some", "beginsWithSome"), L.some_formula, MKTDSExtensionTruth.exists,
        MKTDSEvaluationLevels.some_form_is_kept))
    val all_is_recognised = without_closed_variables (recognised (("code_forall", "all", "beginsWithAll"), L.all_formula, A.forall,
        MKTDSEvaluationLevels.all_form_is_kept))
  end
end;
