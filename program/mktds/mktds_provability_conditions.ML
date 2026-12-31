(* program/mktds/mktds_provability_conditions.ML: the map a |-> "a is provable in PA" is a provability operator of PA with fixed points, and so
   the theorems of Loeb and Goedel hold for PA. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_theory_files.ML";
use "mktds/mktds_provability_logic.mktds";
use "mktds/mktds_extension_conditions.ML";
structure MKTDSProvabilityConditions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSDiagonalLemma
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure SP = MKTDSSelectorProofs
    structure TP = MKTDSTreeProofs
    structure X = MKTDSExtensionReflection
    open MKTDSExtensionArithmetic MKTDSExtensionTrees MKTDSExtensionProvability
    val shows = E.shows
    val v = A.variable
    fun result_of h = case concl h of Node (_, _, e :: _) => e | _ => raise MKTDS "result_of"
    val (w_, y_, u_) = (F.w_, F.y_, F.u_)
    val [hr, hr'] = List.take (R.closed_variables, 2)
    val [r, r'] = List.map element [hr, hr']
    val [f, g, n, b] = List.map V ["f", "g", "n", "b"]
    val [vf, vg, vn, vb] = List.map Var [f, g, n, b]
  in
    (* ---- a fixed point for each set a ----
       With the diagonal lemma for searched(w) = "w is the number of a pair (y, u), and (y --> a) is not provable", where r' is the quotation of
       a: some g1 is equivalent to "(g1 --> a) is provable". Then g1 --> a is the fixed point. [WHY] So a need not be a formula. *)
    val unprovable = A.forall y_ (A.forall u_ (oimp (A.equal (v w_) (F.pa_pair (v y_) (v u_)))
                       (oneg (Pr.provable (sy "number_code_imp" [v y_, r'])))))
    fun at_number c = A.forall w_ (oimp (A.equal (v w_) r) c)
    (* b is c with the closed term r put for w_: PA proves at_number(c) --> b, and the same for the negations *)
    val instance_at_number =
      let
        val h = assume (A.substitution vb vc w_ r)
        val [sb, sc] = List.take (parts 3 (open_def h), 2)
        val sr = A.member_set hr
        val sets = [sb, sc, sr]
        fun way (c, b) =
          let val put_ = Pr.put_with [E.not_free_in (is_set [] w_) hr] [h] sets (oimp (A.equal r r) b, oimp (A.equal (v w_) r) c, w_, r)
              val all_ = at_number c
          in A.in_pa sets (oimp all_ b) (Lam (all_, App (App (Known (K.instance_of (F.name_of w_) (E.term_of hr) put_), Hyp all_), Known (E.reflexive hr)))) end
      in allInI (V "r") E.closed_terms (allIs [V "c", b] (impI (concl h) (E.given sets (andI2 (way (vc, vb)) (up_to ["code_neg"] (shows (oimp (at_number (oneg vc)) (oneg vb))) (way (oimp vc code_bot, oimp vb code_bot))))))) end
    (* what the code c implies of a = "not c" in an extension, for a plain code c *)
    fun negation_holds hc = impE (allE zero (allInE R.holds_negation (R.plain_is_code hc))) R.none_for_all
    val plain_unprovable = R.over [] unprovable
    fun plain_at_number c = R.over [] (at_number c)
    (* If r has the number of the pair (g, q) and r' is the quotation of a: PA proves that unprovable(r) is "(g --> a) is not provable" *)
    val unprovable_says =
      let
        val [hg, ha] = List.map (fn x => assume (mem x M.trees)) [vg, va]
        val hn = assume (C.is_number r (pair vg (Var (V "q"))))
        val (t_pair, _, _) = C.number_parts hn
        val tq = List.nth (MKTDSJudgements.tree_parts [assume (set (Var (V "q")))] t_pair, 1)
        val e' = assume (eq r' (Pr.quotation va))
        val i = oimp vg va
        val ti = M.tree [hg, ha] i
        val closed_i = closed_number (quotation_number ti)
        val box_ = Pr.provable (Pr.quotation i)
        val pk = allInE quotation_formula_is_plain closed_i
        val k_says = F.iff_trans (R.holds_is_member (R.plain_is_code pk)) (allInE provable_meaning ti)
        val pg = tree_point_in hg val pq = tree_point_in tq
        val hq' = point_theorem hr'
        (* the point of r is that of the pair, and the point of r' that of a *)
        val e1 = trans (sym (impEs (at_with [] [r, element t_pair, P.point r] number_has_point) [hn, R.closed_value R.none_for_all hr]))
                       (point_of_tree_term [hg, tq] (element t_pair))
        val e2 = trans (cong P.point e') (sym (is_tree_point va))
        val e_i = move (fn w => eq (tree_point i) (sy "point_code_imp" [Var (V "h"), tree_point vg, w])) (sym e2) (point_of_tree_term [hg, ha] i)
        val provable_i = fn w => provable_point w
        val (f1, f2) = (at_number unprovable, at_number (oneg unprovable))
        val (p1, p2) = (R.over [] f1, R.over [] f2)
        fun said f = R.reading (R.environment_of []) f
        fun inner q = case q of Node (_, [x], [_, Node (_, _, [e, q])]) => (x, e, q) | _ => raise MKTDS "unprovable_says"
        (* prove_ gets |- x = the point of the pair *)
        fun at_pair f prove_ =
          let val (x, e, q) = inner (#2 (F.sides (said f)))
          in impE (iffE2 (said f)) (allInI x points (impI e (prove_ (trans (assume e) e1) q))) end
        val yes =          (* not provable --> unprovable(r) *)
          let val no_box = oneg box_ val pn = R.over [pk] no_box
          in (pn, p1, holds_by_implication (pn, p1) (fn h =>
               let val no = impE (iffE1 (negation_holds pk)) h
               in at_pair f1 (fn e => fn q =>
                    let val (y, u, given_, goal) = (case q of Node (_, [y], [_, Node (_, [u], [_, Node (_, _, [p, c])])]) => (y, u, p, c) | _ => raise MKTDS "unprovable_says")
                        val (hy, hu) = (point_of (Var y), point_of (Var u))
                        val both = impE (at_points pair_is_injective [hy, hu, pg, pq]) (trans (sym (assume given_)) e)
                        val p = (case goal of Node (_, _, [p]) => p | _ => raise MKTDS "unprovable_says")
                        val th = move (fn w => provable_point (sy "point_code_imp" [Var (V "h"), w, P.point r'])) (andE1 both) (assume p)
                        val th = impE (iffE2 k_says) (move provable_point (sym e_i) th)
                    in allInI y points (allInI u points (impI given_ (notI p (notE no th)))) end) end)) end
        val no =           (* provable --> not unprovable(r) *)
          (pk, p2, holds_by_implication (pk, p2) (fn h => at_pair f2 (fn e => fn q =>
             let val all_ = (case q of Node (_, _, [p]) => p | _ => raise MKTDS "unprovable_says")
                 val th = impE (allInE (allInE (assume all_) pg) pq) e
                 val yes = move provable_point e_i (impE (iffE1 k_says) h)
             in notI all_ (notE th yes) end)))
        val sets = A.member_set hr' :: A.member_set hr :: List.map A.member_set [hg, ha, tq]
        fun proved (ha, hb, th) = E.given sets (proved_by_completeness (plain_implication (ha, hb)) th)
        val th = E.given [A.member_set hr', A.member_set hr] (impIs [concl e', concl hn] (andI2 (proved yes) (proved no)))
        val th = List.foldl (fn (h, th) => impE (impI (concl h) th) h) th (List.map A.member_set [hg, ha])
        val th = allInI (V "r") E.closed_terms (allInI (V "r'") E.closed_terms th)       (* [WHY] inside: the quotation put for r' may have a in it *)
      in allInI g M.trees (allInI a M.trees (allSetI (V "q") th)) end
    val box = Pr.box
    fun fixed_point_facts (g, a) = conjs [set g, shows (oimp g (oimp (box g) a)), shows (oimp (oimp (box g) a) g)]
    fun predicate_absent x = List.map (MKTDSProofFormula.absent x) MKTDSProofFormula.parts_of
    val provability_has_fixed_points =
      let
        val sa = assume (set va)
        val ta = TP.part_tree sa
        val a' = TP.part va
        val closed_a = closed_number (quotation_number ta)
        val qa = element closed_a
        val f_code = E.given [A.member_set hr'] (R.plain_is_code plain_unprovable)
        fun absent x = E.given [A.member_set hr'] (X.absent_in (E.not_free_in (is_set [] x) hr' :: (if x = F.x_ then [] else predicate_absent x)) x unprovable)
        val absent_ = List.map absent [F.x_, F.z_, F.t_]
        val no_bot = X.absent_in [] F.x_ code_bot
        val th = impEs (allInE (allInE G.fixed_points_exist f_code) (R.plain_is_code (R.over [] code_bot))) (absent_ @ [no_bot])
        val inner = A.member_set (R.over [] (Pr.provable (sy "number_code_imp" [v y_, r'])))
        val facts = E.given [inner, A.member_set hr'] th
        val th = allInE (allInI (V "r'") E.closed_terms facts) closed_a
        val inner_a = allInE (allInI (V "r'") E.closed_terms inner) closed_a
        val th = obtain th (fn (_, th) => obtain th (fn (_, th) => let val [hg, hn, th] = parts 3 th in
          obtain (open_def th) (fn (q, th) => obtain th (fn (b, th) =>
            let
              val [number_, sq, put_, forth, back] = parts 5 th
              val (g1, b1) = (element hg, result_of put_)
              val hr1 = E.closed_numeral hn
              val tg = M.code_tree hg
              val says_ = impEs (allInE (allInE (allSetE (allInE (allInE unprovable_says tg) ta) sq) hr1) closed_a) [refl qa, number_]
              val f1 = (case concl put_ of Node (_, _, [_, c, _, _]) => c | _ => raise MKTDS "fixed points")
              val at_n = impE (allE b1 (allE f1 (allInE instance_at_number hr1))) put_
              fun sides th = case concl th of Node (_, _, [_, i]) => (case i of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "sides") | _ => raise MKTDS "sides"
              val (s1, s2, i1, i2) = (andE1 says_, andE2 says_, andE1 at_n, andE2 at_n)
              val k = #1 (sides s2)
              val sg = A.member_set hg
              val sk = A.member_set (allInE quotation_formula_is_plain (closed_number (quotation_number (M.tree [tg, ta] (oimp g1 a')))))
              val sets = [sg, sa, hd (parts 3 (open_def put_)), sk, A.member_set hn]
              (* PA proves: g1 <-> k *)
              val in_ = A.in_pa sets (oimp k g1) (Lam (k, App (Known back, Lam (b1, App (App (Known i2, App (Known s2, Hyp k)), Hyp b1)))))
              val out = A.in_pa sets (oimp g1 k) (Lam (g1, App (Classical k, Lam (oneg k, App (App (Known forth, Hyp g1), App (Known i1, App (Known s1, Hyp (oneg k))))))))
              val g = oimp g1 va
              val e_box =       (* |- box(g1 --> a) = k *)
                let val e = trans (part_of_implication [sg, sa] (g1, va)) (cong (fn w => oimp w a') (TP.is_part tg))
                in trans (unfold (body_variables (box g)) (box g)) (cong (Pr.provable o Pr.quotation) e) end
              val th1 = A.in_pa sets (oimp g (oimp k va)) (Lam (g, Lam (k, App (Hyp g, App (Known in_, Hyp k)))))
              val th2 = A.in_pa sets (oimp (oimp k va) g) (Lam (oimp k va, Lam (g1, App (Hyp (oimp k va), App (Known out, Hyp g1)))))
              val th = move (fn w => conj (shows (oimp g (oimp w va))) (shows (oimp (oimp w va) g))) (sym e_box) (andI2 th1 th2)
            in exI (V "g") (fixed_point_facts (vg, va)) g (E.given [sk, inner_a] (andIs [is_set sets g, andE1 th, andE2 th])) end)) end))
      in allSetI a th end

    (* ---- the operator ----
       The class of pairs (a, "a is provable"), so that value(b, a) is this formula for each set a. *)
    val pa = A.pa
    val pair_rule = (V "@x", V "@y", eq (Var (V "@y")) (box (Var (V "@x"))))
    val operator_pairs = let val (x, y, p) = pair_rule in pairs_with x y p end
    val () = define_term ("arithmetic_provability", [], operator_pairs)
    val operator = sy "arithmetic_provability" []
    fun box_set sa = A.member_set (box_is_plain sa)
    val arithmetic_provability_value =               (* all sets a. arithmetic_provability gives a the formula "a is provable" *)
      let val sa = assume (set va)
          val th = SP.value_of_pairs [sa, box_set sa] pair_rule (va, box va) (refl (box va)) (fn _ => fn h => h)
      in allSetI a (move (fn w => eq (sy "value" [w, va]) (box va)) (sym (unfold (MKTDSArithmeticModel.own_names operator) operator)) th) end
    fun value_box u = sy "value" [operator, u]
    (* |- p with value(operator, u) in place of box(u) for the sets us, from |- p. p: the boxes as functions *)
    fun as_value su p th = move p (sym (allSetE arithmetic_provability_value su)) th
    val provability_is_operator =
      let
        val c = V "c"
        val [sa, sc] = List.map (assume o set) [va, vc]
        val one = allSetI a (as_value sa set (box_set sa))
        val two = allSetI a (let val h = assume (shows va) in impI (concl h) (as_value sa shows (impE (allSetE Pr.theorems_are_provable sa) h)) end)
        val three = allSetIs [a, c]
          (as_value (is_set [sa, sc] (oimp va vc)) (fn w => shows (oimp w (oimp (value_box va) (value_box vc))))
            (as_value sa (fn w => shows (oimp (box (oimp va vc)) (oimp w (value_box vc))))
              (as_value sc (fn w => shows (oimp (box (oimp va vc)) (oimp (box va) w))) (at_with [sa, sc] [va, vc] second_derivability_condition))))
        val four = allSetI a
          (let val th = as_value (box_set sa) (fn w => shows (oimp (box va) w)) (allSetE MKTDSExtensionConditions.third_derivability_condition sa)
           in as_value sa (fn w => shows (oimp w (value_box w))) th end)
      in close_def_with [a, c] (sy "isProvabilityOperator" [operator, pa]) (andIs [one, two, three, four]) end
    val operator_has_fixed_points =
      let
        val sa = assume (set va)
        fun facts g = conjs [set g, shows (oimp g (oimp (value_box g) va)), shows (oimp (oimp (value_box g) va) g)]
        val th = obtain (allSetE provability_has_fixed_points sa) (fn (g', th) =>
          let val g' = Var g' val sg = andE1 th
          in exI g (facts vg) g' (as_value sg (fn w => conjs [set g', shows (oimp g' (oimp w va)), shows (oimp (oimp w va) g')]) th) end)
      in close_def_with [a, g] (sy "hasFixedPoints" [operator, pa]) (allSetI a th) end

    (* ---- the theorems of Loeb and Goedel for PA ---- *)
    val provability_of_arithmetic =    (* for PA itself: arithmetic_provability is its notion of provability *)
      close_def_with [] (sy "isProvabilityNotion" [operator, pa]) (andIs [A.arithmetic_is_theory, provability_is_operator, operator_has_fixed_points])
    val loeb_for_arithmetic =          (* all sets a. if PA proves "if a is provable, a", it proves a *)
      let val sa = assume (set va)
          val h = assume (shows (oimp (box va) va))
          val h' = as_value sa (fn w => shows (oimp w va)) h
      in allSetI a (impI (concl h) (impE (allSetE (impE (at_with [] [operator, pa] (MKTDSTheoryFiles.theorem "loeb")) provability_of_arithmetic) sa) h')) end
    val arithmetic_does_not_prove_consistency =
      let val h = assume (shows (oneg (box code_bot)))
          val bot_ = is_set [] code_bot
          val h' = up_to ["code_neg"] (shows (oimp (box code_bot) code_bot)) h
          val th = impE (allSetE loeb_for_arithmetic bot_) h'
      in notI (concl h) (notE MKTDSArithmeticModel.falsity_is_not_proved th) end
    (* The second incompleteness theorem for a theory t that is PA with the axioms a. i: the formula "falsity is provable in t".
       |- not (t proves not i), from |- t is consistent, |- i is a set,
       |- for each set c: t proves c <-> for some k in a, PA proves k --> c,
       and, for a variable k, h_k = |- k in a and |- PA proves: if k --> falsity is provable in PA, then i *)
    fun second_incompleteness_over_arithmetic {theory = t, assumptions = a, inconsistency = i} {consistent, inconsistency_is_set, proved_from, k, h_k, passes_on} =
      let val one = at_with [] [operator, pa] (MKTDSTheoryFiles.theorem "generated_consistency_unprovable")
          val two = impE (at [t, a] (impE one provability_of_arithmetic)) (andI2 consistent proved_from)
          val refuted = is_set [A.member_set h_k] (oimp (Var k) code_bot)
      in impE (allSetE two inconsistency_is_set) (allInI k a (as_value refuted (fn w => shows (oimp w i)) passes_on)) end
  end
end;
