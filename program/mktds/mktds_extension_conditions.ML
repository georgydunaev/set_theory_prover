(* program/mktds/mktds_extension_conditions.ML: each true number is reflected, and so the third condition of Hilbert, Bernays and Loeb for PA.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_rules_provable.ML";
structure MKTDSExtensionConditions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSDiagonalLemma
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure TP = MKTDSTreeProofs
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun code_tree hc = allInE M.codes_are_trees hc
    val (n_, p_, f_) = (F.n_, F.x_, F.y_)
    val v = A.variable
    fun number f us = sy ("number_" ^ f) us
    val r_ = element R.closed_variable
    val point_in_r = allInE P.point_in (allInE E.closed_terms_are_terms R.closed_variable)
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    val point_r = P.point r_
  in
    (* ---- each true number is reflected ----
       By induction along the rules. The formula speaks about the closed term r for the number of T, and same_point says that its point is T_point. *)
    val same_point = assume (eq point_r T_point)
    val claim = oimp (code_truth (v n_)) (A.forall p_ (oimp (code_truth (number "says_quotation" [v p_, v n_]))
          (sy "code_exists" [f_, code_truth (number "says_proof" [v f_, number "code_for_term" [r_, v p_]])])))
    fun statement w n =
      let val (q, f) = (V "q'", V "f'")            (* [WHY] fixed names: replace compares formulas with their bound names *)
      in all_in q points (imp (quotes_ (Var q) n) (ex_in f points (proves_point (Var f, symbol "code_for_term" [w, Var q])))) end
    fun reflected_from n th =           (* |- n is reflected, from what the claim says *)
      let val q = point_of (Var (fresh ()))
          val x = (case element q of Var x => x | _ => raise MKTDS "reflected_from")
          val th = move (fn w => statement w n) same_point (renamed_to (statement point_r n) th)
          val h = assume (quotes_ (Var x) n)
          val u = provable_point (for_point (Var x))
          val z = fresh ()
          val th = members (impE (allInE th q) h, fn (hf, p) => provable_by hf p)
          val goal = reflected n
          val ys = body_variables goal
          val fold_ = fold ys goal
          val body = (case concl fold_ of Node (_, _, [p, _]) => p | _ => raise MKTDS "reflected_from")
      in impE fold_ (renamed_to body (allInI x points (impI (concl h) th))) end
    fun claim_from n target th =        (* the converse *)
      let val q = point_of (Var (fresh ()))
          val x = (case element q of Var x => x | _ => raise MKTDS "claim_from")
          val h = assume (quotes_ (Var x) n)
          val f = fresh ()
          val th = with_proof (use_reflected [q] th h) (fn (hf, p) => exInI f (proves_point (Var f, for_point (Var x))) hf p)
          val th = renamed_to (statement T_point n) (allInI x points (impI (concl h) th))
      in renamed_to target (move (fn w => statement w n) (sym same_point) th) end
    val rules_reflect = List.map named_rule J.rules
    val true_is_reflected =
      let
        val env = R.environment_of []
        val th = strong_induction env (n_, claim) (fn (hm, below) =>
          let
            val m = element hm
            val target = R.says env n_ claim hm
            val h = assume (is_true m)
            fun by_name goal (name, law) hp = with_rule name [hm] goal hp (fn {points = ps, premises, equations, ...} =>
              let
                fun smaller (less_, true_) =
                  let val k = (case concl true_ of Node (_, _, [_, k]) => k | _ => raise MKTDS "true_is_reflected")
                  in reflected_from k (impEs (allInE below (point (hm :: ps) k)) [less_, true_]) end
                val facts = List.concat (List.map (fn (l, t) => [t, smaller (l, t)]) premises)
                fun go th = case concl th of
                    Node ("Imp", _, [p, _]) => go (impE th (valOf (known facts p) handle Option => raise MKTDS (name ^ ": premise"))) | _ => th
                val e = equation_of equations m
              in move reflected (sym e) (go (at_points law ps)) end)
            val goal = reflected m
            fun cases ((name, law) :: more) th = (case (more, concl th) of
                  ([], p) => impE (impI p (by_name goal (name, law) (assume p))) th
                | (_, Node (_, _, [p, q])) => orE2 th (by_name goal (name, law) (assume p)) (cases more (assume q))
                | _ => raise MKTDS "true_is_reflected")
              | cases [] _ = raise MKTDS "true_is_reflected"
            val th = cases rules_reflect (impE (at_points some_rule [hm]) h)
            val inner = (case target of Node (_, _, [_, q]) => q | _ => raise MKTDS "true_is_reflected")
          in impI (concl h) (claim_from m inner th) end)
        val hn = point_of (Var (V "n"))
        val h = assume (is_true (element hn))
        val th = impI (concl h) (reflected_from (element hn) (impE (allInE th hn) h))
        val th = allInI (V "r") E.closed_terms (E.given [A.member_set R.closed_variable] (impI (concl same_point) th))
        val th = impE (allInE th (closed_number (quotation_number T_tree))) (sym (is_tree_point T))
      in all_points [V "n"] th end

    (* ---- the third condition ---- *)
    val x_ = F.x_
    val proved_is_provable =           (* for each closed term r, PA proves: for all x, if T holds for "x is a proof of r", r is provable *)
      let
        val c = A.forall x_ (oimp (for_term (number "says_proof" [v x_, r_])) (Pr.provable r_))
        val hc = R.over [] c
        val i = R.reading (R.environment_of []) c
        val q = right_side i
        val (x, given_, goal) = (case q of Node (_, [x], [_, Node (_, _, [p, q])]) => (x, p, q) | _ => raise MKTDS "proved_is_provable")
        val hx = point_of (Var x)
        val h = assume given_
        val n = symbol "says_proof" [Var x, point_r]
        val p = impE (allInE h (point [hx, point_in_r] n)) (refl n)
        val holds_ = impE (iffE2 provable_reading) (provable_by hx p)
        val said = impE (iffE1 (R.reading (R.environment_of []) (Pr.provable r_))) holds_
        val th = allInI x points (impI given_ (renamed_to goal said))
        val th = E.given [A.member_set R.closed_variable] (shown (proved_by_completeness hc (impE (iffE2 i) th)))
      in allInI (V "r") E.closed_terms (andI2 (E.given [A.member_set R.closed_variable] hc) th) end
    val third_derivability_condition =              (* all sets a. PA proves box(a) --> box(box(a)) *)
      let
        val sa = assume (set va)
        val ta = TP.part_tree sa
        val a = TP.part va
        val r = Pr.quotation a
        val closed_r = closed_number (quotation_number ta)
        val t_r = code_tree (R.plain_is_code (allInE R.closed_are_plain closed_r))
        val both = allInE proved_is_provable closed_r
        val pb = move (fn w => mem w R.plain_codes) (box_def va) (box_is_plain sa)
        val b = Pr.provable r
        val t_b = code_tree (R.plain_is_code pb)
        val (whole, plain_whole) = (andE2 both, andE1 both)
        val code = element plain_whole
        val ts = [T_tree, t_r, t_b]
        val start = move provable_point (point_of_tree_term ts code) (impE (allInE theorem_is_provable (code_tree (R.plain_is_code plain_whole))) whole)
        val (hA, hr) = (tree_point_in ta, tree_point_in t_r)
        val hb = tree_point_in t_b
        val quoted_a = truth [t_r, ta] ("says_quotation", [r, a]) [andE2 (allInE Pr.quotation_of_tree ta)]
        val no_r = E.not_free_in (is_set [] x_) closed_r
        val nx = name_point x_
        fun apart c no tc = (tree_point c, truth [tc] ("says_absent", [x_, c]) [no], truth [tc] ("says_tree", [c]) [])
        val opaque = [T_opaque nx, apart r no_r t_r, apart b (absent_in (no_r :: step_facts) x_ b) t_b]
        val pa_ = box_is_plain sa
        val sb = A.member_set pa_
        val pbb = box_is_plain sb
        val th = holds_by_implication (pa_, pbb) (fn h =>
          with_proof (impE (iffE1 (box_meaning sa)) h) (fn (hf, p) =>
            let
              val (tf, _) = trees_of_proof hf hA p
            in members (impE (at_points quotations_exist [hf]) tf, fn (hq, h) =>
              let
                val q = quoted_from [hf] hq h
                val hs = [hq, hf, hA, hr, hb, tree_point_in T_tree]
                val ih = impE (allInE true_is_reflected (point hs (element (point hs (case concl p of Node (_, _, [_, n]) => n | _ => raise MKTDS "third_derivability_condition"))))) p
                val inst = instantiated hs q (fn _ => opaque) start
                val t = (case concl inst of Node (_, _, [_, Node (_, _, [_, Node (_, _, [_, _, t]), _])]) => t | _ => raise MKTDS "third_derivability_condition")
                val n = (case concl p of Node (_, _, [_, n]) => n | _ => raise MKTDS "third_derivability_condition")
                val hq' = quote_by hs [h, quoted_a, #is_tree q, tf, truth [t_r] ("says_tree", [r]) [], truth [ta] ("says_tree", [a]) []] (t, n)
                val th = detached hs inst [use_reflected hs ih hq']                                (* the point of b is provable *)
                val th = move (fn w => provable_point (tree_point w)) (sym (box_def va)) th
                val th = move (fn w => provable_point (tree_point w)) (sym (TP.is_part (code_tree (R.plain_is_code pa_)))) th
              in impE (iffE2 (box_meaning sb)) th end) end))
      in allSetIs [V "a"] (E.given (sb :: List.map A.member_set [closed_r, ta, t_r, t_b]) (shown (proved_by_completeness (plain_implication (pa_, pbb)) th))) end
  end
end;
