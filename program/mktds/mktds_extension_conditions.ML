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
  end
end;
