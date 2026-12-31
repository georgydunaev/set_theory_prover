(* program/mktds/mktds_induction_selector.ML: a selector for complete induction: one primitive recursive function that takes a formula p, with the name y
   and the formula e of mktds_complete_induction.ML, to a proof in PA of complete induction for p. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_induction.ML.dev.md. *)
use "mktds/mktds_complete_induction.ML";
use "mktds/mktds_shared_programs.ML";
structure MKTDSInductionSelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSExplicitProofs MKTDSCompleteInduction MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSFreshNames
    structure M = MKTDSArithmeticNumbers
    structure S = MKTDSSelectorProofs
    structure U = MKTDSSubstitutionValues
    val [p, e, n, t, x', z'] = List.map V ["p", "e", "n", "t", "@x", "@z"]
    val [vp, ve, vn, vt, vw] = List.map Var [p, e, n, t, V "w"]
    val trees = M.trees
    fun triple y p e = pair y (pair p e)
  in
    (* ---- the instances, the series of the formulas, and the selector ---- *)
    (* [WHY] unusual bound names: value_of_pairs puts the variable y into the rule *)
    val [by_, bp, be] = List.map V ["@y", "@p", "@e"]
    fun put_three (u, v, w) q = put [] w e (put [] v p (put [] u y q))
    fun some_triple q = ex by_ (ex bp (ex be (put_three (Var by_, Var bp, Var be) q)))
    fun value_rule f = some_triple (conjs [set vy, set vp, set ve, eq (Var x') (triple vy vp ve), eq (Var z') f])
    val instance_rule = some_triple (conjs ([eq vx (triple vy vp ve), mem vp trees] @ conditions))
    val series_rule = value_rule (sy "complete_induction" [vy, vp, ve])
    val selector_rule = value_rule written_proof
    val () = List.app define_term
      [("complete_induction_instances", [], class x instance_rule),
       ("complete_induction_series", [], pairs_with x' z' series_rule),
       ("complete_induction_selector", ["u", "w"], pairs_with x' z' selector_rule)]
    val instances = sy "complete_induction_instances" []
    val series = sy "complete_induction_series" []
    val selector = sy "complete_induction_selector" [vu, vw]
    val [su, sw, sy_, sp, se] = List.map (assume o set) [vu, vw, vy, vp, ve]
    (* |- value(c, (y, (p, e))) = f, for the class c of the rule for f; y, p, e: sets, not the names that the rule binds *)
    val [y1, p1, e1] = List.map V ["y1", "p1", "e1"]
    val [vy1, vp1, ve1] = List.map Var [y1, p1, e1]
    val sets1 = List.map (assume o set) [vy1, vp1, ve1]
    val at_1 = put_three (vy1, vp1, ve1)
    fun value_law c f =
      let
        val n = triple vy1 vp1 ve1
        val value_ = at_1 f
        val rule = value_rule f
        fun some q (v :: vs) th = (case q of Node (_, [x], [r]) => exI x r v (some (put [] v x r) vs th) | _ => raise MKTDS "value_law") | some _ [] th = th
        val fact = some (put [] value_ z' (put [] n x' rule)) [vy1, vp1, ve1] (andIs (sets1 @ [refl n, refl value_]))
        fun unique v h = obtain h (fn (y2, h) => obtain h (fn (p2, h) => obtain h (fn (e2, h) =>
              let val hs = parts 5 h
                  val (sets, e_n, e_v) = (List.take (hs, 3) @ sets1, List.nth (hs, 3), List.nth (hs, 4))
                  val (e_y, r) = pair_parts sets e_n
                  val (e_p, e_e) = pair_parts sets r
                  fun g a b c = put_three (a, b, c) f
              in trans e_v (sym (trans (cong (fn w => g w vp1 ve1) e_y)
                   (trans (cong (fn w => g (Var y2) w ve1) e_p) (cong (fn w => g (Var y2) (Var p2) w) e_e)))) end)))
        val sets = sets1 @ [su, sw]
        val th = S.value_of_pairs sets (x', z', rule) (n, value_) fact unique
      in move (fn w => eq (sy "value" [w, n]) value_) (sym (unfold (MKTDSArithmeticModel.own_names c) c)) th end
    val series_value = value_law series (sy "complete_induction" [vy, vp, ve])
    val selector_value = value_law selector written_proof

    (* ---- the values are trees, and one program gives them ---- *)
    val result_is_tree =       (* for all sets x, t, for all e, c: if t and c are trees and e is c with t for x, then e is a tree *)
      let
        fun tr q = mem q trees
        val h = assume (A.substitution ve vc vx vt)
        val ht = assume (tr vt)
        fun two built sets i us =            (* us: the parts of c *)
          let val hc = assume (tr (built (List.map #1 us)))
              val ts = MKTDSJudgements.tree_parts sets hc
              fun part_of i = case concl i of Node (_, _, [Node (_, _, [q, _]), _]) => q | _ => raise MKTDS "result_is_tree"
              val ts' = List.mapPartial (fn (_, i) => Option.map (fn i => impE i (M.tree ts (part_of i))) i) us
          in impI (concl hc) (M.tree (ts' @ ts) i) end
        val th = U.substitution_induction (fn e => fn c => imp (tr c) (tr e))
              (fn _ => impI (tr (A.variable vx)) ht, fn _ => fn (a, _) => impI (tr a) (assume (tr a)),
               fn sets => fn ((a, a', _, i1), (b, b', _, i2)) => two (fn us => code_app (hd us) (List.last us)) sets
                      (code_app a' b') [(a, SOME i1), (b, SOME i2)],
               fn sets => fn (y, _, _) => fn (a, a', _, i1) => two (fn us => code_bind (hd us) (List.last us)) sets
                      (code_bind y a') [(y, NONE), (a, SOME i1)]) h
      in allSetIs [x, t] (allIs [e, c] (impIs [concl ht, concl h] th)) end
    val (hu, hw) = (assume (is_tree vu), assume (is_tree vw))
    val given_ = [is_tree vu, is_tree vw, proof vu nothing_law A.pa, proof vw last_law A.pa]
    (* what use proves for (y, (p, e)), for each n of the instances; use gets |- y, p and e are trees, and the conditions *)
    fun for_instances (goal : expr -> expr) use =
      let val h = assume (mem vn instances)
          val e_i = unfold (body_variables instances) instances
          val (z, r) = case definiens e_i of Node (_, [z], [r]) => (z, r) | _ => raise MKTDS "instances"
          val th = impE (class_elim z r vn) (move (fn w => mem vn w) e_i h)
      in allInI n instances (obtain th (fn (_, h) => obtain h (fn (_, h) => obtain h (fn (_, h) =>
           let val ps = parts 7 h
               val (e_n, hp, hs) = (hd ps, List.nth (ps, 1), List.drop (ps, 2))
               val (hy, sub_) = (hd hs, List.last hs)
               val ty = M.name_tree hy
               val (sets, s_e) = ([A.member_set ty], hd (parts 3 (open_def sub_)))
               val (e', t) = case concl sub_ of Node (_, _, [e', _, _, t]) => (e', t) | _ => raise MKTDS "instances"
               val law = at_with [is_set [] F.x_, is_set (s_e :: sets) t] [F.x_, t] result_is_tree
               val te = impEs (List.foldl (fn (t, th) => allE t th) law [e', A.element hp])
                     [M.tree [ty] t, sub_, hp]
           in move goal (sym e_n) (use (ty, hp, te) hs) end)))) end
    fun at_three f (ty, tp, te) = put_three (A.element ty, A.element tp, A.element te) f
    fun value_at law ts =                  (* |- value(c, n) = f, at the trees ts *)
      only (List.map A.member_set [hu, hw]) (at_with (List.map A.member_set ts) (List.map A.element ts) (allSetIs [y1, p1, e1] law))
    fun list_of (ty, tp, te) = [ty, tp, te]
    (* u and w: proofs of the two theorems of PA. The selector gives for each instance a proof of complete induction, by one program. *)
    val selector_selects =
      let
        val hs' = List.map assume (List.drop (given_, 2))
        fun goal m = proof (sy "value" [selector, m]) (sy "value" [series, m]) A.pa
        val th = for_instances goal (fn ts => fn hs =>
          let val at_ = List.map A.element (list_of ts)
              val th = impEs (List.foldl (fn (t, th) => allE t th) induction_is_proved (at_ @ [vu, vw])) (hs @ hs')
              val (e1, e2) = (value_at selector_value (list_of ts), value_at series_value (list_of ts))
              val m = triple (hd at_) (List.nth (at_, 1)) (List.last at_)
          in move (fn w => proof w (sy "value" [series, m]) A.pa) (sym e1) (move (fn w => proof (at_three written_proof ts) w A.pa) (sym e2) th) end)
      in close_def_with [n] (sy "isSelector" [selector, series, instances, A.pa]) th end
    val selector_is_primitive_recursive =
      let
        val j = V "j"
        val inputs = List.map (assume o is_tree) [vy1, vp1, ve1]
        val value_ = put_three (vy1, vp1, ve1) written_proof
        fun computed m p = computes p m (sy "value" [selector, m])
        val th = members (MKTDSSharedPrograms.program_exists inputs [hu, hw] value_, fn (hj, law) =>
          exInI j (all_in n instances (computed vn (Var j))) hj (for_instances (fn m => computed m (A.element hj)) (fn ts => fn _ =>
            move (computes (A.element hj) (triple (A.element (#1 ts)) (A.element (#2 ts)) (A.element (#3 ts)))) (sym (value_at selector_value (list_of ts)))
              (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed law) (list_of ts)))))
      in close_def_with [j, n] (sy "isPrimitiveRecursive" [selector, instances]) th end
    val complete_induction_selector = allIs [u, V "w"] (impIs given_ (andI2 selector_selects selector_is_primitive_recursive))
    val some_selector =          (* some selector for complete induction is primitive recursive *)
      let
        fun tree_proof c th use = obtain (impE (allInE MKTDSTreeProofs.trees_have_tree_proofs (M.tree [] c)) th) (fn (u, h) => use (Var u, andE1 h, andE2 h))
        fun goal s = conj (sy "isSelector" [s, series, instances, A.pa]) (sy "isPrimitiveRecursive" [s, instances])
      in tree_proof nothing_law nothing_is_proved (fn (u', t1, h1) => tree_proof last_law last_is_proved (fn (w', t2, h2) =>
           exI s (goal vs) (put [] w' (V "w") (put [] u' u selector)) (impEs (allE w' (allE u' complete_induction_selector)) [t1, t2, h1, h2]))) end

    (* ---- each formula has an instance ----
       for all p in codes, for some y, e: (y, (p, e)) is an instance. A name y that p does not use at all can be put for x. *)
    val each_formula_has_instance =
      let
        fun apart q = conj (neg (eq q F.x_)) (neg (eq q F.d_))
        val parameters_are_apart = K.least_induction ("isParameterClosed", N.parameters) apart
              (let fun both h u = let val prover = MKTDSSideConditions.prover (List.map A.member_set h)
                                 in andI2 (#different prover u F.x_) (#different prover u F.d_) end
               in [fn _ => both [] N.first_parameter, fn hs => let val h = #1 (hd hs) in both [h] (sy "bit0" [A.element h]) end] end)
        val hp = assume (mem vp MKTDSMetalemmaVerifier.codes)
        val th = N.with_fresh [hp] (fn (hq, cs) =>
          let val hc = hd cs
              val hy = allInE N.parameters_are_names hq
              val q = A.element hq
              val s0 = is_set [] F.x_
          in obtain (allInE (allInE (at_with [s0] [F.x_] N.unused_names_can_be_put) hy) hc) (fn (e', h) =>
               let val no_q = allInE (at_with [A.member_set hy] [q] N.unused_is_absent) hc
                   val different_ = allInE parameters_are_apart hq
                   val sub_ = andE1 h
                   val sets = [A.member_set hy, A.member_set hp, hd (parts 3 (open_def sub_))]
                   val m = triple q vp (Var e')
                   val e_i = unfold (body_variables instances) instances
                   val (z, r) = case definiens e_i of Node (_, [z], [r]) => (z, r) | _ => raise MKTDS "instances"
                   fun some q' (v :: vs) th = (case q' of Node (_, [x], [r]) => exI x r v (some (put [] v x r) vs th) | _ => raise MKTDS "instances")
                     | some _ [] th = th
                   val inside = some (put [] m z r) [q, vp, Var e']
                         (andIs [refl m, M.code_tree hp, hy, andE1 different_, andE2 different_, no_q, sub_])
                   val th = move (fn w => mem m w) (sym e_i) (impEs (class_intro z r m) [is_set sets m, inside])
                   fun goal y' e' = mem (triple y' vp e') instances
               in exI y (ex e (goal vy ve)) q (exI e (goal q ve) (Var e') th) end) end)
      in allInI p MKTDSMetalemmaVerifier.codes th end
  end
end;
