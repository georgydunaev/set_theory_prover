(* program/mktds/mktds_inner_run_values.ML: each primitive recursive program has a result for each tree of a complete extension of PA, nonstandard ones
   included; so PA proves that it gives exactly one result for each number of a tree. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md.

   isTotalIn(h, p): for each point x that is a tree, p has a run on x with some result. *)
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_inner_examples.ML";
use "mktds/mktds_inner_runs.ML";
structure MKTDSInnerRunValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure PR = MKTDSProgramRuns
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionReflection MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSOpenProvability MKTDSInnerExamples MKTDSInnerRuns
    val names_ as [p, x, y, j, k, a, q, t] = List.map V ["p'", "x'", "y'", "j'", "k'", "a'", "q'", "t'"]
    val [vp, vx, vy, vj, vk, va, vq, vt] = List.map Var names_
    val [hp, hx, hy, hj, hk, ha, hq, ht] = List.map (point_of o Var) names_
    val variable = A.variable
    val places = List.map variable F.places
    fun place i = List.nth (places, i)
    val pair_ = R.point_pair
    val tree_ = assume o tree
  in
    (* ---- a result for each tree ---- *)
    fun code_is_tree t = code_truth (number "says_tree" [t])
    val () = define_said ("code_total", "isTotalIn", ["p'"],
          A.forall F.v10 (oimp (code_is_tree (variable F.v10)) (R.exists F.v9 (code_program_gives (vp, variable F.v10, variable F.v9)))))
    fun code_total p = sy "code_total" [p]
    fun total p = sy "isTotalIn" [vh_, p]
    fun has_result (p, x) = ex_in y points (has_run (p, x, vy))
    (* |- p has a result for x, from |- p is total and |- x is a tree; use gets |- y is a point and |- p gives y for x *)
    fun with_result hs th tx use = cut_members (impE (at_points (opened_fresh th) [point hs (hd (arguments_of tx))]) tx, use)
    (* |- p is total: prove gets |- x is a point and |- x is a tree, and gives |- some y. p gives y for x *)
    fun total_by p prove =
      let val hz = new_point () val h = tree_ (element hz)
      in folded_ (total p) (allInI (name_of hz) points (impI (concl h) (prove (hz, h)))) end
    fun gives (hy, th) = case concl th of Node (_, _, [_, p, x, _]) => some_member (has_result (p, x)) hy th | _ => raise MKTDS "gives"
    val constant_is_total = all_points [a] (let val h = tree_ va in impI (concl h) (total_by (p_constant va) (fn (hz, tz) =>
          gives (ha, impEs (at_points has_constant [ha, hz]) [h, tz]))) end)
    val identity_is_total = total_by p_identity (fn (hz, tz) => gives (hz, impE (at_points has_identity [hz]) tz))
    (* |- goal(z), for the tree z: from goal(0), goal(1) and goal((s, t)) for trees s and t *)
    fun by_tree goal (hz, tz) (at_zero, at_one, at_pair) = by_rules [hz] (goal (element hz)) tz (fn {rule, points = ps, premises, equations} =>
          move goal (sym (equation_of equations (element hz))) (case (rule, ps, premises) of
              ("tree_zero", _, _) => at_zero | ("tree_one", _, _) => at_one
            | (_, [hs, ht], [(ls, ts), (lt, tt)]) => at_pair ((hs, ts, ls), (ht, tt, lt))
            | _ => raise MKTDS "by_tree"))
    fun part_is_total p (z, o_, pair_law) i = total_by p (fn (hz, tz) => by_tree (fn z => has_result (p, z)) (hz, tz)
          (gives (zero_point, z), gives (point [] one_, o_), fn ((hs, ts, _), (ht, tt, _)) => gives (if i = 0 then hs else ht, impEs (at_points pair_law [hs, ht]) [ts, tt])))
    val left_is_total = part_is_total p_left (has_left_zero, has_left_one, has_left) 0
    val right_is_total = part_is_total p_right (has_right_zero, has_right_one, has_right) 1
    val (tot_j, tot_k) = (assume (total vj), assume (total vk))
    fun tree_result hs h = List.last (trees_of_run hs h)                    (* |- the result is a tree *)
    val pairing_is_total = all_points [j, k] (impIs [total vj, total vk] (total_by (p_pairing (vj, vk)) (fn (hz, tz) =>
          with_result [hz] tot_j tz (fn (h1, r1) => with_result [hz] tot_k tz (fn (h2, r2) =>
            gives (point [h1, h2] (pair_ (element h1) (element h2)), impEs (at_points has_pairing [hj, hk, hz, h1, h2]) [r1, r2]))))))
    val after_is_total = all_points [j, k] (impIs [total vj, total vk] (total_by (p_after (vj, vk)) (fn (hz, tz) =>
          with_result [hz] tot_k tz (fn (h1, r1) => with_result [h1] tot_j (tree_result [hj, hk, hz, h1] r1) (fn (h2, r2) =>
            gives (h2, impEs (at_points has_after [hj, hk, hz, h1, h2]) [r1, r2]))))))

    (* Recursion: by induction along the rules for "t is a tree", the program has a result for (q, t), for all trees q. [WHY] j and k are bound in the
       formula of the induction, because rule_induction takes no parameters. *)
    val recursion_at_pairs =          (* all t. t a tree --> for all j, k that are total, k a tree, and all trees q: a result for (q, t) *)
      let
        val c = A.forall F.v1 (A.forall F.v2 (oimp (code_total (place 1)) (oimp (code_total (place 2)) (oimp (code_is_tree (place 2)) (A.forall F.v3
              (oimp (code_is_tree (place 3)) (R.exists F.v4 (code_program_gives (number "program_recursion" [place 1, place 2], F.pa_pair (place 3) (place 0), place 4)))))))))
        val hyps_ = [tot_j, tot_k, tree_ vk, tree_ vq]
        val r = p_recursion (vj, vk)
        fun goal t = has_result (r, pair_ vq t)
        val [_, _, tk, tq] = hyps_
        val th = rule_induction ("says_tree", [F.v0], c) (fn ([ht], h, ih) =>
              let
                fun base law t = with_result [hq] tot_j (true_tree [hq] [tq] (pair_ vq t)) (fn (h1, r1) =>
                      gives (h1, impEs (at_points law [hq, hj, hk, h1]) [tk, r1]))
                val th = by_tree goal (ht, h) (base has_base_pair_zero zero_, base has_base_pair_one one_, fn ((ha, ta, la), (hb, tb, lb)) =>
                  let
                    fun at (hs, ts, less_) = impE (at_points (impEs (at_points (ih ([hs], less_, ts)) [hj, hk]) [tot_j, tot_k, tk]) [hq]) tq
                    val input = pair_ vq (pair_ (element ha) (element hb))
                  in cut_members (at (ha, ta, la), fn (h1, r1) => cut_members (at (hb, tb, lb), fn (h2, r2) =>
                       let val hs = [hj, hk, hq, ha, hb, h1, h2]
                           val u = pair_ input (pair_ (element h1) (element h2))
                       in with_result hs tot_k (true_tree hs [tq, ta, tb, tree_result hs r1, tree_result hs r2] u) (fn (hy, r3) =>
                            gives (hy, impEs (at_points has_step [hj, hk, hq, ha, hb, h1, h2, hy]) [r1, r2, r3])) end)) end)
              in all_points [j, k] (impIs [total vj, total vk, tree vk] (all_points [q] (impI (tree vq) th))) end
            | _ => raise MKTDS "recursion_at_pairs")
      in all_points [t] (at_points th [ht]) end
    val recursion_is_total =
      let val r = p_recursion (vj, vk) val (h, tk) = (recursion_at_pairs, tree_ vk)
      in all_points [j, k] (impIs [total vj, total vk, tree vk] (total_by r (fn (hz, tz) =>
           let fun base law (hx, tx) = with_result [] tot_j tx (fn (h1, r1) => gives (h1, impEs (at_points law [hj, hk, h1]) [tk, r1]))
           in by_tree (fn z => has_result (r, z)) (hz, tz) (base has_base_zero (zero_point, true_tree [] [] zero_), base has_base_one (point [] one_, true_tree [] [] one_),
                fn ((ha, ta, _), (hb, tb, _)) => renamed_to (has_result (r, pair_ (element ha) (element hb)))
                     (impE (at_points (impEs (at_points (impE (at_points h [hb]) tb) [hj, hk]) [tot_j, tot_k, tk]) [ha]) ta)) end))) end

    (* ---- the programs ---- *)
    val programs_are_total_in_extensions =          (* all p in tree_programs. the point of p is total *)
      let
        val claim = total o tree_point
        fun part (h, SOME th) = (allInE PR.programs_are_trees h, th) | part _ = raise MKTDS "programs_are_total_in_extensions"
        fun is i hs th = move total (sym (point_of_tree_term hs (T.form i (List.map element hs)))) th
        fun two i law extra [h1, h2] =
              let val ((t1, p1), (t2, p2)) = (part h1, part h2)
              in is i [t1, t2] (impEs (at_points law (List.map tree_point_in [t1, t2])) ([p1, p2] @ extra t2)) end
          | two _ _ _ _ = raise MKTDS "programs_are_total_in_extensions"
        fun none _ = []
      in MKTDSArithmeticBounds.least_induction ("isProgramClosed", T.programs) claim
           [fn hs => let val h = #1 (hd hs) in is 0 [h] (impE (at_points constant_is_total [tree_point_in h]) (is_tree h)) end,
            fn _ => is 1 [] identity_is_total, fn _ => is 2 [] left_is_total, fn _ => is 3 [] right_is_total,
            two 4 pairing_is_total none, two 5 after_is_total none, two 6 recursion_is_total (fn t2 => [is_tree t2])] end

    (* ---- inside PA ---- *)
    (* "exactly one y_ is what the program with the number r gives for n_" *)
    fun gives_one r =
      let val (n, y, w) = (variable bound_name, variable F.y_, variable F.w_)
      in R.exists F.y_ (sy "code_and" [code_program_gives (r, n, y), A.forall F.w_ (oimp (code_program_gives (r, n, w)) (A.equal w y))]) end
    val hr = hd R.closed_variables
    val programs_are_total_in_arithmetic =          (* all p in tree_programs. PA proves: for all n_, if n_ is the number of a tree, exactly one y_ ... *)
      let
        val hprog = assume (mem vp T.programs)
        val tp = allInE PR.programs_are_trees hprog
        val r = element hr
        val e = point_of_quotation (r, tp)
        val pr = P.point r
        val hpr = point_theorem hr
        val th = for_all_numbers (oimp (code_is_tree (variable bound_name)) (gives_one r)) (fn hn => fn goal => case goal of
              Node (_, _, [p1, p2]) =>
                let
                  val tn = assume p1
                  val tot = move total (sym e) (allInE programs_are_total_in_extensions hprog)
                in impI p1 (with_result [hn] tot tn (fn (hy, r1) =>
                     let val hz = new_point () val r2 = assume (has_run (pr, element hn, element hz))
                         val one = allInI (name_of hz) points (impI (concl r2) (impEs (at_points runs_have_one_result [hpr, hn, hy, hz]) [r1, r2]))
                     in intro_ p2 [hy] (fn q => renamed_to q (andI2 r1 one)) end)) end
            | _ => raise MKTDS "programs_are_total_in_arithmetic")
      in allInI p T.programs (at_quotations (for_closed [hr] (impI (own (r, vp)) th)) [tp]) end
  end
end;
