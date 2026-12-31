(* program/mktds/mktds_inner_runs.ML: runs of the primitive recursive programs on trees in a complete extension of PA, for all points: a run for each step of
   a program, and at most one result. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   hasRunIn(h, p, x, y): some point w is a run of the program p on x with the result y. *)
use "mktds/mktds_program_runs.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_reflection.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_assignments.ML";
structure MKTDSInnerRuns =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure PR = MKTDSProgramRuns
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionReflection MKTDSExtensionSets MKTDSExtensionAssignments
    val names_ as [w, p, x, y, z, j, k, a, b, q, z1, z2] = List.map V ["w'", "p'", "x'", "y'", "z'", "j'", "k'", "a'", "b'", "q'", "z1", "z2"]
    val [vw, vp, vx, vy, vz, vj, vk, va, vb, vq, vz1, vz2] = List.map Var names_
    val [hw, hp, hx, hy, hz, hj, hk, ha, hb, hq, hz1, hz2] = List.map (point_of o Var) names_
    val variable = A.variable
    val place = fn i => variable (List.nth (F.places, i))
    val run_name = List.last F.more_names                        (* the bound variable of code_program_gives: no argument has it *)
    val pair_ = R.point_pair
  in
    (* ---- "the program p gives y for x", as a formula of PA and in an extension ---- *)
    val () = define_said ("code_program_gives", "hasRunIn", ["p'", "x'", "y'"],
          R.exists run_name (code_truth (number "says_run" [variable run_name, vp, vx, vy])))
    fun code_program_gives (p, x, y) = sy "code_program_gives" [p, x, y]
    fun has_run (p, x, y) = sy "hasRunIn" [vh_, p, x, y]
    fun says_run (w, p, x, y) = judgement ("says_run", [w, p, x, y])
    fun program i us = symbol (#1 (List.nth (T.forms, i))) us
    val (p_constant, p_identity, p_left, p_right) = (fn a => program 0 [a], program 1 [], program 2 [], program 3 [])
    fun p_two i (j, k) = program i [j, k]
    val (p_pairing, p_after, p_recursion) = (p_two 4, p_two 5, p_two 6)
    (* |- some run, from |- w is a point and |- w is a run; and use of |- some run: use gets these two *)
    fun some_run hw th = case arguments_of th of
        [_, p, x, y] => let val goal = has_run (p, x, y) val v = fresh () in close_def_with [v] goal (exInI v (says_run (Var v, p, x, y)) hw th) end
      | _ => raise MKTDS "some_run"
    fun with_run h use = cut_members (open_def_with [fresh ()] h, use)

    (* ---- one lemma for each step ---- *)
    (* |- some run, by the rule for the step name, with the terms us for the variables of the rule: premises about trees are proved *)
    fun by_step name hs ths us =
      let
        fun go th = case concl th of
            Node ("Imp", _, [p, _]) => go (impE th (case (known ths p, p) of
                (SOME h, _) => h
              | (NONE, Node (_, _, [_, Node ("point_says_tree", _, [_, u])])) => true_tree hs ths u
              | _ => raise MKTDS ("by_step: no run for " ^ name)))
          | _ => th
        val th = go (at_points (rule name) (List.map (point hs) us))
      in some_run (point hs (hd (arguments_of th))) th end
    val tree_ = assume o tree
    val parts_are_trees =          (* a run, its program, its input and its result are trees *)
      let
        val us = [vw, vp, vx, vy]
        val h = assume (says_run (vw, vp, vx, vy))
        val hs = [hw, hp, hx, hy]
        val th = by_rules hs (conjs (List.map tree us)) h (fn {points = ps, premises, equations, ...} =>
          let fun is_tree_ u = let val e = equation_of equations u in move tree (sym e) (true_tree (hs @ ps) (List.map #2 premises) (definiens e)) end
          in andIs (List.map is_tree_ us) end)
      in all_points [w, p, x, y] (impI (concl h) th) end
    fun trees_of_parts hs r = parts 4 (impE (at_points parts_are_trees (List.map (point hs) (arguments_of r))) r)
    val run_trees = all_points [p, x, y] (let val h = assume (has_run (vp, vx, vy))
      in impI (concl h) (with_run h (fn (hv, r) => andE2 (impE (at_points parts_are_trees [hv, hp, hx, hy]) r))) end)
    fun trees_of_run hs h = case concl h of
        Node (_, _, _ :: us) => parts 3 (impE (at_points run_trees (List.map (point hs) us)) h) | _ => raise MKTDS "trees_of_run"
    fun with_runs hs ths use =          (* use gets the points, the runs, and for each run that it, its program, input and result are trees *)
      let fun go hs' runs [] = use (List.rev hs' @ hs) (List.rev runs) (List.concat (List.map (trees_of_parts (hs' @ hs)) (List.rev runs)))
            | go hs' runs (h :: more) = with_run h (fn (hv, r) => go (hv :: hs') (r :: runs) more)
      in go [] [] ths end
    fun run_of th = hd (arguments_of th)
    val has_constant = all_points [a, x] (let val ts = [tree_ va, tree_ vx] in impIs (List.map concl ts) (by_step "run_constant" [ha, hx] ts [va, vx]) end)
    val has_identity = all_points [x] (impI (tree vx) (by_step "run_identity" [hx] [tree_ vx] [vx]))
    val [has_left_zero, has_left_one, has_right_zero, has_right_one] =
      List.map (fn name => by_step name [] [] []) ["run_left_zero", "run_left_one", "run_right_zero", "run_right_one"]
    val [has_left, has_right] = List.map (fn name => all_points [a, b] (let val ts = [tree_ va, tree_ vb]
      in impIs (List.map concl ts) (by_step name [ha, hb] ts [va, vb]) end)) ["run_left_pair", "run_right_pair"]
    val has_pairing =
      let val hs = [hj, hk, hx, hy, hz] val given_ = List.map assume [has_run (vj, vx, vy), has_run (vk, vx, vz)]
      in all_points [j, k, x, y, z] (impIs (List.map concl given_) (with_runs hs given_ (fn hs => fn runs => fn ts =>
           by_step "run_pair" hs (runs @ ts) ([vj, vk, vx, vy, vz] @ List.map run_of runs)))) end
    val has_after =
      let val hs = [hj, hk, hx, hz, hy] val given_ = List.map assume [has_run (vk, vx, vz), has_run (vj, vz, vy)]
      in all_points [j, k, x, z, y] (impIs (List.map concl given_) (with_runs hs given_ (fn hs => fn runs => fn ts =>
           by_step "run_after" hs (runs @ ts) ([vj, vk, vx, vz, vy] @ List.map run_of runs)))) end
    fun base name own input =
      let val hs = List.map (point_of o Var) (own @ [j, k, y]) val given_ = [tree_ vk, assume (has_run (vj, input, vy))]
      in all_points (own @ [j, k, y]) (impIs (List.map concl given_) (with_runs hs (tl given_) (fn hs => fn runs => fn ts =>
           let val own_ = case (own, ts) of ([_], [_, _, t, _]) => [#1 (pair_trees hs t)] | _ => []
           in by_step name hs (hd given_ :: own_ @ runs @ ts) (List.map Var own @ [vj, vk, vy] @ List.map run_of runs) end))) end
    val (has_base_zero, has_base_one) = (base "run_base_zero" [] zero_, base "run_base_one" [] one_)
    val (has_base_pair_zero, has_base_pair_one) = (base "run_base_pair_zero" [q] (pair_ vq zero_), base "run_base_pair_one" [q] (pair_ vq one_))
    val recursion_trees =          (* the two programs of a recursion that is a tree *)
      let val h = tree_ (p_recursion (vj, vk)) val hs = [hj, hk]
          val (h1, h2) = pair_trees hs (#2 (pair_trees hs h))
      in all_points [j, k] (impI (concl h) (andI2 h1 h2)) end
    val has_step =
      let
        val hs = [hj, hk, hq, ha, hb, hz1, hz2, hy]
        val r = p_recursion (vj, vk)
        val input = pair_ vq (pair_ va vb)
        val given_ = List.map assume [has_run (r, pair_ vq va, vz1), has_run (r, pair_ vq vb, vz2), has_run (vk, pair_ input (pair_ vz1 vz2), vy)]
      in all_points [j, k, q, a, b, z1, z2, y] (impIs (List.map concl given_) (with_runs hs given_ (fn hs => fn runs => fn ts => case ts of
           [tw1, tr, t1, tz1, tw2, _, t2, tz2, tw3, tk, _, ty] =>
             let val tj = andE1 (impE (at_points recursion_trees [hj, hk]) tr)
                 val ((tq, ta), (_, tb)) = (pair_trees hs t1, pair_trees hs t2)
             in by_step "run_step" hs (runs @ [tw1, tw2, tw3, tj, tk, tq, ta, tb, tz1, tz2, ty]) ([vj, vk, vq, va, vb, vz1, vz2, vy] @ List.map run_of runs) end
         | _ => raise MKTDS "has_step"))) end

    (* ---- a computation gives a run in each extension ---- *)
    val computations_run_in_extensions =          (* all p, x in trees. all sets y. p gives y for x --> it does so in h *)
      let
        val [tp, tx] = List.map (fn v => assume (mem v M.trees)) [vp, vx]
        val sets = [A.member_set tp, A.member_set tx, assume (set vy)]
        val h = assume (T.computes vp vx vy)
        val th = impEs (impE (at_with sets [vp, vx, vy] PR.computations_have_runs) h) [tp, tx]
        val ty = andE1 th
        val th = members (andE2 th, fn (tw, r) =>
          let val us = [element tw, vp, vx, vy]
          in some_run (tree_point_in tw) (truth [tw, tp, tx, ty] ("says_run", us) [r]) end)
      in allInI p M.trees (allInI x M.trees (allSetI y (impI (concl h) th))) end

    (* ---- one result ----
       By induction along the rules for the first run. The rule of the second run is the same: the program and the input show it. *)
    val runs_have_one_result =
      let
        val c = A.forall (List.nth (F.places, 4)) (oimp (code_program_gives (place 1, place 2, place 4)) (A.equal (place 4) (place 3)))
        fun is_run_ (_, th) = case concl th of Node (_, _, [_, Node (f, _, _)]) => f = "point_says_run" | _ => false
        val th = rule_induction ("says_run", List.take (F.places, 4), c) (fn (hxs as [_, hp, hx, hy], h, ih) =>
              let
                val (p, x, y) = (element hp, element hx, element hy)
                val hz = new_point () val z = element hz
                val h' = assume (has_run (p, x, z))
                val goal = eq z y
                val th = by_rules hxs goal h (fn {points = ps, premises, equations, ...} =>
                  let
                    val hs = hz :: hxs @ ps
                    val (ep, ex, ey) = (equation_of equations p, equation_of equations x, equation_of equations y)
                    val own = move (fn w => has_run (definiens ep, w, z)) ex (move (fn w => has_run (w, x, z)) ep h')
                    (* e: |- z = the second result. The first runs give one equation v' = v after the other *)
                    fun same hs [] [] e = trans e (sym ey)
                      | same hs ((less_, r) :: rs) (r' :: rs') e =
                          (case (arguments_of r, arguments_of r') of
                             (us as [_, _, _, v], [w', _, _, v']) =>
                               let val e' = impE (at_points (ih (List.map (point hs) us, less_, r)) [point hs v']) (some_run (point hs w') r')
                                   fun for_v' f = case v' of Var n => move (fn w => f (fn u => put [] w n u)) e' | _ => raise MKTDS "runs_have_one_result"
                                   val rs' = List.map (fn th => for_v' (fn g => g (concl th)) th) rs'
                               in same hs rs rs' (for_v' (fn g => eq z (g (definiens e))) e) end
                           | _ => raise MKTDS "runs_have_one_result")
                      | same _ _ _ _ = raise MKTDS "runs_have_one_result: other runs"
                  in with_run own (fn (hw', r') => by_rules (hw' :: hs) goal r' (fn {points = ps', premises = premises', equations = equations', ...} =>
                       same (hw' :: hs @ ps') (List.filter is_run_ premises) (List.map #2 (List.filter is_run_ premises')) (equation_of equations' z))) end)
              in allInI (name_of hz) points (impI (concl h') th) end
            | _ => raise MKTDS "runs_have_one_result")
        val (h, h') = (assume (has_run (vp, vx, vy)), assume (has_run (vp, vx, vz)))
      in all_points [p, x, y, z] (impIs [concl h, concl h'] (with_run h (fn (hv, r) => impE (at_points (impE (at_points th [hv, hp, hx, hy]) r) [hz]) h'))) end
  end
end;
