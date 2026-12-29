(* program/mktds/mktds_tree_programs.ML: primitive recursive functions on trees, and the primitive recursive selector that a strong proof in
   Peano arithmetic gives. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md.

   A program is a tree. The programs are the constants, the identity, the two parts of a pair, the pair of two programs, one program after
   another, and recursion on the second part of the input. Each program gives one result for each tree. *)
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_substitution_values.ML";
structure MKTDSTreePrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure S = MKTDSSelectorProofs
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure V' = MKTDSMetalemmaVerifier
    structure U = MKTDSSubstitutionValues
    val [e, f, g, i, j, k, n, p, t, y', z1, z2] = List.map V ["e", "f", "g", "i", "j", "k", "n", "p", "t", "y'", "z1", "z2"]
    val [ve, vf, vg, vi, vj, vk, vn, vp, vt, vy', vz1, vz2] = List.map Var [e, f, g, i, j, k, n, p, t, y', z1, z2]
    val (trees, tree, numerals, sign_one, element, member_set) = (M.trees, M.tree, A.numerals, M.sign_one, A.element, A.member_set)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun inr t = mem t vr
    fun least closed = class x (all r (imp (sy closed [vr]) (mem vx vr)))
  in
    (* ---- the programs ---- *)
    val tags =      (* seven different trees *)
      let val two = pair zero zero in [zero, sign_one, two, pair zero sign_one, pair sign_one zero, pair sign_one sign_one, pair zero two] end
    val forms = [("program_constant", 1), ("program_identity", 0), ("program_left", 0), ("program_right", 0),
                 ("program_pair", 2), ("program_after", 2), ("program_recursion", 2)]
    fun form i es = sy (#1 (List.nth (forms, i))) es
    val () = List.app (fn (i, (s, n)) =>
      define_term (s, List.take (["a", "b"], n), pair (List.nth (tags, i - 1)) (case n of 0 => zero | 1 => va | _ => pair va vb))) (numbered forms)
    val program_symbols = List.map #1 forms
    val () = constructors := !constructors @ program_symbols
    val programs = sy "tree_programs" []
    val () = define_form ("isProgramClosed", ["r"], conjs
      ([all_in a trees (inr (form 0 [va])), inr (form 1 []), inr (form 2 []), inr (form 3 [])] @
       List.map (fn i => all_in a vr (all_in b vr (inr (form i [va, vb])))) [4, 5, 6]))
    val () = define_term ("tree_programs", [], least "isProgramClosed")

    (* ---- the results ----
       computes j x y: the program j has the result y for the input x. A leaf is ∅ or {∅}. A leaf has no parts, so "left" and "right" leave
       it as it is. Recursion looks at the second part t of the input (q, t): at a leaf t, and at an input that is a leaf itself, it gives the
       result of the first program; at t = (a, b) the second program gets the input and the results for (q, a) and (q, b). *)
    val computations = sy "tree_computations" []
    fun computes_in r j x y = mem (pair j (pair x y)) r
    val computes = computes_in computations
    fun leaf t = sy "isLeaf" [t]
    fun base_input x = sy "isBaseInput" [x]
    val () = List.app define_form
      [("isLeaf", ["t"], disj (eq vt zero) (eq vt sign_one)),
       ("isBaseInput", ["x"], disj (leaf vx) (ex p (ex t (conjs [set vp, leaf vt, eq vx (pair vp vt)]))))]
    fun rule xs hs (j, x, y) = all_sets xs (imps hs (computes_in vr j x y))
    val now = computes_in vr
    fun is_tree t = mem t trees
    val () = List.app define_form
      [("isRecursionStepClosed", ["r"], rule [j, k, p, a, b, z1, z2, y]
          [now (form 6 [vj, vk]) (pair vp va) vz1, now (form 6 [vj, vk]) (pair vp vb) vz2, now vk (pair (pair vp (pair va vb)) (pair vz1 vz2)) vy]
          (form 6 [vj, vk], pair vp (pair va vb), vy)),
       ("isPairProgramClosed", ["r"], rule [j, k, x, y, z] [now vj vx vy, now vk vx vz] (form 4 [vj, vk], vx, pair vy vz)),
       ("isCompositionClosed", ["r"], rule [j, k, x, z, y] [now vk vx vz, now vj vz vy] (form 5 [vj, vk], vx, vy)),
       ("isRecursionBaseClosed", ["r"], rule [j, k, x, y] [base_input vx, now vj vx vy] (form 6 [vj, vk], vx, vy)),
       ("isConstantClosed", ["r"], rule [a, x] [is_tree va, is_tree vx] (form 0 [va], vx, va)),
       ("isLeftOfLeafClosed", ["r"], rule [x] [leaf vx] (form 2 [], vx, vx)),
       ("isLeftOfPairClosed", ["r"], rule [a, b] [is_tree va, is_tree vb] (form 2 [], pair va vb, va)),
       ("isRightOfLeafClosed", ["r"], rule [x] [leaf vx] (form 3 [], vx, vx)),
       ("isRightOfPairClosed", ["r"], rule [a, b] [is_tree va, is_tree vb] (form 3 [], pair va vb, vb)),
       ("isComputationClosed", ["r"], conjs
          [sy "isConstantClosed" [vr], rule [x] [is_tree vx] (form 1 [], vx, vx), sy "isLeftOfLeafClosed" [vr], sy "isLeftOfPairClosed" [vr],
           sy "isRightOfLeafClosed" [vr], sy "isRightOfPairClosed" [vr],
           sy "isPairProgramClosed" [vr], sy "isCompositionClosed" [vr], sy "isRecursionBaseClosed" [vr], sy "isRecursionStepClosed" [vr]])]
    val () = define_term ("tree_computations", [], least "isComputationClosed")
    val computation_induction = V'.pair_induction ("isComputationClosed", computations)
    (* the rule i, used for theorems *)
    fun compute i (j, x, y) sets vs ths = V'.clause computations i (pair j (pair x y)) sets vs ths

    (* ---- different trees ---- *)
    fun leaf_cases h zero_case one_case = orE2 (open_def h) (zero_case (assume (eq (element' h) zero))) (one_case (assume (eq (element' h) sign_one)))
    and element' h = case concl h of Node (_, _, [t]) => t | _ => raise MKTDS "element'"
    fun not_empty sets (s, t) e =        (* |- Bot, from pair(s, t) = ∅ *)
      notE (impE (at_with (List.map (is_set sets) [s, t]) [s, t] MKTDSSideConditions.pair_is_not_empty) (is_set sets s)) e
    fun not_one sets (s, t) e = notE (at_with (List.map (is_set sets) [s, t]) [s, t] M.pair_is_not_one) e
    (* |- Bot, from |- s = t for two different trees of ∅ and {∅} *)
    fun tags_differ e = case concl e of
        Node (_, _, [Node ("pair", _, [a, b]), Node ("pair", _, [c, _])]) =>
          let val (e1, e2) = pair_parts [] e in tags_differ (if a = c then e2 else e1) end
      | Node (_, _, [Node ("pair", _, [a, b]), t]) => if t = zero then not_empty [] (a, b) e else not_one [] (a, b) e
      | Node (_, _, [s, t]) => if s = zero andalso t = sign_one then notE zero_is_not_one e else tags_differ (sym e)
      | _ => raise MKTDS "tags_differ"
    (* |- Bot, from |- isLeaf(x) and |- x = pair(s, t) *)
    fun leaf_is_no_pair sets h e =
      let val (s, t) = case concl e of Node (_, _, [_, Node (_, _, [s, t])]) => (s, t) | _ => raise MKTDS "leaf_is_no_pair"
      in leaf_cases h (fn e' => not_empty sets (s, t) (trans (sym e) e')) (fn e' => not_one sets (s, t) (trans (sym e) e')) end
    (* |- Bot, from |- isBaseInput(x) and |- x = pair(r, pair(s, t)) *)
    fun base_is_no_pair sets h e =
      let val th = open_def h        (* [WHY] once: each call gives new bound names *)
      in orE2 th (leaf_is_no_pair sets (assume (leaf (element' h))) e)
           (case concl th of
              Node (_, _, [_, q]) => obtain (assume q) (fn (_, h) => obtain h (fn (_, h) =>
                let
                  val [s_, l_, e_] = parts 3 h
                  fun as_set u = move set (sym (assume (eq (element' l_) u))) (is_set [] u)
                  val st = leaf_cases l_ (fn _ => as_set zero) (fn _ => as_set sign_one)
                  val (_, e2) = pair_parts (s_ :: st :: sets) (trans (sym e_) e)
                in leaf_is_no_pair sets l_ e2 end))
            | _ => raise MKTDS "base_is_no_pair") end
    fun program_parts sets e = pair_parts sets (impE (#2 (opened program_symbols (concl e))) e)

    (* ---- what a result is, for each kind of program ---- *)
    val [a', b', p'] = List.map V ["a'", "b'", "p'"]
    val [va', vb', vp'] = List.map Var [a', b', p']
    fun pair_result (x, y) = ex z1 (ex z2 (conjs [set vz1, set vz2, computes vj x vz1, computes vk x vz2, eq y (pair vz1 vz2)]))
    fun after_result (x, y) = ex z1 (conjs [set vz1, computes vk x vz1, computes vj vz1 y])
    fun step_result (x, y) = ex z1 (ex z2 (conjs [set vz1, set vz2, computes (form 6 [vj, vk]) (pair vp' va') vz1,
          computes (form 6 [vj, vk]) (pair vp' vb') vz2, computes vk (pair x (pair vz1 vz2)) y]))
    fun part_result which (x, y) = conj (imp (leaf x) (eq y x)) (all_sets [a', b'] (imp (eq x (pair va' vb')) (eq y (which (va', vb')))))
    fun recursion_result (x, y) = conj (imp (base_input x) (computes vj x y))
          (all_sets [p', a', b'] (imp (eq x (pair vp' (pair va' vb'))) (step_result (x, y))))
    val results = [([a'], [va'], fn (_, y) => eq y va'), ([], [], fn (x, y) => eq y x), ([], [], part_result #1), ([], [], part_result #2),
                   ([j, k], [vj, vk], pair_result), ([j, k], [vj, vk], after_result), ([j, k], [vj, vk], recursion_result)]
    fun shape i (u, x, y) = let val (vs, es, result) = List.nth (results, i) in all_sets vs (imp (eq u (form i es)) (result (x, y))) end
    fun shapes q = conjs (List.tabulate (7, fn i => shape i q))
    val [x0, y0] = List.map V ["x0", "y0"]
    fun at_ends q (u, v) = all_sets [x0, y0] (imp (eq v (pair (Var x0) (Var y0))) (q (u, Var x0, Var y0)))
    (* |- at_ends q (u, (x, y)), from |- q(u, x, y) *)
    fun to_ends q sets (u, x, y) th =
      let val e = eq (pair x y) (pair (Var x0) (Var y0))
          val (e1, e2) = pair_parts (assume (set (Var x0)) :: assume (set (Var y0)) :: sets) (assume e)
      in allSetIs [x0, y0] (impI e (move (fn w => q (u, Var x0, w)) e2 (move (fn w => q (u, w, y)) e1 th))) end
    fun from_ends sets (x, y) th = impE (at_with (List.map (is_set sets) [x, y]) [x, y] th) (refl (pair x y))
    fun by_induction q cases =       (* all sets u, x, y. computes u x y --> q(u, x, y) *)
      let
        val [u', v'] = List.map V ["u'", "v'"]
        val [u0, x', y'] = List.map V ["u0", "x'", "y1"]
        val h = assume (computes (Var u0) (Var x') (Var y'))
        val sets = List.map (assume o set o Var) [u0, x', y']
        val body = at_ends q (Var u', Var v')
        fun case_ (vs, sets, facts) (ends as (_, x, y)) prove = to_ends q (is_set sets x :: is_set sets y :: sets) ends (prove vs sets facts)
        val th = computation_induction (u', v', body) (List.map (fn (ends, prove) => fn d as (vs, _, _) => case_ d (ends vs) prove) cases) h
      in allSetIs [u0, x', y'] (impI (concl h) (from_ends sets (Var x', Var y') th)) end
    (* the program, input and result of each rule *)
    fun wrong _ = raise MKTDS "rule_ends"
    val rule_ends =
      [fn [a, x] => (form 0 [a], x, a) | _ => wrong (), fn [x] => (form 1 [], x, x) | _ => wrong (),
       fn [x] => (form 2 [], x, x) | _ => wrong (), fn [a, b] => (form 2 [], pair a b, a) | _ => wrong (),
       fn [x] => (form 3 [], x, x) | _ => wrong (), fn [a, b] => (form 3 [], pair a b, b) | _ => wrong (),
       fn [j, k, x, y, z] => (form 4 [j, k], x, pair y z) | _ => wrong (), fn [j, k, x, _, y] => (form 5 [j, k], x, y) | _ => wrong (),
       fn [j, k, x, y] => (form 6 [j, k], x, y) | _ => wrong (),
       fn [j, k, p, a, b, _, _, y] => (form 6 [j, k], pair p (pair a b), y) | _ => wrong ()]
    val result_shapes =
      let
        (* own: the proof for the shape of the same kind i, from the equations of the arguments *)
        fun all_shapes i (q as (u, _, _)) sets own =
          andIs (List.tabulate (7, fn j =>
            let
              val (vs, es, result) = List.nth (results, j)
              val e = eq u (form j es)
              val sets = List.map (assume o set) es @ sets
              fun parts_of () = program_parts sets (assume e)
              val (_, x, y) = q
            in allSetIs vs (impI e (if i = j then own sets (fn () => #2 (parts_of ())) else raa (result (x, y)) (tags_differ (#1 (parts_of ()))))) end))
        val [sa', sb', sp'] = List.map (assume o set) [va', vb', vp']
        fun kind i prove r = (r, fn vs => fn sets => fn facts => let val q = r vs in all_shapes i q sets (fn sets => fn eqs => prove (vs, q, sets, facts) eqs) end)
        fun fact facts i = #1 (List.nth (facts, i))
        fun some2 body (s1, s2) th = case body of
            Node (_, [v1], [q as Node (_, [v2], [_])]) => exI v1 q s1 (case put [] s1 v1 q of Node (_, _, [q']) => exI v2 q' s2 th | _ => raise MKTDS "some2")
          | _ => raise MKTDS "some2"
        fun on_leaf (_, (_, x, _), sets, facts) _ =
          andI2 (impI (leaf x) (refl x)) (allSetIs [a', b'] (let val e = eq x (pair va' vb')
            in impI e (raa (eq x (hd [va'])) (leaf_is_no_pair (sa' :: sb' :: sets) (fact facts 0) (assume e))) end))
        fun on_leaf_right (_, (_, x, _), sets, facts) _ =
          andI2 (impI (leaf x) (refl x)) (allSetIs [a', b'] (let val e = eq x (pair va' vb')
            in impI e (raa (eq x vb') (leaf_is_no_pair (sa' :: sb' :: sets) (fact facts 0) (assume e))) end))
        fun on_pair which (_, (_, x, y), sets, _) _ =
          andI2 (impI (leaf x) (raa (eq y x) (leaf_is_no_pair sets (assume (leaf x)) (refl x))))
            (allSetIs [a', b'] (let val e = eq x (pair va' vb') in impI e (which (pair_parts (sa' :: sb' :: sets) (assume e))) end))
        (* the arguments j, k of the rule are those of the shape *)
        fun same_arguments sets eqs (j0, k0) q th =
          let val (e1, e2) = pair_parts sets (eqs ()) in move (fn w => q (vj, w)) e2 (move (fn w => q (w, k0)) e1 th) end
        fun with_jk f = fn (j', k') => put [] k' k (put [] j' j f)
        fun on_pairing ([j0, k0, _, y1, y2], (_, x, y), sets, facts) eqs = same_arguments sets eqs (j0, k0) (with_jk (pair_result (x, y)))
              (some2 (with_jk (pair_result (x, y)) (j0, k0)) (y1, y2) (andIs [is_set sets y1, is_set sets y2, fact facts 0, fact facts 1, refl y]))
          | on_pairing _ _ = wrong ()
        fun on_after ([j0, k0, _, z0, _], (_, x, y), sets, facts) eqs = same_arguments sets eqs (j0, k0) (with_jk (after_result (x, y)))
              (case with_jk (after_result (x, y)) (j0, k0) of
                 Node (_, [v], [q]) => exI v q z0 (andIs [is_set sets z0, fact facts 0, fact facts 1]) | _ => wrong ())
          | on_after _ _ = wrong ()
        fun on_base ([j0, k0, _, _], (_, x, y), sets, facts) eqs =
              let
                val (sets', base) = (sa' :: sb' :: sp' :: sets, fact facts 0)
                val e = eq x (pair vp' (pair va' vb'))
                val no = base_is_no_pair sets' base (assume e)          (* a base input is no (p', (a', b')) *)
                fun whole jk = with_jk (recursion_result (x, y)) jk
                val step = (case whole (j0, k0) of Node (_, _, [_, Node (_, _, [Node (_, _, [Node (_, _, [Node (_, _, [_, g])])])])]) => g | _ => wrong ())
              in same_arguments sets eqs (j0, k0) whole (andI2 (impI (base_input x) (fact facts 1)) (allSetIs [p', a', b'] (impI e (raa step no)))) end
          | on_base _ _ = wrong ()
        fun on_step ([j0, k0, p0, a0, b0, y1, y2, _], (_, x, y), sets, facts) eqs =
              let
                val sets' = sa' :: sb' :: sp' :: sets
                val inner = pair a0 b0
                fun whole jk = with_jk (recursion_result (x, y)) jk
                val h = base_input x
                val no = base_is_no_pair sets (assume h) (refl x)
                val e = eq x (pair vp' (pair va' vb'))
                val (e1, e2) = pair_parts sets' (assume e)
                val (e2, e3) = pair_parts sets' e2
                val rec_ = form 6 [j0, k0]
                val body = put [] k0 k (put [] j0 j (step_result (x, y)))
                val h1 = move (fn w => computes rec_ (pair w va') y1) e1 (move (fn w => computes rec_ (pair p0 w) y1) e2 (fact facts 0))
                val h2 = move (fn w => computes rec_ (pair w vb') y2) e1 (move (fn w => computes rec_ (pair p0 w) y2) e3 (fact facts 1))
                val step = some2 body (y1, y2) (andIs [is_set sets y1, is_set sets y2, h1, h2, fact facts 2])
              in same_arguments sets eqs (j0, k0) whole
                   (andI2 (impI h (raa (computes j0 x y) no)) (allSetIs [p', a', b'] (impI e step))) end
          | on_step _ _ = wrong ()
        val proofs = [kind 0 (fn _ => fn eqs => eqs ()), kind 1 (fn (_, (_, x, _), _, _) => fn _ => refl x), kind 2 on_leaf, kind 2 (on_pair #1),
                      kind 3 on_leaf_right, kind 3 (on_pair #2), kind 4 on_pairing, kind 5 on_after, kind 6 on_base, kind 6 on_step]
      in by_induction shapes (List.map (fn (prove, r) => prove r) (ListPair.zip (proofs, rule_ends))) end

    (* ---- each program has at most one result ---- *)
    val programs_have_one_result =
      let
        fun one (u, x, y) = all_set y' (imp (computes u x vy') (eq vy' y))
        val sy' = assume (set vy')
        (* the shape i of |- computes u x y' for u = form i es *)
        fun inverted sets i es (u, x) =
          let val h = assume (computes u x vy')
              val th = List.nth (parts 7 (impE (at_with (List.map (is_set (sy' :: sets)) [u, x, vy']) [u, x, vy'] result_shapes) h), i)
          in impE (at_with (List.map (is_set sets) es) es th) (refl u) end
        (* what the induction says of the fact number i: |- w = y for a result w *)
        fun same sets facts i (x, y) sw th = case List.nth (facts, i) of
            (_, SOME ih) => impE (at_with [sw] [case concl sw of Node (_, _, [w]) => w | _ => wrong ()] (from_ends sets (x, y) ih)) th
          | _ => wrong ()
        fun kind i prove r = (r, fn vs => fn sets => fn facts =>
          let val (u, x, y) = r vs
              val es = case u of Node (_, _, es) => es | _ => wrong ()
          in allSetI y' (impI (computes u x vy') (prove (vs, sets, facts, x, y) (inverted sets i es (u, x)))) end)
        fun on_leaf (_, _, facts, _, _) th = impE (andE1 th) (#1 (hd facts))
        fun on_pair ([a0, b0], sets, _, x, _) th = impE (at_with (List.map (is_set sets) [a0, b0]) [a0, b0] (andE2 th)) (refl x)
          | on_pair _ _ = wrong ()
        fun on_pairing ([_, _, x, y1, y2], sets, facts, _, _) th = obtain th (fn (w1, h) => obtain h (fn (w2, h) =>
              let val [s1, s2, h1, h2, e] = parts 5 h
                  val (e1, e2) = (same sets facts 0 (x, y1) s1 h1, same sets facts 1 (x, y2) s2 h2)
              in move (fn w => eq vy' (pair y1 w)) e2 (move (fn w => eq vy' (pair w (Var w2))) e1 e) end))
          | on_pairing _ _ = wrong ()
        fun on_after ([_, _, x, z0, y], sets, facts, _, _) th = obtain th (fn (w1, h) =>
              let val [s1, h1, h2] = parts 3 h
                  val e1 = same sets facts 0 (x, z0) s1 h1
                  val j0 = case concl h2 of Node (_, _, [Node (_, _, [j0, _]), _]) => j0 | _ => wrong ()
              in same sets facts 1 (z0, y) sy' (move (fn w => computes j0 w vy') e1 h2) end)
          | on_after _ _ = wrong ()
        fun on_base (_, sets, facts, x, y) th = same sets facts 1 (x, y) sy' (impE (andE1 th) (#1 (hd facts)))
        fun on_step ([_, k0, p0, a0, b0, y1, y2, y], sets, facts, x, _) th =
              obtain (impE (at_with (List.map (is_set sets) [p0, a0, b0]) [p0, a0, b0] (andE2 th)) (refl x)) (fn (_, h) => obtain h (fn (w2, h) =>
                let val [s1, s2, h1, h2, h3] = parts 5 h
                    val e1 = same sets facts 0 (pair p0 a0, y1) s1 h1
                    val e2 = same sets facts 1 (pair p0 b0, y2) s2 h2
                    val h3 = move (fn w => computes k0 (pair x (pair w (Var w2))) vy') e1 h3
                    val h3 = move (fn w => computes k0 (pair x (pair y1 w)) vy') e2 h3
                in same sets facts 2 (pair x (pair y1 y2), y) sy' h3 end))
          | on_step _ _ = wrong ()
        val proofs = [kind 0 (fn _ => fn th => th), kind 1 (fn _ => fn th => th), kind 2 on_leaf, kind 2 on_pair, kind 3 on_leaf, kind 3 on_pair,
                      kind 4 on_pairing, kind 5 on_after, kind 6 on_base, kind 6 on_step]
        val th = by_induction one (List.map (fn (prove, r) => prove r) (ListPair.zip (proofs, rule_ends)))
        val (h, h') = (assume (computes vj vx vy), assume (computes vj vx vz))
        val sets = List.map (assume o set) [vj, vx, vy, vz]
      in allSetIs [j, x, y, z] (impIs [concl h, concl h'] (impE (allSetE (impE (at_with sets [vj, vx, vy] th) h) (List.last sets)) h')) end

    (* ---- each program has a result for each tree ---- *)
    fun has_result j x = ex_in y trees (computes j x vy)
    fun result hy th = case concl th of
        Node (_, _, [Node (_, _, [j, Node (_, _, [x, _])]), _]) => exInI y (computes j x vy) hy th | _ => wrong ()
    val zero_leaf = close_def_with [] (leaf zero) (orI1 (eq zero sign_one) (refl zero))
    val one_leaf = close_def_with [] (leaf sign_one) (orI2 (eq sign_one zero) (refl sign_one))
    val tree_cases =       (* all x in trees. isLeaf(x) or x = (a, b) for trees a and b *)
      let
        fun is_pair x = ex_in a trees (ex_in b trees (eq x (pair va vb)))
        fun claim x = disj (leaf x) (is_pair x)
      in E.induction ("isTreeClosed", trees, x, claim)
           [(0, fn _ => tree [] zero, fn _ => orI1 (is_pair zero) zero_leaf),
            (0, fn _ => tree [] sign_one, fn _ => orI1 (is_pair sign_one) one_leaf),
            (2, fn hs => tree hs (pair (element (hd hs)) (element (List.last hs))), fn ps =>
              let val (ha, hb) = (#1 (hd ps), #1 (List.last ps)) val (s, t) = (element ha, element hb) val u = pair s t
              in orI2 (leaf u) (exInI a (ex_in b trees (eq u (pair va vb))) ha (exInI b (eq u (pair s vb)) hb (refl u))) end)] end
    (* p(x) for |- x in trees, from p of a leaf and p of a pair *)
    fun by_tree_cases p hx on_leaf on_pair =
      let val x = element hx val th = allInE tree_cases hx
          val h = case concl th of Node (_, _, [_, h]) => h | _ => wrong ()
      in orE2 th (on_leaf (assume (leaf x))) (members (assume h, fn (ha, h) => members (h, fn (hb, e) => move p (sym e) (on_pair (ha, hb))))) end
    val programs_are_total =
      let
        val hx = assume (is_tree vx)
        val sx = member_set hx
        fun total j = all_in x trees (has_result j vx)
        fun half i which = allInI x trees (by_tree_cases (has_result (form i [])) hx
              (fn h => result hx (compute (2 * i - 2) (form i [], vx, vx) [sx] [vx] [h]))
              (fn (ha, hb) => let val (s, t) = (element ha, element hb)
                 in result (which (ha, hb)) (compute (2 * i - 1) (form i [], pair s t, element (which (ha, hb))) (List.map member_set [ha, hb]) [s, t] [ha, hb]) end))
        fun fact h = case h of (h, SOME p) => (h, p) | _ => wrong ()
        fun two f [h1, h2] = f (fact h1) (fact h2) | two _ _ = wrong ()
        fun on_constant facts = let val ha = #1 (hd facts) val s = element ha
          in allInI x trees (result ha (compute 0 (form 0 [s], vx, s) [member_set ha, sx] [s, vx] [ha, hx])) end
        val on_identity = allInI x trees (result hx (compute 1 (form 1 [], vx, vx) [sx] [vx] [hx]))
        val on_pairing = two (fn (h1, p1) => fn (h2, p2) => allInI x trees (members (allInE p1 hx, fn (hy, c1) => members (allInE p2 hx, fn (hz, c2) =>
          let val (j, k, r, s) = (element h1, element h2, element hy, element hz)
          in result (tree [hy, hz] (pair r s)) (compute 6 (form 4 [j, k], vx, pair r s) (List.map member_set [h1, h2, hx, hy, hz]) [j, k, vx, r, s] [c1, c2]) end))))
        val on_after = two (fn (h1, p1) => fn (h2, p2) => allInI x trees (members (allInE p2 hx, fn (hz, c2) => members (allInE p1 hz, fn (hy, c1) =>
          let val (j, k, s, r) = (element h1, element h2, element hz, element hy)
          in result hy (compute 7 (form 5 [j, k], vx, r) (List.map member_set [h1, h2, hx, hz, hy]) [j, k, vx, s, r] [c2, c1]) end))))
        val on_recursion = two (fn (h1, p1) => fn (h2, p2) =>
          let
            val (j, k) = (element h1, element h2)
            val u = form 6 [j, k]
            fun at_base hx base = members (allInE p1 hx, fn (hy, c) =>
              result hy (compute 8 (u, element hx, element hy) (List.map member_set [h1, h2, hx, hy]) [j, k, element hx, element hy] [base, c]))
            val hp = assume (is_tree vp)
            fun claim t = all_in p trees (has_result u (pair vp t))
            fun on_leaf (ht, l) =
              let val t' = element ht val input = pair vp t'
                  fun inside q = conjs [set vp', leaf vt, eq q (pair vp' vt)]
                  val some = exI p' (ex t (inside input)) vp (exI t (conjs [set vp, leaf vt, eq input (pair vp vt)]) t' (andIs [member_set hp, l, refl input]))
              in allInI p trees (at_base (tree [hp, ht] input) (close_def_with [p', t] (base_input input) (orI2 (leaf input) some))) end
            fun on_step ps =
              let
                val ((ha, pa), (hb, pb)) = (hd ps, List.last ps)
                val (s, t') = (element ha, element hb)
                val input = pair vp (pair s t')
              in allInI p trees (members (allInE pa hp, fn (hy1, c1) => members (allInE pb hp, fn (hy2, c2) =>
                   let val (y1, y2) = (element hy1, element hy2)
                   in members (allInE p2 (tree [hp, ha, hb, hy1, hy2] (pair input (pair y1 y2))), fn (hy, c3) =>
                        result hy (compute 9 (u, input, element hy) (List.map member_set [h1, h2, hp, ha, hb, hy1, hy2, hy])
                          [j, k, vp, s, t', y1, y2, element hy] [c1, c2, c3])) end))) end
            val steps = E.induction ("isTreeClosed", trees, t, claim)
              [(0, fn _ => tree [] zero, fn _ => on_leaf (tree [] zero, zero_leaf)), (0, fn _ => tree [] sign_one, fn _ => on_leaf (tree [] sign_one, one_leaf)),
               (2, fn hs => tree hs (pair (element (hd hs)) (element (List.last hs))), on_step)]
          in allInI x trees (by_tree_cases (has_result u) hx
               (fn l => at_base hx (close_def_with [p', t] (base_input vx) (orI1 (ex p' (ex t (conjs [set vp', leaf vt, eq vx (pair vp' vt)]))) l)))
               (fn (hp, ht) => allInE (allInE steps ht) hp)) end)
      in K.least_induction ("isProgramClosed", programs) total
           [on_constant, fn _ => on_identity, fn _ => half 2 #1, fn _ => half 3 #2, on_pairing, on_after, on_recursion] end

    (* ---- primitive recursive functions ----
       g is primitive recursive on i if one program has the result g(n) for each n in i. *)
    val () = define_form ("isPrimitiveRecursive", ["g", "i"], ex_in j programs (all_in n vi (computes vj vn (sy "value" [vg, vn]))))
    fun program i hs = let val u = form i (List.map element hs)      (* |- the program is one; hs: for its arguments *)
      in A.in_least (u, programs) (is_set (List.map member_set hs) u) (fn (cs, lift) =>
           List.foldl (fn (h, c) => allInE c (if i = 0 then h else lift h)) (List.nth (cs, i)) hs) end
    (* sets_: |- isSet t for the variables of u.
       For |- n in trees and a term u: |- j in programs and |- computes j n u, where j does not contain n. known: such pairs of theorems for
       parts of u; constant: |- a in trees for parts a that do not depend on n. *)
    fun program_for hn (known, constant, sets_) u =
      let
        val n = element hn
        val sn = member_set hn
        val own = sn :: sets_ @ List.map member_set constant
        fun output (_, th) = case concl th of Node (_, _, [Node (_, _, [_, Node (_, _, [_, y])]), _]) => y | _ => raise MKTDS "program_for"
        fun a_constant h = (program 0 [h], compute 0 (form 0 [element h], n, element h) [member_set h, sn] [element h, n] [h, hn])
        fun build u =
          case List.find (fn k => output k = u) known of
            SOME k => k
          | NONE =>
          if u = n then (program 1 [], compute 1 (form 1 [], n, n) [sn] [n] [hn])
          else if u = zero orelse u = sign_one then a_constant (tree [] u)
          else case List.find (fn h => element h = u) constant of
            SOME h => a_constant h
          | NONE => (case u of
              Node ("pair", _, [s, t]) =>
                let val ((h1, c1), (h2, c2)) = (build s, build t)
                    val (j, k) = (element h1, element h2)
                    val sets = List.map member_set [h1, h2] @ [sn, is_set own s, is_set own t]
                in (program 4 [h1, h2], compute 6 (form 4 [j, k], n, pair s t) sets [j, k, n, s, t] [c1, c2]) end
            | Node ("singleton", _, [Node ("singleton", _, [t])]) => moved (M.doubled t) (build (pair t t))
            | Node (_, [], _) => let val def = unfold (body_variables u) u in moved (sym def) (build (definiens def)) end
            | _ => raise MKTDS "program_for: no tree")
        and moved e (h, th) = let val j = element h in (h, move (fn w => computes j n w) e th) end
      in build u end

    (* For each code c there is one program that has for each numeral n the result c(n), c with n put for the open variable. *)
    fun instance e c n = sy "isInstance" [e, c, n]
    val numerals_are_trees =
      E.numeral_induction (n, is_tree) (tree [] A.pa_zero) (fn (h, p) => tree [p] (A.succ (element h)))
    val instances_are_primitive_recursive =
      let
        val hn = assume (mem vn numerals)
        val (tn, sn) = (allInE numerals_are_trees hn, member_set hn)
        val s0 = is_set [] zero
        fun body c j = all_in n numerals (all_set e (imp (instance ve c vn) (computes j vn ve)))
        fun claim c = ex_in j programs (body c vj)
        (* prove gets the four facts of substitution_parts about e and c, and gives |- the program and |- its result e *)
        fun pack sets c prove =
          let
            val h = assume (instance ve c vn)
            val st = is_set sets c
            val ps = parts 4 (impE (at_with [s0, sn, st] [zero, vn, ve, c] U.substitution_parts) (open_def h))
            val (hj, th) = prove ps
          in exInI j (body c vj) hj (allInI n numerals (allSetI e (impI (concl h) th))) end
        fun equal_to e_ (hj, th) = (hj, move (fn w => computes (element hj) vn w) (sym e_) th)
        fun absent hc no = pack [member_set hc] (element hc) (fn ps =>
          equal_to (impE (hd ps) no) (program_for tn ([], [allInE M.codes_are_trees hc], []) (element hc)))
        fun not_free facts sets c = #not_free (MKTDSSideConditions.prover (facts @ sets)) zero c
        (* |- the code of the kind i is in codes; facts: |- in names or in codes for its parts *)
        fun code i us = sy (List.nth (["code_var", "code_const", "code_app", "code_bind"], i)) us
        fun in_codes i facts = let val u = code i (List.map element facts)
          in A.in_least (u, V'.codes) (is_set (List.map member_set facts) u) (fn (cs, lift) =>
               List.foldl (fn (h, c) => allInE c (if concl h = mem (element h) V'.codes then lift h else h)) (List.nth (cs, i)) facts) end
        fun var_case facts =
          let val h = #1 (hd facts) val u = element h
          in K.by_cases zero u
               (fn e_ => move (claim o A.variable) e_ (pack [] (A.variable zero) (fn ps =>
                  equal_to (impE (List.nth (ps, 1)) (refl (A.variable zero))) (program_for tn ([], [], []) vn))))
               (fn no => absent (in_codes 0 [h]) (not_free [no] [member_set h, s0] (A.variable u))) end
        fun const_case facts =
          let val h = #1 (hd facts) in absent (in_codes 1 [h]) (not_free [] [member_set h, s0] (sy "code_const" [element h])) end
        fun with_sets case_ facts = E.given (List.map (member_set o #1) facts) (case_ facts)
        fun set_of_result h = hd (parts 3 (open_def h))
        (* the result of the program in p, |- all n e. ..., for |- isSubstitution(r, a, ∅, n) *)
        fun use p h = let val r = (case concl h of Node (_, _, [r, _, _, _]) => r | _ => wrong ())
          in impE (at_with [set_of_result h] [r] (allInE p hn)) (S.instance_from h) end
        val app_case = K.binary (fn (h1, p1) => fn (h2, p2) => members (p1, fn (hj1, f1) => members (p2, fn (hj2, f2) =>
          let
            val (s, t') = (element h1, element h2)
            val sets = [member_set h1, member_set h2]
            val c0 = code_app s t'
          in pack sets c0 (fn ps =>
               let
                 val made : thm option ref = ref NONE       (* the program does not depend on the parts of e *)
                 val th = obtain (impE (at_with sets [s, t'] (open_def (List.nth (ps, 2)))) (refl c0)) (fn (r1, h) => obtain h (fn (r2, h) =>
                   let val [e_, k1, k2] = parts 3 h
                       val own = [set_of_result k1, set_of_result k2]
                       val (hj, th) = equal_to e_ (program_for tn ([(hj1, use f1 k1), (hj2, use f2 k2)], [], own) (code_app (Var r1) (Var r2)))
                   in made := SOME hj; th end))
               in (valOf (!made), th) end) end)))
        val bind_case = K.binder (fn h => fn (ha, p1) =>
          let
            val (u, s) = (element h, element ha)
            val sets = [member_set h, member_set ha]
            val c0 = code_bind u s
          in K.by_cases zero u
               (fn e_ => absent (in_codes 3 [h, ha]) (move (fn w => sy "NotFreeIn" [zero, code_bind w s]) e_ (not_free [] (s0 :: sets) (code_bind zero s))))
               (fn no => members (p1, fn (hj1, f1) => pack sets c0 (fn ps =>
                 let
                   val made : thm option ref = ref NONE
                   val differ = notI (eq u zero) (notE no (sym (assume (eq u zero))))
                   val th = obtain (impEs (at_with sets [u, s] (open_def (List.nth (ps, 3)))) [refl c0, differ]) (fn (r1, h') =>
                     let val (e_, k1) = (andE1 h', andE2 h')
                         val own = [set_of_result k1]
                         val (hj, th) = equal_to e_ (program_for tn ([(hj1, use f1 k1)], [M.name_tree h], own) (code_bind u (Var r1)))
                     in made := SOME hj; th end)
                 in (valOf (!made), th) end))) end)
      in K.code_induction claim (List.map with_sets [var_case, const_case, app_case, bind_case]) end

    (* ---- Proposition 2(i) with a primitive recursive selector ----
       PA proves "all x. c" by u, and f(n) is c(n). [WHY] Only for a tree u and a code c: a constant program has a tree as its result. *)
    val strong_proof_gives_primitive_recursive_selector =
      let
        val (pa, chosen) = (A.pa, sy "instance_selector" [vf, vu, vc])
        val hs = [mem vc V'.codes, is_tree vu, proof vu (code_all vc) pa, all_in n numerals (instance (sy "value" [vf, vn]) vc vn)]
        val [hc, hu, proved_, are] = List.map assume hs
        val hn = assume (mem vn numerals)
        val h = instance ve vc vn
        val axioms_ = close_def_with [n, c, e] (sy "hasInstanceAxioms" [pa, numerals]) (allInI n numerals
          (allInE (open_def_with [n, c, e] A.arithmetic_has_instance_axioms) (allInE (open_def A.numerals_are_terms) hn)))
        val selects = impEs (at [vf, vu, vc, numerals, pa] A.strong_proof_gives_selector) [axioms_, proved_, member_set hc, are]
        val recursive = members (allInE instances_are_primitive_recursive hc, fn (hj, th) =>
          let
            val fn_ = sy "value" [vf, vn]
            val sf = hd (parts 3 (S.open_instance (allInE are hn)))
            val at_n = impE (allSetE (allInE th hn) sf) (allInE are hn)
            val tn = allInE numerals_are_trees hn
            val whole = by_mp (by_axiom (oimp (code_all vc) fn_)) vu
            val constant = [allInE M.codes_are_trees hc, hu]
            val (hj', th') = program_for tn ([(hj, at_n)], constant, [sf]) whole
            val s_is = A.instance_selector_value [member_set hn, sf, member_set hu, member_set hc] (vf, vu, vc) vn
            val th' = move (fn w => computes (element hj') vn w) (sym s_is) th'
          in close_def_with [j, n] (sy "isPrimitiveRecursive" [chosen, numerals])
               (exInI j (all_in n numerals (computes vj vn (sy "value" [chosen, vn]))) hj' (allInI n numerals th')) end)
      in S.prove [c, u, f] hs (andI2 selects recursive) end
  end
end;
