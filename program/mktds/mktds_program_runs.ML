(* program/mktds/mktds_program_runs.ML: runs of the primitive recursive programs as trees, and the axioms that a program lists. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md.

   A run w shows each step of a program p that gives the result y for the input x. So a formula of PA can check a run step by step. The axioms that
   p lists are its results for all trees; a listing v shows how a conjunction k of such axioms is built. *)
use "mktds/mktds_tree_programs.ML";
use "mktds/mktds_tree_order.ML";
use "mktds/mktds_added_axioms.ML";
structure MKTDSProgramRuns =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure AA = MKTDSAddedAxioms
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure TP = MKTDSTreePrograms
    structure V' = MKTDSMetalemmaVerifier
    val [j, k, p, w, w1, w2, w3, z1, z2] = List.map V ["j", "k", "p", "w", "w1", "w2", "w3", "z1", "z2"]
    val [vj, vk, vp, vw] = List.map Var [j, k, p, w]
    val (trees, sign_one, member_set) = (M.trees, M.sign_one, A.member_set)
    fun tr u = mem u trees
    fun wrong _ = raise MKTDS "program_runs"
  in
    (* ---- the steps of a run ----
       One row for each step: its name, the name of the clause, its variables, which stand for trees, and a function of them that gives the runs
       that the step needs and its conclusion. A run is told as (w, (program, input, result)). [WHY] The tree of a step holds the complete runs
       that it needs, with program, input and result: so a judgement about a needed run is a part of the judgement about the run. *)
    type claim = expr * (expr * expr * expr)
    val (constant, identity, left, right) = (fn a => TP.form 0 [a], TP.form 1 [], TP.form 2 [], TP.form 3 [])
    fun two i (j, k) = TP.form i [j, k]
    val (pairing, after, recursion) = (two 4, two 5, two 6)
    fun body (w, (p, x, y)) = pair w (pair p (pair x y))
    fun held [] = zero | held [c] = body c | held (c :: cs) = pair (body c) (held cs)
    val steps =
      let
        fun leaf name clause xs f = (name, clause, xs, fn vs => ([], f vs))
        fun base name clause xs input = (name, clause, xs @ [j, k, y, w1], fn vs =>
              let val (own, rest) = (List.take (vs, length xs), List.drop (vs, length xs))
              in case rest of [j, k, y, w] => ([(w, (j, input own, y))], (recursion (j, k), input own, y)) | _ => wrong () end)
        fun one_of f vs = f (hd vs)
        fun of_two f vs = f (hd vs, List.nth (vs, 1))
        fun none f _ = f
      in
        [leaf "run_constant" "isConstantRunClosed" [a, x] (of_two (fn (a, x) => (constant a, x, a))),
         leaf "run_identity" "isIdentityRunClosed" [x] (one_of (fn x => (identity, x, x))),
         leaf "run_left_zero" "isLeftZeroRunClosed" [] (none (left, zero, zero)), leaf "run_left_one" "isLeftOneRunClosed" [] (none (left, sign_one, sign_one)),
         leaf "run_left_pair" "isLeftPairRunClosed" [a, b] (of_two (fn (a, b) => (left, pair a b, a))),
         leaf "run_right_zero" "isRightZeroRunClosed" [] (none (right, zero, zero)), leaf "run_right_one" "isRightOneRunClosed" [] (none (right, sign_one, sign_one)),
         leaf "run_right_pair" "isRightPairRunClosed" [a, b] (of_two (fn (a, b) => (right, pair a b, b))),
         ("run_pair", "isPairingRunClosed", [j, k, x, y, z, w1, w2],
            fn [j, k, x, y, z, v, w] => ([(v, (j, x, y)), (w, (k, x, z))], (pairing (j, k), x, pair y z)) | _ => wrong ()),
         ("run_after", "isAfterRunClosed", [j, k, x, z, y, w1, w2],
            fn [j, k, x, z, y, v, w] => ([(v, (k, x, z)), (w, (j, z, y))], (after (j, k), x, y)) | _ => wrong ()),
         base "run_base_zero" "isBaseZeroRunClosed" [] (none zero), base "run_base_one" "isBaseOneRunClosed" [] (none sign_one),
         base "run_base_pair_zero" "isBasePairZeroRunClosed" [p] (one_of (fn p => pair p zero)),
         base "run_base_pair_one" "isBasePairOneRunClosed" [p] (one_of (fn p => pair p sign_one)),
         ("run_step", "isStepRunClosed", [j, k, p, a, b, z1, z2, y, w1, w2, w3],
            fn [j, k, p, a, b, z1, z2, y, w1, w2, w3] =>
                 let val x = pair p (pair a b) val r = recursion (j, k)
                 in ([(w1, (r, pair p a, z1)), (w2, (r, pair p b, z2)), (w3, (k, pair x (pair z1 z2), y))], (r, x, y)) end | _ => wrong ())]
      end
    fun step_trees (needs, (p, x, y)) = body (held needs, (p, x, y))
    fun clause_in tell_in r (_, _, xs, f) =
      let val (needs, gives) = f (List.map Var xs)
      in all_sets xs (imps (List.map (tr o Var) xs @ List.map (fn c => tell_in r (body c)) needs) (tell_in r (step_trees (needs, gives)))) end
    val () = List.app (fn s as (_, clause, _, _) => define_form (clause, ["r"], clause_in (fn r => fn u => mem u r) vr s)) steps
    val () = define_form ("isRunClosed", ["r"], conjs (List.map (fn (_, clause, _, _) => sy clause [vr]) steps))
    val () = define_term ("tree_runs", [], least "isRunClosed")
    val runs = sy "tree_runs" []
    fun is_run c = mem (body c) runs
    val run_induction = V'.pair_induction ("isRunClosed", runs)
    (* |- a run, from the step i, |- that its variables vs are trees, and |- the runs that it needs *)
    fun run_by i vs ts hs =
      let val (_, _, _, f) = List.nth (steps, i) in V'.clause runs i (step_trees (f vs)) (List.map member_set ts) vs (ts @ hs) end
    fun step_number s = let fun at i ((s', _, _, _) :: ss) = if s = s' then i else at (i + 1) ss | at _ [] = raise MKTDS "step_number" in at 0 steps end

    (* ---- each run is reached by one step ---- *)
    fun run_form (u, v) (_, _, xs, f) =
      let val (needs, (p, x, y)) = f (List.map Var xs)
      in exs xs (conjs ([eq u (held needs), eq v (pair p (pair x y))] @ List.map (tr o Var) xs @ List.map is_run needs)) end
    val [u', v'] = List.map V ["u'", "v'"]                   (* the forms bind the other names *)
    val run_rules =          (* all sets u, v. (u, v) in tree_runs --> one of the forms *)
      let
        val (vu', vv') = (Var u', Var v')
        fun forms q = ors (List.map (run_form q) steps)
        fun intro (Node ("Ex", [x], [p])) (w :: ws) th = exI x p w (intro (put [] w x p) ws th) | intro _ _ th = th
        fun case_ (i, s as (_, _, xs, f)) (vs, _, facts : (thm * thm option) list) =
          let val (needs, (p, x, y)) = f vs
              val q = (held needs, pair p (pair x y))
          in by [intro (run_form q s) vs (andIs ([refl (#1 q), refl (#2 q)] @ List.map #1 facts))] (forms q) end
        val h = assume (mem (pair vu' vv') runs)
        val th = run_induction (u', v', forms (vu', vv')) (List.map case_ (numbered steps)) h
      in allSetIs [u', v'] (impI (concl h) th) end

    (* ---- a run of p on x with the result y exists exactly if p gives y for x ---- *)
    val runs_compute =       (* all sets w, p, x, y *)
      let
        val (vu', vv') = (Var u', Var v')
        (* the clause of tree_computations, its variables, and the facts that it takes *)
        val zero_leaf = TP.zero_leaf val one_leaf = TP.one_leaf
        fun of_leaf l = case concl l of Node (_, _, [t]) => t | _ => wrong ()
        fun base_of l = let val t = of_leaf l val goal = TP.base_input t val ys = body_variables goal
              in case definiens (unfold ys goal) of Node (_, _, [_, q]) => close_def_with ys goal (orI1 q l) | _ => wrong () end
        fun base_pair sp l = let val t = of_leaf l val u = pair (set_name sp) t val goal = TP.base_input u val ys = body_variables goal
              in case definiens (unfold ys goal) of
                   Node (_, _, [q, some as Node (_, [p'], [rest])]) => close_def_with ys goal (orI2 q (case put [] (set_name sp) p' rest of
                     some' as Node (_, [t'], [last]) => exI p' rest (set_name sp) (exI t' last t (andIs [sp, l, refl u])) | _ => wrong ()))
                 | _ => wrong () end
        val table =
          [fn (vs, _, hs) => (0, vs, hs), fn (vs, _, hs) => (1, vs, hs),
           fn _ => (2, [zero], [zero_leaf]), fn _ => (2, [sign_one], [one_leaf]), fn (vs, _, hs) => (3, vs, hs),
           fn _ => (4, [zero], [zero_leaf]), fn _ => (4, [sign_one], [one_leaf]), fn (vs, _, hs) => (5, vs, hs),
           fn (vs, _, hs) => (6, List.take (vs, 5), List.drop (hs, 7)), fn (vs, _, hs) => (7, List.take (vs, 5), List.drop (hs, 7)),
           fn ([j, k, y, _], _, hs) => (8, [j, k, zero, y], [base_of zero_leaf, List.last hs]) | _ => wrong (),
           fn ([j, k, y, _], _, hs) => (8, [j, k, sign_one, y], [base_of one_leaf, List.last hs]) | _ => wrong (),
           fn ([p, j, k, y, _], sets, hs) => (8, [j, k, pair p zero, y], [base_pair (is_set sets p) zero_leaf, List.last hs]) | _ => wrong (),
           fn ([p, j, k, y, _], sets, hs) => (8, [j, k, pair p sign_one, y], [base_pair (is_set sets p) one_leaf, List.last hs]) | _ => wrong (),
           fn (vs, _, hs) => (9, List.take (vs, 8), List.drop (hs, 11))]
        fun case_ (make, (_, _, _, f)) (vs, sets, facts : (thm * thm option) list) =
          let val (i, us, hs) = make (vs, sets, List.map (fn (_, SOME th) => th | (h, NONE) => h) facts)
          in TP.compute i (#2 (f vs)) sets us hs end
        val h = assume (mem (pair vu' vv') runs)
        val th = run_induction (u', v', mem vv' TP.computations) (List.map case_ (ListPair.zip (table, steps))) h
      in allSetIs [u', v'] (impI (concl h) th) end
    val computations_have_runs =       (* all sets p, x, y. p gives y for x --> p and x are trees --> y is a tree, and some tree is a run *)
      let
        fun some_run c = ex_in w trees (is_run (vw, c))
        fun result (c as (_, _, y)) = conj (tr y) (some_run c)
        fun q (c as (p, x, _)) = imps [tr p, tr x] (result c)
        (* use gets |- y is a tree and |- w is a tree and |- w is a run *)
        fun with_run th use = members (andE2 th, fn (hw, hr) => use (andE1 th, hw, hr))
        fun told i vs ts hs =
          let val (_, _, _, f) = List.nth (steps, i)
              val (needs, c as (_, _, y)) = f vs
              val goal = is_run (vw, c)
          in andI2 (M.tree ts y) (exInI w goal (M.tree ts (held needs)) (run_by i vs (List.map (M.tree ts) vs) hs)) end
        fun kind prove r = (r, fn vs => fn sets => fn facts =>
          let val c as (p, x, _) = r vs
              val [hp, hx] = List.map (assume o tr) [p, x]
              val ts = O.tree_parts sets hp @ O.tree_parts sets hx
          in impIs [tr p, tr x] (prove (vs, c, sets, ts) facts) end)
        fun ih (sets, ts) facts i (c as (p, x, y)) use = case List.nth (facts, i) of
            (_, SOME th) => with_run (impEs (TP.from_ends sets (x, y) th) [M.tree ts p, M.tree ts x]) use
          | _ => wrong ()
        fun on_leaf i (_, (p, x, y), _, _) facts = TP.leaf_cases (#1 (hd facts))
          (fn e => move (fn w => result (p, w, w)) (sym e) (told i [] [] [])) (fn e => move (fn w => result (p, w, w)) (sym e) (told (i + 1) [] [] []))
        fun plain i (vs, _, _, ts) _ = told i vs ts []
        fun on_pairing (vs as [j, k, x, y, z], _, sets, ts) facts = ih (sets, ts) facts 0 (j, x, y) (fn (hy, h1, r1) => ih (sets, ts) facts 1 (k, x, z) (fn (hz, h2, r2) =>
              told 8 (vs @ List.map A.element [h1, h2]) (h1 :: h2 :: hy :: hz :: ts) [r1, r2]))
          | on_pairing _ _ = wrong ()
        fun on_after (vs as [j, k, x, z, y], _, sets, ts) facts = ih (sets, ts) facts 0 (k, x, z) (fn (hz, h1, r1) => ih (sets, hz :: ts) facts 1 (j, z, y) (fn (hy, h2, r2) =>
              told 9 (vs @ List.map A.element [h1, h2]) (h1 :: h2 :: hy :: hz :: ts) [r1, r2]))
          | on_after _ _ = wrong ()
        fun on_base ([j, k, x, y], (u, _, _), sets, ts) facts = ih (sets, ts) facts 1 (j, x, y) (fn (hy, h1, r1) =>
              let
                val ts = hy :: h1 :: ts
                val w' = A.element h1
                (* the input x is the term t *)
                fun at e i ts more = move (fn w => result (u, w, y)) (sym e) (told i (more @ [j, k, y, w']) ts [move (fn w => is_run (w', (j, w, y))) e r1])
                val base = open_def (#1 (hd facts))
                val goal = result (u, x, y)
              in alternatives goal base
                   [fn l => TP.leaf_cases l (fn e => at e 10 ts []) (fn e => at e 11 ts []),
                    fn h => obtain h (fn (p, h) => obtain h (fn (_, h) =>
                      let val [sp, l, e] = parts 3 h
                          fun leaf_at i e' = let val e = move (fn w => eq x (pair (Var p) w)) e' e
                                             in at e i (O.tree_parts [sp] (move tr e (M.tree ts x)) @ ts) [Var p] end
                      in TP.leaf_cases l (leaf_at 12) (leaf_at 13) end))] end)
          | on_base _ _ = wrong ()
        and alternatives goal th cases = case concl th of
            Node ("Or", _, ps) => orE goal th (List.map (fn (p, f) => f (assume p)) (ListPair.zip (ps, cases))) | _ => wrong ()
        fun on_step (vs as [j, k, p, a, b, y1, y2, y], (r, x, _), sets, ts) facts =
              ih (sets, ts) facts 0 (r, pair p a, y1) (fn (hy1, h1, r1) => ih (sets, ts) facts 1 (r, pair p b, y2) (fn (hy2, h2, r2) =>
                let val ts = hy1 :: hy2 :: ts
                in ih (sets, ts) facts 2 (k, pair x (pair y1 y2), y) (fn (hy, h3, r3) =>
                     told 14 (vs @ List.map A.element [h1, h2, h3]) (h1 :: h2 :: h3 :: hy :: ts) [r1, r2, r3]) end))
          | on_step _ _ = wrong ()
        val proofs = [plain 0, plain 1, on_leaf 2, plain 4, on_leaf 5, plain 7, on_pairing, on_after, on_base, on_step]
      in TP.by_induction q (List.map (fn (prove, r) => kind prove r) (ListPair.zip (proofs, TP.rule_ends))) end

    (* ---- the axioms that a program lists ----
       axioms_listed_by(p) has the results of p for all trees. The programs are the primitive recursive functions on trees, so these classes are the
       empty class apart, all recursively enumerable classes of trees. A listing of a conjunction k of them is told as (v, (p, k)). *)
    fun gives p x y = TP.computes p x y
    val () = define_term ("axioms_listed_by", ["p"], class y (ex_in x trees (gives vp vx vy)))
    fun listed_axioms p = sy "axioms_listed_by" [p]
    val () = define_term ("theory_listed_by", ["p"], AA.with_axioms A.pa (listed_axioms vp))
    fun listed_theory p = sy "theory_listed_by" [p]
    fun listing (v, (p, k)) = pair v (pair p k)
    fun is_listing_in r c = mem (listing c) r
    val [v1, v2, k1, k2] = List.map V ["v1", "v2", "k1", "k2"]
    val [vv1, vv2, vk1, vk2] = List.map Var [v1, v2, k1, k2]
    val listing_steps =     (* the name, the name of the clause, the variables, the runs and the listings that the step needs, and what it gives *)
      [("listed_true", "isTrueListed", [p], fn [p] => ([], [], (zero, (p, AA.code_true))) | _ => wrong ()),
       ("listed_axiom", "isAxiomListed", [w, p, x, y], fn [w, p, x, y] => ([(w, (p, x, y))], [], (body (w, (p, x, y)), (p, y))) | _ => wrong ()),
       ("listed_two", "isConjunctionListed", [v1, v2, p, k1, k2], fn [v, w, p, a, b] =>
          ([], [(v, (p, a)), (w, (p, b))], (pair (listing (v, (p, a))) (listing (w, (p, b))), (p, AA.both a b))) | _ => wrong ())]
    val () = List.app (fn (_, clause, xs, f) => define_form (clause, ["r"],
      let val (needs, own, gives) = f (List.map Var xs)
      in all_sets xs (imps (List.map (tr o Var) xs @ List.map is_run needs @ List.map (is_listing_in vr) own) (is_listing_in vr gives)) end)) listing_steps
    val () = define_form ("isListingClosed", ["r"], conjs (List.map (fn (_, clause, _, _) => sy clause [vr]) listing_steps))
    val () = define_term ("axiom_listings", [], least "isListingClosed")
    val listings = sy "axiom_listings" []
    val is_listing = is_listing_in listings
    val listing_induction = V'.pair_induction ("isListingClosed", listings)
    fun listed_by i vs ts hs =
      let val (_, _, _, f) = List.nth (listing_steps, i) in V'.clause listings i (listing (#3 (f vs))) (List.map member_set ts) vs (ts @ hs) end
    fun listing_form (u, v) (_, _, xs, f) =
      let val (needs, own, (w, (p, k))) = f (List.map Var xs)
      in exs xs (conjs ([eq u w, eq v (pair p k)] @ List.map (tr o Var) xs @ List.map is_run needs @ List.map is_listing own)) end
    val listing_rules =          (* all sets u, v. (u, v) in axiom_listings --> one of the forms *)
      let
        val (vu', vv') = (Var u', Var v')
        fun forms q = ors (List.map (listing_form q) listing_steps)
        fun intro (Node ("Ex", [x], [p])) (w :: ws) th = exI x p w (intro (put [] w x p) ws th) | intro _ _ th = th
        fun case_ (s as (_, _, _, f)) (vs, _, facts : (thm * thm option) list) =
          let val (_, _, (w, (p, k))) = f vs
              val q = (w, pair p k)
          in by [intro (listing_form q s) vs (andIs ([refl (#1 q), refl (#2 q)] @ List.map #1 facts))] (forms q) end
        val h = assume (mem (pair vu' vv') listings)
        val th = listing_induction (u', v', forms (vu', vv')) (List.map case_ listing_steps) h
      in allSetIs [u', v'] (impI (concl h) th) end

    (* ---- a listing exists for each conjunction of the listed axioms, and for nothing else ---- *)
    val hprog = assume (mem vp TP.programs)
    val conjunctions = AA.conjunctions (listed_axioms vp)
    val vk' = Var (V "k")
    fun has_listing k = conj (tr k) (ex_in v trees (is_listing (vv, (vp, k))))
    val programs_are_trees = MKTDSArithmeticBounds.least_induction ("isProgramClosed", TP.programs) tr
      (List.tabulate (7, fn i => fn (hs : (thm * thm option) list) =>
         M.tree (List.map (fn (h, NONE) => h | (_, SOME th) => th) hs) (TP.form i (List.map (A.element o #1) hs))))
    val tp = allInE programs_are_trees hprog
    val conjunctions_have_listings =       (* all p in programs, k in conjunctions(axioms_listed_by p) *)
      let
        fun told i vs ts hs (w, (_, k)) =
          andI2 (M.tree ts k) (exInI v (is_listing (vv, (vp, k))) (M.tree ts w) (listed_by i vs (List.map (M.tree ts) vs) hs))
        fun step i vs ts hs = let val (_, _, _, f) = List.nth (listing_steps, i) in told i vs ts hs (#3 (f vs)) end
        val listed = assume (all_in y vz (mem vy (listed_axioms vp)))
        fun at_axiom m = let val h = allInE listed m in members (A.out_of h, fn (hx, hy) =>
          let val c = (vp, A.element hx, A.element h)
              val th = impEs (at_with (List.map member_set [tp, hx, h]) [vp, A.element hx, A.element h] computations_have_runs) [hy, tp, hx]
          in members (andE2 th, fn (hw, hr) => step 1 [A.element hw, #1 c, #2 c, #3 c] [hw, tp, hx, andE1 th] [hr]) end) end
        fun at_both (_, p1) (_, p2) = members (andE2 p1, fn (h1, l1) => members (andE2 p2, fn (h2, l2) =>
          let val (a, b) = (A.element (andE1 p1), A.element (andE1 p2))
          in step 2 [A.element h1, A.element h2, vp, a, b] [h1, h2, tp, andE1 p1, andE1 p2] [l1, l2] end))
        val th = AA.conjunction_induction has_listing (step 0 [vp] [tp] [], at_axiom, at_both)      (* for a class z with the listed axioms *)
        val th = allE (listed_axioms vp) (allI z (impI (concl listed) th))
      in allInI p TP.programs (impE th (allInI y (listed_axioms vp) (assume (mem vy (listed_axioms vp))))) end
    val listings_have_conjunctions =       (* all sets v, p, k. v is a listing of k --> k in conjunctions(axioms_listed_by p) *)
      let
        val (vu', vv') = (Var u', Var v')
        val [p0, k0] = List.map V ["p0", "k0"]
        val (vp0, vk0) = (Var p0, Var k0)
        fun inside p k = mem k (AA.conjunctions (listed_axioms p))
        fun says v = all_sets [p0, k0] (imp (eq v (pair vp0 vk0)) (inside vp0 vk0))
        (* from |- k is in it, for v = (p, k) *)
        fun to_pair sets (p, k) th =
          let val e = eq (pair p k) (pair vp0 vk0)
              val (e1, e2) = pair_parts (assume (set vp0) :: assume (set vk0) :: sets) (assume e)
          in allSetIs [p0, k0] (impI e (move (fn w => inside vp0 w) e2 (move (fn w => inside w k) e1 th))) end
        fun from_pair sets (p, k) th = impE (at_with (List.map (is_set sets) [p, k]) [p, k] th) (refl (pair p k))
        fun case_ (s as (_, _, _, f)) prove (vs, sets, facts) = let val (_, _, (_, (p, k))) = f vs in to_pair sets (p, k) (prove (vs, sets, facts)) end
        val cases =
          [fn ([p], _, _) => allE (listed_axioms p) AA.nothing_is_conjunction | _ => wrong (),
           fn ([w, p, x, y], sets, facts) =>
             let val c = pair p (pair x y)
                 val hs = List.map (#1 : thm * thm option -> thm) facts
                 val th = impE (at_with (List.map (is_set sets) [w, c]) [w, c] runs_compute) (List.last hs)
             in allInE (allE (listed_axioms p) AA.axiom_is_conjunction)
                  (A.into_class (y, listed_axioms p) (is_set sets y) (fn goal => case goal of
                     Node (_, [x'], [_, q]) => exInI x' q (List.nth (hs, 2)) th | _ => wrong ())) end | _ => wrong (),
           fn ([_, _, p, a, b], sets, facts) =>
             let fun one i k = case List.nth (facts, i) of (_, SOME th) => from_pair sets (p, k) th | _ => wrong ()
             in allInE (allInE (allE (listed_axioms p) AA.two_are_conjunction) (one 5 a)) (one 6 b) end | _ => wrong ()]
        val h = assume (is_listing (vv, (vp, vk')))
        val th = listing_induction (u', v', says vv') (List.map (fn (s, prove) => case_ s prove) (ListPair.zip (listing_steps, cases))) h
        val sets = List.map (assume o set) [vv, vp, vk']
      in allSetIs [v, p, V "k"] (impI (concl h) (from_pair sets (vp, vk') th)) end

    (* ---- proofs from the listed axioms ----
       A proof w of c from the axioms that p lists holds a listing v of a conjunction k of them and a proof u of k --> c in PA. *)
    fun held_proof (v, p, u, k) = pair (listing (v, (p, k))) (pair u k)
    fun listed_proof_from (w, p, c) (v, u, k) = conjs [eq w (held_proof (v, p, u, k)), tr v, tr k, is_listing (v, (p, k)), proof u (oimp k c) A.pa]
    val () = define_form ("isListedProof", ["w", "p", "c"], exs [v, u, V "k"] (listed_proof_from (vw, vp, vc) (vv, vu, vk')))
    fun listed_proof w p c = sy "isListedProof" [w, p, c]
    fun listed_proof_intro (v, p, u, k, c) facts =         (* from |- v and k are trees, |- v is a listing of k and |- u is a proof of k --> c *)
      let val goal = listed_proof (held_proof (v, p, u, k)) p c
          val ys = body_variables goal
          fun intro (Node ("Ex", [x], [p])) (w :: ws) th = exI x p w (intro (put [] w x p) ws th) | intro _ _ th = th
      in close_def_with ys goal (intro (definiens (unfold ys goal)) [v, u, k] (andIs (refl (held_proof (v, p, u, k)) :: facts))) end
    val proved_from_listed_axioms =        (* all sets c. theory_listed_by p proves c <-> for some conjunction k of the axioms that p lists, PA proves k --> c *)
      AA.deduction_theorem_for (A.pa, listed_axioms vp) (unfold [] (listed_theory vp)) A.arithmetic_is_theory
    val proofs_of_listed_theory =          (* all p in programs. all sets c. theory_listed_by p proves c <-> some w is a proof of c from the axioms that p lists *)
      let
        val sc = assume (set vc)
        val T = listed_theory vp
        val law = allSetE proved_from_listed_axioms sc
        val (_, q) = case concl law of Node (_, _, [p, q]) => (p, q) | _ => wrong ()
        val w = V "w"
        val some = ex w (listed_proof (Var w) vp vc)
        val h = assume some
        val out = impI q (members (assume q, fn (hk, th) => MKTDSProofCodes.with_proof th (fn (u, hu) =>
              let val th = allInE (allInE conjunctions_have_listings hprog) hk
              in members (andE2 th, fn (hv, hl) =>
                   exI w (listed_proof (Var w) vp vc) (held_proof (A.element hv, vp, Var u, A.element hk)) (listed_proof_intro (A.element hv, vp, Var u, A.element hk, vc) [hv, andE1 th, hl, hu])) end)))
        val back = impI some (obtain h (fn (_, th) => obtain (open_def th) (fn (v, th) => obtain th (fn (_, th) => obtain th (fn (k, th) =>
              let val [_, tv, tk, hl, hu] = parts 5 th
                  val hk = impE (at_with (List.map member_set [tv, tp, tk]) [Var v, vp, Var k] listings_have_conjunctions) hl
              in case q of Node (_, [x], [_, p]) => exInI x p hk (proves_intro hu) | _ => wrong () end)))))
      in allInI p TP.programs (allSetI c (iffI (impI (proves T vc) (impE out (impE (iffE1 law) (assume (proves T vc))))) (impI some (impE (iffE2 law) (impE back h))))) end
  end
end;
