(* program/mktds/mktds_quantifier_rules.ML: programs for the rules of PA about "for all": generalisation and instances. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_rule_programs.ML.dev.md.

   Generalisation is a recursion on the proof u of a: an axiom a becomes the axiom "for all y, a", and modus ponens becomes two steps of modus ponens
   after the axiom of distribution. For (y, u) the recursion gives (s, (w, a)): s has its results for the two parts of u, w is a proof of "for all y, a".
   [WHY] It gives a too, since the axiom of distribution needs the formulas of the proof. *)
use "mktds/mktds_rule_programs.ML";
use "mktds/mktds_proof_rules.ML";
structure MKTDSQuantifierRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSRulePrograms
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, pa, programs, tree_parts) = (A.element, A.member_set, M.trees, A.pa, T.programs, MKTDSJudgements.tree_parts)
    val [g, l, m, m1, m2, s, t, w, z1, z2] = List.map V ["g", "l", "m", "m1", "m2", "s", "t", "w", "z1", "z2"]
    val [vg, vl, vm, vm1, vm2, vs, vt, vw, vz1, vz2] = List.map Var [g, l, m, m1, m2, s, t, w, z1, z2]
    fun in_trees x = assume (is_tree x)
  in
    (* ---- instances ---- *)
    val instance_of =          (* y in names, a, b in trees: a proof of (for all y, a) --> b, if b is a with t for y *)
      let val (hy, ht, h) = (assume (mem vy A.names), assume (mem vt A.terms), assume (A.substitution vb va vy vt))
      in R.proof_rule_with [ht] [hy, in_trees va, in_trees vb] [concl h] [] (oimp (A.forall vy va) vb) (R.Axiom (A.instantiation_member hy ht h)) end

    (* ---- the shape of an axiom ----
       [WHY] No program tells ∅ from {∅}, so none sees at the first part of a proof whether it is an axiom or modus ponens. The second part tells it: an
       axiom is the code of an application or a binder, ((l, m), w) with a leaf m, and the first part of modus ponens is a proof, (l, (m1, m2)). *)
    fun opened_code q = let val e = unfold [] q in case definiens e of Node ("pair", _, _) => e | q' => trans e (opened_code q') end
    fun code_shape c = ex_in l trees (ex_in m trees (ex_in w trees (conj (T.leaf vm) (eq c (pair (pair vl vm) vw)))))
    val shapes_of_axioms =     (* all x in PA. x in trees --> some l, m, w in trees. m is a leaf, x = ((l, m), w) *)
      let
        val (h, ht) = (assume (mem vx pa), assume (is_tree vx))
        val goal = code_shape vx
        fun by_equation sets e =    (* |- x = q for a formula q *)
          let val e = trans e (opened_code (right_side e))
              val (tag, rest) = case right_side e of Node (_, _, [tag, rest]) => (tag, rest) | _ => raise MKTDS "shapes_of_axioms"
              val n = case tag of Node (_, _, [Node (_, _, [n])]) => n | _ => raise MKTDS "shapes_of_axioms: tag"
              val e = trans e (cong (fn w => pair w rest) (sym (M.doubled n)))
              val hn = M.tree [] n
              val h_rest = M.tree (tree_parts sets (move is_tree e ht)) rest
              fun inner m' w' = conj (T.leaf m') (eq vx (pair (pair n m') w'))
          in exInI l (ex_in m trees (ex_in w trees (conj (T.leaf vm) (eq vx (pair (pair vl vm) vw))))) hn
               (exInI m (ex_in w trees (inner vm vw)) hn (exInI w (inner n vw) h_rest (andI2 (if n = zero then T.zero_leaf else T.one_leaf) e))) end
        fun go sets th = case concl th of
            Node ("Or", _, ps) => orE goal th (List.map (go sets o assume) ps)
          | Node ("Ex", _, _) => obtain th (fn (_, th) => go sets th)
          | Node ("ExIn", _, _) => obtain th (fn (_, th) => go (member_set (andE1 th) :: sets) (andE2 th))
          | Node ("And", _, _) => go (MKTDSJudgementRules.fact_sets (andE1 th) @ sets) (andE2 th)
          | Node ("In", _, _) => go sets (A.out_of th)
          | Node ("Eq", _, _) => by_equation sets th
          | _ => raise MKTDS "shapes_of_axioms: form"
      in allInI x pa (impI (concl ht) (go [] (allInE MKTDSProofRules.arithmetic_rules h))) end

    (* ---- the step of the recursion ----
       The input is ((y, (a, b)), (z1, z2)), with the results z1 at a and z2 at b. The step gives ((z1, z2), g): g is (the axiom "for all y, b", b) if b is
       ((l, m), w) with a leaf m; else modus ponens for the results z2 = (((_, (pv, c --> d)), (_, (pw, c))), _) at the parts of b. *)
    val (left_, right_) = (T.program 2 [], T.program 3 [])
    (* the runs of the parts of the result: of a pair made of the trees ts, else only known to exist *)
    fun split hi ts (r : run) = case result_of r of
        Node ("pair", _, [s, t]) => let val two = (M.tree ts s, M.tree ts t) in (left hi r two, right hi r two) end
      | Node ("code_imp", _, _) => split hi ts (renamed_result (opened_code (result_of r)) r)
      | _ => (guessed hi r left_, guessed hi r right_)
    fun distributed y (c, d) = oimp (A.forall y (oimp c d)) (oimp (A.forall y c) (A.forall y d))
    fun new_axiom y b = pair (by_axiom (A.forall y b)) b
    fun new_detachment y (pv, pw, c, d) = pair (by_mp (by_mp (by_axiom (distributed y (c, d))) pv) pw) d
    fun step_tree ts (y, a, b, r1, r2) = M.tree ts (pair (pair y (pair a b)) (pair r1 r2))
    (* the run of the part g, for the terms y, a, b, z1, z2 made of the trees ts; side: what the flag m is *)
    fun value_run ts (parts as (y, a, b, _, r2)) side =
      let
        val hi = step_tree ts parts
        val split = split hi ts
        val (known, results) = split (input hi)
        val (ry, r_ab) = split known
        val rb = #2 (split r_ab)
        val flag = #2 (split (#1 (split rb)))
        val (rv, rw) = split (#1 (split (#2 (split results))))
        val ((r_pv, r_cd), (r_pw, r_c)) = (split (#2 (split rv)), split (#2 (split rw)))
        val r_d = #2 (split (#2 (split r_cd)))
        val (pv, pw, c, d) = (result_of r_pv, result_of r_pw, result_of r_c, result_of r_d)
      in choose hi flag (run_for hi [ry, rb] [] (new_axiom y (result_of rb)), run_for hi [ry, r_pv, r_pw, r_c, r_d] [] (new_detachment y (pv, pw, c, d)))
          (side (result_of flag)) end
    fun whole_run ts parts value = let val hi = step_tree ts parts in both hi (#2 (split hi ts (input hi))) value end
    val [hy, ha, hb, h1, h2, hg, hl, hm, hm1, hm2, hw] = List.map in_trees [vy, va, vb, vz1, vz2, vg, vl, vm, vm1, vm2, vw]
    val generic = [hy, ha, hb, h1, h2]
    val generic_run = value_run generic (vy, va, vb, vz1, vz2) (Leaf o assume o T.leaf)
    val step_run = whole_run generic (vy, va, vb, vz1, vz2) generic_run
    val () = define_term ("generalisation_step", [], program_of step_run)
    val step_program = sy "generalisation_step" []
    val step_def = unfold [] step_program
    val step_is_program = move is_program (sym step_def) (#program step_run)
    val recursion = T.program 6 [T.program 0 [M.tree [] zero], step_is_program]
    fun recurs y u r = computes (element recursion) (pair y u) r
    (* for the results h1 = (|- z1 in trees, |- the recursion gives it for (y, a)) and h2 at b: |- the recursion gives ((z1, z2), g) for (y, (a, b)),
       where the run
       value_ ts gives g from the parts *)
    fun recursion_step (hy, ha, hb) ((hz1, c1), (hz2, c2)) more value_ =
      let val ts = [hy, ha, hb, hz1, hz2] @ more
          val (y, a, b, r1, r2) = (element hy, element ha, element hb, element hz1, element hz2)
          val r = whole_run ts (y, a, b, r1, r2) (value_ ts (y, a, b, r1, r2))
          val c = move (fn w => computes w (step_tree_term (y, a, b, r1, r2)) (result_of r)) (sym step_def) (#computes r)
      in (#result r, recursion_at_pair (T.program 0 [M.tree [] zero], step_is_program) (hy, ha, hb) (hz1, c1) (hz2, c2) (#result r, c)) end
    and step_tree_term (y, a, b, r1, r2) = pair (pair y (pair a b)) (pair r1 r2)
    (* some result g, for all parts *)
    fun some_value ts parts use = with_total (#program generic_run) (step_tree ts parts) (fn (hg, c) =>
          use {program = #program generic_run, result = hg, computes = c})
    fun with_recursion hy ht use = with_total recursion (M.tree [hy, ht] (pair (element hy) (element ht))) use

    (* ---- generalisation ---- *)
    fun proof_shape u = ex_in l trees (ex_in m1 trees (ex_in m2 trees (eq u (pair vl (pair vm1 vm2)))))
    fun result_at u a (s, w) = conj (recurs vy u (pair s (pair w a))) (proof w (A.forall vy a) pa)
    fun gives_general u a = ex_in s trees (ex_in w trees (result_at u a (vs, vw)))
    val h_name = assume (mem vy A.names)
    val ty = M.name_tree h_name
    fun general_result u a (hs, hw) c p =
      let val (s', w') = (element hs, element hw)
      in exInI s (ex_in w trees (result_at u a (vs, vw))) hs (exInI w (result_at u a (s', vw)) hw (andI2 c p)) end
    fun shape_result (hl, hm1, hm2) =
      let val (l', m1', m2') = (element hl, element hm1, element hm2) val u = pair l' (pair m1' m2')
      in exInI l (ex_in m1 trees (ex_in m2 trees (eq u (pair vl (pair vm1 vm2))))) hl
           (exInI m1 (ex_in m2 trees (eq u (pair l' (pair vm1 vm2)))) hm1 (exInI m2 (eq u (pair l' (pair m1' vm2))) hm2 (refl u))) end
    fun three th = (andE1 th, andE1 (andE2 th), andE2 (andE2 th))
    val generalisation_result =          (* a tree u that proves a: a is a tree, and the recursion gives a proof of "for all y, a" *)
      let
        val h = assume (proof vu va pa)
        fun claim (u, a) = imp (is_tree u) (conjs [is_tree a, proof_shape u, gives_general u a])
        val h0 = M.tree [] zero
        fun on_axiom a m =
          let
            val u = by_axiom a
            val hu = assume (is_tree u)
            val own = tree_parts [member_set m] hu
            val ha = M.tree own a
            val th = members (impE (allInE shapes_of_axioms m) ha, fn (hl, h) => members (h, fn (hm, h) => members (h, fn (hw, h) =>
              let
                val (leaf, e) = (andE1 h, andE2 h)
                val a' = right_side e
                val ts = [hl, hm, hw]
                val ha' = M.tree ts a'
                val m' = move (fn w => mem w pa) e m
                val (a1, a2) = case a' of Node (_, _, [a1, a2]) => (a1, a2) | _ => raise MKTDS "on_axiom"
                val p = let val q = general_member h_name m' in impE (at_with [member_set q] [pa, element q] axiom_lemma) q end
                val th = with_recursion ty h0 (fn r1 => with_recursion ty ha' (fn r2 =>
                  let val (hr, c) = recursion_step (ty, h0, ha') (r1, r2) ts (fn ts => fn parts => value_run ts parts (fn _ => Leaf leaf))
                      val hs = M.tree [#1 r1, #1 r2] (pair (element (#1 r1)) (element (#1 r2)))
                  in general_result (pair zero a') a' (hs, M.tree (ty :: ts) (by_axiom (A.forall vy a'))) c p end))
                val th = andI2 (shape_result (h0, M.tree ts a1, M.tree ts a2)) th
              in move (fn w => conj (proof_shape w) (gives_general w a)) (sym (unfold [] u))
                   (move (fn w => conj (proof_shape (pair zero w)) (gives_general (pair zero w) w)) (sym e) th) end)))
          in impI (concl hu) (andI2 ha th) end
        fun on_mp sets (u1, v1, a, b) i1 i2 =
          let
            val whole = by_mp u1 v1
            val ht = assume (is_tree whole)
            val own = tree_parts sets ht
            val (hu, hv) = (M.tree own u1, M.tree own v1)
            val (h_ab, shape, g1) = three (impE i1 hu)
            val (ha, _, g2) = three (impE i2 hv)
            val hb = M.tree (tree_parts sets h_ab) b
            val e0 = unfold [] whole
            val one_tree = M.tree [] (one zero)
            val th = members (shape, fn (hl, h) => members (h, fn (hm1, h) => members (h, fn (hm2, e) =>
              members (g1, fn (hs1, h) => members (h, fn (hw1, h1) => members (g2, fn (hs2, h) => members (h, fn (hw2, h2) =>
              let
                val ts = [hl, hm1, hm2, hv, hs1, hw1, hs2, hw2, ha, hb]
                val u' = right_side e
                val hu' = M.tree ts u'
                val (r1, r2) = (pair (element hs1) (pair (element hw1) (oimp a b)), pair (element hs2) (pair (element hw2) a))
                val (r1, r2) = ((M.tree ts r1, move (fn w => recurs vy w r1) e (andE1 h1)), (M.tree ts r2, andE1 h2))
                val t_uv = M.tree ts (pair u' v1)
                val d = built_detachment (h1, h2, ha, hb, ts)
              in with_recursion ty one_tree (fn r0 => some_value (ty :: #1 r1 :: #1 r2 :: ts) (vy, u', v1, element (#1 r1), element (#1 r2)) (fn value_ =>
                let
                  val r3 = recursion_step (ty, hu', hv) (r1, r2) ts (fn _ => fn _ => value_)
                  val (hr, c) = recursion_step (ty, one_tree, t_uv) (r0, r3) (#result value_ :: ts)
                      (fn ts => fn parts => value_run ts parts (fn _ => Pair (hm1, hm2)))
                  val hs = M.tree [#1 r0, #1 r3] (pair (element (#1 r0)) (element (#1 r3)))
                  val w' = #1 (R.proof_facts d)
                  val th = general_result (pair (one zero) (pair u' v1)) b (hs, M.tree (ty :: ts) w') c d
                  val th = move (fn w => gives_general (pair (one zero) (pair w v1)) b) (sym e) th
                in move (fn w => conj (proof_shape w) (gives_general w b)) (sym e0) (andI2 (shape_result (one_tree, hu, hv)) th) end)) end)))))))
          in impI (concl ht) (andI2 hb th) end
        and built_detachment (h1, h2, ha, hb, ts) =          (* the proof of "for all y, b" *)
          let val (a, b) = (element ha, element hb)
              val dist = distribution_member h_name ts (a, b)
              val known = MKTDSProofCodes.Known
              val ax = impE (at_with [member_set dist] [pa, element dist] axiom_lemma) dist
          in R.built (ty :: ts) (App (App (known ax, known (andE2 h1)), known (andE2 h2))) [] (A.forall vy b) end
        val th = MKTDSJudgementRules.proof_induction claim on_axiom on_mp h
      in allInI y A.names (allIs [u, a] (impI (concl h) th)) end
    val generalised =
      R.exists_program [h_name, in_trees va, in_trees vu] [proof vu va pa] (tuple [vy, va, vu]) (R.gives_proof (A.forall vy va)) (fn (hi, rs) => fn done =>
        let val (ry, ru) = (hd rs, List.last rs)
            val (tu, h) = (#result ru, assume (proof vu va pa))
            val (_, _, g) = three (impE (impE (at [vu, va] (allInE generalisation_result h_name)) h) tu)
        in members (g, fn (hs, h) => members (h, fn (hw, h) =>
             let val rest = M.tree [hw, in_trees va] (pair (element hw) va)
                 val r = after hi (both hi ry ru) (recursion, M.tree [hs, rest] (pair (element hs) (element rest)), andE1 h)
                 val r = left hi (right hi r (hs, rest)) (hw, in_trees va)
             in done (r, andE2 h) end)) end)

    (* ---- rules that generalise on the way ----
       A made proof is a run and |- its result is a proof of a formula in PA. body gets the made proofs of the premises, and the functions
         made ps s q use: the proof of q by the derivation s from the made proofs ps, its Premise i;
         general hy p use: from a made proof of a, that of "for all y, a";
         apply rule xs facts ps use: the conclusion of a rule, opened before by with_rules, for its inputs xs, side conditions facts and proofs ps;
       and the function done for the last one. *)
    type made = run * thm
    fun formula_of (p : made) = #2 (R.proof_facts (#2 p))
    fun with_rules [] use = use []
      | with_rules (th :: ths) use = members (th, fn r => with_rules ths (fn rs => use (r :: rs)))
    fun composed silent hs side premises c body = members (generalised, fn general_rule =>
      let
        val hus = R.proof_inputs premises
        val facts = R.proof_facts_of premises
        val all_hs = hs @ silent @ hus
        val ts = List.map R.as_tree all_hs
      in R.exists_program all_hs (side @ facts) (R.input_of (hs @ hus)) (R.gives_proof c) (fn (hi, rs) => fn done =>
           let
             fun made ps s q use = R.with_theorems s (fn (constants, d) => if not (null constants) then raise MKTDS "composed: Theorem" else
               let val th = R.built (List.map (#result o #1) ps @ ts) d (List.map #2 ps) q
               in use (run_for hi (List.map #1 ps @ rs) [] (#1 (R.proof_facts th)), th) end)
             fun general hy (p as (r, th) : made) use =
               let val a = formula_of p
               in R.use_rule hi general_rule [run_for hi rs [] (element hy), run_for hi rs [] a, r] [hy, M.tree ts a, #result r] [th] use end
             fun apply rule xs facts ps use =
               let fun input_ x = case List.find (fn h => element h = x) hs of SOME h => h | NONE => M.tree ts x
                   val proofs = List.map (fn (r, _) => #result r) ps
               in R.use_rule hi rule (List.map (run_for hi rs []) xs @ List.map #1 ps) (List.map input_ xs @ proofs) (facts @ List.map #2 ps) use end
           in body {made = made, general = general, apply = apply} (ListPair.zip (List.drop (rs, length hs), List.map assume facts)) done end) end)

    (* ---- conjunction and equivalence in derivations ---- *)
    datatype step = datatype R.step
    fun and_intro (p, q) s t = let val no = oimp p (oneg q) in Lam (no, App (App (Assumed no, s), t)) end
    fun and_first (p, q) s = App (Classical p, Lam (oneg p, App (s, Lam (p, Lam (q, App (Assumed (oneg p), Assumed p))))))
    fun and_second (p, q) s = App (Classical q, Lam (oneg q, App (s, Lam (p, Assumed (oneg q)))))
    fun iff_intro (p, q) s t = and_intro (oimp p q, oimp q p) s t           (* s: p --> q, t: q --> p *)
    fun iff_forth (p, q) s = and_first (oimp p q, oimp q p) s
    fun iff_back (p, q) s = and_second (oimp p q, oimp q p) s
    fun iff_ (p, q) = MKTDSExtensionArithmetic.code_iff p q

    (* ---- "for all" and "for some" on both sides of an equivalence ---- *)
    fun distribution hy ts (a, b) = Axiom (distribution_member hy ts (a, b))
    val vg' = Var (V "g")
    val equivalent = iff_ (va, vb)
    val rule_inputs = [h_name, in_trees va, in_trees vb, in_trees vg']
    (* from u: g --> for all y, (a <-> b) a proof of g --> (p <-> q). Each direction (c, d, s, turned): s derives c --> d from the assumption a <-> b,
       and turned
       makes p --> q, or q --> p, of a derivation of (for all y, c) --> for all y, d under the assumption g. [WHY] The two directions are proofs of
       their own, since the time for a derivation grows with the square of its length *)
    fun under_quantifier (p, q) forth back =
      let
        val ts = ty :: tl rule_inputs
        fun moved (c, d) = App (distribution h_name ts (c, d),
              App (App (distribution h_name ts (equivalent, oimp c d), Premise 2), App (Premise 1, Assumed vg')))
        val result = oimp vg' (iff_ (p, q))
      in composed [] rule_inputs [] [oimp vg' (A.forall vy equivalent)] result (fn {made, general, ...} => fn us => fn done =>
           let fun direction (c, d, s, turned) c' use = made [] (Lam (equivalent, s)) (oimp equivalent (oimp c d)) (fn p => general h_name p (fn p =>
                     made (us @ [p]) (Lam (vg', turned (moved (c, d)))) (oimp vg' c') use))
           in direction forth (oimp p q) (fn p1 => direction back (oimp q p) (fn p2 =>
                made [p1, p2] (Lam (vg', iff_intro (p, q) (App (Premise 1, Assumed vg')) (App (Premise 2, Assumed vg')))) result done)) end) end
    val (forth, back) = (iff_forth (va, vb) (Assumed equivalent), iff_back (va, vb) (Assumed equivalent))
    val under_all =            (* (y, (a, (b, (g, u)))), u: g --> for all y, (a <-> b): a proof of g --> ((for all y, a) <-> for all y, b) *)
      under_quantifier (A.forall vy va, A.forall vy vb) (va, vb, forth, fn s => s) (vb, va, back, fn s => s)
    val under_some =           (* the same with "for some" *)
      let
        val some = MKTDSExtensionTruth.exists
        fun turned (c, d) s = Lam (oneg d, Lam (c, App (Assumed (oneg d), App (s, Assumed c))))       (* not d --> not c, from c --> d *)
        fun none c = A.forall vy (oneg c)
        fun outer (c, d) s = Lam (some vy c, Lam (none d, App (Assumed (some vy c), App (s, Assumed (none d)))))
      in under_quantifier (some vy va, some vy vb) (oneg vb, oneg va, turned (va, vb) forth, outer (va, vb))
           (oneg va, oneg vb, turned (vb, va) back, outer (vb, va)) end

    (* ---- a term for a variable, before the generalisation ---- *)
    val passed_to =   (* (y, (e, (g, (a, (g', (a', (u, v))))))), where g', a' are g, a with a term t for e: from u: g --> a, v: g --> for all y, g',
                         a proof of g --> for all y, a' *)
      let
        val [e_, g', a'] = List.map (Var o V) ["e", "g'", "a'"]
        val (he, ht) = (assume (mem e_ A.names), assume (mem vt A.terms))
        val hs = [h_name, he, in_trees vg', in_trees va, in_trees g', in_trees a']
        val ts = List.map R.as_tree hs
        val (s1, s2) = (assume (A.substitution g' vg' e_ vt), assume (A.substitution a' va e_ vt))
        val sets = List.map member_set (ht :: ts)
        val put_ = A.substituted_with ([], [s1, s2]) sets (oimp g' a') (oimp vg' va) e_ vt
        val at_term = Axiom (A.instantiation_member he ht put_)
        val (inner, result) = (oimp g' a', oimp vg' (A.forall vy a'))
      in composed [ht] hs [concl s1, concl s2] [oimp vg' va, oimp vg' (A.forall vy g')] result (fn {made, general, ...} => fn us => fn done =>
           general he (hd us) (fn p1 => made [p1] (App (at_term, Premise 1)) inner (fn p2 => general h_name p2 (fn p3 =>
             made (us @ [p3]) (Lam (vg', App (App (distribution h_name ts (g', a'), Premise 3), App (Premise 2, Assumed vg')))) result done)))) end
  end
end;
