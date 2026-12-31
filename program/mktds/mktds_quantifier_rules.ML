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
    (* the run of the part g, for the terms y, a, b, z1, z2 made of the trees ts *)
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
      in choose hi flag (run_for hi [ry, rb] [] (new_axiom y (result_of rb)), run_for hi [ry, r_pv, r_pw, r_c, r_d] [] (new_detachment y (pv, pw, c, d))) side end
    fun whole_run ts parts value = let val hi = step_tree ts parts in both hi (#2 (split hi ts (input hi))) value end
    val [hy, ha, hb, h1, h2, hg, hl, hm, hm1, hm2, hw] = List.map in_trees [vy, va, vb, vz1, vz2, vg, vl, vm, vm1, vm2, vw]
    val value_program = #program (value_run [hy, ha, hb, h1, h2] (vy, va, vb, vz1, vz2) (Leaf (assume (T.leaf (Var (V "m'"))))))
  end
end;
