(* program/mktds/mktds_set_theory.ML: ZF with the numbers of Peano arithmetic, PA, as a coded theory: PA with the class set_axioms. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_set_theory.ML.dev.md.

   Two signs are new: membership, and a quantifier for sets. The quantifier of PA is for numbers. A free variable of a theorem stands for a number. *)
use "mktds/mktds_added_axioms.ML";
use "mktds/mktds_arithmetic_numbers.ML";
structure MKTDSSetTheory =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure AA = MKTDSAddedAxioms
    val [e, s, t] = List.map V ["e", "s", "t"]
    val [ve, vs, vt] = List.map Var [e, s, t]
    val (names, terms, forall, equal, variable) = (A.names, A.terms, A.forall, A.equal, A.variable)
    fun sub_ e c y t = sy "isSubstitution" [e, c, y, t]
    fun absent y a = sy "NotFreeIn" [y, a]
    (* names that no formula has to avoid: a formula in a scheme can have its bound variables renamed *)
    val [n0, n1, n2, n3] = [zero, sy "bit0" [zero], sy "bit1" [zero], sy "bit0" [sy "bit0" [zero]]]
    val [x0, x1, x2, x3] = List.map variable [n0, n1, n2, n3]
  in
    (* the name that is_number binds, and the names that the formula in a separation axiom and in a collection axiom must not have free *)
    val (bound_name, separated, collected) = (n0, n1, n3)
    (* ---- the language ---- *)
    val () = List.app define_term
      [("membership_sign", [], A.sign "In" 2), ("set_universal_sign", [], A.sign "AllSet" 1),
       ("code_in", ["a", "b"], code_app (code_app (sy "membership_sign" []) va) vb),
       ("code_all_sets", ["y", "a"], code_bind vy (code_app (sy "set_universal_sign" []) va))]
    val () = constructors := !constructors @ ["membership_sign", "set_universal_sign", "code_in", "code_all_sets"]
    fun member_ a b = sy "code_in" [a, b]
    fun for_all_sets y a = sy "code_all_sets" [y, a]
    fun for_some_set y a = oneg (for_all_sets y (oneg a))
    fun for_some_number y a = oneg (forall y (oneg a))
    fun both_ a b = oneg (oimp a (oneg b))
    fun either a b = oimp (oneg a) b
    fun iff_ a b = both_ (oimp a b) (oimp b a)
    fun same_sets a b = for_all_sets n0 (iff_ (member_ x0 a) (member_ x0 b))         (* a and b without the variable n0 *)
    fun is_number a = for_some_number n0 (equal x0 a)
    (* ---- the axioms of ZF ----
       set_axiom is one sentence for all axioms that are no schemes. The numbers are a set, 0 is the empty set, and S(x) is x with x as one more member: so
       there is an infinite set. *)
    val axiom_list =
      [("extensionality", for_all_sets n1 (for_all_sets n2 (oimp (same_sets x1 x2) (equal x1 x2)))),
       ("foundation", for_all_sets n1 (oimp (for_some_set n0 (member_ x0 x1))
          (for_some_set n2 (both_ (member_ x2 x1) (for_all_sets n0 (oimp (member_ x0 x2) (oneg (member_ x0 x1)))))))),
       ("pairing", for_all_sets n1 (for_all_sets n2 (for_some_set n3 (both_ (member_ x1 x3) (member_ x2 x3))))),
       ("union", for_all_sets n1 (for_some_set n2 (for_all_sets n3 (oimp (member_ x3 x1) (for_all_sets n0 (oimp (member_ x0 x3) (member_ x0 x2))))))),
       ("powers", for_all_sets n1 (for_some_set n2 (for_all_sets n3 (oimp (for_all_sets n0 (oimp (member_ x0 x3) (member_ x0 x1))) (member_ x3 x2))))),
       ("numbers", for_some_set n1 (for_all_sets n2 (iff_ (member_ x2 x1) (is_number x2)))),
       ("zero", for_all_sets n0 (oneg (member_ x0 A.pa_zero))),
       ("next", forall n1 (for_all_sets n0 (iff_ (member_ x0 (A.succ x1)) (either (member_ x0 x1) (equal x0 x1)))))]
    val () = List.app (fn (s, u) => define_term ("axiom_of_" ^ s, [], u)) axiom_list
    val single_axioms = List.map (fn (s, _) => sy ("axiom_of_" ^ s) []) axiom_list
    val () = define_term ("set_axiom", [], List.foldl (fn (u, w) => both_ u w) (hd single_axioms) (tl single_axioms))
    val () = constructors := !constructors @ List.map (fn (s, _) => "axiom_of_" ^ s) axiom_list @ ["set_axiom"]
    val set_axiom = sy "set_axiom" []

    (* ---- the schemes, and the class of axioms ----
       set_axioms holds for all sets as values of its free variables, and is closed under both quantifiers. [WHY] The instantiation axioms of PA are not in it:
       (for all numbers y, c) --> c[t] is wrong for a set t that is no number. guarded_instances has them for a variable u that is a number. An instance for
       sets has the premise t = t, which is provable: so the axiom shows the term t, as shown_context does in replacement_axioms. *)
    fun guarded u y c e = oimp (is_number (variable u)) (oimp (forall y c) e)
    fun set_instance t y c e = oimp (equal t t) (oimp (for_all_sets y c) e)
    fun set_distribution y a b = oimp (for_all_sets y (oimp a b)) (oimp (for_all_sets y a) (for_all_sets y b))
    fun set_vacuous y a = oimp a (for_all_sets y a)
    fun separation c = for_all_sets n2 (for_some_set n1 (for_all_sets n0 (iff_ (member_ x0 x1) (both_ (member_ x0 x2) c))))
    fun collection c = for_all_sets n2 (oimp (for_all_sets n0 (oimp (member_ x0 x2) (for_some_set n1 c)))
          (for_some_set n3 (for_all_sets n0 (oimp (member_ x0 x2) (for_some_set n1 (both_ (member_ x1 x3) c))))))
    val new_schemes =
      [("guarded_instances", class x (exs [y, c, u, e] (conjs [mem vy names, mem vu names, neg (eq vu n0), sub_ ve vc vy (variable vu), eq vx (guarded vu vy vc ve)]))),
       ("set_instances", class x (exs [y, c, t, e] (conjs [mem vy names, mem vt terms, sub_ ve vc vy vt, eq vx (set_instance vt vy vc ve)]))),
       ("set_distributions", class x (exs [y, a, b] (conjs [mem vy names, set va, set vb, eq vx (set_distribution vy va vb)]))),
       ("set_vacuous_axioms", class x (exs [y, a] (conjs [mem vy names, set va, absent vy va, eq vx (set_vacuous vy va)]))),
       ("separation_axioms", class x (ex c (conjs [set vc, absent n1 vc, eq vx (separation vc)]))),
       ("collection_axioms", class x (ex c (conjs [set vc, absent n3 vc, eq vx (collection vc)])))]
    val () = List.app (fn (s, body) => define_term (s, [], body)) new_schemes
    val scheme_names = ["propositional_axioms", "distribution_axioms", "vacuous_axioms", "replacement_axioms", "induction_axioms"] @ List.map #1 new_schemes
    val () = define_form ("isSetAxiomClosed", ["r"], conjs
      (List.map (fn s => sub (sy s []) vr) scheme_names @ [mem set_axiom vr, all_in y names (all_in a vr (mem (forall vy va) vr)),
         all_in y names (all_in a vr (mem (for_all_sets vy va) vr))]))
    val () = define_term ("set_axioms", [], class x (all r (imp (sy "isSetAxiomClosed" [vr]) (mem vx vr))))
    val set_axioms = sy "set_axioms" []
    (* [WHY] trees only: then a proof can be coded together with the axioms that it uses. A class of all sets as in PA would need tree parts here too
       (mktds_tree_proofs.ML). A formula of ZF is a tree, so no axiom is lost. *)
    val () = define_term ("coded_set_axioms", [], class x (conj (mem vx MKTDSArithmeticNumbers.trees) (mem vx set_axioms)))
    val coded_axioms = sy "coded_set_axioms" []
    fun coded_member ht h = let val u = A.element h in A.into_class (u, coded_axioms) (A.member_set h) (by [ht, h]) end
    val () = define_term ("set_theory", [], AA.with_axioms A.pa coded_axioms)
    val set_theory = sy "set_theory" []
    val set_theory_is_theory = move theory (sym (unfold [] set_theory)) (impE (allE coded_axioms (allE A.pa AA.theory_with_axioms_is_theory)) A.arithmetic_is_theory)

    (* ---- membership ---- *)
    val count = length scheme_names
    fun position s = let fun at k (r :: rs) = if r = s then k else at (k + 1) rs | at _ [] = raise MKTDS "position" in at 0 scheme_names end
    fun clause k (cs : thm list) = List.nth (cs, k)
    (* |- q in set_axioms, for an axiom q of the class s, the witnesses of its description and the facts about them *)
    fun axiom_member s q sets witnesses facts =
      let
        val sq = is_set sets q
        fun some (Node ("Ex", [y], [r])) (w :: ws) = exI y r w (some (put [] w y r) ws)
          | some p _ = (case p of Node ("Ex", _, _) => raise MKTDS "axiom_member" | _ => by facts p)
        val inside = A.into_class (q, sy s []) sq (fn goal => some goal witnesses)
      in A.in_least (q, set_axioms) sq (fn (cs, _) => allInE (open_def (clause (position s) cs)) inside) end
    val single_member = A.in_least (set_axiom, set_axioms) (is_set [] set_axiom) (fn (cs, _) => clause count cs)
    (* |- "for all y, a" in set_axioms, from |- y in names and |- a in set_axioms; for sets y, if for_sets *)
    fun general_member for_sets hy ha =
      let val q = (if for_sets then for_all_sets else forall) (A.element hy) (A.element ha)
      in A.in_least (q, set_axioms) (is_set [A.member_set hy, A.member_set ha] q) (fn (cs, lift) =>
           allInE (allInE (clause (count + (if for_sets then 2 else 1)) cs) hy) (lift ha)) end

    (* ---- each axiom has one of these forms ---- *)
    fun some2 (y, a) (t, k) u f = ex_in y t (ex_in a k (eq u (f (Var y) (Var a))))
    fun axiom_forms u = List.map (fn s => mem u (sy s [])) scheme_names
          @ [eq u set_axiom, some2 (y, a) (names, set_axioms) u forall, some2 (y, a) (names, set_axioms) u for_all_sets]
    fun ors ps = Node ("Or", [], ps)
    val set_axiom_rules =
      let
        val z' = fresh ()
        fun says u = conj (mem u set_axioms) (ors (axiom_forms u))
        val whole = class z' (says (Var z'))
        fun enter su u th = impEs (class_intro z' (says (Var z')) u) [su, th]
        fun out u h = impE (class_elim z' (says (Var z')) u) h
        fun scheme (i, s) =
          let
            val m = assume (mem vx (sy s []))
            val inside = A.in_least (vx, set_axioms) (A.member_set m) (fn (cs, _) => allInE (open_def (clause (i - 1) cs)) m)
          in close_def_with [x] (sub (sy s []) whole) (allInI x (sy s []) (enter (A.member_set m) vx (andI2 inside (by [m] (ors (axiom_forms vx)))))) end
        val single = enter (is_set [] set_axiom) set_axiom (andI2 single_member (by [refl set_axiom] (ors (axiom_forms set_axiom))))
        val (y', a') = (fresh (), fresh ())     (* new names, since the forms bind y and a *)
        fun general for_sets =
          let
            val f = if for_sets then for_all_sets else forall
            val (hy, ha) = (assume (mem (Var y') names), assume (mem (Var a') whole))
            val m = andE1 (out (Var a') ha)
            val u = f (Var y') (Var a')
            val some = exInI y (ex_in a set_axioms (eq u (f vy va))) hy (exInI a (eq u (f (Var y') va)) m (refl u))
          in allInI y' names (allInI a' whole (enter (is_set [A.member_set hy, A.member_set m] u) u
               (andI2 (general_member for_sets hy m) (by [some] (ors (axiom_forms u)))))) end
        val closed_ = close_def_with [y', a'] (sy "isSetAxiomClosed" [whole]) (andIs (List.map scheme (numbered scheme_names) @ [single, general false, general true]))
        val m = assume (mem vx set_axioms)
      in allInI x set_axioms (andE2 (out vx (A.least_in m closed_))) end

    (* ---- the conjunctions of these axioms ---- *)
    val assumptions = AA.conjunctions coded_axioms
    val assumption_rules =
      let
        val own = AA.conjunctions vz
        fun forms u = ors [eq u AA.code_true, mem u vz, some2 (s, e) (own, own) u AA.both]     (* [WHY] not a and b: the induction speaks of members a and b *)
        val th = AA.conjunction_induction forms
          (by [refl AA.code_true] (forms AA.code_true), fn h => by [h] (forms (A.element h)),
           fn (ha, _) => fn (hb, _) =>
             let val u = AA.both (A.element ha) (A.element hb)
                 val some = exInI s (ex_in e own (eq u (AA.both vs ve))) ha (exInI e (eq u (AA.both (A.element ha) ve)) hb (refl u))
             in by [some] (forms u) end)
      in allE coded_axioms (allI z th) end
    val true_code = AA.code_true
    val true_assumption = allE coded_axioms AA.nothing_is_conjunction
    val axiom_assumption = allE coded_axioms AA.axiom_is_conjunction
    val two_assumptions = allE coded_axioms AA.two_are_conjunction
    val proved_from_assumptions =    (* all sets c. set_theory proves c <-> for some conjunction k of these axioms, PA proves k --> c *)
      let val th = impE (allE coded_axioms (allE A.pa AA.deduction_theorem)) A.arithmetic_is_theory
          val c = fresh () val sc = assume (set (Var c)) val law = allSetE th sc
          val right = (case concl law of Node (_, _, [_, q]) => q | _ => raise MKTDS "proved_from_assumptions")
      in allSetI c (move (fn w => iff (proves w (Var c)) right) (sym (unfold [] set_theory)) law) end

    (* ---- proofs ----
       A proof w of c from the set axioms is a pair of a conjunction k of them and a proof of k --> c in PA (deduction_theorem). *)
    val (k, w) = (V "k", V "w")
    fun proof_from u k w c = conjs [eq w (pair u k), mem k assumptions, proof u (oimp k c) A.pa]
    val () = define_form ("isSetProof", ["w", "c"], ex u (ex k (proof_from vu (Var k) (Var w) vc)))
    fun set_proof w c = sy "isSetProof" [w, c]
    fun set_proof_intro (u, k, c) facts =         (* from |- k in assumptions and |- u is a proof of k --> c *)
      let val goal = set_proof (pair u k) c val ys as [u', k'] = body_variables goal
          fun body (u'', k'') = proof_from u'' k'' (pair u k) c
      in close_def_with ys goal (exI u' (ex k' (body (Var u', Var k'))) u (exI k' (body (u, Var k')) k (andIs (refl (pair u k) :: facts)))) end
  end
end;
