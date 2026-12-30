(* program/mktds/mktds_set_theory.ML: ZF with the numbers of Peano arithmetic, PA, as a coded theory: PA with the class set_axioms. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: docs/want/plans/PLAN_18_CODED_ZF.md.

   Two signs are new: membership, and a quantifier for sets. The quantifier of PA is for numbers. A free variable of a theorem stands for a number. *)
use "mktds/mktds_added_axioms.ML";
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
    val [n0, n1, n2, n3, n4] = [zero, sy "bit0" [zero], sy "bit1" [zero], sy "bit0" [sy "bit0" [zero]], sy "bit1" [sy "bit0" [zero]]]
    val [x0, x1, x2, x3, x4] = List.map variable [n0, n1, n2, n3, n4]
  in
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
    val () = define_term ("set_theory", [], AA.with_axioms A.pa set_axioms)
    val set_theory = sy "set_theory" []
    val set_theory_is_theory = move theory (sym (unfold [] set_theory)) (impE (allE set_axioms (allE A.pa AA.theory_with_axioms_is_theory)) A.arithmetic_is_theory)
  end
end;
