(**
  set_theory_prover/program/mktd3/library/library_ordinals.ML
  Membership is well founded (from axm_regularity), and the order of the ordinals: trichotomy,
  least elements, transfinite induction, successors, unions and intersections of ordinals.
**)

structure LibraryOrdinals =
struct

  open LibraryClassAlgebra

  val a = Var "a" and b = Var "b" and c = Var "c" and m = Var "m" and y = Var "y"
  val h = Var "h" and k = Var "k"
  val classPredicate = Pi ("_", TClass, TProp)
  val P = Var "P"
  fun Or3 p q r = Or p (Or q r)
  fun lam v ty body = Lam (v, ty, body)
  (* classes x in a class: Pi x. x in c -> body *)
  fun ForallIn v c body = Forall v TClass (Impl (In (Var v) c) body)
  fun existsIn v c body = ("" ^ v, TClass, And (In (Var v) c) body)
  fun ExistsIn v c body = Exists v TClass (And (In (Var v) c) body)

  (* ta : Trans a, hb : b in a, hz : z in b give z in a *)
  fun transMember a ta b hb z hz = useSubset b a (apply (unfolded (Trans a) ta) [b, hb]) z hz
  (* ho : Ord a, hb : b in a give Trans b *)
  fun memberTrans ho b hb = apply (Snd ho) [b, hb]
  (* ho : Ord a, hb : b in a give Ord b *)
  fun memberOrd a ho b hb =
    asT (Ord b) (asT (And (Trans b) (ForallIn "B'" b (Trans (Var "B'"))))
      (Pair (memberTrans ho b hb,
        lam "B'" TClass (lam "hB'" (In (Var "B'") b)
          (memberTrans ho (Var "B'") (transMember a (Fst ho) b hb (Var "B'") (Var "hB'")))))))
  fun inOn a hs ho = asT (In a On) (asT (And (IsSet a) (Ord a)) (Pair (hs, ho)))
  fun memberOn a ho b hb = inOn b (isSetBy b a hb) (memberOrd a ho b hb)

  (* ---- well-foundedness of membership ---- *)

  val hereditaryPredicate =
    Forall "x" TClass (Impl (IsSet x) (Impl (ForallIn "y" x (App (P, y))) (App (P, x))))
  val thm_membership_induction = record 500 "thm_membership_induction"
    (Forall "P" classPredicate (Impl hereditaryPredicate (Forall "x" TClass (Impl (IsSet x) (App (P, x))))))
    (let
       val X = Kappa "k" (App (P, Var "k"))
       val step = lam "z" TClass (lam "h" (In z (Power X))
         (inClass z X (Fst h) (apply (Var "H") [z, Fst h,
           lam "y" TClass (lam "hy" (In y z) (Snd (useSubset z X (Snd h) y (Var "hy"))))])))
     in
       lam "P" classPredicate (lam "H" hereditaryPredicate (lam "x" TClass (lam "hs" (IsSet x)
         (Snd (useSubset UnivV X (apply (Const "axm_regularity") [X, asT (Subset (Power X) X) step]) x
                 (inClass x UnivV (Var "hs") TrueIntro))))))
     end)
  (* induct (v, body) step x hs : body[x/v] *)
  fun induct (v, body) step x hs = cite thm_membership_induction [lam v TClass body, step, x, hs]
  fun at (v, body) t = eval [] (subst v t body)
  (* the induction step: fix w with hs : Set w and ih : forall y in w. body[y] *)
  fun inductionStep (v, body) w hs ih inner =
    lam w TClass (lam hs (IsSet (Var w)) (lam ih (ForallIn "y" (Var w) (at (v, body) (Var "y"))) inner))

  val thm_no_class_in_itself = record 501 "thm_no_class_in_itself"
    (Forall "x" TClass (Not (In x x)))
    (let val p = ("w", Not (In (Var "w") (Var "w")))
     in lam "x" TClass (lam "h" (In x x) (App (induct p
          (inductionStep p "v" "hs" "ih" (lam "e" (In (Var "v") (Var "v"))
             (apply (Var "ih") [Var "v", Var "e", Var "e"]))) x (isSetBy x x h), h)))
     end)

  val thm_no_two_cycle = record 502 "thm_no_two_cycle"
    (forallClasses ["x", "y"] (Impl (In x y) (Not (In y x))))
    (let val p = ("w", Forall "u" TClass (Impl (In (Var "w") (Var "u")) (Not (In (Var "u") (Var "w")))))
     in lam "x" TClass (lam "y" TClass (lam "h" (In x y)
          (apply (induct p (inductionStep p "v" "hs" "ih" (lam "u" TClass (lam "e" (In (Var "v") (Var "u"))
             (lam "f" (In (Var "u") (Var "v"))
                (apply (Var "ih") [Var "u", Var "f", Var "v", Var "f", Var "e"])))))
             x (isSetBy x y h)) [y, h])))
     end)

  val thm_no_three_cycle = record 503 "thm_no_three_cycle"
    (forallClasses ["x", "y", "z"] (Impl (In x y) (Impl (In y z) (Not (In z x)))))
    (let val w = Var "w" and u = Var "u" and t = Var "t" and v = Var "v"
         val p = ("w", forallClasses ["u", "t"] (Impl (In w u) (Impl (In u t) (Not (In t w)))))
     in lam "x" TClass (lam "y" TClass (lam "z" TClass (lam "h" (In x y)
          (apply (induct p (inductionStep p "v" "hs" "ih" (lamClasses ["u", "t"]
              (lam "e" (In v u) (lam "f" (In u t) (lam "g" (In t v)
                 (apply (Var "ih") [t, Var "g", v, u, Var "g", Var "e", Var "f"])))))) x (isSetBy x y h)) [y, z, h]))))
     end)

  fun irreflexive x p = cite thm_no_class_in_itself [x, p]

  val thm_universal_class_proper = record 504 "thm_universal_class_proper"
    (IsProper UnivV)
    (asT (IsProper UnivV) (lam "h" (IsSet UnivV) (irreflexive UnivV (inClass UnivV UnivV h TrueIntro))))

  (* every nonempty class has a member that is minimal for membership *)
  fun disjointFrom A m = ForallIn "y" m (Not (In y A))
  val thm_minimal_member = record 505 "thm_minimal_member"
    (Forall "A" TClass (Impl (Exists "x" TClass (In x A)) (ExistsIn "m" A (disjointFrom A m))))
    (let val goal = ExistsIn "m" A (disjointFrom A m)
         val p = ("w", Not (In (Var "w") A))
     in lam "A" TClass (lam "h" (Exists "x" TClass (In x A)) (byContradiction goal "n"
          (ExElim h (Const "False") ("x", TClass, In x A) "hx"
            (App (induct p (inductionStep p "v" "hs" "ih" (lam "e" (In (Var "v") A)
               (App (Var "n", ExIntro (existsIn "m" A (disjointFrom A m)) (Var "v") (asT (And (In (Var "v") A) (disjointFrom A (Var "v")))
                   (Pair (Var "e", Var "ih")))))))
               x (isSetBy x A (Var "hx")), Var "hx")))))
     end)

  (* ---- members, intersections and unions of ordinals ---- *)

  val thm_member_of_ordinal = record 510 "thm_member_of_ordinal"
    (forallClasses ["a", "b"] (Impl (Ord a) (Impl (In b a) (Ord b))))
    (lamClasses ["a", "b"] (lam "h" (Ord a) (lam "k" (In b a) (memberOrd a h b k))))

  val thm_ordinals_transitive = record 511 "thm_ordinals_transitive" (Trans On)
    (asT (Trans On) (lam "a" TClass (lam "h" (In a On)
      (asT (Subset a On) (lam "b" TClass (lam "k" (In b a) (memberOn a (Snd h) b k)))))))

  val thm_ordinals_is_ordinal = record 512 "thm_ordinals_is_ordinal" (Ord On)
    (asT (Ord On) (asT (And (Trans On) (ForallIn "B" On (Trans B))) (Pair (#proofProgram thm_ordinals_transitive,
      lam "B" TClass (lam "h" (In B On) (Fst (Snd h)))))))

  val thm_ordinals_proper = record 513 "thm_ordinals_proper" (IsProper On)
    (asT (IsProper On) (lam "h" (IsSet On)
      (irreflexive On (inOn On h (#proofProgram thm_ordinals_is_ordinal)))))

  val thm_ordinal_iff_transitive_class_of_ordinals = record 514 "thm_ordinal_iff_transitive_class_of_ordinals"
    (Forall "a" TClass (Iff (Ord a) (And (Trans a) (Subset a On))))
    (lam "a" TClass (asT (Iff (Ord a) (And (Trans a) (Subset a On))) (Pair (
      lam "h" (Ord a) (asT (And (Trans a) (Subset a On)) (Pair (Fst h,
        asT (Subset a On) (lam "b" TClass (lam "k" (In b a) (memberOn a h b k)))))),
      lam "h" (And (Trans a) (Subset a On))
        (asT (Ord a) (asT (And (Trans a) (ForallIn "B" a (Trans B))) (Pair (Fst h,
          lam "B" TClass (lam "k" (In B a) (Fst (Snd (useSubset a On (Snd h) B k)))))))))))) 

  val allOrdinals = ForallIn "y" A (Ord y)
  val thm_big_union_of_ordinals = record 515 "thm_big_union_of_ordinals"
    (Forall "A" TClass (Impl allOrdinals (Ord (UnionOf A))))
    (let
       val member = ("y", TClass, And (In y A) (In (Var "B") y))
       fun memberAt t = ("y", TClass, And (In y A) (In t y))
       val U = UnionOf A
       fun elim p t goal inner = apply (asT (Exists "y" TClass (#3 (memberAt t))) p) [goal, lam "y" TClass (lam "hy" (#3 (memberAt t)) inner)]
       val trans = lam "B" TClass (lam "k" (In B U)
         (elim (Var "k") B (Subset B U) (asT (Subset B U) (lam "z" TClass (lam "hz" (In z B)
            (asT (In z U) (ExIntro (memberAt z) y (asT (And (In y A) (In z y)) (Pair (Fst (Var "hy"),
               transMember y (Fst (apply h [y, Fst (Var "hy")])) B (Snd (Var "hy")) z (Var "hz")))))))))))
       val members = lam "B" TClass (lam "k" (In B U)
         (elim (Var "k") B (Trans B) (memberTrans (apply h [y, Fst (Var "hy")]) B (Snd (Var "hy")))))
     in
       lam "A" TClass (lam "h" allOrdinals (asT (Ord U) (asT (And (Trans U) (ForallIn "B" U (Trans B)))
         (Pair (asT (Trans U) trans, members)))))
     end)

  val thm_big_inter_of_ordinals = record 516 "thm_big_inter_of_ordinals"
    (forallClasses ["A", "c"] (Impl (In c A) (Impl allOrdinals (Ord (InterOf A)))))
    (let
       val I = InterOf A
       val trans = lam "B" TClass (lam "k" (In B I) (asT (Subset B I) (lam "z" TClass (lam "hz" (In z B)
         (inClass z I (isSetBy z B (Var "hz")) (lam "y" TClass (lam "hy" (In y A)
            (transMember y (Fst (apply h [y, Var "hy"])) B (apply (Snd k) [y, Var "hy"]) z (Var "hz")))))))))
       val members = lam "B" TClass (lam "k" (In B I)
         (memberTrans (apply h [c, Var "hc"]) B (apply (Snd k) [c, Var "hc"])))
     in
       lamClasses ["A", "c"] (lam "hc" (In c A) (lam "h" allOrdinals (asT (Ord I)
         (asT (And (Trans I) (ForallIn "B" I (Trans B))) (Pair (asT (Trans I) trans, members))))))
     end)

  (* ---- comparison of ordinals ---- *)

  (* [WHY] Two inductions on membership: the outer one over a (for every b), the inner one over b.
     If neither a in b nor b in a, then a and b have the same members by the two hypotheses. *)
  val thm_ordinal_trichotomy = record 520 "thm_ordinal_trichotomy"
    (forallClasses ["a", "b"] (Impl (In a On) (Impl (In b On) (Or3 (In a b) (Eq a b) (In b a)))))
    (let
       val u = Var "u" and v = Var "v"
       fun tri s t = Or3 (In s t) (Eq s t) (In t s)
       val outer = ("w", Impl (Ord (Var "w")) (ForallIn "b" On (tri (Var "w") b)))
       val inner = ("w", Impl (Ord (Var "w")) (tri u (Var "w")))
       val no = Var "no"
       (* no : not (tri u v) *)
       val notIn = lam "e" (In u v) (App (no, orIntro (In u v) (Or (Eq u v) (In v u)) true (Var "e")))
       val notIn' = lam "e" (In v u) (App (no, orIntro (In u v) (Or (Eq u v) (In v u)) false (orIntro (Eq u v) (In v u) false (Var "e"))))
       fun cases s t p goal l e r = orElim (In s t) (Or (Eq s t) (In t s)) p goal (lam "c1" (In s t) l)
         (lam "c2" (Or (Eq s t) (In t s)) (orElim (Eq s t) (In t s) (Var "c2") goal (lam "c3" (Eq s t) e) (lam "c4" (In t s) r)))
       val forward = lam "hx" (In x u)
         (cases x v (apply (Var "ihu") [x, Var "hx", memberOrd u (Var "ou") x (Var "hx"), v, inOn v (Var "sv") (Var "ov")]) (In x v)
            (Var "c1")
            (exFalso (In x v) (App (notIn', rewrite ("q", In (Var "q") u) x v (Var "c3") (Var "hx"))))
            (exFalso (In x v) (App (notIn', transMember u (Fst (Var "ou")) x (Var "hx") v (Var "c4")))))
       val backward = lam "hx" (In x v)
         (cases u x (apply (Var "ihv") [x, Var "hx", memberOrd v (Var "ov") x (Var "hx")]) (In x u)
            (exFalso (In x u) (App (notIn, transMember v (Fst (Var "ov")) x (Var "hx") u (Var "c1"))))
            (exFalso (In x u) (App (notIn, rewrite ("q", In (Var "q") v) x u (eqSym u x (Var "c3")) (Var "hx"))))
            (Var "c4"))
       val same = byExtensionality u v (lam "x" TClass (asT (Iff (In x u) (In x v)) (Pair (forward, backward))))
       val innerStep = inductionStep inner "v" "sv" "ihv" (lam "ov" (Ord v)
         (byContradiction (tri u v) "no"
            (App (no, orIntro (In u v) (Or (Eq u v) (In v u)) false (orIntro (Eq u v) (In v u) true same)))))
       val outerStep = inductionStep outer "u" "su" "ihu" (lam "ou" (Ord u) (lam "b" TClass (lam "hb" (In b On)
         (App (induct inner innerStep b (Fst (Var "hb")), Snd (Var "hb"))))))
     in
       lamClasses ["a", "b"] (lam "h" (In a On) (lam "k" (In b On)
         (apply (induct outer outerStep a (Fst h)) [Snd h, b, k])))
     end)
  (* cases on the order of a and b; the branches may use c1 : a in b, c3 : a = b, c4 : b in a *)
  fun compareOrdinals s t hs ht goal l e r =
    orElim (In s t) (Or (Eq s t) (In t s)) (cite thm_ordinal_trichotomy [s, t, hs, ht]) goal (lam "c1" (In s t) l)
      (lam "c2" (Or (Eq s t) (In t s)) (orElim (Eq s t) (In t s) (Var "c2") goal (lam "c3" (Eq s t) e) (lam "c4" (In t s) r)))

  val thm_ordinal_subset_is_less_or_equal = record 521 "thm_ordinal_subset_is_less_or_equal"
    (forallClasses ["a", "b"] (Impl (In a On) (Impl (In b On) (Impl (Subset a b) (Or (In a b) (Eq a b))))))
    (lamClasses ["a", "b"] (lam "ha" (In a On) (lam "hb" (In b On) (lam "s" (Subset a b)
      (compareOrdinals a b (Var "ha") (Var "hb") (Or (In a b) (Eq a b))
        (orIntro (In a b) (Eq a b) true (Var "c1"))
        (orIntro (In a b) (Eq a b) false (Var "c3"))
        (exFalso (Or (In a b) (Eq a b)) (irreflexive b (useSubset a b (Var "s") b (Var "c4")))))))))

  val subsetRefl = fn t => asT (Subset t t) (lam "z" TClass (lam "hz" (In z t) (Var "hz")))
  fun memberSubset a b hb k = (* hb : b in On, k : a in b *) apply (unfolded (Trans b) (Fst (Snd hb))) [a, k]

  val thm_ordinals_comparable_by_inclusion = record 522 "thm_ordinals_comparable_by_inclusion"
    (forallClasses ["a", "b"] (Impl (In a On) (Impl (In b On) (Or (Subset a b) (In b a)))))
    (lamClasses ["a", "b"] (lam "ha" (In a On) (lam "hb" (In b On)
      (compareOrdinals a b (Var "ha") (Var "hb") (Or (Subset a b) (In b a))
        (orIntro (Subset a b) (In b a) true (memberSubset a b (Var "hb") (Var "c1")))
        (orIntro (Subset a b) (In b a) true (rewrite ("q", Subset a (Var "q")) a b (Var "c3") (subsetRefl a)))
        (orIntro (Subset a b) (In b a) false (Var "c4"))))))
  fun subsetOrMember a b ha hb = cite thm_ordinals_comparable_by_inclusion [a, b, ha, hb]

  val thm_least_ordinal = record 523 "thm_least_ordinal"
    (Forall "A" TClass (Impl (Subset A On) (Impl (Exists "x" TClass (In x A))
      (ExistsIn "m" A (ForallIn "y" A (Subset m y))))))
    (let
       val goal = ExistsIn "m" A (ForallIn "y" A (Subset m y))
       fun on t p = useSubset A On (Var "s") t p
     in
       lam "A" TClass (lam "s" (Subset A On) (lam "h" (Exists "x" TClass (In x A))
         (ExElim (cite thm_minimal_member [A, h]) goal (existsIn "m" A (disjointFrom A m)) "hm"
           (ExIntro (existsIn "m" A (ForallIn "y" A (Subset m y))) m
             (asT (And (In m A) (ForallIn "y" A (Subset m y))) (Pair (Fst (Var "hm"),
               lam "y" TClass (lam "hy" (In y A)
                 (orElim (Subset m y) (In y m) (subsetOrMember m y (on m (Fst (Var "hm"))) (on y (Var "hy"))) (Subset m y)
                   (lam "l" (Subset m y) (Var "l"))
                   (lam "r" (In y m) (exFalso (Subset m y) (apply (Snd (Var "hm")) [y, Var "r", Var "hy"])))))))))))) 
     end)

  val ordinalStep = ForallIn "a" On (Impl (ForallIn "b" a (App (P, b))) (App (P, a)))
  val thm_transfinite_induction = record 524 "thm_transfinite_induction"
    (Forall "P" classPredicate (Impl ordinalStep (ForallIn "a" On (App (P, a)))))
    (let val p = ("w", Impl (In (Var "w") On) (App (P, Var "w")))
     in lam "P" classPredicate (lam "H" ordinalStep (lam "a" TClass (lam "h" (In a On)
          (App (induct p (inductionStep p "v" "hs" "ih" (lam "o" (In (Var "v") On)
            (apply (Var "H") [Var "v", Var "o", lam "b" TClass (lam "hb" (In b (Var "v"))
               (apply (Var "ih") [b, Var "hb", memberOn (Var "v") (Snd (Var "o")) b (Var "hb")]))])))
            a (Fst h), h)))))
     end)

  val thm_ordinal_class_is_ordinal_or_on = record 525 "thm_ordinal_class_is_ordinal_or_on"
    (Forall "a" TClass (Impl (Ord a) (Or (In a On) (Eq a On))))
    (let
       val goal = Or (In a On) (Eq a On)
       val inOrdinals = lam "x" TClass (lam "hx" (In x a) (memberOn a (Var "o") x (Var "hx")))
       val notOn = lam "e" (In a On) (App (Var "n", orIntro (In a On) (Eq a On) true (Var "e")))
       (* x in On outside a would make a a subclass of the set x *)
       val covers = lam "hx" (In x On) (byContradiction (In x a) "q"
         (App (notOn, inOn a (apply (Const "axm_heredity") [a, x, asT (And (Subset a x) (IsSet x)) (Pair (
            asT (Subset a x) (lam "z" TClass (lam "hz" (In z a)
              (compareOrdinals z x (memberOn a (Var "o") z (Var "hz")) (Var "hx") (In z x)
                (Var "c1")
                (exFalso (In z x) (App (Var "q", rewrite ("p", In (Var "p") a) z x (Var "c3") (Var "hz"))))
                (exFalso (In z x) (App (Var "q", transMember a (Fst (Var "o")) z (Var "hz") x (Var "c4"))))))),
            Fst (Var "hx")))]) (Var "o"))))
       val same = byExtensionality a On (lam "x" TClass (asT (Iff (In x a) (In x On)) (Pair (App (inOrdinals, x), covers))))
     in
       lam "a" TClass (lam "o" (Ord a) (byContradiction goal "n" (App (Var "n", orIntro (In a On) (Eq a On) false same))))
     end)

  (* ---- successors ---- *)

  (* membership in a u {a}, introduction and elimination *)
  fun succTy z a = Or (In z a) (And (IsSet a) (Eq z a))
  fun inSuccLeft z a p = asT (In z (Successor a)) (asT (succTy z a) (orIntro (In z a) (And (IsSet a) (Eq z a)) true p))
  fun inSuccSelf a hs = asT (In a (Successor a)) (asT (succTy a a)
    (orIntro (In a a) (And (IsSet a) (Eq a a)) false (asT (And (IsSet a) (Eq a a)) (Pair (hs, Refl a)))))
  fun succElimWith (n1, n2) z a p goal l r = orElim (In z a) (And (IsSet a) (Eq z a)) (asT (succTy z a) p) goal
    (lam n1 (In z a) l) (lam n2 (And (IsSet a) (Eq z a)) r)
  val succElim = succElimWith ("s1", "s2")

  val thm_member_of_successor = record 530 "thm_member_of_successor"
    (Forall "a" TClass (Impl (IsSet a) (In a (Successor a))))
    (lam "a" TClass (lam "h" (IsSet a) (inSuccSelf a h)))

  val thm_successor_not_equal = record 531 "thm_successor_not_equal"
    (Forall "a" TClass (Impl (IsSet a) (Not (Eq (Successor a) a))))
    (lam "a" TClass (lam "h" (IsSet a) (lam "e" (Eq (Successor a) a)
      (irreflexive a (rewrite ("q", In a (Var "q")) (Successor a) a (Var "e") (inSuccSelf a h))))))

  val thm_successor_injective = record 532 "thm_successor_injective"
    (forallClasses ["a", "b"] (Impl (IsSet a) (Impl (IsSet b) (Impl (Eq (Successor a) (Successor b)) (Eq a b)))))
    (lamClasses ["a", "b"] (lam "ha" (IsSet a) (lam "hb" (IsSet b) (lam "e" (Eq (Successor a) (Successor b))
      (succElim a b (rewrite ("q", In a (Var "q")) (Successor a) (Successor b) (Var "e") (inSuccSelf a (Var "ha"))) (Eq a b)
        (succElimWith ("t1", "t2") b a (rewrite ("q", In b (Var "q")) (Successor b) (Successor a) (eqSym (Successor a) (Successor b) (Var "e")) (inSuccSelf b (Var "hb"))) (Eq a b)
          (exFalso (Eq a b) (cite thm_no_two_cycle [b, a, Var "t1", Var "s1"]))
          (eqSym b a (Snd (Var "t2"))))
        (Snd (Var "s2")))))))

  val thm_successor_least = record 533 "thm_successor_least"
    (forallClasses ["a", "b"] (Impl (Ord b) (Impl (In a b) (Subset (Successor a) b))))
    (lamClasses ["a", "b"] (lam "o" (Ord b) (lam "h" (In a b) (asT (Subset (Successor a) b) (lam "z" TClass (lam "hz" (In z (Successor a))
      (succElim z a (Var "hz") (In z b)
        (transMember b (Fst (Var "o")) a h z (Var "s1"))
        (rewrite ("q", In (Var "q") b) a z (eqSym z a (Snd (Var "s2"))) h))))))))

  fun successorOn a ha =
    inOn (Successor a) (apply (Const "pst_ord_succ_set") [a, Fst ha]) (apply (Const "pst_ord_succ_ord") [a, asT (And (IsSet a) (Ord a)) (Pair (Fst ha, Snd ha))])
  val thm_successor_is_ordinal = record 534 "thm_successor_is_ordinal"
    (ForallIn "a" On (In (Successor a) On))
    (lam "a" TClass (lam "h" (In a On) (successorOn a h)))

  val thm_successor_monotone = record 535 "thm_successor_monotone"
    (forallClasses ["a", "b"] (Impl (In b On) (Impl (In a b) (In (Successor a) (Successor b)))))
    (lamClasses ["a", "b"] (lam "hb" (In b On) (lam "h" (In a b)
      (orElim (In (Successor a) b) (Eq (Successor a) b)
        (cite thm_ordinal_subset_is_less_or_equal [Successor a, b, successorOn a (memberOn b (Snd (Var "hb")) a h), Var "hb",
           cite thm_successor_least [a, b, Snd (Var "hb"), h]])
        (In (Successor a) (Successor b))
        (lam "l" (In (Successor a) b) (inSuccLeft (Successor a) b (Var "l")))
        (lam "e" (Eq (Successor a) b) (rewrite ("q", In (Var "q") (Successor b)) b (Successor a) (eqSym (Successor a) b (Var "e"))
           (inSuccSelf b (Fst (Var "hb")))))))))

  val thm_union_of_successor = record 536 "thm_union_of_successor"
    (Forall "a" TClass (Impl (IsSet a) (Impl (Trans a) (Eq (UnionOf (Successor a)) a))))
    (let
       val U = UnionOf (Successor a)
       fun member t = And (In y (Successor a)) (In t y)
     in
       lam "a" TClass (lam "hs" (IsSet a) (lam "ta" (Trans a) (byExtensionality U a (lam "z" TClass
         (asT (Iff (In z U) (In z a)) (Pair (
           lam "h" (In z U) (apply (asT (Exists "y" TClass (member z)) h) [In z a, lam "y" TClass (lam "hy" (member z)
             (succElim y a (Fst (Var "hy")) (In z a)
               (transMember a (Var "ta") y (Var "s1") z (Snd (Var "hy")))
               (rewrite ("q", In z (Var "q")) y a (Snd (Var "s2")) (Snd (Var "hy")))))]),
           lam "h" (In z a) (asT (In z U) (ExIntro ("y", TClass, member z) a
             (asT (And (In a (Successor a)) (In z a)) (Pair (inSuccSelf a (Var "hs"), h)))))))))))) 
     end)

  val thm_ordinal_successor_or_limit = record 537 "thm_ordinal_successor_or_limit"
    (ForallIn "a" On (Or (ExistsIn "b" a (Eq a (Successor b))) (App (Const "LimitOrd", a))))
    (let
       val left = ExistsIn "b" a (Eq a (Successor b))
       val limit = App (Const "LimitOrd", a)
       val goal = Or left limit
       val no = fn p => App (Var "n", orIntro left limit true p)
       val closed = lam "b" TClass (lam "hb" (In b a)
         (orElim (In (Successor b) a) (Eq (Successor b) a)
           (cite thm_ordinal_subset_is_less_or_equal [Successor b, a, successorOn b (memberOn a (Snd h) b (Var "hb")), h,
              cite thm_successor_least [b, a, Snd h, Var "hb"]])
           (In (Successor b) a)
           (lam "l" (In (Successor b) a) (Var "l"))
           (lam "e" (Eq (Successor b) a) (exFalso (In (Successor b) a)
             (no (ExIntro (existsIn "b" a (Eq a (Successor b))) b (asT (And (In b a) (Eq a (Successor b)))
                (Pair (Var "hb", eqSym (Successor b) a (Var "e"))))))))))
     in
       lam "a" TClass (lam "h" (In a On) (byContradiction goal "n"
         (App (Var "n", orIntro left limit false
           (asT limit (asT (And (Ord a) (ForallIn "b" a (In (Successor b) a))) (Pair (Snd h, closed))))))))
     end)

  val ordinalRecords : TheoremRecord list = [
    thm_membership_induction, thm_no_class_in_itself, thm_no_two_cycle, thm_no_three_cycle,
    thm_universal_class_proper, thm_minimal_member, thm_member_of_ordinal, thm_ordinals_transitive,
    thm_ordinals_is_ordinal, thm_ordinals_proper, thm_ordinal_iff_transitive_class_of_ordinals,
    thm_big_union_of_ordinals, thm_big_inter_of_ordinals, thm_ordinal_trichotomy,
    thm_ordinal_subset_is_less_or_equal, thm_ordinals_comparable_by_inclusion, thm_least_ordinal,
    thm_transfinite_induction, thm_ordinal_class_is_ordinal_or_on, thm_member_of_successor,
    thm_successor_not_equal, thm_successor_injective, thm_successor_least,
    thm_successor_is_ordinal, thm_successor_monotone, thm_union_of_successor,
    thm_ordinal_successor_or_limit
  ]

end;
