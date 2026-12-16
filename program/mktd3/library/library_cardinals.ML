(**
  set_theory_prover/program/mktd3/library/library_cardinals.ML
  The order of cardinalities K <= L (an injection, CardLessEq), Cantor's theorem for it, and the
  cardinality |K| = On n Inter{a | a in On and K <= a} of every class: |On| = On (#8246), every set
  is bounded by an ordinal (from Tarski's universes), cardinals and induction on cardinals.
**)

structure LibraryCardinals =
struct

  open LibraryOrdinals

  val A = Var "A" and B = Var "B" and C = Var "C" and K = Var "K" and R = Var "R" and U = Var "U"
  val x = Var "x" and y = Var "y" and z = Var "z" and u = Var "u" and a = Var "a" and b = Var "b"
  fun PairOf s t = App (App (Const "DOPair", s), t)
  fun Edge s t f = In (PairOf s t) f
  fun ClassMap f s t = App (App (App (Const "ClassMap", f), s), t)
  fun Injective f = App (Const "Injective", f)
  fun CardLess s t = App (App (Const "CardLess", s), t)
  fun CardOf s = App (Const "CardOf", s)
  fun Card s = App (Const "Card", s)
  fun PowerOf s = App (Const "Power", s)
  val relation = Pi ("_", TClass, Pi ("_", TClass, TProp))
  fun rel r s t = App (App (r, s), t)
  fun both s t p q = asT (And s t) (Pair (p, q))
  fun lamHyps hyps body = List.foldr (fn ((v, t), e) => Lam (v, t, e)) body hyps

  (* ---- injections given by a relation ---- *)

  fun graphMember s t r p = Exists "x" TClass (And (In x s) (Exists "y" TClass (And (In y t) (And (Eq p (PairOf x y)) (rel r x y)))))
  fun graphOf s t r = Kappa "p" (graphMember s t r (Var "p"))
  val G = graphOf A B R
  fun inner p = And (In y B) (And (Eq p (PairOf x y)) (rel R x y))
  fun outer p = And (In x A) (Exists "y" TClass (inner p))
  val D = Var "D" and s = Var "s" and t = Var "t"

  val thm_relation_graph_edge = record 540 "thm_relation_graph_edge"
    (forallClasses ["A", "B"] (Forall "R" relation (forallClasses ["s", "t"]
      (Iff (Edge s t G) (And (In s A) (And (In t B) (rel R s t)))))))
    (let
       val st = PairOf s t
       val rhs = And (In s A) (And (In t B) (rel R s t))
       val same = cite thm_64_dunaev_pair_injectivity [s, t, x, y, Fst (Snd (Var "hy"))]
       val sx = eqSym s x (Fst same) and ty = eqSym t y (Snd same)
       val forward = lam "h" (Edge s t G)
         (ExElim (asT (graphMember A B R st) (Snd (asT (And (IsSet st) (graphMember A B R st)) h))) rhs ("x", TClass, outer st) "hx"
           (ExElim (Snd (Var "hx")) rhs ("y", TClass, inner st) "hy"
             (both (In s A) (And (In t B) (rel R s t))
               (rewrite ("q", In (Var "q") A) x s sx (Fst (Var "hx")))
               (both (In t B) (rel R s t)
                 (rewrite ("q", In (Var "q") B) y t ty (Fst (Var "hy")))
                 (rewrite ("q", rel R s (Var "q")) y t ty (rewrite ("q", rel R (Var "q") y) x s sx (Snd (Snd (Var "hy")))))))))
       val backward = lam "h" rhs (inClass st G
         (cite thm_dunaev_pair_set [s, t, both (IsSet s) (IsSet t) (isSetBy s A (Fst h)) (isSetBy t B (Fst (Snd h)))])
         (ExIntro ("x", TClass, outer st) s (both (In s A) (Exists "y" TClass (And (In y B) (And (Eq st (PairOf s y)) (rel R s y)))) (Fst h)
           (ExIntro ("y", TClass, And (In y B) (And (Eq st (PairOf s y)) (rel R s y))) t
             (both (In t B) (And (Eq st st) (rel R s t)) (Fst (Snd h)) (both (Eq st st) (rel R s t) (Refl st) (Snd (Snd h))))))))
     in
       lamClasses ["A", "B"] (lam "R" relation (lamClasses ["s", "t"]
         (asT (Iff (Edge s t G) rhs) (Pair (forward, backward)))))
     end)

  (* ---- the converse of a relation ---- *)

  fun Converse r = App (Const "RelConverse", r)
  fun reversed p x = Exists "y" TClass (And (Eq p (PairOf x y)) (Edge y x R))
  fun reversal p = Exists "x" TClass (reversed p x)
  fun forSets body = Lam ("R", TClass, lamClasses ["s", "t"] (lam "hs" (IsSet s) (lam "ht" (IsSet t) body)))
  fun forSetsStatement body =
    forallClasses ["R", "s", "t"] (Impl (IsSet s) (Impl (IsSet t) body))

  val thm_rel_converse_edge = record 584 "thm_rel_converse_edge"
    (forSetsStatement (Iff (Edge s t (Converse R)) (Edge t s R)))
    (let
       val st = PairOf s t
       val goal = Edge t s R
       fun at x = And (Eq st (PairOf x y)) (Edge y x R)
       val same = cite thm_64_dunaev_pair_injectivity [s, t, x, y, Fst (Var "hy")]
       val forward = lam "h" (Edge s t (Converse R))
         (ExElim (Snd (asT (And (IsSet st) (reversal st)) (Var "h"))) goal ("x", TClass, reversed st x) "hx"
           (ExElim (Var "hx") goal ("y", TClass, at x) "hy"
             (rewrite ("q", Edge t (Var "q") R) x s (eqSym s x (Fst same))
               (rewrite ("q", Edge (Var "q") x R) y t (eqSym t y (Snd same)) (Snd (Var "hy"))))))
       val backward = lam "h" goal (inClass st (Converse R)
         (cite thm_dunaev_pair_set [s, t, both (IsSet s) (IsSet t) (Var "hs") (Var "ht")])
         (ExIntro ("x", TClass, reversed st x) s
           (ExIntro ("y", TClass, at s) t (both (Eq st st) goal (Refl st) (Var "h")))))
     in forSets (asT (Iff (Edge s t (Converse R)) goal) (Pair (forward, backward))) end)

  val thm_106_dunaev_rel_inverse_involutive = record 106 "thm_dunaev_rel_inverse_involutive"
    (forSetsStatement (Iff (Edge s t (Converse (Converse R))) (Edge s t R)))
    (let
       fun edge r s t hs ht = cite thm_rel_converse_edge [r, s, t, Var hs, Var ht]
       val twice = edge (Converse R) s t "hs" "ht" and once = edge R t s "ht" "hs"
     in
       forSets (asT (Iff (Edge s t (Converse (Converse R))) (Edge s t R)) (Pair (
         lam "h" (Edge s t (Converse (Converse R))) (App (Fst once, App (Fst twice, Var "h"))),
         lam "h" (Edge s t R) (App (Snd twice, App (Snd once, Var "h"))))))
     end)

  (* a relation total on A with values in B, single-valued and injective, gives A <= B *)
  val totalOn = ForallIn "x" A (Exists "y" TClass (And (In y B) (rel R x y)))
  fun atMostOne v body = App (Const "AtMostOne", lam v TClass body)
  val singleValued = Forall "x" TClass (atMostOne "y" (rel R x y))
  val injectiveRelation = Forall "y" TClass (atMostOne "x" (rel R x y))
  val thm_card_less_eq_by_relation = record 541 "thm_card_less_eq_by_relation"
    (forallClasses ["A", "B"] (Forall "R" relation (Impl totalOn (Impl singleValued (Impl injectiveRelation (CardLessEq A B))))))
    (let
       fun edge s t = cite thm_relation_graph_edge [A, B, R, s, t]
       fun relOf s t p = Snd (Snd (App (Fst (edge s t), p)))
       val function = asT (App (Const "Func", G)) (lamClasses ["x", "y", "z"] (lam "e" (And (Edge x y G) (Edge x z G))
         (apply (unfolded (atMostOne "y" (rel R x y)) (App (Var "single", x))) [y, z, relOf x y (Fst (Var "e")), relOf x z (Snd (Var "e"))])))
       val values = Exists "y" TClass (And (In y B) (Eq (Var "p") (PairOf x y)))
       val pairsTy = ForallIn "p" G (Exists "x" TClass (And (In x A) values))
       val p = Var "p"
       val pairs = lam "p" TClass (lam "hp" (In p G)
         (ExElim (asT (graphMember A B R p) (Snd (asT (And (IsSet p) (graphMember A B R p)) (Var "hp")))) (Exists "x" TClass (And (In x A) values)) ("x", TClass, outer p) "hx"
           (ExIntro ("x", TClass, And (In x A) values) x (both (In x A) values (Fst (Var "hx"))
             (ExElim (Snd (Var "hx")) values ("y", TClass, inner p) "hy"
               (ExIntro ("y", TClass, And (In y B) (Eq p (PairOf x y))) y
                 (both (In y B) (Eq p (PairOf x y)) (Fst (Var "hy")) (Fst (Snd (Var "hy"))))))))))
       val image = Exists "y" TClass (And (In y B) (Edge x y G))
       val total = lam "x" TClass (lam "hx" (In x A)
         (ExElim (apply (Var "total") [x, Var "hx"]) image ("y", TClass, And (In y B) (rel R x y)) "hy"
           (ExIntro ("y", TClass, And (In y B) (Edge x y G)) y
             (both (In y B) (Edge x y G) (Fst (Var "hy")) (App (Snd (edge x y),
               both (In x A) (And (In y B) (rel R x y)) (Var "hx") (Var "hy")))))))
       val map = asT (ClassMap G A B) (both (App (Const "Func", G)) (And pairsTy (ForallIn "x" A image)) function
                   (both pairsTy (ForallIn "x" A image) pairs total))
       val inj = asT (Injective G) (lam "y" TClass (asT (atMostOne "x" (Edge x y G))
         (lamClasses ["x", "u"] (lam "e" (Edge x y G) (lam "f" (Edge u y G)
           (apply (unfolded (atMostOne "x" (rel R x y)) (App (Var "injective", y))) [x, u, relOf x y (Var "e"), relOf u y (Var "f")]))))))
       val g = Var "G"
     in
       lamClasses ["A", "B"] (lam "R" relation (lamHyps [("total", totalOn), ("single", singleValued), ("injective", injectiveRelation)]
         (asT (CardLessEq A B) (ExIntro ("G", TClass, And (ClassMap g A B) (Injective g)) G (both (ClassMap G A B) (Injective G) map inj)))))
     end)

  val thm_subclass_implies_card_less_eq = record 542 "thm_subclass_implies_card_less_eq"
    (forallClasses ["A", "B"] (Impl (Subset A B) (CardLessEq A B)))
    (lamClasses ["A", "B"] (lam "s" (Subset A B) (cite thm_card_less_eq_by_relation [A, B, lamClasses ["v", "w"] (Eq (Var "v") (Var "w")),
       lam "x" TClass (lam "hx" (In x A) (ExIntro ("y", TClass, And (In y B) (Eq x y)) x
         (both (In x B) (Eq x x) (useSubset A B (Var "s") x (Var "hx")) (Refl x)))),
       lamClasses ["x", "y", "z"] (lam "e" (Eq x y) (lam "f" (Eq x z) (eqTrans y x z (eqSym x y (Var "e")) (Var "f")))),
       lamClasses ["y", "x", "u"] (lam "e" (Eq x y) (lam "f" (Eq u y) (eqTrans x y u (Var "e") (eqSym u y (Var "f")))))])))
  fun leOfSubset s t p = cite thm_subclass_implies_card_less_eq [s, t, p]

  val thm_card_less_eq_reflexive = record 543 "thm_card_less_eq_reflexive"
    (Forall "A" TClass (CardLessEq A A))
    (lam "A" TClass (leOfSubset A A (subsetRefl A)))

  val thm_empty_class_card_less_eq = record 544 "thm_empty_class_card_less_eq"
    (Forall "A" TClass (CardLessEq EmptySet A))
    (lam "A" TClass (leOfSubset EmptySet A (apply (#proofProgram thm_95_emptyset_subset_all) [A])))

  val thm_class_card_less_eq_universal_class = record 545 "thm_class_card_less_eq_universal_class"
    (Forall "A" TClass (CardLessEq A UnivV))
    (lam "A" TClass (leOfSubset A UnivV (asT (Subset A UnivV) (lam "z" TClass (lam "hz" (In z A)
       (inClass z UnivV (isSetBy z A (Var "hz")) TrueIntro))))))

  val f = Var "f" and g = Var "g"
  fun injection v s t = ("G", TClass, And (ClassMap (Var "G") s t) (Injective (Var "G")))
  fun openInjection p s t goal v h inner =
    ExElim (asT (Exists v TClass (And (ClassMap (Var v) s t) (Injective (Var v)))) p) goal
      (v, TClass, And (ClassMap (Var v) s t) (Injective (Var v))) h inner
  (* facts of m : f maps s to t injectively *)
  fun mapLaws f s t m =
    let
      val v = Var "p" and x = Var "x" and y = Var "y"
      val pairs = ForallIn "p" f (Exists "x" TClass (And (In x s) (Exists "y" TClass (And (In y t) (Eq v (PairOf x y))))))
      val total = ForallIn "x" s (Exists "y" TClass (And (In y t) (Edge x y f)))
    in asT (And (App (Const "Func", f)) (And pairs total)) (Fst m) end
  fun mapTotal f s t m e he = apply (Snd (Snd (mapLaws f s t m))) [e, he]
  fun mapSingle f s t m e v w p q =
    apply (asT (forallClasses ["x", "y", "z"] (Impl (And (Edge (Var "x") (Var "y") f) (Edge (Var "x") (Var "z") f)) (Eq (Var "y") (Var "z"))))
      (Fst (mapLaws f s t m))) [e, v, w, both (Edge e v f) (Edge e w f) p q]
  fun mapInjective f m e e' v p q =
    apply (asT (forallClasses ["y", "x", "u"] (Impl (Edge (Var "x") (Var "y") f) (Impl (Edge (Var "u") (Var "y") f) (Eq (Var "x") (Var "u")))))
      (Snd m)) [v, e, e', p, q]

  val thm_card_less_eq_transitive = record 546 "thm_card_less_eq_transitive"
    (forallClasses ["A", "B", "C"] (Impl (CardLessEq A B) (Impl (CardLessEq B C) (CardLessEq A C))))
    (let
       val v = Var "v" and w = Var "w" and m = Var "m"
       fun via s t = ("m", TClass, And (Edge s m f) (Edge m t g))
       fun Via s t = Exists "m" TClass (#3 (via s t))
       val composite = lamClasses ["v", "w"] (Via v w)
       val mf = Var "mf" and mg = Var "mg"
       val goalAt = Exists "z" TClass (And (In z C) (Via x z))
       val total = lam "x" TClass (lam "hx" (In x A)
         (ExElim (mapTotal f A B mf x (Var "hx")) goalAt ("y", TClass, And (In y B) (Edge x y f)) "hy"
           (ExElim (mapTotal g B C mg y (Fst (Var "hy"))) goalAt ("z", TClass, And (In z C) (Edge y z g)) "hz"
             (ExIntro ("z", TClass, And (In z C) (Via x z)) z (both (In z C) (Via x z) (Fst (Var "hz"))
               (ExIntro (via x z) y (both (Edge x y f) (Edge y z g) (Snd (Var "hy")) (Snd (Var "hz")))))))))
       val n = Var "n"
       fun twoVias (s, t) (s', t') goal inner =
         lam "e" (Via s t) (lam "e'" (Via s' t') (ExElim (Var "e") goal (via s t) "hm"
           (ExElim (Var "e'") goal ("n", TClass, And (Edge s' n f) (Edge n t' g)) "hn" inner)))
       val single = lamClasses ["x", "y", "z"] (twoVias (x, y) (x, z) (Eq y z)
         (mapSingle g B C mg n y z
            (rewrite ("q", Edge (Var "q") y g) m n (mapSingle f A B mf x m n (Fst (Var "hm")) (Fst (Var "hn"))) (Snd (Var "hm")))
            (Snd (Var "hn"))))
       val injective = lamClasses ["y", "x", "u"] (twoVias (x, y) (u, y) (Eq x u)
         (mapInjective f mf x u n
            (rewrite ("q", Edge x (Var "q") f) m n (mapInjective g mg m n y (Snd (Var "hm")) (Snd (Var "hn"))) (Fst (Var "hm")))
            (Fst (Var "hn"))))
     in
       lamClasses ["A", "B", "C"] (lam "h" (CardLessEq A B) (lam "k" (CardLessEq B C)
         (openInjection h A B (CardLessEq A C) "f" "mf" (openInjection k B C (CardLessEq A C) "g" "mg"
           (cite thm_card_less_eq_by_relation [A, C, composite, total, single, injective])))))
     end)
  fun leTrans s t r p q = cite thm_card_less_eq_transitive [s, t, r, p, q]

  val thm_card_less_then_less_eq = record 547 "thm_card_less_then_less_eq"
    (forallClasses ["A", "B", "C"] (Impl (CardLess A B) (Impl (CardLessEq B C) (CardLess A C))))
    (lamClasses ["A", "B", "C"] (lam "h" (CardLess A B) (lam "k" (CardLessEq B C) (asT (CardLess A C) (lam "e" (CardLessEq C A)
      (App (asT (Not (CardLessEq B A)) h, leTrans B C A k (Var "e"))))))))
  val thm_card_less_eq_then_less = record 548 "thm_card_less_eq_then_less"
    (forallClasses ["A", "B", "C"] (Impl (CardLessEq A B) (Impl (CardLess B C) (CardLess A C))))
    (lamClasses ["A", "B", "C"] (lam "h" (CardLessEq A B) (lam "k" (CardLess B C) (asT (CardLess A C) (lam "e" (CardLessEq C A)
      (App (asT (Not (CardLessEq C B)) k, leTrans C A B (Var "e") h)))))))

  (* ---- Cantor's theorem ---- *)

  val thm_power_not_card_less_eq = record 550 "thm_power_not_card_less_eq"
    (Forall "A" TClass (Impl (IsSet A) (Not (CardLessEq (PowerOf A) A))))
    (let
       (* f maps the power of A into A; d = f(D) for D = {v in A | some w with f(w) = v and v not in w} *)
       val v = Var "v" and w = Var "w" and d = Var "d"
       val body = fn t => ("w", TClass, And (Edge w t f) (Not (In t w)))
       fun bad t = Exists "w" TClass (#3 (body t))
       val DD = Kappa "v" (And (In v A) (bad v))
       fun openD t p = Snd (asT (And (IsSet t) (And (In t A) (bad t))) p)
       val sub = asT (Subset DD A) (lam "z" TClass (lam "hz" (In z DD) (Fst (openD z (Var "hz")))))
       val setD = apply (Const "axm_heredity") [DD, A, both (Subset DD A) (IsSet A) sub (Var "hs")]
       val inPower = asT (In DD (PowerOf A)) (both (IsSet DD) (Subset DD A) setD sub)
       val falsum = Const "False"
       val m = Var "mf"
       val notIn = lam "e" (In d DD) (ExElim (Snd (openD d (Var "e"))) falsum (body d) "hw"
         (App (Snd (Var "hw"), rewrite ("q", In d (Var "q")) DD w
            (mapInjective f m DD w d (Snd (Var "hd")) (Fst (Var "hw"))) (Var "e"))))
       val member = inClass d DD (isSetBy d A (Fst (Var "hd"))) (both (In d A) (bad d) (Fst (Var "hd"))
         (ExIntro (body d) DD (both (Edge DD d f) (Not (In d DD)) (Snd (Var "hd")) notIn)))
     in
       lam "A" TClass (lam "hs" (IsSet A) (lam "h" (CardLessEq (PowerOf A) A)
         (openInjection h (PowerOf A) A falsum "f" "mf"
           (ExElim (mapTotal f (PowerOf A) A m DD inPower) falsum ("d", TClass, And (In d A) (Edge DD d f)) "hd"
             (App (notIn, member))))))
     end)

  val thm_set_card_less_than_power = record 551 "thm_set_card_less_than_power"
    (Forall "A" TClass (Impl (IsSet A) (CardLess A (PowerOf A))))
    (lam "A" TClass (lam "hs" (IsSet A) (asT (CardLess A (PowerOf A)) (cite thm_power_not_card_less_eq [A, Var "hs"]))))

  val thm_set_less_than_universal_class = record 552 "thm_set_less_than_universal_class"
    (Forall "A" TClass (Impl (IsSet A) (CardLess A UnivV)))
    (lam "A" TClass (lam "hs" (IsSet A) (cite thm_card_less_then_less_eq [A, PowerOf A, UnivV,
       cite thm_set_card_less_than_power [A, Var "hs"], cite thm_class_card_less_eq_universal_class [PowerOf A]])))

  (* ---- the ordinals of a universe ---- *)

  fun Preuniverse u = App (Const "ClassPreuniverse", u)
  fun UniverseOf u = App (Const "Universe", u)
  fun law name u = App (Const name, u)
  fun laws u p = asT (And (law "Trans" u) (And (law "Hereditary" u) (And (law "Powerful" u) (And (law "Pairful" u) (law "Tight" u))))) p
  fun preTrans u p = Fst (laws u p)
  fun prePower u p b hb = apply (asT (Forall "B" TClass (Impl (In B u) (In (PowerOf B) u))) (Fst (Snd (Snd (laws u p))))) [b, hb]
  fun preTight u p = Snd (Snd (Snd (Snd (laws u p))))
  fun universePre u p = Snd (asT (And (In Omega u) (Preuniverse u)) (Fst (asT (And (App (Const "ClassUniverse", u)) (IsSet u)) p)))
  fun universeSet u p = Snd (asT (And (App (Const "ClassUniverse", u)) (IsSet u)) p)

  val thm_universe_not_card_less_eq_member = record 553 "thm_universe_not_card_less_eq_member"
    (forallClasses ["U", "a"] (Impl (Preuniverse U) (Impl (In a U) (Not (CardLessEq U a)))))
    (lamClasses ["U", "a"] (lam "pre" (Preuniverse U) (lam "ha" (In a U) (lam "h" (CardLessEq U a)
      (cite thm_power_not_card_less_eq [a, isSetBy a U (Var "ha"),
         leTrans (PowerOf a) U a
           (leOfSubset (PowerOf a) U (apply (unfolded (Trans U) (preTrans U (Var "pre"))) [PowerOf a, prePower U (Var "pre") a (Var "ha")])) h])))))

  fun heightOf u = BinInter u On
  fun heightIn z u p q = asT (In z (heightOf u)) (both (In z u) (In z On) p q)
  fun heightOut z u p = asT (And (In z u) (In z On)) p

  val thm_universe_inter_on_is_ordinal = record 554 "thm_universe_inter_on_is_ordinal"
    (Forall "U" TClass (Impl (Trans U) (Ord (heightOf U))))
    (let val H = heightOf U
     in lam "U" TClass (lam "t" (Trans U) (asT (Ord H) (both (Trans H) (ForallIn "B" H (Trans B))
       (asT (Trans H) (lam "B" TClass (lam "k" (In B H) (asT (Subset B H) (lam "z" TClass (lam "hz" (In z B)
         (heightIn z U (transMember U (Var "t") B (Fst (heightOut B U k)) z (Var "hz"))
            (memberOn B (Snd (Snd (heightOut B U k))) z (Var "hz")))))))))
       (lam "B" TClass (lam "k" (In B H) (Fst (Snd (Snd (heightOut B U k)))))))))
     end)

  val thm_universe_inter_on_not_member = record 555 "thm_universe_inter_on_not_member"
    (Forall "U" TClass (Impl (Trans U) (Not (In (heightOf U) U))))
    (let val H = heightOf U
     in lam "U" TClass (lam "t" (Trans U) (lam "h" (In H U) (irreflexive H
          (heightIn H U h (inOn H (isSetBy H U h) (cite thm_universe_inter_on_is_ordinal [U, Var "t"])))))) end)

  (* tightness: a subclass of U that is not a member of U has the cardinality of U *)
  val thm_universe_card_less_eq_its_ordinals = record 556 "thm_universe_card_less_eq_its_ordinals"
    (Forall "U" TClass (Impl (Preuniverse U) (CardLessEq U (heightOf U))))
    (let
       val H = heightOf U
       val goal = CardLessEq U H
       val sub = asT (Subset H U) (lam "z" TClass (lam "hz" (In z H) (Fst (heightOut z U (Var "hz")))))
       val less = CardLess H U
       val notIn = Not (In H U)
       val tight = apply (asT (Forall "B" TClass (Impl (Subset B U)
           (And (Impl (Not (In B U)) (Not (CardLess B U))) (Impl (Not (CardLess B U)) (Not (In B U))))))
         (preTight U (Var "pre"))) [H, sub]
     in
       lam "U" TClass (lam "pre" (Preuniverse U) (byContradiction goal "n"
         (apply (Fst tight) [cite thm_universe_inter_on_not_member [U, preTrans U (Var "pre")], asT less (Var "n")])))
     end)

  val someUniverse = fn s => ("U", TClass, And (UniverseOf U) (In s U))
  fun inUniverse s hs goal inner = ExElim (apply (Const "axm_tarski_universes") [s, hs]) goal (someUniverse s) "hU" inner

  (* #8246: no ordinal that is a set dominates On *)
  val thm_ordinals_not_card_less_eq_ordinal = record 557 "thm_ordinals_not_card_less_eq_ordinal"
    (ForallIn "a" On (Not (CardLessEq On a)))
    (let
       val H = heightOf U
       val pre = universePre U (Fst (Var "hU"))
       val sub = asT (Subset H On) (lam "z" TClass (lam "hz" (In z H) (Snd (heightOut z U (Var "hz")))))
     in
       lam "a" TClass (lam "ha" (In a On) (lam "h" (CardLessEq On a) (inUniverse a (Fst (Var "ha")) (Const "False")
         (cite thm_universe_not_card_less_eq_member [U, a, pre, Snd (Var "hU"),
            leTrans U H a (cite thm_universe_card_less_eq_its_ordinals [U, pre]) (leTrans H On a (leOfSubset H On sub) h)]))))
     end)

  (* every set is dominated by an ordinal (the well-ordering theorem for sets, from the universes) *)
  fun boundOf k = ("a", TClass, And (In a On) (CardLessEq k a))
  fun Bounded k = Exists "a" TClass (#3 (boundOf k))
  val thm_set_card_less_eq_some_ordinal = record 558 "thm_set_card_less_eq_some_ordinal"
    (Forall "K" TClass (Impl (IsSet K) (Bounded K)))
    (let
       val H = heightOf U
       val pre = universePre U (Fst (Var "hU"))
       val sub = asT (Subset H U) (lam "z" TClass (lam "hz" (In z H) (Fst (heightOut z U (Var "hz")))))
       val setH = apply (Const "axm_heredity") [H, U, both (Subset H U) (IsSet U) sub (universeSet U (Fst (Var "hU")))]
       val subK = apply (unfolded (Trans U) (preTrans U pre)) [K, Snd (Var "hU")]
     in
       lam "K" TClass (lam "hs" (IsSet K) (inUniverse K (Var "hs") (Bounded K)
         (ExIntro (boundOf K) H (both (In H On) (CardLessEq K H)
            (inOn H setH (cite thm_universe_inter_on_is_ordinal [U, preTrans U pre]))
            (leTrans K U H (leOfSubset K U subK) (cite thm_universe_card_less_eq_its_ordinals [U, pre]))))))
     end)

  (* ---- the cardinality of a class ---- *)

  fun boundsOf k = Kappa "a" (And (In a On) (CardLessEq k a))
  fun inBounds y k hy le = inClass y (boundsOf k) (Fst hy) (both (In y On) (CardLessEq k y) hy le)
  fun aboveBounds z k = ForallIn "y" (boundsOf k) (In z y)
  fun cardParts z k p = (* p : z in |k| *) asT (And (In z On) (And (IsSet z) (aboveBounds z k))) p
  fun belowBound z k p y hy le = apply (Snd (Snd (cardParts z k p))) [y, inBounds y k hy le]
  (* inner : z in y under y, hy : y in On and le : k <= y *)
  fun inCardOf z k hz inner =
    asT (In z (CardOf k)) (both (In z On) (And (IsSet z) (aboveBounds z k)) hz (both (IsSet z) (aboveBounds z k) (Fst hz)
      (lam "y" TClass (lam "hb" (In y (boundsOf k))
        (apply (lam "hy" (In y On) (lam "le" (CardLessEq k y) inner))
          [Fst (Snd (asT (And (IsSet y) (And (In y On) (CardLessEq k y))) (Var "hb"))),
           Snd (Snd (asT (And (IsSet y) (And (In y On) (CardLessEq k y))) (Var "hb")))])))))
  (* equal by two inclusions *)
  fun byInclusions s t p q = byExtensionality s t (lam "z" TClass (asT (Iff (In z s) (In z t))
    (Pair (lam "hz" (In z s) (useSubset s t p z (Var "hz")), lam "hz" (In z t) (useSubset t s q z (Var "hz"))))))

  val thm_cardinality_without_ordinal_bound = record 560 "thm_cardinality_without_ordinal_bound"
    (Forall "K" TClass (Impl (ForallIn "a" On (Not (CardLessEq K a))) (Eq (CardOf K) On)))
    (lam "K" TClass (lam "no" (ForallIn "a" On (Not (CardLessEq K a)))
      (byExtensionality (CardOf K) On (lam "z" TClass (asT (Iff (In z (CardOf K)) (In z On)) (Pair (
         lam "hz" (In z (CardOf K)) (Fst (cardParts z K (Var "hz"))),
         lam "hz" (In z On) (inCardOf z K (Var "hz") (exFalso (In z y) (apply (Var "no") [y, Var "hy", Var "le"]))))))))))

  val thm_cardinality_of_ordinals = record 561 "thm_cardinality_of_ordinals" (Eq (CardOf On) On)
    (cite thm_cardinality_without_ordinal_bound [On, #proofProgram thm_ordinals_not_card_less_eq_ordinal])

  val thm_cardinality_of_universal_class = record 562 "thm_cardinality_of_universal_class" (Eq (CardOf UnivV) On)
    (cite thm_cardinality_without_ordinal_bound [UnivV, lam "a" TClass (lam "ha" (In a On)
       (asT (Not (CardLessEq UnivV a)) (cite thm_set_less_than_universal_class [a, Fst (Var "ha")])))])

  val thm_ordinals_is_cardinal = record 563 "thm_ordinals_is_cardinal" (Card On)
    (asT (Card On) (ExIntro ("K", TClass, Eq (CardOf K) On) On (#proofProgram thm_cardinality_of_ordinals)))

  val thm_cardinality_is_ordinal = record 564 "thm_cardinality_is_ordinal"
    (Forall "K" TClass (Ord (CardOf K)))
    (let
       val N = CardOf K
       val trans = lam "B" TClass (lam "k" (In B N) (asT (Subset B N) (lam "z" TClass (lam "hz" (In z B)
         (inCardOf z K (memberOn B (Snd (Fst (cardParts B K k))) z (Var "hz"))
           (transMember y (Fst (Snd (Var "hy"))) B (belowBound B K k y (Var "hy") (Var "le")) z (Var "hz")))))))
     in
       lam "K" TClass (asT (Ord N) (both (Trans N) (ForallIn "B" N (Trans B)) (asT (Trans N) trans)
         (lam "B" TClass (lam "k" (In B N) (Fst (Snd (Fst (cardParts B K k))))))))
     end)

  val thm_cardinality_monotone = record 565 "thm_cardinality_monotone"
    (forallClasses ["A", "B"] (Impl (CardLessEq A B) (Subset (CardOf A) (CardOf B))))
    (lamClasses ["A", "B"] (lam "h" (CardLessEq A B) (asT (Subset (CardOf A) (CardOf B)) (lam "z" TClass (lam "hz" (In z (CardOf A))
      (inCardOf z B (Fst (cardParts z A (Var "hz")))
        (belowBound z A (Var "hz") y (Var "hy") (leTrans A B y h (Var "le")))))))))

  val thm_equinumerous_classes_same_cardinality = record 566 "thm_equinumerous_classes_same_cardinality"
    (forallClasses ["A", "B"] (Impl (CardLessEq A B) (Impl (CardLessEq B A) (Eq (CardOf A) (CardOf B)))))
    (lamClasses ["A", "B"] (lam "h" (CardLessEq A B) (lam "k" (CardLessEq B A)
      (byInclusions (CardOf A) (CardOf B) (cite thm_cardinality_monotone [A, B, h]) (cite thm_cardinality_monotone [B, A, k])))))

  val thm_cardinality_below_ordinal_bound = record 567 "thm_cardinality_below_ordinal_bound"
    (forallClasses ["K", "a"] (Impl (In a On) (Impl (CardLessEq K a) (Subset (CardOf K) a))))
    (lamClasses ["K", "a"] (lam "ha" (In a On) (lam "h" (CardLessEq K a) (asT (Subset (CardOf K) a) (lam "z" TClass (lam "hz" (In z (CardOf K))
      (belowBound z K (Var "hz") a (Var "ha") h)))))))

  val attained = fn k => And (In (CardOf k) On) (CardLessEq k (CardOf k))
  val thm_cardinality_is_least_bound = record 568 "thm_cardinality_is_least_bound"
    (Forall "K" TClass (Impl (Bounded K) (attained K)))
    (let
       val S = boundsOf K and N = CardOf K and m = Var "m"
       fun parts t p = Snd (asT (And (IsSet t) (And (In t On) (CardLessEq K t))) p)
       val subS = asT (Subset S On) (lam "x" TClass (lam "hx" (In x S) (Fst (parts x (Var "hx")))))
       val some = ExElim (Var "h") (Exists "x" TClass (In x S)) (boundOf K) "ha"
         (ExIntro ("x", TClass, In x S) a (inBounds a K (Fst (Var "ha")) (Snd (Var "ha"))))
       val hm = Var "hm"
       val onM = Fst (parts m (Fst hm)) and leM = Snd (parts m (Fst hm))
       val below = cite thm_cardinality_below_ordinal_bound [K, m, onM, leM]
       val above = asT (Subset m N) (lam "z" TClass (lam "hz" (In z m) (inCardOf z K (memberOn m (Snd onM) z (Var "hz"))
         (useSubset m y (apply (Snd hm) [y, inBounds y K (Var "hy") (Var "le")]) z (Var "hz")))))
       val same = eqSym N m (byInclusions N m below above)
       val goalAt = fn t => And (In t On) (CardLessEq K t)
     in
       lam "K" TClass (lam "h" (Bounded K) (ExElim (cite thm_least_ordinal [S, subS, some]) (attained K)
         ("m", TClass, And (In m S) (ForallIn "y" S (Subset m y))) "hm"
         (rewrite ("q", goalAt (Var "q")) m N same (both (In m On) (CardLessEq K m) onM leM))))
     end)

  val thm_set_card_less_eq_own_cardinality = record 569 "thm_set_card_less_eq_own_cardinality"
    (Forall "K" TClass (Impl (IsSet K) (attained K)))
    (lam "K" TClass (lam "hs" (IsSet K) (cite thm_cardinality_is_least_bound [K, cite thm_set_card_less_eq_some_ordinal [K, Var "hs"]])))

  (* ---- cardinals ---- *)

  val thm_cardinality_idempotent = record 570 "thm_cardinality_idempotent"
    (Forall "K" TClass (Eq (CardOf (CardOf K)) (CardOf K)))
    (let
       val N = CardOf K
       val goal = Eq (CardOf N) N
       val at = cite thm_cardinality_is_least_bound [K, Var "b"]
       val bounded = byInclusions (CardOf N) N
         (cite thm_cardinality_below_ordinal_bound [N, N, Fst at, cite thm_card_less_eq_reflexive [N]])
         (cite thm_cardinality_monotone [K, N, Snd at])
       val isOn = cite thm_cardinality_without_ordinal_bound [K, lam "a" TClass (lam "ha" (In a On) (lam "le" (CardLessEq K a)
         (App (Var "nb", ExIntro (boundOf K) a (both (In a On) (CardLessEq K a) (Var "ha") (Var "le"))))))]
       val unbounded = rewrite ("q", Eq (CardOf (Var "q")) (Var "q")) On N (eqSym N On isOn) (#proofProgram thm_cardinality_of_ordinals)
     in
       lam "K" TClass (byContradiction goal "n" (App (lam "nb" (Not (Bounded K)) (App (Var "n", unbounded)),
         lam "b" (Bounded K) (App (Var "n", bounded)))))
     end)

  val k = Var "k" and j = Var "j"
  val thm_cardinal_iff_own_cardinality = record 571 "thm_cardinal_iff_own_cardinality"
    (Forall "k" TClass (Iff (Card k) (Eq (CardOf k) k)))
    (lam "k" TClass (asT (Iff (Card k) (Eq (CardOf k) k)) (Pair (
      lam "h" (Card k) (ExElim (asT (Exists "K" TClass (Eq (CardOf K) k)) h) (Eq (CardOf k) k) ("K", TClass, Eq (CardOf K) k) "e"
        (rewrite ("q", Eq (CardOf (Var "q")) (Var "q")) (CardOf K) k (Var "e") (cite thm_cardinality_idempotent [K]))),
      lam "h" (Eq (CardOf k) k) (asT (Card k) (ExIntro ("K", TClass, Eq (CardOf K) k) k h))))))
  fun ownCard t p = App (Fst (cite thm_cardinal_iff_own_cardinality [t]), p)
  fun isCardinal t p = App (Snd (cite thm_cardinal_iff_own_cardinality [t]), p)

  val thm_cardinality_is_cardinal = record 572 "thm_cardinality_is_cardinal"
    (Forall "K" TClass (Card (CardOf K)))
    (lam "K" TClass (isCardinal (CardOf K) (cite thm_cardinality_idempotent [K])))

  val thm_cardinal_is_ordinal = record 573 "thm_cardinal_is_ordinal"
    (Forall "k" TClass (Impl (Card k) (Ord k)))
    (lam "k" TClass (lam "h" (Card k) (rewrite ("q", Ord (Var "q")) (CardOf k) k (ownCard k h) (cite thm_cardinality_is_ordinal [k]))))

  fun initial t = ForallIn "b" t (Not (CardLessEq t b))
  val thm_cardinal_is_initial_ordinal = record 574 "thm_cardinal_is_initial_ordinal"
    (Forall "k" TClass (Impl (Card k) (initial k)))
    (lam "k" TClass (lam "h" (Card k) (lam "b" TClass (lam "hb" (In b k) (lam "le" (CardLessEq k b)
      (irreflexive b (useSubset (CardOf k) b
         (cite thm_cardinality_below_ordinal_bound [k, b, memberOn k (cite thm_cardinal_is_ordinal [k, h]) b (Var "hb"), Var "le"]) b
         (rewrite ("q", In b (Var "q")) k (CardOf k) (eqSym (CardOf k) k (ownCard k h)) (Var "hb")))))))))

  val thm_initial_ordinal_is_cardinal = record 575 "thm_initial_ordinal_is_cardinal"
    (let val a = Var "c" in Forall "c" TClass (Impl (Ord a) (Impl (initial a) (Card a))) end)
    (let
       val a = Var "c"  (* boundsOf binds the name a *)
       val small = isCardinal a (byInclusions (CardOf a) a
         (cite thm_cardinality_below_ordinal_bound [a, a, Var "on", cite thm_card_less_eq_reflexive [a]])
         (asT (Subset a (CardOf a)) (lam "z" TClass (lam "hz" (In z a)
           (inCardOf z a (memberOn a (Var "o") z (Var "hz"))
             (compareOrdinals z y (memberOn a (Var "o") z (Var "hz")) (Var "hy") (In z y)
               (Var "c1")
               (exFalso (In z y) (apply (Var "i") [z, Var "hz", rewrite ("q", CardLessEq a (Var "q")) y z (eqSym z y (Var "c3")) (Var "le")]))
               (exFalso (In z y) (apply (Var "i") [y, transMember a (Fst (Var "o")) z (Var "hz") y (Var "c4"), Var "le"]))))))))
     in
       lam "c" TClass (lam "o" (Ord a) (lam "i" (initial a)
         (orElim (In a On) (Eq a On) (cite thm_ordinal_class_is_ordinal_or_on [a, Var "o"]) (Card a)
           (lam "on" (In a On) small)
           (lam "e" (Eq a On) (rewrite ("q", Card (Var "q")) On a (eqSym a On (Var "e")) (#proofProgram thm_ordinals_is_cardinal))))))
     end)

  val allCardinals = ForallIn "k" A (Card k)
  val thm_union_of_cardinals_is_cardinal = record 576 "thm_union_of_cardinals_is_cardinal"
    (Forall "A" TClass (Impl allCardinals (Card (UnionOf A))))
    (let
       val S = UnionOf A
       fun member t = ("y", TClass, And (In y A) (In t y))
       val cardY = apply h [y, Fst (Var "hy")]
       val ords = lam "y" TClass (lam "hy" (In y A) (cite thm_cardinal_is_ordinal [y, apply h [y, Var "hy"]]))
       val sub = asT (Subset y S) (lam "z" TClass (lam "hz" (In z y) (asT (In z S) (ExIntro (member z) y (both (In y A) (In z y) (Fst (Var "hy")) (Var "hz"))))))
     in
       lam "A" TClass (lam "h" allCardinals (cite thm_initial_ordinal_is_cardinal [S,
         cite thm_big_union_of_ordinals [A, ords],
         lam "b" TClass (lam "hb" (In b S) (lam "le" (CardLessEq S b)
           (ExElim (asT (Exists "y" TClass (#3 (member b))) (Var "hb")) (Const "False") (member b) "hy"
             (cite thm_cardinal_is_initial_ordinal [y, cardY, b, Snd (Var "hy"), leTrans y S b (leOfSubset y S sub) (Var "le")]))))]))
     end)

  val larger = ("k", TClass, And (And (In k On) (Card k)) (In a k))
  val thm_cardinals_unbounded = record 577 "thm_cardinals_unbounded"
    (ForallIn "a" On (Exists "k" TClass (#3 larger)))
    (let
       val q = PowerOf a
       val N = CardOf q
       val at = cite thm_set_card_less_eq_own_cardinality [q, apply (Const "axm_exponent") [a, Fst (Var "ha")]]
       val above = orElim (Subset N a) (In a N) (subsetOrMember N a (Fst at) (Var "ha")) (In a N)
         (lam "l" (Subset N a) (exFalso (In a N) (cite thm_power_not_card_less_eq [a, Fst (Var "ha"),
            leTrans q N a (Snd at) (leOfSubset N a (Var "l"))])))
         (lam "r" (In a N) (Var "r"))
     in
       lam "a" TClass (lam "ha" (In a On) (ExIntro larger N (both (And (In N On) (Card N)) (In a N)
         (both (In N On) (Card N) (Fst at) (cite thm_cardinality_is_cardinal [q])) above)))
     end)

  (* ---- induction on cardinals ---- *)

  val cardinalStep = ForallIn "k" On (Impl (Card k) (Impl (ForallIn "j" k (Impl (Card j) (App (P, j)))) (App (P, k))))
  val thm_cardinal_induction = record 578 "thm_cardinal_induction"
    (Forall "P" classPredicate (Impl cardinalStep (ForallIn "k" On (Impl (Card k) (App (P, k))))))
    (lam "P" classPredicate (lam "H" cardinalStep
      (cite thm_transfinite_induction [lam "w" TClass (Impl (Card (Var "w")) (App (P, Var "w"))),
        lam "a" TClass (lam "ha" (In a On) (lam "ih" (ForallIn "b" a (Impl (Card b) (App (P, b)))) (lam "c" (Card a)
          (apply (Var "H") [a, Var "ha", Var "c", Var "ih"]))))])))

  val leastCardinal = ExistsIn "m" A (ForallIn "y" A (CardLessEq (Var "m") y))
  val thm_least_cardinality_among_ordinals = record 579 "thm_least_cardinality_among_ordinals"
    (Forall "A" TClass (Impl (Subset A On) (Impl (Exists "x" TClass (In x A)) leastCardinal)))
    (let val m = Var "m"
     in lam "A" TClass (lam "s" (Subset A On) (lam "h" (Exists "x" TClass (In x A))
       (ExElim (cite thm_least_ordinal [A, Var "s", h]) leastCardinal ("m", TClass, And (In m A) (ForallIn "y" A (Subset m y))) "hm"
         (ExIntro ("m", TClass, And (In m A) (ForallIn "y" A (CardLessEq m y))) m (both (In m A) (ForallIn "y" A (CardLessEq m y)) (Fst (Var "hm"))
           (lam "y" TClass (lam "hy" (In y A) (leOfSubset m y (apply (Snd (Var "hm")) [y, Var "hy"])))))))))
     end)

  (* ---- the cardinality of a universe ---- *)

  val thm_cardinality_of_universe = record 580 "thm_cardinality_of_universe"
    (Forall "U" TClass (Impl (UniverseOf U) (Eq (CardOf U) (heightOf U))))
    (let
       val H = heightOf U
       val pre = universePre U (Var "hu")
       val sub = asT (Subset H U) (lam "z" TClass (lam "hz" (In z H) (Fst (heightOut z U (Var "hz")))))
       val setH = apply (Const "axm_heredity") [H, U, both (Subset H U) (IsSet U) sub (universeSet U (Var "hu"))]
       val onH = inOn H setH (cite thm_universe_inter_on_is_ordinal [U, preTrans U pre])
       fun no t ht le = cite thm_universe_not_card_less_eq_member [U, t, pre, ht, le]
       val zU = Fst (heightOut z U (Var "hz")) and zOn = Snd (heightOut z U (Var "hz"))
     in
       lam "U" TClass (lam "hu" (UniverseOf U) (byInclusions (CardOf U) H
         (cite thm_cardinality_below_ordinal_bound [U, H, onH, cite thm_universe_card_less_eq_its_ordinals [U, pre]])
         (asT (Subset H (CardOf U)) (lam "z" TClass (lam "hz" (In z H) (inCardOf z U zOn
           (compareOrdinals z y zOn (Var "hy") (In z y)
             (Var "c1")
             (exFalso (In z y) (no z zU (rewrite ("q", CardLessEq U (Var "q")) y z (eqSym z y (Var "c3")) (Var "le"))))
             (exFalso (In z y) (no y (transMember U (preTrans U pre) z zU y (Var "c4")) (Var "le"))))))))))
     end)

  (* ---- omega is a cardinal ---- *)

  val n = Var "n"
  val omegaIsInductive = App (App (Const "pst_ind_elim", Omega), #proofProgram thm_46_omega_ind)
  val zeroInOmega = Fst omegaIsInductive
  fun successorInOmega k hk = apply (Snd omegaIsInductive) [k, hk]
  fun emptyElim goal k p = exFalso goal (apply (Const "pst_empty_no_elements") [k, p])
  (* e : k + 1 = 0, for k in omega *)
  fun successorNotZero goal k hk e =
    emptyElim goal k (rewrite ("q", In k (Var "q")) (Successor k) EmptySet e (inSuccSelf k (isSetBy k Omega hk)))

  (* Let f inject omega into n + 1. Send k to f(k + 1), but to f(0) if f(k + 1) = n. These values
     are members of n, and the new map is again injective. *)
  val thm_omega_injection_shrinks = record 581 "thm_omega_injection_shrinks"
    (Forall "n" TClass (Impl (CardLessEq Omega (Successor n)) (CardLessEq Omega n)))
    (let
       val N = Successor n
       fun other k y = And (Edge (Successor k) y f) (Not (Eq y n))
       fun last k y = And (Edge (Successor k) n f) (Edge EmptySet y f)
       fun shifted k y = And (In k Omega) (Or (other k y) (last k y))
       val shift = lamClasses ["v", "w"] (shifted (Var "v") (Var "w"))
       val mf = Var "mf" and hx = Var "hx"
       fun total e he = mapTotal f Omega N mf e he
       fun single e v w p q = mapSingle f Omega N mf e v w p q
       fun injective e e' v p q = mapInjective f mf e e' v p q
       fun split k y p goal (l, atOther) (r, atLast) =
         orElim (other k y) (last k y) (Snd p) goal (lam l (other k y) atOther) (lam r (last k y) atLast)
       val goal = Exists "y" TClass (And (In y n) (shifted x y))
       fun value t ht left p = ExIntro ("y", TClass, And (In y n) (shifted x y)) t
         (both (In t n) (shifted x t) ht (both (In x Omega) (Or (other x t) (last x t)) hx (orIntro (other x t) (last x t) left p)))
       val toLast = rewrite ("q", Edge (Successor x) (Var "q") f) y n (Snd (Var "s2")) (Snd (Var "hy"))
       val isTotal = lam "x" TClass (lam "hx" (In x Omega)
         (ExElim (total (Successor x) (successorInOmega x hx)) goal ("y", TClass, And (In y N) (Edge (Successor x) y f)) "hy"
           (succElim y n (Fst (Var "hy")) goal
             (value y (Var "s1") true (both (Edge (Successor x) y f) (Not (Eq y n)) (Snd (Var "hy"))
               (lam "e" (Eq y n) (irreflexive n (rewrite ("q", In (Var "q") n) y n (Var "e") (Var "s1"))))))
             (ExElim (total EmptySet zeroInOmega) goal ("z", TClass, And (In z N) (Edge EmptySet z f)) "hz"
               (succElimWith ("t1", "t2") z n (Fst (Var "hz")) goal
                 (value z (Var "t1") false (both (Edge (Successor x) n f) (Edge EmptySet z f) toLast (Snd (Var "hz"))))
                 (successorNotZero goal x hx (injective (Successor x) EmptySet n toLast
                   (rewrite ("q", Edge EmptySet (Var "q") f) z n (Snd (Var "t2")) (Snd (Var "hz"))))))))))
       val e1 = Var "e1" and e2 = Var "e2" and l1 = Var "l1" and l2 = Var "l2" and r1 = Var "r1" and r2 = Var "r2"
       val isSingle = lamClasses ["x", "y", "z"] (lam "e1" (shifted x y) (lam "e2" (shifted x z)
         (split x y e1 (Eq y z)
           ("l1", split x z e2 (Eq y z)
             ("l2", single (Successor x) y z (Fst l1) (Fst l2))
             ("r2", exFalso (Eq y z) (App (Snd l1, single (Successor x) y n (Fst l1) (Fst r2)))))
           ("r1", split x z e2 (Eq y z)
             ("l2", exFalso (Eq y z) (App (Snd l2, single (Successor x) z n (Fst l2) (Fst r1))))
             ("r2", single EmptySet y z (Snd r1) (Snd r2))))))
       val same = Eq x u
       fun equalInputs v p q = cite thm_successor_injective [x, u, isSetBy x Omega (Fst e1), isSetBy u Omega (Fst e2),
         injective (Successor x) (Successor u) v p q]
       val isInjective = lamClasses ["y", "x", "u"] (lam "e1" (shifted x y) (lam "e2" (shifted u y)
         (split x y e1 same
           ("l1", split u y e2 same
             ("l2", equalInputs y (Fst l1) (Fst l2))
             ("r2", successorNotZero same x (Fst e1) (injective (Successor x) EmptySet y (Fst l1) (Snd r2))))
           ("r1", split u y e2 same
             ("l2", successorNotZero same u (Fst e2) (injective (Successor u) EmptySet y (Fst l2) (Snd r1)))
             ("r2", equalInputs n (Fst r1) (Fst r2))))))
     in
       lam "n" TClass (lam "h" (CardLessEq Omega N) (openInjection (Var "h") Omega N (CardLessEq Omega n) "f" "mf"
         (cite thm_card_less_eq_by_relation [Omega, n, shift, isTotal, isSingle, isInjective])))
     end)

  val thm_omega_not_card_less_eq_member = record 582 "thm_omega_not_card_less_eq_member"
    (ForallIn "n" Omega (Not (CardLessEq Omega n)))
    (let
       fun good k = And (In k Omega) (Not (CardLessEq Omega k))
       val Y = Kappa "n" (good n)
       fun inY k hk p = inClass k Y (isSetBy k Omega hk) (both (In k Omega) (Not (CardLessEq Omega k)) hk p)
       fun partsY k p = Snd (asT (And (IsSet k) (good k)) p)
       val atZero = inY EmptySet zeroInOmega (lam "h" (CardLessEq Omega EmptySet)
         (openInjection (Var "h") Omega EmptySet (Const "False") "f" "mf"
           (ExElim (mapTotal f Omega EmptySet (Var "mf") EmptySet zeroInOmega) (Const "False")
             ("y", TClass, And (In y EmptySet) (Edge EmptySet y f)) "hy"
             (emptyElim (Const "False") y (Fst (Var "hy"))))))
       val atSuccessor = lam "y" TClass (lam "hy" (In y Y)
         (inY (Successor y) (successorInOmega y (Fst (partsY y (Var "hy")))) (lam "h" (CardLessEq Omega (Successor y))
           (App (Snd (partsY y (Var "hy")), cite thm_omega_injection_shrinks [y, Var "h"])))))
       val inductive = apply (Const "pst_ind_intro") [Y, Pair (atZero, atSuccessor)]
     in
       lam "n" TClass (lam "hn" (In n Omega)
         (Snd (partsY n (apply (Fst (App (#proofProgram def_44_omega, n))) [Var "hn", Y, inductive]))))
     end)

  val thm_cardinality_of_omega = record 583 "thm_cardinality_of_omega" (Eq (CardOf Omega) Omega)
    (let
       val ordOmega = #proofProgram thm_48_ord_omega
       fun no k hk p = apply (#proofProgram thm_omega_not_card_less_eq_member) [k, hk, p]
       val zOn = memberOn Omega ordOmega z (Var "hz")
     in
       byInclusions (CardOf Omega) Omega
         (cite thm_cardinality_below_ordinal_bound [Omega, Omega, #proofProgram thm_49_omega_in_on, cite thm_card_less_eq_reflexive [Omega]])
         (asT (Subset Omega (CardOf Omega)) (lam "z" TClass (lam "hz" (In z Omega) (inCardOf z Omega zOn
           (compareOrdinals z y zOn (Var "hy") (In z y)
             (Var "c1")
             (exFalso (In z y) (no z (Var "hz") (rewrite ("q", CardLessEq Omega (Var "q")) y z (eqSym z y (Var "c3")) (Var "le"))))
             (exFalso (In z y) (no y (transMember Omega (Fst ordOmega) z (Var "hz") y (Var "c4")) (Var "le"))))))))
     end)

  val thm_omega_card = record 52 "thm_omega_card" (Card Omega)
    (asT (Card Omega) (ExIntro ("K", TClass, Eq (CardOf K) Omega) Omega (#proofProgram thm_cardinality_of_omega)))

  val cardinalRecords : TheoremRecord list = [
    thm_relation_graph_edge, thm_rel_converse_edge, thm_106_dunaev_rel_inverse_involutive,
    thm_card_less_eq_by_relation, thm_subclass_implies_card_less_eq,
    thm_card_less_eq_reflexive, thm_empty_class_card_less_eq, thm_class_card_less_eq_universal_class,
    thm_card_less_eq_transitive, thm_card_less_then_less_eq, thm_card_less_eq_then_less,
    thm_power_not_card_less_eq, thm_set_card_less_than_power, thm_set_less_than_universal_class,
    thm_universe_not_card_less_eq_member, thm_universe_inter_on_is_ordinal,
    thm_universe_inter_on_not_member, thm_universe_card_less_eq_its_ordinals,
    thm_ordinals_not_card_less_eq_ordinal, thm_set_card_less_eq_some_ordinal,
    thm_cardinality_without_ordinal_bound, thm_cardinality_of_ordinals,
    thm_cardinality_of_universal_class, thm_ordinals_is_cardinal, thm_cardinality_is_ordinal,
    thm_cardinality_monotone, thm_equinumerous_classes_same_cardinality,
    thm_cardinality_below_ordinal_bound, thm_cardinality_is_least_bound,
    thm_set_card_less_eq_own_cardinality, thm_cardinality_idempotent,
    thm_cardinal_iff_own_cardinality, thm_cardinality_is_cardinal, thm_cardinal_is_ordinal,
    thm_cardinal_is_initial_ordinal, thm_initial_ordinal_is_cardinal,
    thm_union_of_cardinals_is_cardinal, thm_cardinals_unbounded, thm_cardinal_induction,
    thm_least_cardinality_among_ordinals, thm_cardinality_of_universe,
    thm_omega_injection_shrinks, thm_omega_not_card_less_eq_member, thm_cardinality_of_omega,
    thm_omega_card
  ]

end;
