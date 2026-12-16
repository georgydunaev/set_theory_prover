(**
  set_theory_prover/program/mktd3/library/library_families.ML
  The graph model of dependent products (PiGraph).
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryFamilies =
struct

  open LibraryRecursion

  (* [WHY] #8157: Fst/Snd do not unfold a membership definition; a hypothesis
     h : f in PiGraph(B) is first ascribed its unfolded type by a typed let (as def_universal_class does
     for V), after which its four components can be projected. *)
  fun piGraphUnfolded (b : Term) (f : Term) : Term =
    let
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val pure = Forall "p" TClass (Impl (In (Var "p") f)
        (Exists "x" TClass (Exists "y" TClass
          (And (Id (TClass, Var "p", dp (Var "x") (Var "y")))
               (And (In (Var "x") (dom b)) (In (Var "y") (valOf b (Var "x"))))))))
      val total = Forall "x" TClass (Impl (In (Var "x") (dom b))
        (Exists "y" TClass (In (dp (Var "x") (Var "y")) f)))
    in
      And (IsSet f) (And pure (And total (App (Const "Func", f))))
    end
  fun asPiGraph (b : Term) (f : Term) (h : Term) : Term =
    Let ("_pg", piGraphUnfolded b f, h, Var "_pg")

  (* The empty graph is a section exactly when the index domain is empty.
     Totality forces a graph entry for every index, even on an empty fibre. *)
  val thm_315_pigraph_empty_domain : TheoremRecord =
    let
      val b = Var "F"
      fun dom t = App (Const "Dom", t)
      fun valOf f x = App (App (Const "ValOf", f), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val domain = dom b
      val emptyDomain = Eq domain EmptySet
      val section = In EmptySet (App (Const "PiGraph", b))
      fun noElem z h = App (App (Const "pst_empty_no_elements", z), h)
      fun exFalso prop h = App (App (Const "pst_false_elim", prop), h)
      val pureGoal =
        Exists "x" TClass (Exists "y" TClass
          (And (Id (TClass, Var "p", dp (Var "x") (Var "y")))
               (And (In (Var "x") (dom b)) (In (Var "y") (valOf b (Var "x"))))))
      val totalGoal = Exists "y" TClass (In (dp (Var "x") (Var "y")) EmptySet)
      val x = Var "x"
      val impossiblePair = ExElim (App (App (Var "total", x), Var "hx"))
        (In x EmptySet) ("y", TClass, In (dp x (Var "y")) EmptySet) "entry"
        (exFalso (In x EmptySet) (noElem (dp x (Var "y")) (Var "entry")))
      val totalType = Forall "x" TClass (Impl (In x domain) totalGoal)
      val forward = Lam ("section", section,
        Let ("total", totalType, Fst (Snd (Snd (asPiGraph b EmptySet (Var "section")))),
          App (App (App (Const "axm_extensionality", domain), EmptySet),
            Lam ("x", TClass, Pair (Lam ("hx", In x domain, impossiblePair),
              Lam ("hx", In x EmptySet, exFalso (In x domain) (noElem x (Var "hx"))))))))
      val inEmpty = Transport (TClass, Lam ("D", TClass, In x (Var "D")),
                               domain, EmptySet, Var "empty", Var "hx")
      val backward = Lam ("empty", emptyDomain,
            Pair (Const "pst_empty_set",
              Pair (Lam ("p", TClass, Lam ("hp", In (Var "p") EmptySet,
                      exFalso pureGoal (noElem (Var "p") (Var "hp")))),
                Pair (Lam ("x", TClass, Lam ("hx", In (Var "x") (dom b),
                        exFalso totalGoal (noElem x inEmpty))),
                  (* Func(EmptySet): forall x y z. ((x,y) in 0 /\ (x,z) in 0) -> y = z *)
                  Lam ("x", TClass, Lam ("y", TClass, Lam ("z", TClass,
                    Lam ("h", And (In (dp (Var "x") (Var "y")) EmptySet)
                                  (In (dp (Var "x") (Var "z")) EmptySet),
                      exFalso (Id (TClass, Var "y", Var "z"))
                        (noElem (dp (Var "x") (Var "y")) (Fst (Var "h")))))))))))
    in {
      id = 315,
      name = "thm_pigraph_empty_domain",
      statement = Forall "F" TClass (Iff section emptyDomain),
      proofProgram = Lam ("F", TClass, Pair (forward, backward))
    } end

  (* 316. #8157 PiGraph elimination: a member of PiGraph(F) is a set and single-valued.
          forall F f. f in PiGraph(F) -> (Set(f) /\ Func(f)) *)
  val thm_316_pigraph_set_func : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val memb = In (Var "f") (App (Const "PiGraph", Var "F"))
    in {
      id = 316,
      name = "thm_pigraph_set_func",
      statement =
        Forall "F" TClass (Forall "f" TClass
          (Impl memb (And (IsSet (Var "f")) (App (Const "Func", Var "f"))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("h", memb,
          Pair (Fst hPG, Snd (Snd (Snd hPG))))))
    } end

  (* 317. #8157 PiGraph application (totality): every x in Dom(F) has a value in f.
          forall F f x. f in PiGraph(F) -> x in Dom(F) -> exists y. (x, y)_D in f *)
  val thm_317_pigraph_total : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val memb = In (Var "f") (App (Const "PiGraph", Var "F"))
      val inDom = In (Var "x") (App (Const "Dom", Var "F"))
      val hasVal = Exists "y" TClass
        (In (App (App (Const "DOPair", Var "x"), Var "y")) (Var "f"))
    in {
      id = 317,
      name = "thm_pigraph_total",
      statement =
        Forall "F" TClass (Forall "f" TClass (Forall "x" TClass
          (Impl memb (Impl inDom hasVal)))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("x", TClass,
          Lam ("h", memb, Lam ("hx", inDom,
            App (App (Fst (Snd (Snd hPG)), Var "x"), Var "hx"))))))
    } end

  (* 318. #8157 PiGraph introduction: a set graph that is pure (all members Dunaev pairs (x, y)
          with x in Dom(F), y in F(x)), total on Dom(F) and single-valued belongs to PiGraph(F). *)
  val thm_318_pigraph_intro : TheoremRecord =
    let
      val b = Var "F"
      val f = Var "f"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val pure = Forall "p" TClass (Impl (In (Var "p") f)
        (Exists "x" TClass (Exists "y" TClass
          (And (Id (TClass, Var "p", dp (Var "x") (Var "y")))
               (And (In (Var "x") (dom b)) (In (Var "y") (valOf b (Var "x"))))))))
      val total = Forall "x" TClass (Impl (In (Var "x") (dom b))
        (Exists "y" TClass (In (dp (Var "x") (Var "y")) f)))
      val func = App (Const "Func", f)
    in {
      id = 318,
      name = "thm_pigraph_intro",
      statement =
        Forall "F" TClass (Forall "f" TClass
          (Impl (IsSet f) (Impl pure (Impl total (Impl func
            (In f (App (Const "PiGraph", b)))))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass,
          Lam ("hs", IsSet f, Lam ("hp", pure, Lam ("ht", total, Lam ("hf", func,
            Pair (Var "hs", Pair (Var "hp", Pair (Var "ht", Var "hf")))))))))
    } end

  (* 319. #8157 PiGraph value law: a pair (a, b)_D in a member f of PiGraph(F) has a in Dom(F)
          and b in F(a).  Purity gives (a, b)_D = (x1, y1)_D with x1 in Dom(F), y1 in F(x1);
          injectivity (thm_dunaev_pair_injectivity) and transport carry this back to a and b. *)
  val thm_319_pigraph_value : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val bB = Var "F"
      val f = Var "f"
      val a = Var "a"
      val b = Var "b"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val memb = In f (App (Const "PiGraph", bB))
      val goal = And (In a (dom bB)) (In b (valOf bB a))
      fun body x1 y1 = And (Id (TClass, dp a b, dp x1 y1))
                           (And (In x1 (dom bB)) (In y1 (valOf bB x1)))
      val x1 = Var "x1"
      val y1 = Var "y1"
      val sym = equalityProof "pst_eq_sym"
      val inj = App (App (App (App (App (#proofProgram thm_64_dunaev_pair_injectivity, a), b), x1), y1),
                     Fst (Var "e2"))
      val ax = App (App (App (sym, a), x1), Fst inj)      (* x1 = a *)
      val by = App (App (App (sym, b), y1), Snd inj)      (* y1 = b *)
      val aInDom =
        Transport (TClass, Lam ("w", TClass, In (Var "w") (dom bB)), x1, a, ax, Fst (Snd (Var "e2")))
      val bInVx1 =
        Transport (TClass, Lam ("w", TClass, In (Var "w") (valOf bB x1)), y1, b, by, Snd (Snd (Var "e2")))
      val bInVa =
        Transport (TClass, Lam ("w", TClass, In b (valOf bB (Var "w"))), x1, a, ax, bInVx1)
      val pureAt = App (App (Fst (Snd hPG), dp a b), Var "hab")
    in {
      id = 319,
      name = "thm_pigraph_value",
      statement =
        Forall "F" TClass (Forall "f" TClass (Forall "a" TClass (Forall "b" TClass
          (Impl memb (Impl (In (dp a b) f) goal))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("a", TClass, Lam ("b", TClass,
          Lam ("h", memb, Lam ("hab", In (dp a b) f,
            App (App (pureAt, goal),
              Lam ("x1", TClass, Lam ("e1", Exists "y" TClass (body x1 (Var "y")),
                App (App (Var "e1", goal),
                  Lam ("y1", TClass, Lam ("e2", body x1 y1,
                    Pair (aInDom, bInVa)))))))))))))
    } end

  (* A represented value of a single-valued graph agrees with evaluation. *)
  val thm_value_of_graph_pair : TheoremRecord =
    let
      val f = Var "F" and u = Var "u" and y = Var "y" and z = Var "z"
      fun dp x1 y1 = App (App (Const "DOPair", x1), y1)
      fun valOf g x = App (App (Const "ValOf", g), x)
      val funcType = Forall "x" TClass (Forall "y" TClass (Forall "z" TClass
        (Impl (And (In (dp (Var "x") (Var "y")) f) (In (dp (Var "x") (Var "z")) f))
              (Id (TClass, Var "y", Var "z")))))
      val func = Let ("_fn", funcType, Var "single", Var "_fn")
      (* the two disjuncts of z in ValOf(f, u) *)
      val caseA = Exists "s" TClass (And (In (dp u (Var "s")) f) (In z (Var "s")))
      val hasVal = Exists "s" TClass (In (dp u (Var "s")) f)
      val caseB = Impl hasVal (Const "False")
      val case1 =
        Lam ("ex1", caseA,
          App (App (Var "ex1", In z y),
            Lam ("s", TClass, Lam ("hs", And (In (dp u (Var "s")) f) (In z (Var "s")),
              Transport (TClass, Lam ("w", TClass, In z (Var "w")), Var "s", y,
                App (App (App (App (func, u), Var "s"), y), Pair (Fst (Var "hs"), Var "hy")),
                Snd (Var "hs"))))))
      val exUY =
        Let ("_e", hasVal,
          Lam ("C", TProp, Lam ("k", Pi ("s", TClass, Pi ("_", In (dp u (Var "s")) f, Var "C")),
            App (App (Var "k", y), Var "hy"))),
          Var "_e")
      val case2 =
        Lam ("nex", caseB, App (App (Const "pst_false_elim", In z y), App (Var "nex", exUY)))
      (* z in ValOf(f, u) ascribed its unfolded type (Set(z) and the two cases), as asPiGraph *)
      val hzU = Let ("_hz", And (IsSet z) (Or caseA caseB), Var "hz", Var "_hz")
      val dir1 = Lam ("hz", In z (valOf f u), orElim caseA caseB (Snd hzU) (In z y) case1 case2)
      val setZ =
        Let ("_s", Exists "Y" TClass (In z (Var "Y")),
          Lam ("C", TProp, Lam ("k", Pi ("Y", TClass, Pi ("_", In z (Var "Y"), Var "C")),
            App (App (Var "k", y), Var "hzy"))),
          Var "_s")
      val exA =
        Lam ("C2", TProp, Lam ("k", Pi ("s", TClass, Pi ("_", And (In (dp u (Var "s")) f) (In z (Var "s")), Var "C2")),
          App (App (Var "k", y), Pair (Var "hy", Var "hzy"))))
      val orLeft =
        Lam ("C", TProp, Lam ("l", Pi ("_", caseA, Var "C"), Lam ("r", Pi ("_", caseB, Var "C"),
          App (Var "l", exA))))
      val dir2 = Lam ("hzy", In z y, Pair (setZ, orLeft))
      val eqVY = App (App (App (Const "axm_extensionality", valOf f u), y),
                      Lam ("z", TClass, Pair (dir1, dir2)))
      val edge = In (dp u y) f
      fun bind k body = k ("F", TClass, k ("u", TClass, k ("y", TClass, body)))
    in {id = 358, name = "thm_value_of_graph_pair",
        statement = bind Pi (Impl (Func f) (Impl edge (Eq (valOf f u) y))),
        proofProgram = bind Lam (Lam ("single", Func f, Lam ("hy", edge, eqVY)))} end

  (* 320. #8157 bridge: the function-graph product lies in the pointwise product,
          forall F f. f in PiGraph(F) -> f in PiModel(F).
          For u in Dom(F), totality gives y with (u, y)_D in f; single-valuedness and
          extensionality give ValOf(f, u) = y; thm_pigraph_value gives y in F(u). (The converse fails:
          on an empty domain PiModel admits every set, thm_pigraph_empty_domain's remark.) *)
  val thm_320_pigraph_sub_pimodel : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val bB = Var "F"
      val f = Var "f"
      val u = Var "u"
      val y = Var "y"
      val z = Var "z"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x1 y1 = App (App (Const "DOPair", x1), y1)
      val sym = equalityProof "pst_eq_sym"
      val memb = In f (App (Const "PiGraph", bB))
      val gu = In (valOf f u) (valOf bB u)
      val eqVY = App (App (App (App (App (#proofProgram thm_value_of_graph_pair, f), u), y),
                               Snd (Snd (Snd hPG))), Var "hy")
      val eqYV = App (App (App (sym, valOf f u), y), eqVY)
      val valLaw = App (App (App (App (App (App (#proofProgram thm_319_pigraph_value, bB), f), u), y),
                             Var "h"), Var "hy")
      val mainY = Transport (TClass, Lam ("w", TClass, In (Var "w") (valOf bB u)), y, valOf f u,
                             eqYV, Snd valLaw)
      val tot = App (App (Fst (Snd (Snd hPG)), u), Var "hu")
    in {
      id = 320,
      name = "thm_pigraph_sub_pimodel",
      statement =
        Forall "F" TClass (Forall "f" TClass (Impl memb (In f (App (Const "PiModel", bB))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("h", memb,
          Pair (Fst hPG,
            Lam ("u", TClass, Lam ("hu", In u (dom bB),
              App (App (tot, gu), Lam ("y", TClass, Lam ("hy", In (dp u y) f, mainY)))))))))
    } end

  (* A pair from either graph supplies an input and output. Totality supplies an edge
     in the other graph. FamEq on the domain of g and the value law identify the outputs. *)
  val thm_321_pigraph_ext : TheoremRecord =
    let
      val bB = Var "F"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x1 y1 = App (App (Const "DOPair", x1), y1)
      val sym = equalityProof "pst_eq_sym"
      fun memb t = In t (App (Const "PiGraph", bB))
      val f = Var "f" and g = Var "g"
      val hyp = App (App (Const "FamEq", f), g)
      val p = Var "p"
      val x = Var "x"
      val y = Var "y"
      val y2 = Var "y2"
      fun body xx yy = And (Id (TClass, p, dp xx yy))
                           (And (In xx (dom bB)) (In yy (valOf bB xx)))
      (* p in src -> p in dst; hSrc, hDst: membership proofs of src, dst in PiGraph(F);
         eqOf inSrc inDst: a proof of Eq y y2 from (x,y) in src and (x,y2) in dst *)
      fun direction src dst hSrc hDst eqOf =
        let
          val pureAt = App (App (Fst (Snd (asPiGraph bB src (Var hSrc))), p), Var "hp")
          val inSrc = Transport (TClass, Lam ("w", TClass, In (Var "w") src), p, dp x y,
                                 Fst (Var "e2"), Var "hp")
          val eqYY2 = eqOf inSrc (Var "hy2")
          val pXY2 = Transport (TClass, Lam ("w", TClass, Id (TClass, p, dp x (Var "w"))), y, y2,
                                eqYY2, Fst (Var "e2"))
          val result = Transport (TClass, Lam ("w", TClass, In (Var "w") dst), dp x y2, p,
                                  App (App (App (sym, p), dp x y2), pXY2), Var "hy2")
          val tot = App (App (Fst (Snd (Snd (asPiGraph bB dst (Var hDst)))), x), Fst (Snd (Var "e2")))
        in
          Lam ("hp", In p src,
            App (App (pureAt, In p dst),
              Lam ("x", TClass, Lam ("e1", Exists "y" TClass (body x (Var "y")),
                App (App (Var "e1", In p dst),
                  Lam ("y", TClass, Lam ("e2", body x y,
                    App (App (tot, In p dst),
                      Lam ("y2", TClass, Lam ("hy2", In (dp x y2) dst, result))))))))))
        end
      val onDomain = Let ("h", familyEqualityOver f g (dom g), Var "hH", Var "h")
      fun atEdge graph hg y edge =
        App (App (App (App (App (#proofProgram thm_value_of_graph_pair, graph), x), y),
                            Snd (Snd (Snd (asPiGraph bB graph (Var hg))))), edge)
      fun hApp a b inF inG =
        let val setX = ExIntro ("A", TClass, In x (Var "A")) (dom bB) (Fst (Snd (Var "e2")))
            val inDomG = Let ("domain", In x (dom g),
              Pair (setX, ExIntro ("v", TClass, In (dp x (Var "v")) g) b inG), Var "domain")
            val equality = App (App (onDomain, x), inDomG)
            val fx = valOf f x and gx = valOf g x
            val lhs = App (App (App (sym, fx), a), atEdge f "hf" a inF)
            fun trans i j k ij jk = App (App (App (App (App (equalityProof "pst_eq_trans", i), j), k), ij), jk)
        in trans a fx b lhs (trans fx gx b equality (atEdge g "hg" b inG)) end
      val d1 = direction (Var "f") (Var "g") "hf" "hg" (fn inF => fn inG => hApp y y2 inF inG)
      val d2 = direction (Var "g") (Var "f") "hg" "hf"
                 (fn inG => fn inF => App (App (App (sym, y2), y), hApp y2 y inF inG))
    in {
      id = 321,
      name = "thm_pigraph_ext",
      statement =
        Forall "F" TClass (Forall "f" TClass (Forall "g" TClass
          (Impl (memb (Var "f")) (Impl (memb (Var "g")) (Impl hyp (Eq (Var "f") (Var "g"))))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("g", TClass,
          Lam ("hf", memb (Var "f"), Lam ("hg", memb (Var "g"), Lam ("hH", hyp,
            App (App (App (Const "axm_extensionality", Var "f"), Var "g"),
              Lam ("p", TClass, Pair (d1, d2)))))))))
    } end

end;
