(**
  set_theory_prover/program/mktd3/library/library_definitions.ML
  Small types and the definitional records of the class predicates.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryDefinitions =
struct

  open LibraryInductiveTypes

  (* [WHY] #8227 (operator 2026-12-09: "justify, keep"): the primitive List and Tree are
     isomorphic to ListW and TreeW. Every round trip computes on constructors, so each proof is
     an induction whose step is congruence (one transport per recursive argument). *)
  local
    val A = Var "A"
    fun forallA body = Pi ("A", Universe 0, body)
    fun lamA body = Lam ("A", Universe 0, body)
    fun c2 name x = App (App (Const name, A), x)
    fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
    (* from e : Id(ty, a, b) and a goal Id(ty2, f a, f b): congruence by transport *)
    fun cong ty ty2 f a b e = Transport (ty, Lam ("w_q", ty, Id (ty2, f a, f (Var "w_q"))), a, b, e, Refl (f a))
    (* list *)
    val listT = TList A
    val listW = App (Const "ListW", A)
    fun lRound l = c2 "ListFromW" (c2 "ListToW" l)
    fun wRoundL l = c2 "ListToW" (c2 "ListFromW" l)
    (* tree *)
    val treeT = TTree A
    val treeW = App (Const "TreeW", A)
    fun tRound t = c2 "TreeFromW" (c2 "TreeToW" t)
    fun wRoundT t = c2 "TreeToW" (c2 "TreeFromW" t)
    fun consW h t = App (App (App (Const "ConsW", A), h), t)
    fun branchW l r = App (App (App (Const "BranchW", A), l), r)
  in
    val thm_324_list_to_listw_round_trip : TheoremRecord = {
      id = 324, name = "thm_list_to_listw_round_trip",
      statement = forallA (Pi ("l", listT, Id (listT, lRound (Var "l"), Var "l"))),
      proofProgram = lamA (Lam ("l", listT,
        ListRec (A, Lam ("w_m", listT, Id (listT, lRound (Var "w_m"), Var "w_m")), Refl (Nil A),
          Lam ("w_h", A, Lam ("w_t", listT, Lam ("w_ih", Id (listT, lRound (Var "w_t"), Var "w_t"),
            cong listT listT (fn x => Cons (A, Var "w_h", x)) (lRound (Var "w_t")) (Var "w_t") (Var "w_ih")))),
          Var "l")))
    }
    val thm_325_listw_to_list_round_trip : TheoremRecord =
      let
        val motive = Lam ("w_m", listW, Id (listW, wRoundL (Var "w_m"), Var "w_m"))
        val step = Lam ("w_h", A, Lam ("w_t", listW, Lam ("w_ih", Id (listW, wRoundL (Var "w_t"), Var "w_t"),
          cong listW listW (fn x => consW (Var "w_h") x) (wRoundL (Var "w_t")) (Var "w_t") (Var "w_ih"))))
      in {
        id = 325, name = "thm_listw_to_list_round_trip",
        statement = forallA (Pi ("l", listW, Id (listW, wRoundL (Var "l"), Var "l"))),
        proofProgram = lamA (Lam ("l", listW,
          apps (#proofProgram thm_307_listw_induction) [A, motive, Refl (App (Const "NilW", A)), step, Var "l"]))
      } end
    val thm_326_tree_to_treew_round_trip : TheoremRecord =
      let
        fun eqT t = Id (treeT, tRound t, t)
        (* both subtrees: first rewrite the left, then the right *)
        val step = Lam ("w_l", treeT, Lam ("w_r", treeT, Lam ("w_il", eqT (Var "w_l"), Lam ("w_ir", eqT (Var "w_r"),
          Transport (treeT, Lam ("w_q", treeT, Id (treeT, Branch (A, tRound (Var "w_l"), tRound (Var "w_r")), Branch (A, Var "w_l", Var "w_q"))),
                     tRound (Var "w_r"), Var "w_r", Var "w_ir",
                     cong treeT treeT (fn x => Branch (A, x, tRound (Var "w_r"))) (tRound (Var "w_l")) (Var "w_l") (Var "w_il"))))))
      in {
        id = 326, name = "thm_tree_to_treew_round_trip",
        statement = forallA (Pi ("t", treeT, eqT (Var "t"))),
        proofProgram = lamA (Lam ("t", treeT,
          TreeRec (A, Lam ("w_m", treeT, eqT (Var "w_m")), Lam ("w_a", A, Refl (Leaf (A, Var "w_a"))), step, Var "t")))
      } end
    val thm_327_treew_to_tree_round_trip : TheoremRecord =
      let
        fun eqW t = Id (treeW, wRoundT t, t)
        val step = Lam ("w_l", treeW, Lam ("w_r", treeW, Lam ("w_il", eqW (Var "w_l"), Lam ("w_ir", eqW (Var "w_r"),
          Transport (treeW, Lam ("w_q", treeW, Id (treeW, branchW (wRoundT (Var "w_l")) (wRoundT (Var "w_r")), branchW (Var "w_l") (Var "w_q"))),
                     wRoundT (Var "w_r"), Var "w_r", Var "w_ir",
                     cong treeW treeW (fn x => branchW x (wRoundT (Var "w_r"))) (wRoundT (Var "w_l")) (Var "w_l") (Var "w_il"))))))
      in {
        id = 327, name = "thm_treew_to_tree_round_trip",
        statement = forallA (Pi ("t", treeW, eqW (Var "t"))),
        proofProgram = lamA (Lam ("t", treeW,
          apps (#proofProgram thm_312_treew_induction)
            [A, Lam ("w_m", treeW, eqW (Var "w_m")), Lam ("w_a", A, Refl (App (App (Const "LeafW", A), Var "w_a"))), step, Var "t"]))
      } end
  end

  (* [WHY] #8228, FACTBOOK 6a: small types (SmallType n, model U_n). The second record proves the
     same statement through the large polymorphic identity, so the checker's one-way subsumption
     (a small type where a large sort is expected) is exercised at load time. *)
  local
    val S0 = SmallUniverse 0
    val smallIdTy = Pi ("X", S0, Pi ("_", Var "X", Var "X"))
    val largeId = Lam ("Y", Universe 0, Lam ("y", Var "Y", Var "y"))
  in
    (* 328. the identity on every small type *)
    val thm_328_small_identity : TheoremRecord = {
      id = 328, name = "thm_small_identity", statement = smallIdTy,
      proofProgram = Lam ("X", S0, Lam ("x", Var "X", Var "x"))
    }
    (* 329. the same, by instantiating the large identity at a small type *)
    val thm_329_small_identity_by_large : TheoremRecord = {
      id = 329, name = "thm_small_identity_by_large", statement = smallIdTy,
      proofProgram = Lam ("X", S0, App (largeId, Var "X"))
    }
  end

  local
    val u = Var "U"
    fun pred name = App (Const name, u)
    fun definition id name lhs rhs : TheoremRecord = {
      id = id, name = name,
      statement = Forall "U" TClass (Iff lhs rhs),
      proofProgram = Lam ("U", TClass, DefIff lhs rhs)
    }
  in
    val def_class_preuniverse = definition 343 "def_class_preuniverse" (pred "ClassPreuniverse") (preuniverseBody u)
    val def_limit_ordinal = definition 344 "def_limit_ordinal" (pred "LimitOrd") (And (Ord u) (successorClosure u))
    val def_nonempty_limit_ordinal_class = definition 345 "def_nonempty_limit_ordinal_class" (pred "NonemptyLimitOrd")
      (And (pred "LimitOrd") (Impl (Eq u EmptySet) (Const "False")))
    val def_class_universe = definition 290 "def_class_universe" (pred "ClassUniverse")
      (And (In Omega u) (pred "ClassPreuniverse"))
    val def_universe = definition 291 "def_universe" (pred "Universe")
      (And (pred "ClassUniverse") (IsSet u))
  end

  local
    fun definition id name params head body : TheoremRecord =
      let val lhs = List.foldl (fn (x, f) => App (f, Var x)) (Const head) params
          fun bind constructor term = List.foldr (fn (x,b) => constructor (x,TClass,b)) term params
      in {id = id, name = name, statement = bind Pi (Iff lhs body),
          proofProgram = bind Lam (DefIff lhs body)} end
    val a = Var "A" and b = Var "B" and f = Var "F"
    val n = Var "n"
    val element = Var "a"
    val tag = taggedElement element n
    val marked = App (App (Const "Mark", a), n)
    val graph = Var "L"
    val projectorTag = Var "s"
    val projected = taggedProjection projectorTag graph
    fun bindProjection constructor body =
      constructor ("s", TClass, constructor ("L", TClass, body))
    fun projection id name symbol tag : TheoremRecord =
      let val coordinate = App (Const symbol, graph)
      in {id = id, name = name, statement = Pi ("L", TClass, Eq coordinate (taggedProjection tag graph)),
          proofProgram = Lam ("L", TClass, Refl coordinate)} end
    fun numeral id name symbol body : TheoremRecord =
      {id = id, name = name, statement = Eq (Const symbol) body, proofProgram = Refl (Const symbol)}
  in
    val def_set1 = numeral 341 "def_set1" "set1" set1Body
    val def_set2 = numeral 342 "def_set2" "set2" set2Body
    val def_tagged_element : TheoremRecord = {id = 337, name = "def_tagged_element",
      statement = Pi ("a", TClass, Pi ("n", TClass, Eq tag (taggedElementBody element n))),
      proofProgram = Lam ("a", TClass, Lam ("n", TClass, Refl tag))}
    val def_class_function = definition 362 "def_class_function" ["F"] "ClassFunction" (classFunctionBody f)
    val def_identity_class_function : TheoremRecord =
      {id = 363, name = "def_identity_class_function",
       statement = Eq (Const "IdentityClassFunction") identityClassBody,
       proofProgram = Refl (Const "IdentityClassFunction")}
    val def_indexed_union_closed = definition 364 "def_indexed_union_closed" ["U"] "IndexedUnionClosed"
      (indexedUnionBody (Var "U"))
    val def_family_equality_over = definition 353 "def_family_equality_over" ["F","G","A"] "FamEqOver"
      (familyEqualityOver f (Var "G") a)
    val def_family_membership_over = definition 354 "def_family_membership_over" ["F","G","A"] "FamInOver"
      (familyMembershipOver f (Var "G") a)
    val def_family_equality = definition 355 "def_family_equality" ["F","G"] "FamEq"
      (familyOver "FamEqOver" f (Var "G") (App (Const "Dom", Var "G")))
    val def_family_membership = definition 356 "def_family_membership" ["F","G"] "FamIn"
      (familyOver "FamInOver" f (Var "G") (App (Const "Dom", Var "G")))
    val def_pointwise_product : TheoremRecord =
      let val member = In (Var "f") (App (Const "PiModel", f))
          val rhs = And (IsSet (Var "f")) (App (App (Const "FamIn", Var "f"), f))
          fun bind k body = k ("F", TClass, k ("f", TClass, body))
      in {id = 357, name = "def_pointwise_product", statement = bind Pi (Iff member rhs),
          proofProgram = bind Lam (DefIff member rhs)} end
    val def_relational_image : TheoremRecord = {id = 346, name = "def_relational_image",
      statement = Forall "F" TClass (Forall "A" TClass (Eq (App (App (Const "Image", f), a)) (relationalImageBody f a))),
      proofProgram = Lam ("F", TClass, Lam ("A", TClass, Refl (App (App (Const "Image", f), a))))}
    val def_mark : TheoremRecord = {id = 333, name = "def_mark",
      statement = Pi ("A", TClass, Pi ("n", TClass, Eq marked (markBody a n))),
      proofProgram = Lam ("A", TClass, Lam ("n", TClass, Refl marked))}
    val def_tagged_projection : TheoremRecord = {id = 340, name = "def_tagged_projection",
      statement = bindProjection Pi (Eq projected (taggedProjectionBody projectorTag graph)),
      proofProgram = bindProjection Lam (Refl projected)}
    val def_first_projection = projection 338 "def_first_projection" "DunaevPr1" (Const "set1")
    val def_second_projection = projection 339 "def_second_projection" "DunaevPr2" (Const "set2")
    val def_class_map = definition 334 "def_class_map" ["F","A","B"] "ClassMap" (classMapBody f a b)
    val def_at_most_one : TheoremRecord =
      let val p = Var "P" and pTy = Pi ("_", TClass, TProp)
          val lhs = App (Const "AtMostOne", p) and rhs = atMostOneBody p
      in {id = 365, name = "def_at_most_one", statement = Pi ("P", pTy, Iff lhs rhs),
          proofProgram = Lam ("P", pTy, DefIff lhs rhs)} end
    val def_injective = definition 335 "def_injective" ["F"] "Injective" (injectiveBody f)
    val def_class_injection = definition 366 "def_class_injection" ["F"] "ClassInjection" (classInjectionBody f)
    val def_card_less_eq = definition 336 "def_card_less_eq" ["A","B"] "CardLessEq" (cardLessEqBody a b)
  end

  local
    val a = Var "A" and b = Var "B" and r = Var "R"
    fun equation id name params lhs : TheoremRecord =
      let fun bind k body = List.foldr (fn (v, t) => k (v, TClass, t)) body params
      in {id = id, name = name, statement = bind Pi (Eq lhs (unfoldStatement lhs)),
          proofProgram = bind Lam (Refl lhs)} end
  in
    val def_or : TheoremRecord =
      let fun bind k body = k ("A", TProp, k ("B", TProp, body))
          val expanded = unfoldStatement (Or a b)
      in {id = 585, name = "def_or", statement = bind Pi (Iff (Or a b) expanded),
          proofProgram = bind Lam (DefIff (Or a b) expanded)} end
    val def_complement = equation 586 "def_complement" ["A"] (App (Const "Complement", a))
    val def_difference = equation 587 "def_difference" ["A", "B"] (App (App (Const "Difference", a), b))
    val def_rel_converse = equation 588 "def_rel_converse" ["R"] (App (Const "RelConverse", r))
  end

  local
    val u = Var "U" and b = Var "b"
    fun pre u = App (Const "ClassPreuniverse", u)
    fun limit u = App (Const "LimitOrd", u)
    fun succ x = App (Const "SuccOrd", x)
    fun asType ty proof = Let ("p%", ty, proof, Var "p%")
    fun pairfulLaw u =
      Forall "x" TClass (Forall "y" TClass
        (Impl (And (In (Var "x") u) (In (Var "y") u)) (In (UPair (Var "x") (Var "y")) u)))
    fun memberSubset a b proof = App (Fst (App (App (#proofProgram def_25_subclass, a), b)), proof)
    fun omegaInd () = App (App (Const "pst_ind_elim", Omega), #proofProgram thm_46_omega_ind)
    val noZero = Const "pst_empty_no_elements"
  in
    val thm_class_preuniverse_pair_closed : TheoremRecord =
      let val closure = asType (preuniverseBody u) (Var "pre")
      in {id = 349, name = "thm_class_preuniverse_pair_closed",
          statement = Forall "U" TClass (Impl (pre u) (pairfulLaw u)),
          proofProgram = Lam ("U", TClass, Lam ("pre", pre u, Fst (Snd (Snd (Snd closure)))))} end

    val thm_empty_limit_ordinal : TheoremRecord =
      let val contradiction = App (App (noZero, b), Var "hb")
          val closure = Lam ("b", TClass, Lam ("hb", In b EmptySet,
            App (App (Const "pst_false_elim", In (succ b) EmptySet), contradiction)))
      in {id = 350, name = "thm_empty_limit_ordinal", statement = limit EmptySet,
          proofProgram = Pair (Const "pst_empty_ord", closure)} end

    val thm_omega_nonempty_limit_ordinal : TheoremRecord =
      let val eq = Eq Omega EmptySet
          val zeroInOmega = Fst (omegaInd ())
          val inEmpty = Transport (TClass, Lam ("c", TClass, In EmptySet (Var "c")),
                                    Omega, EmptySet, Var "equal", zeroInOmega)
      in {id = 351, name = "thm_omega_nonempty_limit_ordinal",
          statement = App (Const "NonemptyLimitOrd", Omega),
          proofProgram = Pair (Pair (#proofProgram thm_48_ord_omega, Snd (omegaInd ())),
            Lam ("equal", eq, App (App (noZero, EmptySet), inEmpty)))} end

    (* If omega were pairful, {1,1} would belong to omega and hence be transitive.
       Then 0 in 1 in {1,1} would give 0 = 1. Here 1 is the successor of 0. *)
    val thm_omega_not_class_preuniverse : TheoremRecord =
      let
        val zero = EmptySet
        val one = succ zero
        val pair = UPair one one
        val ind = omegaInd ()
        val zeroIn = Fst ind
        val oneIn = App (App (Snd ind, zero), zeroIn)
        val oneSet = ExIntro ("A", TClass, In one (Var "A")) Omega oneIn
        val pairful = asType (pairfulLaw Omega)
          (App (App (#proofProgram thm_class_preuniverse_pair_closed, Omega), Var "pre"))
        val pairIn = App (App (App (pairful, one), one), Pair (oneIn, oneIn))
        val membersTrans = Snd (App (Fst (App (#proofProgram def_31_ord, Omega)),
                                             #proofProgram thm_48_ord_omega))
        val pairTrans = asType (Forall "b" TClass (Impl (In b pair) (Subset b pair)))
                               (App (App (membersTrans, pair), pairIn))
        val oneInPair = App (App (App (#proofProgram thm_72_upair_left_in, one), one), oneSet)
        val oneSubset = App (App (pairTrans, one), oneInPair)
        val single = App (Const "Singleton", zero)
        val sub = App (App (#proofProgram thm_77_union_subset_right, zero), single)
        val selfIn = App (App (#proofProgram thm_71_singleton_self_in, zero), Const "pst_empty_set")
        val zeroInOne = App (App (memberSubset single one sub, zero), selfIn)
        val zeroInPair = App (App (memberSubset one pair oneSubset, zero), zeroInOne)
        val choices = Snd (App (Fst (App (App (App (#proofProgram def_61_upair, one), one), zero)), zeroInPair))
        val eqProof = orElim (Eq zero one) (Eq zero one) choices (Eq zero one)
                        (Lam ("h", Eq zero one, Var "h")) (Lam ("h", Eq zero one, Var "h"))
        val oneEqZero = App (App (App (equalityProof "pst_eq_sym", zero), one), eqProof)
        val zeroInZero = Transport (TClass, Lam ("c", TClass, In zero (Var "c")),
                                    one, zero, oneEqZero, zeroInOne)
      in {id = 352, name = "thm_omega_not_class_preuniverse",
          statement = Impl (pre Omega) (Const "False"),
          proofProgram = Lam ("pre", pre Omega, App (App (noZero, zero), zeroInZero))} end
  end

end;
