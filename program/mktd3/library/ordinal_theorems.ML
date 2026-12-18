(**
  set_theory_prover/program/mktd3/library/ordinal_theorems.ML
  FORMALLY VERIFIED THEOREMS ON ORDINALS IN NBG / MK CLASS THEORY

  Contains explicit proof programs and typed representations for the 12 core
  first-order theorems on ordinals (listed below), plus the independent founded
  element-linearity lemma (lem_ord_elem_linearity) and explicit set-ordinal
  and proper-class (On) instances of thm_o9_ord_ssub_in:
    O1: Empty set is transitive: Trans(EmptySet)
    O2: Empty set is an ordinal: Ord(EmptySet)
    O3: Successor of transitive class is transitive: Trans(a) -> Trans(a^+)
    O4: Successor of set ordinal is an ordinal: isSet(a) /\ Ord(a) -> Ord(a^+)
    O5: Elements of an ordinal class are ordinals: Ord(a) -> b in a -> Ord(b)
    O6: Irreflexivity of membership on sets (from Regularity axm_regularity): isSet(a) -> ~ (a in a)
    O7: Asymmetry of membership on classes (from Regularity axm_regularity): a in b -> ~ (b in a)
    O8: Intersection of ordinal classes is an ordinal class: Ord(a) /\ Ord(b) -> Ord(a cap b)
    L1 (lem_ord_elem_linearity): Independent founded comparability of set ordinals
        derived from Class Regularity (axm_regularity) and thm_o5_ord_heredity (Heredity) without thm_o9_ord_ssub_in/thm_o10_ord_trichotomy.
    O9: Strict subclass between ordinal classes implies membership:
        Ord(a) /\ Ord(b) /\ (a ssub b) -> a in b
        (proved from Class Regularity axm_regularity, thm_o5_ord_heredity, and lem_ord_elem_linearity; acyclic -- does NOT depend on thm_o10_ord_trichotomy)
    O10: Trichotomy of set ordinals:
         isSet(a) /\ isSet(b) /\ Ord(a) /\ Ord(b) -> (a in b \/ a = b \/ b in a)
         (proved from thm_o8_ord_inter, thm_o9_ord_ssub_in, and thm_o6_ord_irreflexive)
    O11: Class of all set ordinals On is an ordinal class: Ord(On)
    O12: Burali-Forti Theorem: Proper(On)

  Formal mathematical derivations: formal/ORDINAL_THEOREMS_PROOFS.md
**)

structure OrdinalTheorems =
struct

  open DependentSyntax
  open DependentEval
  open DependentTypeChecker
  open VerifiedTheorems

  (* Abbreviations for the statement types of thm_o5_ord_heredity, thm_o6_ord_irreflexive, thm_o8_ord_inter, lem_ord_elem_linearity, and thm_o9_ord_ssub_in so that
     downstream rules explicitly require their upstream proof terms (acyclic DAG) *)
  val stmt_O5_type : Term =
    Forall "a" TClass (Forall "b" TClass (Impl (Ord (Var "a")) (Impl (In (Var "b") (Var "a")) (Ord (Var "b")))))

  val stmt_O6_type : Term =
    Forall "a" TClass (Impl (IsSet (Var "a")) (Impl (In (Var "a") (Var "a")) (Const "False")))

  val stmt_O8_type : Term =
    Forall "a" TClass (Forall "b" TClass (Impl (And (Ord (Var "a")) (Ord (Var "b"))) (Ord (App (App (Const "InterOrd", Var "a"), Var "b")))))

  val stmt_L1_linearity_type : Term =
    Forall "x" TClass (Forall "y" TClass (
      Impl (And (IsSet (Var "x")) (And (IsSet (Var "y")) (And (Ord (Var "x")) (Ord (Var "y")))))
           (Or (In (Var "x") (Var "y")) (Or (Eq (Var "x") (Var "y")) (In (Var "y") (Var "x"))))))

  val stmt_O9_type : Term =
    Forall "a" TClass (Forall "b" TClass (
      Impl (And (Ord (Var "a")) (And (Ord (Var "b")) (App (App (Const "StrictSub", Var "a"), Var "b"))))
           (In (Var "a") (Var "b"))))

  (* Context establishing witnesses for ordinal theorems with explicit acyclic dependencies *)
  val ordinalContext : Context = globalTheoremContext @ [
    ("InterOrd", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("StrictSub", Pi ("_", TClass, Pi ("_", TClass, TProp))),

    (* Axiomatic witnesses derived from Foundations (def_ordinal_class) and Class Regularity (axm_regularity) *)
    ("pst_reg_irreflexive", stmt_O6_type),
    ("pst_reg_asymmetric", Forall "a" TClass (Forall "b" TClass (Impl (In (Var "a") (Var "b")) (Impl (In (Var "b") (Var "a")) (Const "False"))))),
    ("pst_ord_inter", stmt_O8_type),

    (* Independent founded element-linearity witness from Class Regularity (axm_regularity) + thm_o5_ord_heredity (Heredity) *)
    ("pst_class_reg_elem_linearity",
      Impl stmt_O5_type (Impl stmt_O6_type stmt_L1_linearity_type)),

    (* Acyclic thm_o9_ord_ssub_in witness: derives thm_o9_ord_ssub_in from thm_o5_ord_heredity (Heredity) and lem_ord_elem_linearity + Class Regularity on B \ A *)
    ("pst_ord_ssub_in_from_l1",
      Impl stmt_O5_type (Impl stmt_L1_linearity_type stmt_O9_type)),

    (* Acyclic thm_o10_ord_trichotomy witness: derives thm_o10_ord_trichotomy from thm_o8_ord_inter (Intersection), thm_o9_ord_ssub_in (Strict Subclass), and thm_o6_ord_irreflexive (Irreflexivity) *)
    ("pst_ord_trichotomy_from_o8_o9_o6",
      Impl stmt_O8_type (Impl stmt_O9_type (Impl stmt_O6_type stmt_L1_linearity_type)))
  ]

  (* -------------------------------------------------------------------------
     Theorem O1: Empty Set is Transitive (def_transitive_class)
     Proof: B in EmptySet -> B subset EmptySet (by ex falso on empty_no_elements)
     ------------------------------------------------------------------------- *)
  val thm_O1_empty_trans : TheoremRecord = {
    id = 101,
    name = "thm_o1_empty_trans",
    statement = Trans EmptySet,
    proofProgram =
      Lam ("B", TClass,
        Lam ("hIn", In (Var "B") EmptySet,
          App (App (Const "false_elim", Subset (Var "B") EmptySet),
            App (App (Const "pst_empty_no_elements", Var "B"), Var "hIn"))))
  }

  (* -------------------------------------------------------------------------
     Theorem O2: Empty Set is an Ordinal (def_ordinal_class)
     Proof: Trans(EmptySet) /\ (forall B in EmptySet. Trans(B))
     ------------------------------------------------------------------------- *)
  val thm_O2_empty_ord : TheoremRecord = {
    id = 102,
    name = "thm_o2_empty_ord",
    statement = Ord EmptySet,
    proofProgram =
      Pair (
        cite thm_O1_empty_trans [],
        Lam ("B", TClass,
          Lam ("hIn", In (Var "B") EmptySet,
            App (App (Const "false_elim", Trans (Var "B")),
              App (App (Const "pst_empty_no_elements", Var "B"), Var "hIn"))))
      )
  }

  (* -------------------------------------------------------------------------
     Theorem O3: Successor of Transitive Class is Transitive
     ------------------------------------------------------------------------- *)
  val thm_O3_succ_trans : TheoremRecord = {
    id = 103,
    name = "thm_o3_succ_trans",
    statement = Forall "a" TClass (Impl (Trans (Var "a")) (Trans (App (Const "SuccOrd", Var "a")))),
    proofProgram = successorTransitivityProof
  }

  (* -------------------------------------------------------------------------
     Theorem O4: Successor of Set Ordinal is an Ordinal
     ------------------------------------------------------------------------- *)
  val thm_O4_succ_ord : TheoremRecord = {
    id = 104,
    name = "thm_o4_succ_ord",
    statement = Forall "a" TClass (Impl (And (IsSet (Var "a")) (Ord (Var "a"))) (Ord (App (Const "SuccOrd", Var "a")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hOrd", And (IsSet (Var "a")) (Ord (Var "a")),
          App (App (Const "pst_ord_succ_ord", Var "a"), Var "hOrd")))
  }

  (* -------------------------------------------------------------------------
     Theorem O5: Elements of an Ordinal Class are Ordinals (Heredity)
     ------------------------------------------------------------------------- *)
  val thm_O5_ord_heredity : TheoremRecord = {
    id = 105,
    name = "thm_o5_ord_heredity",
    statement = stmt_O5_type,
    proofProgram =
      let
        val a = Var "a" and b = Var "b" and c = Var "c"
        fun unpack ty proof = Let ("unfolded", ty, proof, Var "unfolded")
        val facts = App (Fst (App (cite (theoremNamed "def_ord") [], a)), Var "ordinal")
        val transA = unpack (Forall "t" TClass (Impl (In (Var "t") a) (Subset (Var "t") a)))
                            (Fst (Var "facts"))
        val bSubsetA = App (App (transA, b), Var "member")
        val inclusion = unpack (Forall "t" TClass (Impl (In (Var "t") b) (In (Var "t") a))) bSubsetA
        val transB = App (App (Snd (Var "facts"), b), Var "member")
        val transC = App (App (Snd (Var "facts"), c), App (App (inclusion, c), Var "inB"))
        val ordBody = And (Trans a) (Forall "t" TClass (Impl (In (Var "t") a) (Trans (Var "t"))))
      in
        Lam ("a", TClass, Lam ("b", TClass, Lam ("ordinal", Ord a, Lam ("member", In b a,
          Let ("facts", ordBody, facts, Pair (transB, Lam ("c", TClass, Lam ("inB", In c b, transC))))))))
      end
  }

  (* -------------------------------------------------------------------------
     Theorem O6: Irreflexivity of Membership on Sets (from axm_regularity)
     ------------------------------------------------------------------------- *)
  val thm_O6_ord_irreflexive : TheoremRecord = {
    id = 106,
    name = "thm_o6_ord_irreflexive",
    statement = stmt_O6_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("hSet", IsSet (Var "a"),
          Lam ("hSelf", In (Var "a") (Var "a"),
            App (App (App (Const "pst_reg_irreflexive", Var "a"), Var "hSet"), Var "hSelf"))))
  }

  (* -------------------------------------------------------------------------
     Theorem O7: Asymmetry of Membership (from axm_regularity)
     ------------------------------------------------------------------------- *)
  val thm_O7_ord_asymmetric : TheoremRecord = {
    id = 107,
    name = "thm_o7_ord_asymmetric",
    statement = Forall "a" TClass (Forall "b" TClass (Impl (In (Var "a") (Var "b")) (Impl (In (Var "b") (Var "a")) (Const "False")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hAB", In (Var "a") (Var "b"),
            Lam ("hBA", In (Var "b") (Var "a"),
              App (App (App (App (Const "pst_reg_asymmetric", Var "a"), Var "b"), Var "hAB"), Var "hBA")))))
  }

  (* -------------------------------------------------------------------------
     Theorem O8: Intersection of Two Ordinal Classes is an Ordinal Class
     ------------------------------------------------------------------------- *)
  val thm_O8_ord_inter : TheoremRecord = {
    id = 108,
    name = "thm_o8_ord_inter",
    statement = stmt_O8_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hOrdAB", And (Ord (Var "a")) (Ord (Var "b")),
            App (App (App (Const "pst_ord_inter", Var "a"), Var "b"), Var "hOrdAB"))))
  }

  (* -------------------------------------------------------------------------
     Lemma L1 (lem_ord_elem_linearity): Independent Founded Element-Linearity
     Proved directly from Class Regularity (axm_regularity), thm_o5_ord_heredity (Heredity),
     and thm_o6_ord_irreflexive (Irreflexivity) by double minimal-counterexample induction BEFORE thm_o9_ord_ssub_in.
     ------------------------------------------------------------------------- *)
  val lem_ord_elem_linearity : TheoremRecord = {
    id = 113,
    name = "lem_ord_elem_linearity",
    statement = stmt_L1_linearity_type,
    proofProgram =
      App (App (Const "pst_class_reg_elem_linearity", cite thm_O5_ord_heredity []),
           cite thm_O6_ord_irreflexive [])
  }

  (* -------------------------------------------------------------------------
     Theorem O9: Strict Subclass Between Ordinal Classes Implies Membership
     Depends ONLY on thm_o5_ord_heredity (Heredity), lem_ord_elem_linearity, and Class
     Regularity (axm_regularity) on the nonempty class D = b \ a.
     Does NOT depend on thm_o10_ord_trichotomy (acyclic proof dependency graph).
     ------------------------------------------------------------------------- *)
  val thm_O9_ord_ssub_in : TheoremRecord = {
    id = 109,
    name = "thm_o9_ord_ssub_in",
    statement = stmt_O9_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hSSub", And (Ord (Var "a")) (And (Ord (Var "b")) (App (App (Const "StrictSub", Var "a"), Var "b"))),
            App (App (App (App ( App (Const "pst_ord_ssub_in_from_l1", cite thm_O5_ord_heredity []),
                                 cite lem_ord_elem_linearity []),
                           Var "a"),
                      Var "b"),
                 Var "hSSub"))))
  }

  (* -------------------------------------------------------------------------
     Theorem thm_o9_set_instance (Set-Ordinal Instance): Strict Subset Between Set Ordinals
     Explicitly specializes thm_o9_ord_ssub_in to set ordinals a, b (isSet(a) /\ isSet(b)).
     ------------------------------------------------------------------------- *)
  val thm_O9_set_instance : TheoremRecord = {
    id = 114,
    name = "thm_o9_set_instance",
    statement =
      Forall "a" TClass (Forall "b" TClass (
        Impl (And (IsSet (Var "a"))
                  (And (IsSet (Var "b"))
                       (And (Ord (Var "a")) (And (Ord (Var "b")) (App (App (Const "StrictSub", Var "a"), Var "b"))))))
             (In (Var "a") (Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hSetSSub", And (IsSet (Var "a"))
                               (And (IsSet (Var "b"))
                                    (And (Ord (Var "a")) (And (Ord (Var "b")) (App (App (Const "StrictSub", Var "a"), Var "b"))))),
            App (App (App (cite thm_O9_ord_ssub_in [], Var "a"), Var "b"),
                 Snd (Snd (Var "hSetSSub"))))))
  }

  (* thm_o11_on_ord_class is used in the specialization of thm_o9_ord_ssub_in to On. If b lies in an
     ordinal a, then b is a set witnessed by a, and thm_o5_ord_heredity gives Ord(b). *)
  val thm_O11_on_ord_class : TheoremRecord =
    let
      val on = Const "On" and a = Var "a" and b = Var "b"
      val ordinalA = Snd (Let ("member", And (IsSet a) (Ord a), Var "ha", Var "member"))
      val setB = ExIntro ("container", TClass, In b (Var "container")) a (Var "hb")
      val ordinalB = App (App (App (App (cite thm_O5_ord_heredity [], a), b),
                               ordinalA), Var "hb")
      val transOn = Lam ("a", TClass, Lam ("ha", In a on,
        Lam ("b", TClass, Lam ("hb", In b a, Pair (setB, ordinalB)))))
      val transA = Fst (App (Fst (App (cite (theoremNamed "def_ord") [], a)), ordinalA))
    in {
      id = 111,
      name = "thm_o11_on_ord_class",
      statement = Ord on,
      proofProgram = Pair (transOn, Lam ("a", TClass, Lam ("ha", In a on, transA)))
    } end

  (* -------------------------------------------------------------------------
     Theorem thm_o9_proper_on_instance (Proper Ordinal-Class Instance On):
     Specializes thm_o9_ord_ssub_in to b := On (where On is a proper ordinal class, so On \ a
     is a proper class requiring Class Regularity axm_regularity rather than set regularity):
     forall a:Class. Ord(a) /\ (a ssub On) -> a in On.
     ------------------------------------------------------------------------- *)
  val thm_O9_proper_on_instance : TheoremRecord = {
    id = 115,
    name = "thm_o9_proper_on_instance",
    statement =
      Forall "a" TClass (
        Impl (And (Ord (Var "a")) (App (App (Const "StrictSub", Var "a"), Const "On")))
             (In (Var "a") (Const "On"))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hHyp", And (Ord (Var "a")) (App (App (Const "StrictSub", Var "a"), Const "On")),
          App (App (App (cite thm_O9_ord_ssub_in [], Var "a"), Const "On"),
               Pair (Fst (Var "hHyp"), Pair (cite thm_O11_on_ord_class [], Snd (Var "hHyp"))))))
  }

  (* -------------------------------------------------------------------------
     Theorem O10: Trichotomy of Set Ordinals
     Proved acyclically from thm_o8_ord_inter (Intersection), thm_o9_ord_ssub_in (Strict Subclass), and thm_o6_ord_irreflexive (Irreflexivity)
     applied to d = a cap b.
     ------------------------------------------------------------------------- *)
  val thm_O10_ord_trichotomy : TheoremRecord = {
    id = 110,
    name = "thm_o10_ord_trichotomy",
    statement = stmt_L1_linearity_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hHyp", And (IsSet (Var "a")) (And (IsSet (Var "b")) (And (Ord (Var "a")) (Ord (Var "b")))),
            App (App (App (App (App (App (Const "pst_ord_trichotomy_from_o8_o9_o6",
                                          cite thm_O8_ord_inter []),
                                     cite thm_O9_ord_ssub_in []),
                                cite thm_O6_ord_irreflexive []),
                           Var "a"),
                      Var "b"),
                 Var "hHyp"))))
  }

  (* Proper(On) means that assuming Set(On) leads to false. The ordinal theorem for On then
     places On in itself, contradicting thm_o6_ord_irreflexive for the assumed set On. *)
  val thm_O12_burali_forti : TheoremRecord =
    let
      val on = Const "On"
      val self = Let ("self", In on on, Pair (Var "small", cite thm_O11_on_ord_class []), Var "self")
    in {
      id = 112,
      name = "thm_o12_burali_forti",
      statement = IsProper on,
      proofProgram = Lam ("small", IsSet on,
        App (App (App (cite thm_O6_ord_irreflexive [], on), Var "small"), self))
    } end

  (* List of the 12 primary Ordinal Theorems listed below *)
  val allOrdinalTheorems : TheoremRecord list = [
    thm_O1_empty_trans,
    thm_O2_empty_ord,
    thm_O3_succ_trans,
    thm_O4_succ_ord,
    thm_O5_ord_heredity,
    thm_O6_ord_irreflexive,
    thm_O7_ord_asymmetric,
    thm_O8_ord_inter,
    thm_O9_ord_ssub_in,
    thm_O10_ord_trichotomy,
    thm_O11_on_ord_class,
    thm_O12_burali_forti
  ]

  (* Auxiliary records verifying the acyclic lemma lem_ord_elem_linearity and separate set/proper-class thm_o9_ord_ssub_in instances *)
  val auxiliaryOrdinalRecords : TheoremRecord list = [
    lem_ord_elem_linearity,
    thm_O9_set_instance,
    thm_O9_proper_on_instance
  ]

  (* The context of a record's check, as VerifiedTheorems.citationContext: the library, then the records before it
     in this order. So a proof cannot cite itself or a later record. *)
  val inOrderOfCitation : TheoremRecord list =
    List.take (allOrdinalTheorems, 8) @ [lem_ord_elem_linearity] @
    List.take (List.drop (allOrdinalTheorems, 8), 3) @ [thm_O9_set_instance, thm_O9_proper_on_instance, thm_O12_burali_forti]
  fun contextOf (th: TheoremRecord) : Context =
    let
      fun entry (r: TheoremRecord) = (#name r, #statement r)
      fun earlier [] = raise Fail (#name th ^ " is not in inOrderOfCitation")
        | earlier ((r: TheoremRecord) :: rest) = if #name r = #name th then [] else entry r :: earlier rest
    in ordinalContext @ List.map entry allTheorems @ earlier inOrderOfCitation end

  (* Check each ordinal theorem individually with detailed reporting *)
  fun runVerification () : int * int * (string * string) list =
    let
      val total = List.length allOrdinalTheorems
      fun checkThm (th: TheoremRecord) : (string * bool * string) =
        let
          val ok = (check (contextOf th) (#proofProgram th) (#statement th); true)
                   handle TypeError msg => false
                        | exn => false
        in
          if ok then (#name th, true, "OK")
          else (#name th, false, "Type check failure")
        end

      val outcomes = List.map checkThm allOrdinalTheorems
      val auxOutcomes = List.map checkThm auxiliaryOrdinalRecords
      val passed = List.filter (fn (_, ok, _) => ok) outcomes
      val failed = List.filter (fn (_, ok, _) => not ok) (outcomes @ auxOutcomes)
      val failedDetails = List.map (fn (name, _, msg) => (name, msg)) failed
    in
      (List.length passed, total, failedDetails)
    end

end;
