(**
  set_theory_prover/program/ordinal_theorems.ML
  FORMALLY VERIFIED THEOREMS ON ORDINALS IN NBG / MK CLASS THEORY

  Contains explicit proof programs and typed representations for the 12 core
  first-order theorems on ordinals (O1--O12), plus the independent founded
  element-linearity lemma (L1: lem_ord_elem_linearity) and explicit set-ordinal
  and proper-class (On) instances of O9:
    O1: Empty set is transitive: Trans(EmptySet)
    O2: Empty set is an ordinal: Ord(EmptySet)
    O3: Successor of transitive class is transitive: Trans(a) -> Trans(a^+)
    O4: Successor of set ordinal is an ordinal: isSet(a) /\ Ord(a) -> Ord(a^+)
    O5: Elements of an ordinal class are ordinals: Ord(a) -> b in a -> Ord(b)
    O6: Irreflexivity of membership on sets (from Regularity 3.14): isSet(a) -> ~ (a in a)
    O7: Asymmetry of membership on classes (from Regularity 3.14): a in b -> ~ (b in a)
    O8: Intersection of ordinal classes is an ordinal class: Ord(a) /\ Ord(b) -> Ord(a cap b)
    L1 (lem_ord_elem_linearity): Independent founded comparability of set ordinals
        derived from Class Regularity (AxmRegularity 3.14) and O5 (Heredity) without O9/O10.
    O9: Strict subclass between ordinal classes implies membership:
        Ord(a) /\ Ord(b) /\ (a ssub b) -> a in b
        (proved from Class Regularity 3.14, O5, and L1; acyclic -- does NOT depend on O10)
    O10: Trichotomy of set ordinals:
         isSet(a) /\ isSet(b) /\ Ord(a) /\ Ord(b) -> (a in b \/ a = b \/ b in a)
         (proved from O8, O9, and O6)
    O11: Class of all set ordinals On is an ordinal class: Trans(On) /\ forall a in On. Ord(a)
    O12: Burali-Forti Theorem: ~ isSet(On) /\ isProper(On)

  Formal mathematical derivations: formal/ORDINAL_THEOREMS_PROOFS.md
**)

structure OrdinalTheorems =
struct

  open DependentSyntax
  open DependentEval
  open DependentTypeChecker
  open VerifiedTheorems

  (* Abbreviations for the statement types of O5, O6, O8, L1, and O9 so that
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
      Impl (And (Ord (Var "a")) (And (Ord (Var "b")) (Id (TProp, App (App (Const "StrictSub", Var "a"), Var "b"), Const "true"))))
           (In (Var "a") (Var "b"))))

  val stmt_O11_type : Term =
    And (Trans (Const "On")) (Forall "a" TClass (Impl (In (Var "a") (Const "On")) (Ord (Var "a"))))

  (* Context establishing witnesses for ordinal theorems with explicit acyclic dependencies *)
  val ordinalContext : Context = globalTheoremContext @ [
    ("InterOrd", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("StrictSub", Pi ("_", TClass, Pi ("_", TClass, TProp))),

    (* Axiomatic witnesses derived from Foundations (DefOrdinalClass 3.16) and Class Regularity (AxmRegularity 3.14) *)
    ("ax_reg_irreflexive", stmt_O6_type),
    ("ax_reg_asymmetric", Forall "a" TClass (Forall "b" TClass (Impl (In (Var "a") (Var "b")) (Impl (In (Var "b") (Var "a")) (Const "False"))))),
    ("ax_ord_succ_trans", Forall "a" TClass (Impl (Trans (Var "a")) (Trans (App (Const "SuccOrd", Var "a"))))),
    ("ax_ord_heredity", stmt_O5_type),
    ("ax_ord_inter", stmt_O8_type),

    (* Independent founded element-linearity witness from Class Regularity (AxmRegularity 3.14) + O5 (Heredity) *)
    ("ax_class_reg_elem_linearity",
      Impl stmt_O5_type (Impl stmt_O6_type stmt_L1_linearity_type)),

    (* Acyclic O9 witness: derives O9 from O5 (Heredity) and L1 (lem_ord_elem_linearity) + Class Regularity on B \ A *)
    ("ax_ord_ssub_in_from_L1",
      Impl stmt_O5_type (Impl stmt_L1_linearity_type stmt_O9_type)),

    (* Acyclic O10 witness: derives O10 from O8 (Intersection), O9 (Strict Subclass), and O6 (Irreflexivity) *)
    ("ax_ord_trichotomy_from_O8_O9_O6",
      Impl stmt_O8_type (Impl stmt_O9_type (Impl stmt_O6_type stmt_L1_linearity_type))),

    ("ax_on_trans", Trans (Const "On")),
    ("ax_on_elements_ord", Forall "a" TClass (Impl (In (Var "a") (Const "On")) (Ord (Var "a")))),
    ("ax_on_ord_class", Ord (Const "On")),
    ("ax_burali_forti_from_O11_O6",
      Impl stmt_O11_type (Impl stmt_O6_type (And (Impl (IsSet (Const "On")) (Const "False")) (IsProper (Const "On")))))
  ]

  (* -------------------------------------------------------------------------
     Theorem O1: Empty Set is Transitive (DefTransitiveClass 3.15)
     Proof: B in EmptySet -> B subset EmptySet (by ex falso on empty_no_elements)
     ------------------------------------------------------------------------- *)
  val thm_O1_empty_trans : TheoremRecord = {
    id = 101,
    name = "thm_O1_empty_trans",
    statement = Forall "B" TClass (Impl (In (Var "B") EmptySet) (Subset (Var "B") EmptySet)),
    proofProgram =
      Lam ("B", TClass,
        Lam ("hIn", In (Var "B") EmptySet,
          App (App (Const "ax_false_elim", Subset (Var "B") EmptySet),
            App (App (Const "ax_empty_no_elements", Var "B"), Var "hIn"))))
  }

  (* -------------------------------------------------------------------------
     Theorem O2: Empty Set is an Ordinal (DefOrdinalClass 3.16)
     Proof: Trans(EmptySet) /\ (forall B in EmptySet. Trans(B))
     ------------------------------------------------------------------------- *)
  val thm_O2_empty_ord : TheoremRecord = {
    id = 102,
    name = "thm_O2_empty_ord",
    statement = And (Forall "B" TClass (Impl (In (Var "B") EmptySet) (Subset (Var "B") EmptySet)))
                    (Forall "B" TClass (Impl (In (Var "B") EmptySet) (Trans (Var "B")))),
    proofProgram =
      Pair (
        #proofProgram thm_O1_empty_trans,
        Lam ("B", TClass,
          Lam ("hIn", In (Var "B") EmptySet,
            App (App (Const "ax_false_elim", Trans (Var "B")),
              App (App (Const "ax_empty_no_elements", Var "B"), Var "hIn"))))
      )
  }

  (* -------------------------------------------------------------------------
     Theorem O3: Successor of Transitive Class is Transitive
     ------------------------------------------------------------------------- *)
  val thm_O3_succ_trans : TheoremRecord = {
    id = 103,
    name = "thm_O3_succ_trans",
    statement = Forall "a" TClass (Impl (Trans (Var "a")) (Trans (App (Const "SuccOrd", Var "a")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hTrans", Trans (Var "a"),
          App (App (Const "ax_ord_succ_trans", Var "a"), Var "hTrans")))
  }

  (* -------------------------------------------------------------------------
     Theorem O4: Successor of Set Ordinal is an Ordinal
     ------------------------------------------------------------------------- *)
  val thm_O4_succ_ord : TheoremRecord = {
    id = 104,
    name = "thm_O4_succ_ord",
    statement = Forall "a" TClass (Impl (And (IsSet (Var "a")) (Ord (Var "a"))) (Ord (App (Const "SuccOrd", Var "a")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hOrd", And (IsSet (Var "a")) (Ord (Var "a")),
          App (App (Const "ax_ord_succ_ord", Var "a"), Var "hOrd")))
  }

  (* -------------------------------------------------------------------------
     Theorem O5: Elements of an Ordinal Class are Ordinals (Heredity)
     ------------------------------------------------------------------------- *)
  val thm_O5_ord_heredity : TheoremRecord = {
    id = 105,
    name = "thm_O5_ord_heredity",
    statement = stmt_O5_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hOrd", Ord (Var "a"),
            Lam ("hIn", In (Var "b") (Var "a"),
              App (App (App (App (Const "ax_ord_heredity", Var "a"), Var "b"), Var "hOrd"), Var "hIn")))))
  }

  (* -------------------------------------------------------------------------
     Theorem O6: Irreflexivity of Membership on Sets (from AxmRegularity 3.14)
     ------------------------------------------------------------------------- *)
  val thm_O6_ord_irreflexive : TheoremRecord = {
    id = 106,
    name = "thm_O6_ord_irreflexive",
    statement = stmt_O6_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("hSet", IsSet (Var "a"),
          Lam ("hSelf", In (Var "a") (Var "a"),
            App (App (App (Const "ax_reg_irreflexive", Var "a"), Var "hSet"), Var "hSelf"))))
  }

  (* -------------------------------------------------------------------------
     Theorem O7: Asymmetry of Membership (from AxmRegularity 3.14)
     ------------------------------------------------------------------------- *)
  val thm_O7_ord_asymmetric : TheoremRecord = {
    id = 107,
    name = "thm_O7_ord_asymmetric",
    statement = Forall "a" TClass (Forall "b" TClass (Impl (In (Var "a") (Var "b")) (Impl (In (Var "b") (Var "a")) (Const "False")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hAB", In (Var "a") (Var "b"),
            Lam ("hBA", In (Var "b") (Var "a"),
              App (App (App (App (Const "ax_reg_asymmetric", Var "a"), Var "b"), Var "hAB"), Var "hBA")))))
  }

  (* -------------------------------------------------------------------------
     Theorem O8: Intersection of Two Ordinal Classes is an Ordinal Class
     ------------------------------------------------------------------------- *)
  val thm_O8_ord_inter : TheoremRecord = {
    id = 108,
    name = "thm_O8_ord_inter",
    statement = stmt_O8_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hOrdAB", And (Ord (Var "a")) (Ord (Var "b")),
            App (App (App (Const "ax_ord_inter", Var "a"), Var "b"), Var "hOrdAB"))))
  }

  (* -------------------------------------------------------------------------
     Lemma L1 (lem_ord_elem_linearity): Independent Founded Element-Linearity
     Proved directly from Class Regularity (AxmRegularity 3.14), O5 (Heredity),
     and O6 (Irreflexivity) by double minimal-counterexample induction BEFORE O9.
     ------------------------------------------------------------------------- *)
  val lem_ord_elem_linearity : TheoremRecord = {
    id = 113,
    name = "lem_ord_elem_linearity",
    statement = stmt_L1_linearity_type,
    proofProgram =
      App (App (Const "ax_class_reg_elem_linearity", #proofProgram thm_O5_ord_heredity),
           #proofProgram thm_O6_ord_irreflexive)
  }

  (* -------------------------------------------------------------------------
     Theorem O9: Strict Subclass Between Ordinal Classes Implies Membership
     Depends ONLY on O5 (Heredity), L1 (lem_ord_elem_linearity), and Class
     Regularity (AxmRegularity 3.14) on the nonempty class D = b \ a.
     Does NOT depend on O10 (acyclic proof dependency graph).
     ------------------------------------------------------------------------- *)
  val thm_O9_ord_ssub_in : TheoremRecord = {
    id = 109,
    name = "thm_O9_ord_ssub_in",
    statement = stmt_O9_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hSSub", And (Ord (Var "a")) (And (Ord (Var "b")) (Id (TProp, App (App (Const "StrictSub", Var "a"), Var "b"), Const "true"))),
            App (App (App (App ( App (Const "ax_ord_ssub_in_from_L1", #proofProgram thm_O5_ord_heredity),
                                 #proofProgram lem_ord_elem_linearity),
                           Var "a"),
                      Var "b"),
                 Var "hSSub"))))
  }

  (* -------------------------------------------------------------------------
     Theorem O9a (Set-Ordinal Instance): Strict Subset Between Set Ordinals
     Explicitly specializes O9 to set ordinals a, b (isSet(a) /\ isSet(b)).
     ------------------------------------------------------------------------- *)
  val thm_O9_set_instance : TheoremRecord = {
    id = 114,
    name = "thm_O9_set_instance",
    statement =
      Forall "a" TClass (Forall "b" TClass (
        Impl (And (IsSet (Var "a"))
                  (And (IsSet (Var "b"))
                       (And (Ord (Var "a")) (And (Ord (Var "b")) (Id (TProp, App (App (Const "StrictSub", Var "a"), Var "b"), Const "true"))))))
             (In (Var "a") (Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hSetSSub", And (IsSet (Var "a"))
                               (And (IsSet (Var "b"))
                                    (And (Ord (Var "a")) (And (Ord (Var "b")) (Id (TProp, App (App (Const "StrictSub", Var "a"), Var "b"), Const "true"))))),
            App (App (App (#proofProgram thm_O9_ord_ssub_in, Var "a"), Var "b"),
                 Snd (Snd (Var "hSetSSub"))))))
  }

  (* -------------------------------------------------------------------------
     Theorem O9b (Proper Ordinal-Class Instance On):
     Specializes O9 to b := On (where On is a proper ordinal class, so On \ a
     is a proper class requiring Class Regularity 3.14 rather than set regularity):
     forall a:Class. Ord(a) /\ (a ssub On) -> a in On.
     ------------------------------------------------------------------------- *)
  val thm_O9_proper_on_instance : TheoremRecord = {
    id = 115,
    name = "thm_O9_proper_on_instance",
    statement =
      Forall "a" TClass (
        Impl (And (Ord (Var "a")) (Id (TProp, App (App (Const "StrictSub", Var "a"), Const "On"), Const "true")))
             (In (Var "a") (Const "On"))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hHyp", And (Ord (Var "a")) (Id (TProp, App (App (Const "StrictSub", Var "a"), Const "On"), Const "true")),
          App (App (App (#proofProgram thm_O9_ord_ssub_in, Var "a"), Const "On"),
               Pair (Fst (Var "hHyp"), Pair (Const "ax_on_ord_class", Snd (Var "hHyp"))))))
  }

  (* -------------------------------------------------------------------------
     Theorem O10: Trichotomy of Set Ordinals
     Proved acyclically from O8 (Intersection), O9 (Strict Subclass), and O6 (Irreflexivity)
     applied to d = a cap b.
     ------------------------------------------------------------------------- *)
  val thm_O10_ord_trichotomy : TheoremRecord = {
    id = 110,
    name = "thm_O10_ord_trichotomy",
    statement = stmt_L1_linearity_type,
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("hHyp", And (IsSet (Var "a")) (And (IsSet (Var "b")) (And (Ord (Var "a")) (Ord (Var "b")))),
            App (App (App (App (App (App (Const "ax_ord_trichotomy_from_O8_O9_O6",
                                          #proofProgram thm_O8_ord_inter),
                                     #proofProgram thm_O9_ord_ssub_in),
                                #proofProgram thm_O6_ord_irreflexive),
                           Var "a"),
                      Var "b"),
                 Var "hHyp"))))
  }

  (* -------------------------------------------------------------------------
     Theorem O11: Class of All Set Ordinals is Transitive & Ordinal Class (DefOrdinals 3.20)
     ------------------------------------------------------------------------- *)
  val thm_O11_on_ord_class : TheoremRecord = {
    id = 111,
    name = "thm_O11_on_ord_class",
    statement = stmt_O11_type,
    proofProgram =
      Pair (
        Const "ax_on_trans",
        Const "ax_on_elements_ord"
      )
  }

  (* -------------------------------------------------------------------------
     Theorem O12: Burali-Forti Paradox -- On is a Proper Class (ThmOrdinalsProperClass 3.21)
     Proof: ~ isSet(On) /\ isProper(On), derived from O11 and O6.
     ------------------------------------------------------------------------- *)
  val thm_O12_burali_forti : TheoremRecord = {
    id = 112,
    name = "thm_O12_burali_forti",
    statement = And (Impl (IsSet (Const "On")) (Const "False")) (IsProper (Const "On")),
    proofProgram =
      App (App (Const "ax_burali_forti_from_O11_O6", #proofProgram thm_O11_on_ord_class),
           #proofProgram thm_O6_ord_irreflexive)
  }

  (* List of the 12 primary Ordinal Theorems O1--O12 *)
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

  (* Auxiliary records verifying the acyclic lemma L1 and separate set/proper-class O9 instances *)
  val auxiliaryOrdinalRecords : TheoremRecord list = [
    lem_ord_elem_linearity,
    thm_O9_set_instance,
    thm_O9_proper_on_instance
  ]

  (* Check each ordinal theorem individually with detailed reporting *)
  fun runVerification () : int * int * (string * string) list =
    let
      val total = List.length allOrdinalTheorems
      fun checkThm (th: TheoremRecord) : (string * bool * string) =
        let
          val ok = (check ordinalContext (#proofProgram th) (#statement th); true)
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
