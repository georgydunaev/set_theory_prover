(**
  set_theory_prover/program/mktd3/library_naturals.ML
  The natural numbers, omega, On and the cardinality postulates on them.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryNaturals =
struct

  open LibrarySetAxioms

  (*****************************************************************************)
  (* PART 4: NATURAL NUMBERS THEOREMS (PEANO & INDUCTION IN NBG)               *)
  (*****************************************************************************)

  (* 37. Zero is Nat: Id Nat 0 0 *)
  val thm_37_zero_is_nat : TheoremRecord = {
    id = 37,
    name = "thm_zero_is_nat",
    statement = Id (TNat, NatLit 0, NatLit 0),
    proofProgram = Refl (NatLit 0)
  }

  (* 38. Successor Preserves Nat: Pi (n : Nat) -> Id Nat (succ n) (succ n) *)
  val thm_38_succ_preserves_nat : TheoremRecord = {
    id = 38,
    name = "thm_succ_preserves_nat",
    statement = Pi ("n", TNat, Id (TNat, Succ (Var "n"), Succ (Var "n"))),
    proofProgram = Lam ("n", TNat, Refl (Succ (Var "n")))
  }

  (* 39. Zero Not Successor: Pi (n : Nat) -> Id Nat (succ n) 0 -> False *)
  val thm_39_zero_not_succ : TheoremRecord = {
    id = 39,
    name = "thm_zero_not_succ",
    statement = Pi ("n", TNat, Pi ("h", Id (TNat, Succ (Var "n"), NatLit 0), Const "False")),
    proofProgram =
      Lam ("n", TNat,
        Lam ("h", Id (TNat, Succ (Var "n"), NatLit 0),
          App (App (Const "pst_peano_zero_not_succ", Var "n"), Var "h")))
  }

  (* 40. Successor Injective: Pi (n m : Nat) -> Id Nat (succ n) (succ m) -> Id Nat n m *)
  val thm_40_succ_injective : TheoremRecord = {
    id = 40,
    name = "thm_succ_injective",
    statement =
      Pi ("n", TNat,
        Pi ("m", TNat,
          Pi ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
            Id (TNat, Var "n", Var "m")))),
    proofProgram =
      Lam ("n", TNat,
        Lam ("m", TNat,
          Lam ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
            App (App (App (Const "pst_peano_succ_inj", Var "n"), Var "m"), Var "h"))))
  }

  (* 41. Addition Zero Left Identity: Pi (n : Nat) -> Id Nat (add 0 n) n *)
  val thm_41_add_zero_left : TheoremRecord = {
    id = 41,
    name = "thm_add_zero_left",
    statement = Pi ("n", TNat, Id (TNat, NatAdd (NatLit 0) (Var "n"), Var "n")),
    proofProgram = Lam ("n", TNat, Refl (Var "n"))
  }

  (* 42. Mathematical Induction Principle (Peano Axiom 5 via NatRec) *)
  val thm_42_mathematical_induction : TheoremRecord = {
    id = 42,
    name = "thm_mathematical_induction",
    statement =
      let
        val pType = Pi ("_", TNat, TProp)
        val stepType = Pi ("n", TNat, Pi ("ih", App (Var "P", Var "n"), App (Var "P", Succ (Var "n"))))
      in
        Pi ("P", pType,
          Pi ("base", App (Var "P", NatLit 0),
            Pi ("step", stepType,
              Pi ("n", TNat, App (Var "P", Var "n")))))
      end,
    proofProgram =
      let
        val pType = Pi ("_", TNat, TProp)
        val stepType = Pi ("n", TNat, Pi ("ih", App (Var "P", Var "n"), App (Var "P", Succ (Var "n"))))
      in
        Lam ("P", pType,
          Lam ("base", App (Var "P", NatLit 0),
            Lam ("step", stepType,
              Lam ("n", TNat,
                NatRec (Var "P", Var "base", Var "step", Var "n")))))
      end
  }

  (* 43. Universal Class is Inductive: Ind(V) -- Derived by Argon from UnivV char + pst_empty_set + pst_ord_succ_set *)
  val thm_43_v_ind : TheoremRecord = {
    id = 43,
    name = "thm_v_ind",
    statement = Ind UnivV,
    proofProgram =
      let
        (* vChar : forall z:Class. (z in V -> Set(z)) /\ (Set(z) -> z in V) *)
        val vChar = App (Fst (App (#proofProgram def_24_universal_class, UnivV)), Refl UnivV)
        val emptyInV = App (Snd (App (vChar, EmptySet)), Const "pst_empty_set")
        val stepInV =
          Lam ("y", TClass,
            Lam ("hyInV", In (Var "y") UnivV,
              let
                val hySet = App (Fst (App (vChar, Var "y")), Var "hyInV")
                val hSuccSet = App (App (Const "pst_ord_succ_set", Var "y"), hySet)
              in
                App (Snd (App (vChar, App (Const "SuccOrd", Var "y"))), hSuccSet)
              end))
      in
        App (App (Const "pst_ind_intro", UnivV), Pair (emptyInV, stepInV))
      end
  }

  (* 44. Intersection of Inductive Classes is Omega: Omega def *)
  val def_44_omega : TheoremRecord = {
    id = 44,
    name = "def_omega",
    statement = Forall "x" TClass (Iff (In (Var "x") Omega) (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q"))))),
    proofProgram =
      Lam ("x", TClass,
        DefIff (In (Var "x") Omega)
               (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q")))))
  }

  (* 45. Axiom of Infinity: Set(Omega) *)
  val thm_45_omega_set : TheoremRecord = {
    id = 45,
    name = "axm_omega_set",
    statement = IsSet Omega,
    proofProgram = Const "axm_omega_set"
  }

  (* 46. Omega is Inductive: Ind(Omega) -- Constructively derived by Argon from def_44_omega + pst_ind_elim + pst_ind_intro *)
  val thm_46_omega_ind : TheoremRecord = {
    id = 46,
    name = "thm_omega_ind",
    statement = Ind Omega,
    proofProgram =
      let
        val emptyInOmega =
          App (Snd (App (#proofProgram def_44_omega, EmptySet)),
            Lam ("Q", TClass,
              Lam ("hIndQ", Ind (Var "Q"),
                Fst (App (App (Const "pst_ind_elim", Var "Q"), Var "hIndQ")))))
        val stepInOmega =
          Lam ("y", TClass,
            Lam ("hyInOmega", In (Var "y") Omega,
              App (Snd (App (#proofProgram def_44_omega, App (Const "SuccOrd", Var "y"))),
                Lam ("Q", TClass,
                  Lam ("hIndQ", Ind (Var "Q"),
                    let
                      val hyInQ = App (App (Fst (App (#proofProgram def_44_omega, Var "y")), Var "hyInOmega"), Var "Q")
                      val hyInQProof = App (hyInQ, Var "hIndQ")
                      val hStepQ = Snd (App (App (Const "pst_ind_elim", Var "Q"), Var "hIndQ"))
                    in
                      App (App (hStepQ, Var "y"), hyInQProof)
                    end)))))
      in
        App (App (Const "pst_ind_intro", Omega), Pair (emptyInOmega, stepInOmega))
      end
  }

  (* 47. Transitivity of Omega: Trans(Omega) -- Constructively derived by Argon from thm_46_omega_ind + pst_omega_elements_trans *)
  val thm_47_tr_omega : TheoremRecord = {
    id = 47,
    name = "thm_tr_omega",
    statement = Trans Omega,
    proofProgram =
      App (App (Const "pst_omega_trans_from_ind", #proofProgram thm_46_omega_ind),
        Const "pst_omega_elements_trans")
  }

  (* 48. Omega is an Ordinal: Ord(Omega) -- Derived by Argon from def_ord + Trans(Omega) + elements transitive *)
  val thm_48_ord_omega : TheoremRecord = {
    id = 48,
    name = "thm_ord_omega",
    statement = Ord Omega,
    proofProgram =
      App (Snd (App (#proofProgram def_31_ord, Omega)),
        Pair (#proofProgram thm_47_tr_omega, Const "pst_omega_elements_trans"))
  }

  (* 49. Omega in On: Omega in On -- Derived from Set(Omega) and Ord(Omega) *)
  val thm_49_omega_in_on : TheoremRecord = {
    id = 49,
    name = "thm_omega_in_on",
    statement = In Omega (Const "On"),
    proofProgram =
      App (App (Const "pst_on_intro", Omega),
        Pair (#proofProgram thm_45_omega_set, #proofProgram thm_48_ord_omega))
  }

  (* 50. Class of Ordinals is Inductive: Ind(On) *)
  val thm_50_on_ind : TheoremRecord = {
    id = 50,
    name = "thm_on_ind",
    statement =
      And (In EmptySet (Const "On"))
          (Forall "a" TClass (Impl (In (Var "a") (Const "On"))
                                   (In (App (Const "SuccOrd", Var "a")) (Const "On")))),
    proofProgram =
      let
        val emptyInOn =
          App (App (Const "pst_on_intro", EmptySet),
            Pair (Const "pst_empty_set", Const "pst_empty_ord"))
        val succInOn =
          Lam ("a", TClass,
            Lam ("hIn", In (Var "a") (Const "On"),
              let
                val hAnd = App (App (Const "pst_on_elim", Var "a"), Var "hIn")
                val hSet = Fst hAnd
                val hSuccSet = App (App (Const "pst_ord_succ_set", Var "a"), hSet)
                val hSuccOrd = App (App (Const "pst_ord_succ_ord", Var "a"), hAnd)
                val hSuccPair = Pair (hSuccSet, hSuccOrd)
              in
                App (App (Const "pst_on_intro", App (Const "SuccOrd", Var "a")), hSuccPair)
              end))
      in
        Pair (emptyInOn, succInOn)
      end
  }

  (* 51. Cardinal Definition: Card(C) <-> exists K. |K| = C *)
  val def_51_is_card : TheoremRecord = {
    id = 51,
    name = "def_is_card",
    statement = Forall "C" TClass (Iff (App (Const "Card", Var "C")) (Exists "K" TClass (Eq (App (Const "CardOf", Var "K")) (Var "C")))),
    proofProgram =
      Lam ("C", TClass,
        DefIff (App (Const "Card", Var "C"))
               (Exists "K" TClass (Eq (App (Const "CardOf", Var "K")) (Var "C"))))
  }

  (* 52. Omega is Cardinal: Card(Omega) -- Derived by Argon from def_is_card + pst_cardof_omega *)
  val thm_52_omega_card : TheoremRecord = {
    id = 52,
    name = "thm_omega_card",
    statement = App (Const "Card", Omega),
    proofProgram =
      App (Snd (App (#proofProgram def_51_is_card, Omega)),
        ExIntro ("K", TClass, Eq (App (Const "CardOf", Var "K")) Omega) Omega (Const "pst_cardof_omega"))
  }

  (* 53. Use V as the witness for Card(On). If an injection f sent V into a
     set a, separate from a the outputs of inputs that omit their own output.
     This diagonal is a set. Its image under f gives a contradiction. *)
  val thm_53_on_card : TheoremRecord =
    let
      val on = Const "On"
      val bot = Const "False"
      fun apps f args = List.foldl (fn (x, g) => App (g, x)) f args
      fun asType ty body = Let ("typed%", ty, body, Var "typed%")
      fun comprehension x body = App (Const "Kappa", Lam (x, TClass, body))
      fun neg p = Impl p bot
      fun memberSet x a h = ExIntro ("container%", TClass, In x (Var "container%")) a h
      val a = Var "a%"
      val f = Var "f%"
      val z = Var "z%"
      val s = Var "s%"
      fun edge u v = In (apps (Const "DOPair") [u,v]) f
      fun totalAt u v = And (In v a) (edge u v)
      val mapF = apps (Const "ClassMap") [f,UnivV,a]
      val graph = And mapF (App (Const "Injective", f))
      val le = apps (Const "CardLessEq") [UnivV,a]
      val eligible = comprehension "a%" (And (In a on) le)
      fun omitted u v = And (edge u v) (neg (In v u))
      fun diagonalBody v = And (In v a) (Exists "s%" TClass (omitted s v))
      fun diagonalMember v = And (IsSet v) (diagonalBody v)
      val diagonal = comprehension "z%" (diagonalBody z)
      val diagonalSub = Lam ("z%", TClass, Lam ("hz%", In z diagonal,
                          Fst (Snd (asType (diagonalMember z) (Var "hz%")))))
      val diagonalSet = apps (Const "axm_heredity")
                          [diagonal,a,Pair (diagonalSub, Var "setA%")]
      val diagonalInV = asType (And (IsSet diagonal) (Const "True")) (Pair (diagonalSet, TrueIntro))
      val output = Var "output%"
      val zInA = Fst output
      val edgeDZ = Snd output
      val injective = asType (injectiveBody f) (Snd (Var "graph%"))
      val preimages = Pi ("x%", TClass, Pi ("u%", TClass,
                        Impl (edge (Var "x%") z) (Impl (edge (Var "u%") z) (Eq (Var "x%") (Var "u%")))))
      val sourceEq = apps (asType preimages (App (injective, z))) [diagonal,s,edgeDZ,Fst (Var "omits%")]
      val zInS = Transport (TClass, Lam ("w%", TClass, In z (Var "w%")),
                           diagonal, s, sourceEq, Var "inside%")
      val outside = Lam ("inside%", In z diagonal,
        ExElim (Snd (Snd (asType (diagonalMember z) (Var "inside%")))) bot
          ("s%", TClass, omitted s z) "omits%" (App (Snd (Var "omits%"), zInS)))
      val inside = asType (In z diagonal) (asType (diagonalMember z)
        (Pair (memberSet z a zInA, Pair (zInA,
          ExIntro ("s%", TClass, omitted s z) diagonal (Pair (edgeDZ, Var "outside%"))))))
      val contradiction = ExElim (apps (Snd (Snd (asType (classMapBody f UnivV a) (Fst (Var "graph%"))))) [diagonal,diagonalInV])
        bot ("z%", TClass, totalAt diagonal z) "output%"
        (Let ("outside%", neg (In z diagonal), outside, App (Var "outside%", inside)))
      val memberEligible = And (IsSet a) (And (In a on) le)
      val emptyFamily = Lam ("a%", TClass, Lam ("ha%", In a eligible,
        Let ("elig%", memberEligible, Var "ha%",
          Let ("setA%", IsSet a, Fst (Var "elig%"),
            ExElim (asType (Exists "f%" TClass graph) (Snd (Snd (Var "elig%")))) bot
              ("f%", TClass, graph) "graph%" contradiction))))
      val cardV = App (Const "CardOf", UnivV)
      val inter = App (Const "Inter", eligible)
      val forward = Lam ("h%", In z cardV, Fst (asType (And (In z on) (In z inter)) (Var "h%")))
      val allMembers = Lam ("a%", TClass, Lam ("ha%", In a eligible,
        apps (Const "pst_false_elim") [In z a, apps (Var "emptyFamily%") [a,Var "ha%"]]))
      val backward = Lam ("h%", In z on, asType (And (In z on) (In z inter))
        (Pair (Var "h%", asType (And (IsSet z) (Forall "a%" TClass (Impl (In a eligible) (In z a))))
          (Pair (memberSet z on (Var "h%"), allMembers)))))
      val cardEq = Let ("emptyFamily%", Forall "a%" TClass (neg (In a eligible)), emptyFamily,
        apps (Const "axm_extensionality") [cardV,on,Lam ("z%", TClass, Pair (forward,backward))])
    in
      {id = 53, name = "thm_on_card", statement = App (Const "Card", on),
       proofProgram = App (Snd (App (#proofProgram def_51_is_card, on)),
         ExIntro ("K", TClass, Eq (App (Const "CardOf", Var "K")) on) UnivV cardEq)}
    end

  (* 54. Universal Class Not Cardinal: ~Card(V) -- Derived by Argon from def_is_card + pst_cardof_never_v *)
  val thm_54_v_not_card : TheoremRecord = {
    id = 54,
    name = "thm_v_not_card",
    statement = Impl (App (Const "Card", UnivV)) (Const "False"),
    proofProgram =
      Lam ("hCardV", App (Const "Card", UnivV),
        let
          val hEx = App (Fst (App (#proofProgram def_51_is_card, UnivV)), Var "hCardV")
        in
          ExElim hEx (Const "False") ("K", TClass, Eq (App (Const "CardOf", Var "K")) UnivV) "hEqV"
            (App (App (Const "pst_cardof_never_v", Var "K"), Var "hEqV"))
        end)
  }

end;
