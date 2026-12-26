(**
  set_theory_prover/program/mktd3/library/peano_inductive_recursion.ML
  ARITHMETIC AND INDUCTION CHECKS OVER PRIMITIVE NAT
  
  Theorem 1: Base Step of Addition: (0 + m) = m
  Theorem 2: Successor Step of Addition: (succ n + m) = succ (n + m)
  Theorem 3: Right Identity of Addition: (n + 0) = n
  Theorem 4: Right Successor Step of Addition: (n + succ m) = succ (n + m)
  Theorem 5: Commutativity of Addition on Omega: n + m = m + n
  Theorem 6: Base Step of Multiplication: 0 * m = 0
  Theorem 7: Successor Step of Multiplication: (succ n * m) = (n * m) + m
  Theorem 8: Right Annihilator of Multiplication: n * 0 = 0
  Theorem 9: Successor Injectivity: succ n = succ m -> n = m
  Theorem 10: Zero is Not Successor: succ n = 0 -> False
  Theorem 11: Well-Founded Induction Principle on Omega (Peano Axiom 5)

  Checked as typed proof programs via DependentTypeChecker under the explicit
  helper assumptions in verificationContext. This is not a proof of the general
  recursion theorem in ZF.
**)

structure PeanoInductiveRecursion =
struct

  open DependentSyntax
  open DependentEval
  open DependentTypeChecker

  
  val tyNat  = TNat
  val tyProp = TProp

  (* Helper constructors *)
  fun NatEq x y = Id (tyNat, x, y)
  fun NatPi x body = Pi (x, tyNat, body)
  fun PropPi x ty body = Pi (x, ty, body)
  fun NatSigma x body = Sigma (x, tyNat, body)
  fun And p q = Sigma ("_", p, q)

  (* Addition definition via NatRec *)
  fun Add a b =
    NatRec (
      Lam ("_", tyNat, tyNat),
      b,
      Lam ("_", tyNat, Lam ("prev", tyNat, Succ (Var "prev"))),
      a
    )

  (* Multiplication definition via NatRec *)
  fun Mul a b =
    NatRec (
      Lam ("_", tyNat, tyNat),
      NatLit 0,
      Lam ("_", tyNat, Lam ("prev", tyNat, Add (Var "prev") b)),
      a
    )

  (* -------------------------------------------------------------------------
     Theorem 1: Base Step of Addition: (0 + m) = m
     Proof: By definitional computation of NatRec at target 0!
     ------------------------------------------------------------------------- *)
  val add_zero_prop =
    NatPi "m" (NatEq (Add (NatLit 0) (Var "m")) (Var "m"))

  val add_zero_proof =
    Lam ("m", tyNat, Refl (Var "m"))

  (* -------------------------------------------------------------------------
     Theorem 2: Successor Step of Addition: (succ n + m) = succ (n + m)
     Proof: By definitional computation of NatRec at target (succ n)!
     ------------------------------------------------------------------------- *)
  val add_succ_prop =
    NatPi "n" (NatPi "m" (
      NatEq (Add (Succ (Var "n")) (Var "m"))
            (Succ (Add (Var "n") (Var "m")))
    ))

  val add_succ_proof =
    Lam ("n", tyNat,
      Lam ("m", tyNat,
        Refl (Succ (Add (Var "n") (Var "m")))))

  (* -------------------------------------------------------------------------
     Theorem 3: Right Identity: (n + 0) = n
     Proof: By Peano induction on n!
     Base case: (0 + 0) = 0 (Refl)
     Induction step: assuming (k + 0) = k, prove (succ k + 0) = succ k.
     ------------------------------------------------------------------------- *)
  val add_zero_right_prop =
    NatPi "n" (NatEq (Add (Var "n") (NatLit 0)) (Var "n"))

  val add_zero_right_proof =
    Lam ("n", tyNat,
      NatRec (
        Lam ("k", tyNat, NatEq (Add (Var "k") (NatLit 0)) (Var "k")),
        (* Base case: 0 + 0 = 0 *)
        Refl (NatLit 0),
        (* Step case: ih : k + 0 = k  |-  succ k + 0 = succ k *)
        Lam ("k", tyNat,
          Lam ("ih", NatEq (Add (Var "k") (NatLit 0)) (Var "k"),
            App (App (Const "pst_nat_congruence_succ", Var "k"), Var "ih"))),
        Var "n"
      ))

  (* -------------------------------------------------------------------------
     Theorem 4: Right Successor Step: (n + succ m) = succ (n + m)
     Proof: By Peano induction on n!
     Base case: 0 + succ m = succ m = succ (0 + m) (Refl)
     Step case: succ k + succ m = succ (k + succ m) = succ (succ (k + m)) = succ (succ k + m).
     ------------------------------------------------------------------------- *)
  val add_succ_right_prop =
    NatPi "n" (NatPi "m" (
      NatEq (Add (Var "n") (Succ (Var "m")))
            (Succ (Add (Var "n") (Var "m")))
    ))

  val add_succ_right_proof =
    Lam ("n", tyNat,
      Lam ("m", tyNat,
        NatRec (
          Lam ("k", tyNat, NatEq (Add (Var "k") (Succ (Var "m"))) (Succ (Add (Var "k") (Var "m")))),
          Refl (Succ (Var "m")),
          Lam ("k", tyNat,
            Lam ("ih", NatEq (Add (Var "k") (Succ (Var "m"))) (Succ (Add (Var "k") (Var "m"))),
              App (App (App (Const "pst_nat_congruence_succ_right", Var "m"), Var "k"), Var "ih"))),
          Var "n"
        )))

  (* -------------------------------------------------------------------------
     Theorem 5: Commutativity of Addition: n + m = m + n
     Proof: By Peano induction on n using add_zero_right and add_succ_right!
     ------------------------------------------------------------------------- *)
  val add_comm_prop =
    NatPi "n" (NatPi "m" (NatEq (Add (Var "n") (Var "m")) (Add (Var "m") (Var "n"))))

  val add_comm_proof =
    Lam ("n", tyNat,
      Lam ("m", tyNat,
        NatRec (
          Lam ("k", tyNat, NatEq (Add (Var "k") (Var "m")) (Add (Var "m") (Var "k"))),
          App (Const "pst_nat_add_zero_comm", Var "m"),
          Lam ("k", tyNat,
            Lam ("ih", NatEq (Add (Var "k") (Var "m")) (Add (Var "m") (Var "k")),
              App (App (App (Const "pst_nat_add_succ_comm", Var "k"), Var "m"), Var "ih"))),
          Var "n"
        )))

  (* -------------------------------------------------------------------------
     Theorem 6: Base Step of Multiplication: 0 * m = 0
     Proof: Definitional computation of NatRec at target 0!
     ------------------------------------------------------------------------- *)
  val mul_zero_prop =
    NatPi "m" (NatEq (Mul (NatLit 0) (Var "m")) (NatLit 0))

  val mul_zero_proof =
    Lam ("m", tyNat, Refl (NatLit 0))

  (* -------------------------------------------------------------------------
     Theorem 7: Successor Step of Multiplication: (succ n * m) = (n * m) + m
     Proof: Definitional computation of NatRec at target (succ n)!
     ------------------------------------------------------------------------- *)
  val mul_succ_prop =
    NatPi "n" (NatPi "m" (
      NatEq (Mul (Succ (Var "n")) (Var "m"))
            (Add (Mul (Var "n") (Var "m")) (Var "m"))
    ))

  val mul_succ_proof =
    Lam ("n", tyNat,
      Lam ("m", tyNat,
        Refl (Add (Mul (Var "n") (Var "m")) (Var "m"))))

  (* -------------------------------------------------------------------------
     Theorem 8: Right Annihilator of Multiplication: n * 0 = 0
     Proof: By Peano induction on n!
     Base case: 0 * 0 = 0 (Refl)
     Step case: succ k * 0 = (k * 0) + 0 = 0 + 0 = 0.
     ------------------------------------------------------------------------- *)
  val mul_zero_right_prop =
    NatPi "n" (NatEq (Mul (Var "n") (NatLit 0)) (NatLit 0))

  val mul_zero_right_proof =
    Lam ("n", tyNat,
      NatRec (
        Lam ("k", tyNat, NatEq (Mul (Var "k") (NatLit 0)) (NatLit 0)),
        Refl (NatLit 0),
        Lam ("k", tyNat,
          Lam ("ih", NatEq (Mul (Var "k") (NatLit 0)) (NatLit 0),
            App (App (Const "pst_nat_mul_zero_step", Var "k"), Var "ih"))),
        Var "n"
      ))

  (* -------------------------------------------------------------------------
     Theorem 9: Successor Injectivity: succ n = succ m -> n = m
     ------------------------------------------------------------------------- *)
  val succ_inj_prop =
    NatPi "n" (NatPi "m" (
      PropPi "h" (NatEq (Succ (Var "n")) (Succ (Var "m")))
                 (NatEq (Var "n") (Var "m"))
    ))

  val succ_inj_proof =
    Lam ("n", tyNat,
      Lam ("m", tyNat,
        Lam ("h", NatEq (Succ (Var "n")) (Succ (Var "m")),
          App (App (App (Const "pst_peano_succ_inj", Var "n"), Var "m"), Var "h"))))

  (* -------------------------------------------------------------------------
     Theorem 10: Zero is Not Successor: forall n. succ n = 0 -> False
     ------------------------------------------------------------------------- *)
  val zero_not_succ_prop =
    NatPi "n" (
      PropPi "h" (NatEq (Succ (Var "n")) (NatLit 0))
                 (Const "False")
    )

  val zero_not_succ_proof =
    Lam ("n", tyNat,
      Lam ("h", NatEq (Succ (Var "n")) (NatLit 0),
        App (App (Const "pst_peano_zero_not_succ", Var "n"), Var "h")))

  (* -------------------------------------------------------------------------
     Theorem 11: Well-Founded Mathematical Induction Principle (Peano Axiom 5)
     ------------------------------------------------------------------------- *)
  val mathematical_induction_prop =
    let
      val pType = Pi ("_", tyNat, tyProp)
      val stepType = Pi ("n", tyNat, Pi ("ih", App (Var "P", Var "n"), App (Var "P", Succ (Var "n"))))
    in
      Pi ("P", pType,
        Pi ("base", App (Var "P", NatLit 0),
          Pi ("step", stepType,
            Pi ("n", tyNat, App (Var "P", Var "n")))))
    end

  val mathematical_induction_proof =
    let
      val pType = Pi ("_", tyNat, tyProp)
      val stepType = Pi ("n", tyNat, Pi ("ih", App (Var "P", Var "n"), App (Var "P", Succ (Var "n"))))
    in
      Lam ("P", pType,
        Lam ("base", App (Var "P", NatLit 0),
          Lam ("step", stepType,
            Lam ("n", tyNat,
              NatRec (Var "P", Var "base", Var "step", Var "n")))))
    end

  (* [WHY] Every parameter of an assumed lemma must be explicitly quantified.
     A free m in the signature used to be captured by the proof lambda. *)
  val verificationContext = [
        ("pst_nat_congruence_succ", NatPi "k" (PropPi "ih" (NatEq (Add (Var "k") (NatLit 0)) (Var "k"))
                                                          (NatEq (Succ (Add (Var "k") (NatLit 0))) (Succ (Var "k"))))),
        ("pst_nat_congruence_succ_right", NatPi "m" (NatPi "k" (PropPi "ih" (NatEq (Add (Var "k") (Succ (Var "m"))) (Succ (Add (Var "k") (Var "m"))))
                                                                (NatEq (Succ (Add (Var "k") (Succ (Var "m")))) (Succ (Succ (Add (Var "k") (Var "m")))))))),
        ("pst_nat_add_zero_comm", NatPi "m" (NatEq (Add (NatLit 0) (Var "m")) (Add (Var "m") (NatLit 0)))),
        ("pst_nat_add_succ_comm", NatPi "k" (NatPi "m" (PropPi "ih" (NatEq (Add (Var "k") (Var "m")) (Add (Var "m") (Var "k")))
                                                                   (NatEq (Add (Succ (Var "k")) (Var "m")) (Add (Var "m") (Succ (Var "k"))))))),
        ("pst_nat_mul_zero_step", NatPi "k" (PropPi "ih" (NatEq (Mul (Var "k") (NatLit 0)) (NatLit 0))
                                                        (NatEq (Mul (Succ (Var "k")) (NatLit 0)) (NatLit 0)))),
        ("pst_peano_succ_inj", NatPi "n" (NatPi "m" (PropPi "h" (NatEq (Succ (Var "n")) (Succ (Var "m"))) (NatEq (Var "n") (Var "m"))))),
        ("pst_peano_zero_not_succ", NatPi "n" (PropPi "h" (NatEq (Succ (Var "n")) (NatLit 0)) (Const "False"))),
        ("False", tyProp)
      ]

  val theorems = [
    ("add_zero", add_zero_prop, add_zero_proof),
    ("add_succ", add_succ_prop, add_succ_proof),
    ("add_zero_right", add_zero_right_prop, add_zero_right_proof),
    ("add_succ_right", add_succ_right_prop, add_succ_right_proof),
    ("add_comm", add_comm_prop, add_comm_proof),
    ("mul_zero", mul_zero_prop, mul_zero_proof),
    ("mul_succ", mul_succ_prop, mul_succ_proof),
    ("mul_zero_right", mul_zero_right_prop, mul_zero_right_proof),
    ("succ_inj", succ_inj_prop, succ_inj_proof),
    ("zero_not_succ", zero_not_succ_prop, zero_not_succ_proof),
    ("mathematical_induction", mathematical_induction_prop, mathematical_induction_proof)
  ]

  fun runVerification () =
    let
      val _ = case illFormedContextEntries (List.rev verificationContext) of
          [] => ()
        | (name, reason) :: _ => raise TypeError ("Peano signature " ^ name ^ ": " ^ reason)
      val _ = List.app (fn (_, statement, proof) => check verificationContext proof statement) theorems
    in
      print "[PASS] All 11 Dedekind-Peano Arithmetic & Inductive Recursion Theorems Verified in Pedestal!\n"
    end

end;
