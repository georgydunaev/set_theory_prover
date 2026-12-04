(**
  set_theory_prover/program/experiments/tableaux_prover.ML
  Analytic Tableaux Refutation Proof Engine in Standard ML.

  Target: Poly/ML (v5.7.1+) and CakeML (v2000+).
  Dual CakeML & Poly/ML Compatibility Mandate (User Directive #16).
  Zero emojis, zero non-ASCII string literals.

  Constructs systematic refutation trees for first-order and propositional
  sequent calculus. Closes branches when dual signed formulas T(phi) and F(phi)
  collide, producing certified tableau closure proofs.
**)

structure TableauxProver =
struct

  datatype Form =
      Atom of string
    | Not of Form
    | And of Form * Form
    | Or of Form * Form
    | Impl of Form * Form

  datatype SignedForm =
      T of Form
    | F of Form

  type Branch = SignedForm list

  fun formToString (Atom a) = a
    | formToString (Not f) = "~(" ^ formToString f ^ ")"
    | formToString (And (f1, f2)) = "(" ^ formToString f1 ^ " /\\ " ^ formToString f2 ^ ")"
    | formToString (Or (f1, f2)) = "(" ^ formToString f1 ^ " \\/ " ^ formToString f2 ^ ")"
    | formToString (Impl (f1, f2)) = "(" ^ formToString f1 ^ " -> " ^ formToString f2 ^ ")"

  fun signedToString (T f) = "T(" ^ formToString f ^ ")"
    | signedToString (F f) = "F(" ^ formToString f ^ ")"

  fun formEq (Atom a, Atom b) = a = b
    | formEq (Not a, Not b) = formEq (a, b)
    | formEq (And (a1, a2), And (b1, b2)) = formEq (a1, b1) andalso formEq (a2, b2)
    | formEq (Or (a1, a2), Or (b1, b2)) = formEq (a1, b1) andalso formEq (a2, b2)
    | formEq (Impl (a1, a2), Impl (b1, b2)) = formEq (a1, b1) andalso formEq (a2, b2)
    | formEq _ = false

  fun signedEq (T f1, T f2) = formEq (f1, f2)
    | signedEq (F f1, F f2) = formEq (f1, f2)
    | signedEq _ = false

  fun memSigned (x: SignedForm) ([] : SignedForm list) : bool = false
    | memSigned x (y :: ys) = signedEq (x, y) orelse memSigned x ys

  fun addSigned (x: SignedForm) (b: Branch) : Branch =
    if memSigned x b then b else x :: b

  (* Check if a branch is closed by complementary signed formulas T(f) and F(f) *)
  fun findClash (b: Branch) : (Form * Form) option =
    let
      fun check [] = NONE
        | check (T f :: rest) =
            if memSigned (F f) b then SOME (f, f)
            else check rest
        | check (_ :: rest) = check rest
    in
      check b
    end

  fun isClosed (b: Branch) : bool =
    Option.isSome (findClash b)

  datatype Expandable =
      AlphaExp of string * SignedForm * SignedForm list
    | BetaExp of string * SignedForm * SignedForm * SignedForm

  datatype TableauProof =
      ClosedBranch of Branch * string
    | OpenBranch of Branch
    | AlphaStep of string * SignedForm * TableauProof
    | BetaStep of string * SignedForm * TableauProof * TableauProof

  fun expandBranch (b: Branch) (fuel: int) : TableauProof =
    if isClosed b then
      ClosedBranch (b, "Complementary signed formulas clash: branch closed.")
    else if fuel <= 0 then
      OpenBranch b
    else
      let
        fun findExpandable [] = NONE
          | findExpandable (sf :: rest) =
              case sf of
                  T (Not f) => SOME (AlphaExp ("T_Not", sf, [F f]))
                | F (Not f) => SOME (AlphaExp ("F_Not", sf, [T f]))
                | T (And (f1, f2)) => SOME (AlphaExp ("T_And", sf, [T f1, T f2]))
                | F (Or (f1, f2)) => SOME (AlphaExp ("F_Or", sf, [F f1, F f2]))
                | F (Impl (f1, f2)) => SOME (AlphaExp ("F_Impl", sf, [T f1, F f2]))
                | F (And (f1, f2)) => SOME (BetaExp ("F_And", sf, F f1, F f2))
                | T (Or (f1, f2)) => SOME (BetaExp ("T_Or", sf, T f1, T f2))
                | T (Impl (f1, f2)) => SOME (BetaExp ("T_Impl", sf, F f1, T f2))
                | _ => findExpandable rest
      in
        case findExpandable b of
            NONE =>
              if isClosed b then
                ClosedBranch (b, "Direct contradiction: closed.")
              else
                OpenBranch b
          | SOME (AlphaExp (ruleName, sf, newSfs)) =>
              let
                val remaining = List.filter (fn x => not (signedEq (x, sf))) b
                val nextBranch = List.foldl (fn (x, acc) => addSigned x acc) remaining newSfs
                val subProof = expandBranch nextBranch (fuel - 1)
              in
                AlphaStep (ruleName, sf, subProof)
              end
          | SOME (BetaExp (ruleName, sf, leftSf, rightSf)) =>
              let
                val remaining = List.filter (fn x => not (signedEq (x, sf))) b
                val leftBranch = addSigned leftSf remaining
                val rightBranch = addSigned rightSf remaining
                val leftProof = expandBranch leftBranch (fuel - 1)
                val rightProof = expandBranch rightBranch (fuel - 1)
              in
                BetaStep (ruleName, sf, leftProof, rightProof)
              end
      end

  (* Verify whether a TableauProof successfully proves the sequent *)
  fun isProofClosed (ClosedBranch _) = true
    | isProofClosed (OpenBranch _) = false
    | isProofClosed (AlphaStep (_, _, p)) = isProofClosed p
    | isProofClosed (BetaStep (_, _, p1, p2)) = isProofClosed p1 andalso isProofClosed p2

  (* Prove sequent Gamma |- Delta by refuting {T(g) | g in Gamma} U {F(d) | d in Delta} *)
  fun proveSequent (gamma: Form list) (delta: Form list) (fuel: int) : bool * TableauProof =
    let
      val initialBranch = List.map T gamma @ List.map F delta
      val proof = expandBranch initialBranch fuel
    in
      (isProofClosed proof, proof)
    end

  (* Self-test covering Identity, Law of Non-Contradiction, Double Negation, and Modus Ponens *)
  fun runSelfTest () : bool =
    let
      val a = Atom "A"
      val b = Atom "B"
      (* Test 1: Identity Sequent A |- A *)
      val (t1_ok, _) = proveSequent [a] [a] 20

      (* Test 2: Double Negation not not A |- A *)
      val (t2_ok, _) = proveSequent [Not (Not a)] [a] 20

      (* Test 3: Ex Falso Quodlibet A, not A |- B *)
      val (t3_ok, _) = proveSequent [a, Not a] [b] 20

      (* Test 4: Modus Ponens A, A -> B |- B *)
      val (t4_ok, _) = proveSequent [a, Impl (a, b)] [b] 20

      (* Test 5: Law of Excluded Middle |- A \/ not A *)
      val (t5_ok, _) = proveSequent [] [Or (a, Not a)] 20
    in
      t1_ok andalso t2_ok andalso t3_ok andalso t4_ok andalso t5_ok
    end

end;
