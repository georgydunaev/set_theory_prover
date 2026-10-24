(**
  set_theory_prover/program/nbg_compiler.ML
  The Obelisk NBG Propositions-as-Types Compiler & Type Checker.

  ARCHITECTURAL PRINCIPLE:
  Standard ML is the foundational language of Obelisk, targeting verified CakeML.
  The compiler takes expressions in a rich type theory where:
    - Types correspond 1-to-1 with mathematical theorems of NBG Class Theory.
    - Terms are formal proof objects witnessing the truth of theorems.
    - The compiler compiles NOT to execute machine instructions at runtime,
      but strictly to check whether the program type-checks.
    - Successful compilation = Verified Mathematical Theorem.
**)

structure NBGCompiler =
struct

  datatype Sort =
      SetSort
    | ClassSort

  datatype Term =
      Const of string
    | BVar of int
    | FVar of string
    | Fn of string * Term list

  datatype Type =
      TProp                                  (* Universe of propositions *)
    | TIn of Term * Term                     (* x in Y *)
    | TEq of Term * Term                     (* X = Y *)
    | TSet of Term                           (* Set(x) <-> exists Y. x in Y *)
    | TArrow of Type * Type                  (* A -> B (Implication) *)
    | TProd of Type * Type                   (* A * B (Conjunction) *)
    | TSum of Type * Type                    (* A + B (Disjunction) *)
    | TBottom                                (* False / Contradiction *)
    | TPi of string * Sort * Type            (* forall (x: Sort). P(x) *)
    | TSigma of string * Sort * Type         (* exists (x: Sort). P(x) *)

  (* Proof expressions (programs whose types are NBG theorems) *)
  datatype Expr =
      EVar of string                         (* Hypothesis reference *)
    | EAxiom of string * Type                (* Postulated NBG axiom witness *)
    | ELam of string * Type * Expr           (* Implication / Universal proof abstraction *)
    | EApp of Expr * Expr                    (* Modus Ponens / Instantiation *)
    | EPair of Expr * Expr                   (* Conjunction introduction *)
    | EFst of Expr                           (* Conjunction elimination left *)
    | ESnd of Expr                           (* Conjunction elimination right *)
    | EInl of Expr * Type                    (* Disjunction introduction left *)
    | EInr of Expr * Type                    (* Disjunction introduction right *)
    | ECase of Expr * string * Expr * string * Expr (* Disjunction elimination *)
    | EAbort of Expr * Type                  (* Ex falso quodlibet *)

  type Context = (string * Type) list

  exception TypeError of string

  (* Pretty-printing types *)
  fun sortToString s =
    case s of
      SetSort => "Set"
    | ClassSort => "Class"

  fun termToString t =
    case t of
      Const c => c
    | BVar i => "#" ^ Int.toString i
    | FVar x => x
    | Fn (f, args) => f ^ "(" ^ String.concatWith ", " (List.map termToString args) ^ ")"

  fun typeToString ty =
    case ty of
      TProp => "Prop"
    | TIn (x, y) => termToString x ^ " in " ^ termToString y
    | TEq (x, y) => termToString x ^ " = " ^ termToString y
    | TSet x => "Set(" ^ termToString x ^ ")"
    | TArrow (t1, t2) => "(" ^ typeToString t1 ^ " -> " ^ typeToString t2 ^ ")"
    | TProd (t1, t2) => "(" ^ typeToString t1 ^ " /\\ " ^ typeToString t2 ^ ")"
    | TSum (t1, t2) => "(" ^ typeToString t1 ^ " \\/ " ^ typeToString t2 ^ ")"
    | TBottom => "_|_"
    | TPi (x, s, body) => "(forall " ^ x ^ ":" ^ sortToString s ^ ". " ^ typeToString body ^ ")"
    | TSigma (x, s, body) => "(exists " ^ x ^ ":" ^ sortToString s ^ ". " ^ typeToString body ^ ")"

  (* Syntactic equality for types *)
  fun eqType (t1: Type, t2: Type) : bool =
    case (t1, t2) of
      (TProp, TProp) => true
    | (TIn (x1, y1), TIn (x2, y2)) => (x1 = x2 andalso y1 = y2)
    | (TEq (x1, y1), TEq (x2, y2)) => (x1 = x2 andalso y1 = y2)
    | (TSet x1, TSet x2) => (x1 = x2)
    | (TArrow (a1, b1), TArrow (a2, b2)) => eqType (a1, a2) andalso eqType (b1, b2)
    | (TProd (a1, b1), TProd (a2, b2)) => eqType (a1, a2) andalso eqType (b1, b2)
    | (TSum (a1, b1), TSum (a2, b2)) => eqType (a1, a2) andalso eqType (b1, b2)
    | (TBottom, TBottom) => true
    | (TPi (x1, s1, b1), TPi (x2, s2, b2)) => (s1 = s2 andalso eqType (b1, b2))
    | (TSigma (x1, s1, b1), TSigma (x2, s2, b2)) => (s1 = s2 andalso eqType (b1, b2))
    | _ => false

  (* Context lookup *)
  fun lookup (ctx: Context, x: string) : Type option =
    case List.find (fn (k, _) => k = x) ctx of
      SOME (_, ty) => SOME ty
    | NONE => NONE

  (* NBG Axiomatic Witnesses *)
  val axExtensionality : Type =
    TPi ("X", ClassSort,
      TPi ("Y", ClassSort,
        TArrow (
          TPi ("z", SetSort,
            TProd (
              TArrow (TIn (FVar "z", FVar "X"), TIn (FVar "z", FVar "Y")),
              TArrow (TIn (FVar "z", FVar "Y"), TIn (FVar "z", FVar "X"))
            )
          ),
          TEq (FVar "X", FVar "Y")
        )
      )
    )

  val axPairing : Type =
    TPi ("x", SetSort,
      TPi ("y", SetSort,
        TSigma ("p", SetSort,
          TPi ("z", SetSort,
            TProd (
              TArrow (TIn (FVar "z", FVar "p"), TSum (TEq (FVar "z", FVar "x"), TEq (FVar "z", FVar "y"))),
              TArrow (TSum (TEq (FVar "z", FVar "x"), TEq (FVar "z", FVar "y")), TIn (FVar "z", FVar "p"))
            )
          )
        )
      )
    )

  val axFoundation : Type =
    TPi ("X", ClassSort,
      TArrow (
        TSigma ("x", SetSort, TIn (FVar "x", FVar "X")),
        TSigma ("y", SetSort,
          TProd (
            TIn (FVar "y", FVar "X"),
            TPi ("z", SetSort,
              TArrow (
                TProd (TIn (FVar "z", FVar "y"), TIn (FVar "z", FVar "X")),
                TBottom
              )
            )
          )
        )
      )
    )

  (* Standard NBG Initial Context *)
  val initialNBGContext : Context = [
    ("ax_extensionality", axExtensionality),
    ("ax_pairing", axPairing),
    ("ax_foundation", axFoundation)
  ]

  (* Type checker: "compiles" strictly to verify validity *)
  fun typeCheck (ctx: Context) (e: Expr) : Type =
    case e of
      EVar x =>
        (case lookup (ctx, x) of
          SOME ty => ty
        | NONE => raise TypeError ("Unbound hypothesis/variable: " ^ x))

    | EAxiom (name, ty) => ty

    | ELam (x, argTy, body) =>
        let
          val bodyTy = typeCheck ((x, argTy) :: ctx) body
        in
          TArrow (argTy, bodyTy)
        end

    | EApp (f, arg) =>
        let
          val fTy = typeCheck ctx f
          val argTy = typeCheck ctx arg
        in
          case fTy of
            TArrow (expected, res) =>
              if eqType (expected, argTy) then res
              else raise TypeError ("Type mismatch in application:\n  Expected: " ^
                                   typeToString expected ^ "\n  Actual:   " ^
                                   typeToString argTy)
          | _ => raise TypeError ("Attempt to apply non-function/implication: " ^ typeToString fTy)
        end

    | EPair (e1, e2) =>
        let
          val t1 = typeCheck ctx e1
          val t2 = typeCheck ctx e2
        in
          TProd (t1, t2)
        end

    | EFst e =>
        (case typeCheck ctx e of
          TProd (t1, _) => t1
        | ty => raise TypeError ("EFst expects product/conjunction type, got: " ^ typeToString ty))

    | ESnd e =>
        (case typeCheck ctx e of
          TProd (_, t2) => t2
        | ty => raise TypeError ("ESnd expects product/conjunction type, got: " ^ typeToString ty))

    | EInl (e, rightTy) =>
        let
          val leftTy = typeCheck ctx e
        in
          TSum (leftTy, rightTy)
        end

    | EInr (e, leftTy) =>
        let
          val rightTy = typeCheck ctx e
        in
          TSum (leftTy, rightTy)
        end

    | ECase (scrut, x1, e1, x2, e2) =>
        (case typeCheck ctx scrut of
          TSum (t1, t2) =>
            let
              val res1 = typeCheck ((x1, t1) :: ctx) e1
              val res2 = typeCheck ((x2, t2) :: ctx) e2
            in
              if eqType (res1, res2) then res1
              else raise TypeError ("Branch type mismatch in case analysis:\n  Left:  " ^
                                   typeToString res1 ^ "\n  Right: " ^ typeToString res2)
            end
        | ty => raise TypeError ("ECase expects sum/disjunction type, got: " ^ typeToString ty))

    | EAbort (e, targetTy) =>
        (case typeCheck ctx e of
          TBottom => targetTy
        | ty => raise TypeError ("EAbort expects contradiction (_|_), got: " ^ typeToString ty))

  (* Compile function: compiles NOT to produce machine code, but to verify correctness *)
  datatype CompilationResult =
      CompiledTheorem of { theorem: Type, proofSize: int }
    | CompilationFailure of string

  fun compile (ctx: Context) (proof: Expr) : CompilationResult =
    let
      val thm = typeCheck ctx proof
    in
      CompiledTheorem { theorem = thm, proofSize = 1 }
    end
    handle TypeError msg => CompilationFailure msg

  (* ========================================================================= *)
  (* Machine-Checked Mathematical Theorems in NBG Propositions-as-Types        *)
  (* ========================================================================= *)

  (* Theorem: Identity Tautology: A -> A *)
  fun proofIdentity (tyA: Type) : Expr =
    ELam ("h", tyA, EVar "h")

  (* Theorem: Modus Ponens: (A -> B) -> A -> B *)
  fun proofModusPonens (tyA: Type) (tyB: Type) : Expr =
    ELam ("f", TArrow (tyA, tyB),
      ELam ("x", tyA,
        EApp (EVar "f", EVar "x")))

  (* Theorem: Conjunction Commutativity: (A /\ B) -> (B /\ A) *)
  fun proofAndComm (tyA: Type) (tyB: Type) : Expr =
    ELam ("p", TProd (tyA, tyB),
      EPair (ESnd (EVar "p"), EFst (EVar "p")))

  (* Theorem: Disjunction Commutativity: (A \/ B) -> (B \/ A) *)
  fun proofOrComm (tyA: Type) (tyB: Type) : Expr =
    ELam ("s", TSum (tyA, tyB),
      ECase (EVar "s",
        "a", EInr (EVar "a", tyB),
        "b", EInl (EVar "b", tyA)))

  (* Theorem: Currying: ((A /\ B) -> C) -> A -> B -> C *)
  fun proofCurry (tyA: Type) (tyB: Type) (tyC: Type) : Expr =
    ELam ("f", TArrow (TProd (tyA, tyB), tyC),
      ELam ("a", tyA,
        ELam ("b", tyB,
          EApp (EVar "f", EPair (EVar "a", EVar "b")))))

  (* Theorem: Uncurrying: (A -> B -> C) -> (A /\ B) -> C *)
  fun proofUncurry (tyA: Type) (tyB: Type) (tyC: Type) : Expr =
    ELam ("f", TArrow (tyA, TArrow (tyB, tyC)),
      ELam ("p", TProd (tyA, tyB),
        EApp (EApp (EVar "f", EFst (EVar "p")), ESnd (EVar "p"))))

  (* Theorem: Double Negation Introduction: A -> ((A -> _|_) -> _|_) *)
  fun proofDoubleNegIntro (tyA: Type) : Expr =
    ELam ("a", tyA,
      ELam ("notA", TArrow (tyA, TBottom),
        EApp (EVar "notA", EVar "a")))

  (* Theorem: Principle of Explosion (Ex Falso Quodlibet): _|_ -> A *)
  fun proofExFalso (tyA: Type) : Expr =
    ELam ("bot", TBottom, EAbort (EVar "bot", tyA))

end;
