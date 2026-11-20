(**
  set_theory_prover/program/dependent_typechecker.ML
  Bidirectional Dependent Type Checker for Obelisk.

  FOUNDATIONAL SEMANTICS:
    - Non-Computational Classical Semantics: Obelisk formalizes classical set theory
      with Global Choice and classical logic. The semantics is declarative, not computational.
    - Compile-to-Check Invariant: The compiler checks well-typedness of derivations.
      Bytecode is NEVER produced.
    - Technically type theory may be computational without choice, but choice is mandatory
      for classical mathematics.

  Features:
    - Types depending on values (Pi, Sigma, Id, Refinement).
    - Dependent Application: (f a) has type B[x := a] when f has type Pi (x:A) -> B.
    - Dependent Pairs: (a, b) has type Sigma (x:A) * B where b has type B[x := a].
    - Propositional Equality: Id A x y with Refl witness.
    - Definitional Conversion: Types containing values are normalized before checking.
**)

structure DependentTypeChecker =
struct

  open DependentSyntax
  open DependentEval

  type Context = (string * Term) list

  exception TypeError of string

  fun lookup (ctx: Context) (x: string) : Term =
    case List.find (fn (v, _) => v = x) ctx of
      SOME (_, ty) => ty
    | NONE => raise TypeError ("Unbound identifier: " ^ x)

  (* Bidirectional checking: infer type of term *)
  fun infer (ctx: Context) (t: Term) : Term =
    case t of
      Universe i => Universe (i + 1)
    | TProp => Universe 0
    | TSet => Universe 0
    | TClass => Universe 1
    | TNat => Universe 0
    | NatLit _ => TNat
    | Succ n =>
        let val _ = check ctx n TNat in
          TNat
        end

    | Var x => lookup ctx x
    | Const c => lookup ctx c

    | Pi (x, a, b) =>
        let
          val sortA = infer ctx a
          val sortB = infer ((x, a) :: ctx) b
        in
          case (sortA, sortB) of
            (Universe i, Universe j) => Universe (Int.max (i, j))
          | _ => Universe 0
        end

    | Sigma (x, a, b) =>
        let
          val sortA = infer ctx a
          val sortB = infer ((x, a) :: ctx) b
        in
          case (sortA, sortB) of
            (Universe i, Universe j) => Universe (Int.max (i, j))
          | _ => Universe 0
        end

    | Id (a, u, v) =>
        let
          val _ = infer ctx a
          val _ = check ctx u a
          val _ = check ctx v a
        in
          TProp
        end

    | Refine (x, a, p) =>
        let
          val _ = infer ctx a
          val _ = check ((x, a) :: ctx) p TProp
        in
          Universe 0
        end

    | Lam (x, a, body) =>
        let
          val _ = infer ctx a
          val b = infer ((x, a) :: ctx) body
        in
          Pi (x, a, b)
        end

    | App (f, arg) =>
        let
          val fTy = eval [] (infer ctx f)
        in
          case fTy of
            Pi (x, a, b) =>
              let
                val _ = check ctx arg a
                (* DEPENDENT TYPE: replace x with argument value in return type! *)
                val resTy = subst x arg b
              in
                eval [] resTy
              end
          | _ =>
              raise TypeError ("Application of non-function type: " ^ termToString fTy)
        end

    | Pair (a, b) =>
        let
          val tyA = infer ctx a
          val tyB = infer ctx b
        in
          (* Non-dependent product fallback if not checked against Sigma *)
          Sigma ("_", tyA, tyB)
        end

    | Fst p =>
        let
          val pTy = eval [] (infer ctx p)
        in
          case pTy of
            Sigma (_, a, _) => a
          | _ => raise TypeError ("Fst expects Sigma/Pair type, got: " ^ termToString pTy)
        end

    | Snd p =>
        let
          val pTy = eval [] (infer ctx p)
        in
          case pTy of
            Sigma (x, a, b) =>
              (* DEPENDENT TYPE: second element has type B[x := fst p]! *)
              eval [] (subst x (Fst p) b)
          | _ => raise TypeError ("Snd expects Sigma/Pair type, got: " ^ termToString pTy)
        end

    | Refl x =>
        let
          val a = infer ctx x
        in
          Id (a, x, x)
        end

    | NatRec (p, base, step, target) =>
        let
          val _ = check ctx target TNat
          val pSort = eval [] (infer ctx p)
          val _ =
            case pSort of
              Pi (_, TNat, Universe _) => ()
            | Pi (_, TNat, TProp) => ()
            | _ => raise TypeError ("NatRec expects predicate P : Nat -> Type/Prop, got: " ^ termToString pSort)
          val expectedBase = eval [] (App (p, NatLit 0))
          val _ = check ctx base expectedBase
          val expectedStep = eval [] (Pi ("n", TNat, Pi ("ih", App (p, Var "n"), App (p, Succ (Var "n")))))
          val _ = check ctx step expectedStep
        in
          eval [] (App (p, target))
        end

    | Let (x, ty, e1, e2) =>
        let
          val _ = infer ctx ty
          val _ = check ctx e1 ty
        in
          infer ((x, ty) :: ctx) e2
        end

  (* Bidirectional checking: check term against expected type *)
  and check (ctx: Context) (t: Term) (expectedTy: Term) : unit =
    let
      val expectedNorm = eval [] expectedTy
    in
      case (t, expectedNorm) of
        (Lam (x, a, body), Pi (y, expectedA, expectedB)) =>
          if conv [] a expectedA then
            let
              val bodyExpected = subst y (Var x) expectedB
            in
              check ((x, a) :: ctx) body bodyExpected
            end
          else
            raise TypeError ("Parameter type mismatch: " ^ termToString a ^
                             " vs expected " ^ termToString expectedA)

      | (Const "fst", Pi (y, expectedA, expectedB)) =>
          let
            val pVar = if y = "_" then fresh "p" (List.map #1 ctx) else y
          in
            check ctx (Lam (pVar, expectedA, Fst (Var pVar))) (Pi (y, expectedA, expectedB))
          end

      | (Const "snd", Pi (y, expectedA, expectedB)) =>
          let
            val pVar = if y = "_" then fresh "p" (List.map #1 ctx) else y
          in
            check ctx (Lam (pVar, expectedA, Snd (Var pVar))) (Pi (y, expectedA, expectedB))
          end

      | (Pair (a, b), Sigma (x, tyA, tyB)) =>
          let
            val _ = check ctx a tyA
            (* DEPENDENT TYPE: check b against tyB[x := a] *)
            val expectedB = subst x a tyB
          in
            check ctx b expectedB
          end

      | (Refl x, Id (a, u, v)) =>
          let
            val _ = check ctx x a
            val uNorm = eval [] u
            val vNorm = eval [] v
            val xNorm = eval [] x
          in
            if conv [] uNorm xNorm andalso conv [] vNorm xNorm then ()
            else
              raise TypeError ("Refl cannot prove equality: " ^ termToString uNorm ^
                               " != " ^ termToString vNorm)
          end

      | (Let (x, ty, e1, e2), _) =>
          let
            val _ = infer ctx ty
            val _ = check ctx e1 ty
          in
            check ((x, ty) :: ctx) e2 expectedNorm
          end

      | _ =>
          let
            val inferred = infer ctx t
          in
            if conv [] inferred expectedNorm then ()
            else
              raise TypeError ("Type mismatch:\n  Expected: " ^ termToString expectedNorm ^
                               "\n  Actual:   " ^ termToString inferred)
          end
    end

  (* Check declaration and return new context entry *)
  fun checkDecl (ctx: Context) (d: Decl) : Context =
    case d of
      ValDecl (name, ty, expr) =>
        let
          val _ = infer ctx ty
          val _ = check ctx expr ty
        in
          (name, ty) :: ctx
        end

    | FunDecl (name, params, retTy, body) =>
        let
          (* Construct dependent Pi type from parameters *)
          val fullTy = List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) retTy params
          val bodyCtx = List.rev params @ ctx
          val _ = infer bodyCtx retTy
          val _ = check bodyCtx body retTy
        in
          (name, fullTy) :: ctx
        end

    | TypeDecl (name, params, body) =>
        let
          val fullTy = List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) (Universe 0) params
          val bodyCtx = List.rev params @ ctx
          val _ = infer bodyCtx body
        in
          (name, fullTy) :: ctx
        end

end;
