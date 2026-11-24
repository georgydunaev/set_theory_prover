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

  (* [WHY] Constants live in the global signature, which is the suffix of the context
     (local binders are prepended).  Looking Const c up like a variable let a local
     binder named c shadow the constant: typing then used the binder's type, while
     substitution (which never replaces Const) and unfoldDefs still treated c as the
     global constant, e.g. (fn (V:Nat) => Const "V") 0 was typed Nat but reduces to the
     class V.  A constant therefore resolves to its LAST declaration. *)
  fun lookupConst (ctx: Context) (c: string) : Term =
    case List.foldl (fn ((v, ty), acc) => if v = c then SOME ty else acc) NONE ctx of
      SOME ty => ty
    | NONE => raise TypeError ("Unknown constant: " ^ c)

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
    | Const c => lookupConst ctx c

    (* [WHY] Formation rules (audit #8079): every domain/codomain/carrier must be
       a TYPE, i.e. its own type must normalize to a sort (Universe i or TProp).
       The previous fallback `| _ => Universe 0` accepted numerals and other
       terms as types, and Refine always landed in Universe 0, so that
       Refine (x : Universe 0 | p) : Universe 0 (the Type:Type pattern).
       Sorting discipline (CIC-style):
         - Pi into a proposition is a proposition (impredicative Prop; sound in
           the proof-irrelevant model Prop = {false, true}).
         - Sigma is a proposition only if BOTH components are propositions; a
           strong Sigma over a large carrier must never live in Prop (Coquand).
         - Otherwise Pi/Sigma live predicatively in Universe (max i j), TProp
           counting as level 0 (TProp : Universe 0).
         - Refine (x : A | p) lives in the sort of A. *)
    | Pi (x, a, b) =>
        let
          val sortA = sortOf ctx a
          val sortB = sortOf ((x, a) :: ctx) b
        in
          case sortB of
            TProp => TProp
          | _ => Universe (Int.max (sortLevel sortA, sortLevel sortB))
        end

    | Sigma (x, a, b) =>
        let
          val sortA = sortOf ctx a
          val sortB = sortOf ((x, a) :: ctx) b
        in
          case (sortA, sortB) of
            (TProp, TProp) => TProp
          | _ => Universe (Int.max (sortLevel sortA, sortLevel sortB))
        end

    | Id (a, u, v) =>
        let
          val _ = sortOf ctx a
          val _ = check ctx u a
          val _ = check ctx v a
        in
          TProp
        end

    | Refine (x, a, p) =>
        let
          val sortA = sortOf ctx a
          val _ = check ((x, a) :: ctx) p TProp
        in
          sortA
        end

    | Lam (x, a, body) =>
        let
          val _ = sortOf ctx a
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
          (* [WHY] Fixed binder names n / ih captured free variables n / ih of the motive p. *)
          val n = fresh "n" (freeVars p)
          val ih = fresh "ih" (n :: freeVars p)
          val expectedStep = eval [] (Pi (n, TNat, Pi (ih, App (p, Var n), App (p, Succ (Var n)))))
          val _ = check ctx step expectedStep
        in
          eval [] (App (p, target))
        end

    (* [WHY] let x : A = t in u: u is typed under x : A (A acts as an ascription; the
       library relies on this to view t at the unfolded type A), and the result type is
       B[t/x].  Before, B itself was returned, so the bound x could escape its scope.
       B[t/x] is the type of the zeta-reduct u[t/x] (substitution lemma), which is what
       DependentEval reduces Let to. *)
    | Let (x, ty, e1, e2) =>
        let
          val _ = sortOf ctx ty
          val _ = check ctx e1 ty
        in
          eval [] (subst x e1 (infer ((x, ty) :: ctx) e2))
        end

  (* The sort of a type: its own type, normalized, which must be Universe i or
     TProp.  Raises TypeError when `a` is not a type (e.g. the numeral 0). *)
  and sortOf (ctx: Context) (a: Term) : Term =
    case eval [] (infer ctx a) of
      Universe i => Universe i
    | TProp => TProp
    | s => raise TypeError ("Not a type: " ^ termToString a ^
                            " has type " ^ termToString s ^
                            ", which is not a sort (Universe i or Prop)")

  and sortLevel (s: Term) : int =
    case s of
      Universe i => i
    | _ => 0

  (* Bidirectional checking: check term against expected type *)
  and check (ctx: Context) (t: Term) (expectedTy: Term) : unit =
    let
      val expectedNorm = eval [] expectedTy
    in
      case (t, expectedNorm) of
        (Lam (x0, a, body0), Pi (y, expectedA, expectedB)) =>
          if conv [] a expectedA then
            let
              (* [WHY] SOUNDNESS (2026-11-24): renaming y to the lambda's x in B captured a
                 free outer x of B.  In context x:Class, (fn x => refl x) was accepted as a
                 proof of (forall y, x = y), and closed, fn x => fn x => refl x proved
                 forall x y, x = y.  Rename the lambda binder when x is free in B. *)
              val (x, body) =
                if x0 <> y andalso List.exists (fn v => v = x0) (freeVars expectedB) then
                  let val x' = fresh x0 (freeVars expectedB @ freeVars body0 @ List.map #1 ctx)
                  in (x', subst x0 (Var x') body0) end
                else (x0, body0)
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

      | (Let (x0, ty, e1, e2_0), _) =>
          let
            val _ = sortOf ctx ty
            val _ = check ctx e1 ty
            (* [WHY] If the expected type mentions an outer x, checking the body under the
               new x : A would capture it; rename the binder first. *)
            val (x, e2) =
              if List.exists (fn v => v = x0) (freeVars expectedNorm) then
                let val x' = fresh x0 (freeVars expectedNorm @ freeVars e2_0 @ List.map #1 ctx)
                in (x', subst x0 (Var x') e2_0) end
              else (x0, e2_0)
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
          val _ = sortOf ctx ty
          val _ = check ctx expr ty
        in
          (name, ty) :: ctx
        end

    | FunDecl (name, params, retTy, body) =>
        let
          (* Construct dependent Pi type from parameters *)
          val fullTy = List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) retTy params
          val _ = sortOf ctx fullTy
          val bodyCtx = List.rev params @ ctx
          val _ = check bodyCtx body retTy
        in
          (name, fullTy) :: ctx
        end

    | TypeDecl (name, params, body) =>
        let
          (* [WHY] #8079: the declared kind ends in the ACTUAL sort of `body`,
             not a hard-coded Universe 0 (which let a large type be declared
             small). *)
          val bodyCtx = List.rev params @ ctx
          val bodySort = sortOf bodyCtx body
          val fullTy = List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) bodySort params
          val _ = sortOf ctx fullTy
        in
          (name, fullTy) :: ctx
        end

  (* Well-formedness of a whole context, read as a telescope in declaration
     order (the head of the list is declared first): every declared type must be
     a type in the context of the EARLIER entries only, and no name is declared
     twice.  Returns the offending names with a reason.
     [WHY] Checking each entry against the full context (the previous rule) let
     a postulate refer to itself or to a later postulate, i.e. circular
     postulates were not rejected. *)
  fun illFormedContextEntries (ctx: Context) : (string * string) list =
    let
      fun go (_, [], acc) = List.rev acc
        | go (prev, (name, ty) :: rest, acc) =
            let
              val acc1 =
                if List.exists (fn (m, _) => m = name) prev
                then (name, "declared twice") :: acc
                else acc
              val acc2 =
                (ignore (sortOf (List.rev prev) ty); acc1)
                handle TypeError msg => (name, msg) :: acc1
            in
              go ((name, ty) :: prev, rest, acc2)
            end
    in
      go ([], ctx, [])
    end

end;
