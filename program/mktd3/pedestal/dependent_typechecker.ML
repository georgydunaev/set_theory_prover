(**
  set_theory_prover/program/mktd3/pedestal/dependent_typechecker.ML
  Bidirectional Dependent Type Checker for Obelisk.

  FOUNDATIONAL SEMANTICS:
    - The mathematical signature formalizes classical set theory with explicit
      postulates. The pure dependent core also computes by structural recursion.
    - This type checker validates derivations; it does not emit bytecode. ODL programs
      checked by it may implement compilers and produce ordinary instruction data.
    - Classical logic and Choice are distinct assumptions. The supplied theorem
      signature specifies its set-theoretic and choice postulates explicitly.

  Features:
    - Types depending on values (Pi, Sigma, Id).
    - Dependent Application: (f a) has type B[x := a] when f has type Pi (x:A) -> B.
    - Dependent Pairs: (a, b) has type Sigma (x:A) * B where b has type B[x := a].
    - Propositional Equality: Id A x y with Refl witness.
    - Definitional Conversion: Types containing values are normalized before checking.

  [HOW I KNOW] A closed proposition with an accepted proof is true in the model, on paper: docs/reference/models/mktd3_model.tex,
  "thm:sound". Not checked by machine: that this file does what that paper describes.
**)

structure DependentTypeChecker =
struct

  open DependentSyntax
  open DependentEval

  type Context = (string * Term) list

  exception TypeError of string

  (* [WHY] These Const names are polymorphic projection shorthands in checking
     and reduction. Giving them an ordinary signature type (e.g. Nat -> Nat)
     made an accepted application reduce to the ill-typed Fst/Snd of a numeral.
     Local Var binders remain unrestricted; only signature declarations collide. *)
  fun projectionName name = name = "fst" orelse name = "snd"
  fun declarationName name =
    if projectionName name then
      raise TypeError ("Reserved projection constant: " ^ name)
    else if Char.contains name #"%" then
      raise TypeError ("Reserved for the parameters of definitions: " ^ name)
    else ()

  (* The type False: its formation, its one constructor and its eliminator. The computation rule is in
     DependentEval.iotaStep.
     [WHY] They are known in every context, and a context may declare them only with these types: with
     another type for false_elim, the computation rule would give a term of another type (as for fst, snd). *)
  val falseRules : Context = [
    ("False", TProp),
    ("false_intro", Pi ("_", Pi ("P", TProp, Var "P"), Const "False")),
    ("false_elim", Pi ("P", TProp, Pi ("_", Const "False", Var "P")))
  ]
  fun falseRule name = Option.map #2 (List.find (fn (n, _) => n = name) falseRules)

  (* The type of the symbol that a definition defines. *)
  fun definitionType (d: Definition) : Term =
    let
      fun from tys result = List.foldr (fn (ty, acc) => Pi ("_", ty, acc)) result tys
      fun classes n = List.tabulate (n, fn _ => TClass)
    in
      case d of
        DefPred (_, n, _) => from (classes n) TProp
      | DefMember (_, n, _) => from (classes n) TClass
      | DefPairMember (_, n, _) => from (classes n) TClass
      | DefMemberTyped (_, tys, _) => from tys TClass
      | DefClass _ => TClass
      | DefOperator (_, n, _) => from (classes n) TClass
      | DefType (_, tys, _) => from tys TProp
      | DefTerm (_, ty, _) => ty
    end

  (* Membership, the only constant without a definition, besides False, that the definitions use. *)
  val membershipType : Term = Pi ("_", TClass, Pi ("_", TClass, TProp))

  fun definitionsOf name = List.filter (fn d => definitionHead d = name) (definitionTable ())

  (* The declared names that the added definitions use, with the types they had when the definition was checked.
     [WHY] Conversion unfolds a definition in every context, but its body was checked in one. With K : Prop there,
     P := K makes P a proposition; in a context with K : LargeType 0, two elements of K became two proofs of P,
     and proof irrelevance proves False. So such a name keeps its type in every context, and so do the names in it. *)
  local
    val used : Context ref = ref []
    fun fixed name = Option.isSome (falseRule name) orelse name = "In" orelse not (List.null (definitionsOf name))
    fun record ctx name =
      if fixed name orelse List.exists (fn (n, _) => n = name) (!used) then ()
      else case List.find (fn (n, _) => n = name) (List.rev ctx) of
             NONE => ()
           | SOME (_, ty) => (used := (name, ty) :: !used; List.app (record ctx) (constsOf ty @ freeVars ty))
  in
    fun typesUsed name = List.mapPartial (fn (n, ty) => if n = name then SOME ty else NONE) (!used)
    fun recordTypesUsed ctx d = List.app (record ctx) (constsOf (definitionBody d) @ constsOf (definitionType d))
  end

  (* A name with a fixed meaning has one type in every context, up to the names of bound variables.
     [WHY] #8513: conversion unfolds a definition by its name, whatever the context says of it. With Bool : Prop,
     the two elements of the registered Bool are proofs of one proposition, so proof irrelevance and a transport
     prove False. The same holds for In, which conversion reads in the membership definitions. *)
  fun declared (name, ty) =
    let
      fun only what ty' =
        if ty = ty' orelse alphaEq ty ty' then () else raise TypeError (what ^ " declared with another type: " ^ name)
    in
      declarationName name;
      case falseRule name of SOME ty' => only "A rule of False" ty' | NONE => ();
      if name = "In" then only "Membership" membershipType else ();
      List.app (only "A definition" o definitionType) (definitionsOf name);
      List.app (only "A name used in a definition") (typesUsed name)
    end

  (* A new declaration takes a name that no definition and no entry of ctx has.
     [WHY] Conversion would unfold the name of a definition to its body. #8563: with two entries of one name, a term
     checked before the second one changes its meaning, because the last entry gives the type of a constant (lookupConst);
     two elements of a type became two proofs of one proposition, and proof irrelevance proves False. *)
  fun declaredNew ctx (name, ty) =
    if List.null (definitionsOf name) andalso not (List.exists (fn (n, _) => n = name) ctx) then declared (name, ty)
    else raise TypeError (name ^ ": the name is already used")
  fun projectionSignature ctx = List.app declared ctx

  (* The names that assume and checkDecl have declared, in any signature. define refuses them. extend and define each test
     a name and enter it in one step (DependentDefinitions.alone).
     [WHY] GitHub #207: conversion unfolds a definition by its name in every signature. With P declared in one signature
     and defined in another, the definition changed what was already checked in the first one, and two such
     definitions made a cycle P == Q == (P -> False), which proves False. So a name is declared or defined, never both. *)
  local
    val names : string list ref = ref []
  in
    fun wasDeclared name = List.exists (fn n => n = name) (!names)
    fun extend (ctx : Context) (name, ty) : Context =
      (alone (fn () =>
         if not (List.null (definitionsOf name)) then raise TypeError (name ^ ": the name is already used")
         else if wasDeclared name then () else names := name :: !names);
       ctx @ [(name, ty)])
  end

  (* Every free variable of a type in ctx and of the terms is the name of an entry of ctx.
     [WHY] openBinder keeps a new binder apart from the names of the entries only. That is enough because of this
     check at every public entry: a variable without an entry, in the context or in an expected type that is not
     checked itself, would be captured by a binder of its name. Going below a binder, reducing and unfolding a
     (closed) definition keep it true, so it is not checked again inside. *)
  fun scoped (ctx: Context) (terms: Term list) : unit =
    let
      fun entry x = List.exists (fn (name, _) => name = x) ctx
      fun closed t = case List.find (not o entry) (freeVars t) of
                         NONE => ()
                       | SOME x => raise TypeError ("Unbound identifier: " ^ x)
    in List.app (closed o #2) ctx; List.app closed terms end

  fun lookup (ctx: Context) (x: string) : Term =
    case List.find (fn (v, _) => v = x) ctx of
      SOME (_, ty) => ty
    | NONE => raise TypeError ("Unbound identifier: " ^ x)

  (* [WHY] Constants resolve only in the signature supplied at the public entry
     point. Local binders extend a separate variable context, never this list. *)
  fun lookupConst (signatureCtx: Context) (c: string) : Term =
    case (case falseRule c of
            NONE => List.foldl (fn ((v, ty), acc) => if v = c then SOME ty else acc) NONE signatureCtx
          | known => known) of
      SOME ty => ty
    | NONE => raise TypeError ("Unknown constant: " ^ c)

  local
  (* [WHY] Context entries contain named types. Reusing a name could capture an
     older entry's dependencies (p : Id Class a b under a second binder a).
     Rename the new binder and its body, leaving older declarations unchanged. *)
  fun openBinder (ctx: Context) x body avoid =
    let
      (* the names are all that the types in ctx mention: scoped *)
      val used = List.map #1 ctx @ avoid
      val x' = if List.exists (fn name => name = x) used
               then fresh x (used @ freeVars body) else x
    in
      (x', if x' = x then body else subst x (Var x') body)
    end

  (* defined types are abbreviations: unfold defined heads, also a DefTerm head applied to
     arguments (ListW A), before a size check looks at the former (delta, as conv does) *)
  fun unfoldTypeDefs (u0: Term) : Term =
    let
      fun unfold 0 u = u
        | unfold n u =
            case lookupDefinition u of
              SOME v => unfold (n - 1) (eval [] v)
            | NONE =>
                (case spine u of
                   SOME (c, args) =>
                     (case (args, lookupDefinition (Const c)) of
                        (_ :: _, SOME v) => unfold (n - 1) (eval [] (List.foldl (fn (x, f) => App (f, x)) v args))
                      | _ => u)
                 | NONE => u)
    in unfold 1000 u0 end

  (* Bidirectional checking: infer type of term *)
  (* [WHY] A defined type (DependentEval.definitionTable, e.g. Iff A B := (A -> B) x (B -> A)) is an abbreviation: before a rule matches a type former, unfold
     defined heads (delta, as conv does) until the head is not a defined constant. Bounded,
     though the table is acyclic (checked at load, M1). *)
  fun unfoldDefinedHead (t: Term) : Term =
    let
      fun go 0 u = u
        | go n u = case lookupDefinition u of SOME v => go (n - 1) (eval [] v) | NONE => u
    in go 1000 t end

  fun inferIn (signatureCtx: Context) (ctx: Context) (t: Term) : Term =
    case t of
      (* [WHY] The raw AST stores integers, but the model's universe
         levels and natural literals range over nonnegative integers only. *)
      Universe i =>
        if i < 0 then raise TypeError "Universe level must be nonnegative"
        else Universe (i + 1)
    (* [WHY] #8228, FACTBOOK 6a: SmallType n is the n-th Tarski universe U_n of M, a set, so it
       lies in U_(n+1). It is never inferred to be large; a small type is accepted where a large
       sort is expected by the one-way subsumption in checkIn (U_n is a subset of V_kappa). *)
    | SmallUniverse i =>
        if i < 0 then raise TypeError "Small universe level must be nonnegative"
        else SmallUniverse (i + 1)
    | TProp => Universe 0
    | TSet => Universe 0
    | TClass => Universe 1
    | TNat => Universe 0
    | NatLit n =>
        if n < 0 then raise TypeError "Natural literal must be nonnegative" else TNat
    | Succ n =>
        let val _ = checkIn signatureCtx ctx n TNat in
          TNat
        end

    | Var x => lookup ctx x
    | Const c => lookupConst signatureCtx c

    (* [WHY] Formation rules (audit #8079): every domain/codomain/carrier must be
       a TYPE, i.e. its own type must normalize to a sort (Universe i or TProp).
       The previous fallback `| _ => Universe 0` accepted numerals and other
       terms as types, and the refinement type (retired in M3, 2026-12-03) always
       landed in Universe 0 (the Type:Type pattern).
       Sorting discipline (CIC-style):
         - Pi into a proposition is a proposition (impredicative Prop; sound in
           the proof-irrelevant model Prop = {false, true}).
         - Sigma is a proposition only if BOTH components are propositions; a
           strong Sigma over a large carrier must never live in Prop (Coquand).
         - Otherwise Pi/Sigma live predicatively in Universe (max i j), TProp
           counting as level 0 (TProp : Universe 0). *)
    | Pi (x, a, b) =>
        let
          val sortA = sortOfIn signatureCtx ctx a
          val (x', b') = openBinder ctx x b (freeVars a)
          val sortB = sortOfIn signatureCtx ((x', a) :: ctx) b'
        in
          case sortB of
            TProp => TProp
          | _ => Universe (IntInf.max (sortLevel sortA, sortLevel sortB))
        end

    | Sigma (x, a, b) =>
        let
          val sortA = sortOfIn signatureCtx ctx a
          val (x', b') = openBinder ctx x b (freeVars a)
          val sortB = sortOfIn signatureCtx ((x', a) :: ctx) b'
        in
          case (sortA, sortB) of
            (TProp, TProp) => TProp
          | _ => Universe (IntInf.max (sortLevel sortA, sortLevel sortB))
        end

    | Id (a, u, v) =>
        let
          val _ = sortOfIn signatureCtx ctx a
          val _ = checkIn signatureCtx ctx u a
          val _ = checkIn signatureCtx ctx v a
        in
          TProp
        end


    | Lam (x, a, body) =>
        let
          val _ = sortOfIn signatureCtx ctx a
          val (x', body') = openBinder ctx x body (freeVars a)
          val b = inferIn signatureCtx ((x', a) :: ctx) body'
        in
          Pi (x', a, b)
        end

    | App (f, arg) =>
        let
          val fTy = eval [] (inferIn signatureCtx ctx f)
        in
          case fTy of
            Pi (x, a, b) =>
              let
                val _ = checkIn signatureCtx ctx arg a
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
          val tyA = inferIn signatureCtx ctx a
          val tyB = inferIn signatureCtx ctx b
        in
          (* Non-dependent product fallback if not checked against Sigma *)
          (* [WHY] Even a product's unused binder must not capture a free
             variable of the second component's type. *)
          Sigma (fresh "_" (freeVars tyA @ freeVars tyB), tyA, tyB)
        end

    | Fst p =>
        let
          val pTy = unfoldDefinedHead (eval [] (inferIn signatureCtx ctx p))
        in
          case pTy of
            Sigma (_, a, _) => a
          | _ => raise TypeError ("Fst expects Sigma/Pair type, got: " ^ termToString pTy)
        end

    | Snd p =>
        let
          val pTy = unfoldDefinedHead (eval [] (inferIn signatureCtx ctx p))
        in
          case pTy of
            Sigma (x, a, b) =>
              (* DEPENDENT TYPE: second element has type B[x := fst p]! *)
              eval [] (subst x (Fst p) b)
          | _ => raise TypeError ("Snd expects Sigma/Pair type, got: " ^ termToString pTy)
        end

    (* Fixed positive sums and trees live in Type, including Prop carriers. *)
    (* [WHY] W-types (#8226): the rules of foundations
       (130_classes_as_types.tex, "Rules of W-types and M-types"). The family B : A -> Type
       is a term, so W binds nothing. Model: the least class closed under sup (MKTD1A
       def_w_type, thm_w_type_introduction / induction / inversion); for a set signature it is
       the union of the stages W_n. *)
    | TW (a, b) =>
        let
          fun level t = case t of TProp => 0 | Universe n => n | SmallUniverse _ => 0
                                | _ => raise TypeError "W: labels are not a type"
          val la = level (sortOfIn signatureCtx ctx a)
          val lb =
            case eval [] (inferIn signatureCtx ctx b) of
              Pi (_, dom, cod) =>
                if not (conv [] dom a) then raise TypeError "W: the arity family has the wrong domain"
                else (case cod of TProp => 0 | Universe n => n | SmallUniverse _ => 0
                                | _ => raise TypeError "W: the arity family must land in Type or Prop")
            | _ => raise TypeError "W expects an arity family over its labels"
        in Universe (IntInf.max (la, lb)) end
    | Sup (a, b, x, s) =>
        let
          val wTy = TW (a, b)
          val _ = sortOfIn signatureCtx ctx wTy
          val _ = checkIn signatureCtx ctx x a
          val y = fresh "branch" (freeVars a @ freeVars b @ freeVars x)
          val _ = checkIn signatureCtx ctx s (Pi (y, App (b, x), wTy))
        in wTy end
    | WRec (a, b, p, e, target) =>
        let
          val wTy = TW (a, b)
          val _ = sortOfIn signatureCtx ctx wTy
          val _ = checkIn signatureCtx ctx target wTy
          val _ = checkRecursorMotive signatureCtx ctx "WRec" "tree" wTy p
          val used = freeVars a @ freeVars b @ freeVars p
          val x = fresh "label" used
          val sv = fresh "subtrees" (x :: used)
          val y = fresh "branch" (sv :: x :: used)
          val k = fresh "values" (y :: sv :: x :: used)
          (* e : Pi (x : A) (s : B x -> W) (k : Pi (y : B x), P (s y)), P (sup x s) *)
          val stepTy =
            Pi (x, a, Pi (sv, Pi (y, App (b, Var x), wTy),
              Pi (k, Pi (y, App (b, Var x), App (p, App (Var sv, Var y))),
                App (p, Sup (a, b, Var x, Var sv)))))
          val _ = checkIn signatureCtx ctx e stepTy
        in eval [] (App (p, target)) end
    | TSum (a, b) =>
        let fun level t = case sortOfIn signatureCtx ctx t of
                  TProp => 0 | Universe n => n | SmallUniverse _ => 0
                | _ => raise TypeError "Sum carrier is not a type"
        in Universe (IntInf.max (level a, level b)) end
    | InL (a, b, x) =>
        (ignore (sortOfIn signatureCtx ctx (TSum (a, b)));
         checkIn signatureCtx ctx x a; TSum (a, b))
    | InR (a, b, x) =>
        (ignore (sortOfIn signatureCtx ctx (TSum (a, b)));
         checkIn signatureCtx ctx x b; TSum (a, b))
    | SumRec (a, b, p, l, r, target) =>
        let
          val sumTy = TSum (a, b)
          val _ = sortOfIn signatureCtx ctx sumTy
          val _ = checkIn signatureCtx ctx target sumTy
          val _ = checkRecursorMotive signatureCtx ctx "SumRec" "sum" sumTy p
          val x = fresh "payload" (freeVars a @ freeVars b @ freeVars p)
          val _ = checkIn signatureCtx ctx l
            (Pi (x, a, App (p, InL (a, b, Var x))))
          val _ = checkIn signatureCtx ctx r
            (Pi (x, b, App (p, InR (a, b, Var x))))
        in eval [] (App (p, target)) end
    | TTree a =>
        (case sortOfIn signatureCtx ctx a of TProp => Universe 0 | s => s)
    | Leaf (a, x) =>
        (ignore (sortOfIn signatureCtx ctx a);
         checkIn signatureCtx ctx x a; TTree a)
    | Branch (a, l, r) =>
        (ignore (sortOfIn signatureCtx ctx a);
         checkIn signatureCtx ctx l (TTree a);
         checkIn signatureCtx ctx r (TTree a); TTree a)
    | TreeRec (a, p, leafCase, branchCase, target) =>
        let
          val _ = sortOfIn signatureCtx ctx a
          val treeTy = TTree a
          val _ = checkIn signatureCtx ctx target treeTy
          val _ = checkRecursorMotive signatureCtx ctx "TreeRec" "tree" treeTy p
          val used = freeVars a @ freeVars p
          val x = fresh "payload" used
          val l = fresh "left" used
          val r = fresh "right" (l :: used)
          val il = fresh "ihLeft" (r :: l :: used)
          val ir = fresh "ihRight" (il :: r :: l :: used)
          val _ = checkIn signatureCtx ctx leafCase
            (Pi (x, a, App (p, Leaf (a, Var x))))
          val stepTy = Pi (l, treeTy, Pi (r, treeTy,
            Pi (il, App (p, Var l), Pi (ir, App (p, Var r),
              App (p, Branch (a, Var l, Var r))))))
          val _ = checkIn signatureCtx ctx branchCase stepTy
        in eval [] (App (p, target)) end

    (* A fixed strictly positive data type; List never inhabits Prop. *)
    | TList a =>
        (case sortOfIn signatureCtx ctx a of TProp => Universe 0 | s => s)
    | Nil a => (ignore (sortOfIn signatureCtx ctx a); TList a)
    | Cons (a, h, t) =>
        (ignore (sortOfIn signatureCtx ctx a);
         checkIn signatureCtx ctx h a;
         checkIn signatureCtx ctx t (TList a); TList a)
    | ListRec (a, p, b, s, target) =>
        let
          val _ = sortOfIn signatureCtx ctx a
          val listTy = TList a
          val _ = checkIn signatureCtx ctx target listTy
          val _ = checkRecursorMotive signatureCtx ctx "ListRec" "list" listTy p
          val _ = checkIn signatureCtx ctx b (App (p, Nil a))
          val used = freeVars a @ freeVars p
          val h = fresh "head" used
          val t = fresh "tail" (h :: used)
          val ih = fresh "ih" (t :: h :: used)
          val stepTy = Pi (h, a, Pi (t, listTy,
            Pi (ih, App (p, Var t), App (p, Cons (a, Var h, Var t)))))
          val _ = checkIn signatureCtx ctx s stepTy
        in eval [] (App (p, target)) end

    | Transport (a, p, x, y, e, px) =>
        let
          (* [WHY] Prop-only elimination: no witness extraction or large
             elimination from proof-irrelevant identity into computational data. *)
          val _ = sortOfIn signatureCtx ctx a
          val binder = fresh "_transport" (freeVars a)
          val _ = checkIn signatureCtx ctx p (Pi (binder, a, TProp))
          val _ = checkIn signatureCtx ctx x a
          val _ = checkIn signatureCtx ctx y a
          val _ = checkIn signatureCtx ctx e (Id (a, x, y))
          val _ = checkIn signatureCtx ctx px (App (p, x))
        in
          eval [] (App (p, y))
        end

    | Refl x =>
        let
          val a = inferIn signatureCtx ctx x
        in
          Id (a, x, x)
        end

    | NatRec (p, base, step, target) =>
        let
          val _ = checkIn signatureCtx ctx target TNat
          val pSort = eval [] (inferIn signatureCtx ctx p)
          val _ =
            case pSort of
              Pi (_, TNat, Universe _) => ()
            | Pi (_, TNat, SmallUniverse _) => ()
            | Pi (_, TNat, TProp) => ()
            | _ => raise TypeError ("NatRec expects predicate P : Nat -> Type/Prop, got: " ^ termToString pSort)
          val expectedBase = eval [] (App (p, NatLit 0))
          val _ = checkIn signatureCtx ctx base expectedBase
          (* [WHY] Fixed binder names n / ih captured free variables n / ih of the motive p. *)
          val n = fresh "n" (freeVars p)
          val ih = fresh "ih" (n :: freeVars p)
          val expectedStep = eval [] (Pi (n, TNat, Pi (ih, App (p, Var n), App (p, Succ (Var n)))))
          val _ = checkIn signatureCtx ctx step expectedStep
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
          val _ = sortOfIn signatureCtx ctx ty
          val _ = checkIn signatureCtx ctx e1 ty
          (* Keep the checked annotation while exposing the local definition
             to conversion. Raw inlining loses dependent Sigma ascriptions;
             an opaque context entry instead loses the defining equality. *)
          val k = fresh "_letValue" (freeVars ty)
          val ascribed = App (Lam (k, ty, Var k), e1)
        in
          (* The common ascription form already has a checked result type.
             Do not recheck its value through another identity application. *)
          if e2 = Var x then eval [] ty
          else eval [] (inferIn signatureCtx ctx (subst x ascribed e2))
        end

  (* The sort of a type: its own type, normalized, which must be Universe i or
     TProp.  Raises TypeError when `a` is not a type (e.g. the numeral 0). *)
  and sortOfIn (signatureCtx: Context) (ctx: Context) (a: Term) : Term =
    case eval [] (inferIn signatureCtx ctx a) of
      Universe i => Universe i
    | SmallUniverse i => SmallUniverse i
    | TProp => TProp
    | s => raise TypeError ("Not a type: " ^ termToString a ^
                            " has type " ^ termToString s ^
                            ", which is not a sort (Universe i or Prop)")

  (* [WHY] Lists, sums and trees share the same motive formation check;
     branch types and freshness remain specific to each recursor. *)
  and checkRecursorMotive signatureCtx ctx name carrier expectedDomain motive =
    case eval [] (inferIn signatureCtx ctx motive) of
      Pi (_, domain, codomain) =>
        if conv [] domain expectedDomain then
          (case codomain of Universe _ => () | SmallUniverse _ => () | TProp => ()
           | _ => raise TypeError (name ^ " motive must land in Type or Prop"))
        else raise TypeError (name ^ " motive has the wrong " ^ carrier ^ " domain")
    | _ => raise TypeError (name ^ " expects a family over " ^ carrier ^ "s")

  and sortLevel (s: Term) : IntInf.int =
    case s of
      Universe i => i
    | _ => 0

  (* [WHY] #8228, FACTBOOK 6a: SOME m when the type a is small at level m, i.e. its carrier lies
     in the Tarski universe U_m. Nat and the truth values lie in U_0; SmallType n lies in U_(n+1);
     a proposition has at most one element; U_m is closed under Pi, Sigma, Sum, List, Tree and W
     (mu_m is inaccessible, so regular). Defined types are unfolded first (delta, as conv does).
     Anything else, in particular Set, Class and variables of a large sort, is not small. *)
  and smallLevelOf (signatureCtx: Context) (ctx: Context) (a0: Term) : IntInf.int option =
    let
      val a = unfoldTypeDefs (eval [] a0)
      fun both (SOME i, SOME j) = SOME (IntInf.max (i, j))
        | both _ = NONE
      fun level t = smallLevelOf signatureCtx ctx t
      fun binder (x, dom, body) =
        case level dom of
          NONE => NONE
        | SOME i =>
            let val (x', body') = openBinder ctx x body (freeVars dom)
            in both (SOME i, smallLevelOf signatureCtx ((x', dom) :: ctx) body') end
      (* a proposition is at level 0 whatever it quantifies over (GitHub #208) *)
      fun formed (SOME 0) = SOME 0
        | formed other =
            if (case eval [] (inferIn signatureCtx ctx a) of TProp => true | _ => false) handle TypeError _ => false
            then SOME 0 else other
      fun byType () =
        case eval [] (inferIn signatureCtx ctx a) of
          SmallUniverse m => SOME m
        | TProp => SOME 0
        | _ => NONE
    in
      case a of
        TNat => SOME 0
      | TProp => SOME 0
      | SmallUniverse i => if i < 0 then NONE else SOME (i + 1)
      | Universe _ => NONE
      | TSet => NONE
      | TClass => NONE
      | Pi (x, d, b) => formed (binder (x, d, b))
      | Sigma (x, d, b) => formed (binder (x, d, b))
      | TSum (l, r) => both (level l, level r)
      | TList e => level e
      | TTree e => level e
      | TW (l, f) =>
          (case eval [] f of
             Lam (x, d, body) => both (level l, binder (x, d, body))
           | _ =>
               (case eval [] (inferIn signatureCtx ctx f) of
                  Pi (_, _, SmallUniverse m) => both (level l, SOME m)
                | Pi (_, _, TProp) => level l
                | _ => NONE))
      | _ => byType ()
    end

  (* Bidirectional checking: check term against expected type *)
  and checkIn (signatureCtx: Context) (ctx: Context) (t: Term) (expectedTy: Term) : unit =
    let
      val expectedNorm = eval [] expectedTy
    in
      case (t, expectedNorm) of
        (Lam (x0, a, body0), Pi (y, expectedA, expectedB)) =>
          if conv [] a expectedA then
            let
              val _ = sortOfIn signatureCtx ctx a
              (* expectedB's y is bound by the expected Pi, not an outer name. *)
              val (x, body) = openBinder ctx x0 body0
                (freeVars a @ List.filter (fn name => name <> y) (freeVars expectedB))
              val bodyExpected = subst y (Var x) expectedB
            in
              checkIn signatureCtx ((x, a) :: ctx) body bodyExpected
            end
          else
            raise TypeError ("Parameter type mismatch: " ^ termToString a ^
                             " vs expected " ^ termToString expectedA)

      | (Const "fst", Pi (y, expectedA, expectedB)) =>
          let
            val pVar = if y = "_" then fresh "p" (List.map #1 ctx) else y
          in
            checkIn signatureCtx ctx (Lam (pVar, expectedA, Fst (Var pVar))) (Pi (y, expectedA, expectedB))
          end

      | (Const "snd", Pi (y, expectedA, expectedB)) =>
          let
            val pVar = if y = "_" then fresh "p" (List.map #1 ctx) else y
          in
            checkIn signatureCtx ctx (Lam (pVar, expectedA, Snd (Var pVar))) (Pi (y, expectedA, expectedB))
          end

      | (Pair (a, b), Sigma (x, tyA, tyB)) =>
          let
            val _ = checkIn signatureCtx ctx a tyA
            (* DEPENDENT TYPE: check b against tyB[x := a] *)
            val expectedB = subst x a tyB
          in
            checkIn signatureCtx ctx b expectedB
          end

      | (Refl x, Id (a, u, v)) =>
          let
            val _ = checkIn signatureCtx ctx x a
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
            val _ = sortOfIn signatureCtx ctx ty
            val _ = checkIn signatureCtx ctx e1 ty
            val k = fresh "_letValue" (freeVars ty)
            val ascribed = App (Lam (k, ty, Var k), e1)
          in
            if e2_0 = Var x0 then
              (if conv [] ty expectedNorm then ()
               else raise TypeError "Let ascription does not match the expected type")
            else checkIn signatureCtx ctx (subst x0 ascribed e2_0) expectedNorm
          end

      | _ =>
          let
            val inferred = inferIn signatureCtx ctx t
            fun mismatch () =
              raise TypeError ("Type mismatch:\n  Expected: " ^ termToString expectedNorm ^
                               "\n  Actual:   " ^ termToString inferred)
            fun isSort s = case s of Universe _ => true | SmallUniverse _ => true | TProp => true | _ => false
          in
            if conv [] inferred expectedNorm then ()
            else
              (* [WHY] #8228: U_m is a subset of U_n for m <= n and of V_kappa, which lies in every
                 V_lambda_i, so a small type is accepted where a larger small sort or any large
                 sort is expected. Never the other way: a large type is never small. *)
              case (eval [] inferred, expectedNorm) of
                (SmallUniverse _, Universe _) => ()
              | (s, SmallUniverse n) =>
                  if n >= 0 andalso isSort s
                     andalso (case smallLevelOf signatureCtx ctx t of SOME m => m <= n | NONE => false)
                  then () else mismatch ()
              | _ => mismatch ()
          end
    end


  (* [WHY] #8231, docs/reference/rules/mktd2_rules.tex (approved 2026-12-09): a type is set-elemented when
     every element of it is a set. Data function types of the strict MKTD2 need such a domain,
     because their elements are families (def_family), whose domain is a class of sets. *)
  fun setElementedIn (signatureCtx: Context) (ctx: Context) (a0: Term) : bool =
    case smallLevelOf signatureCtx ctx a0 of
      SOME _ => true
    | NONE =>
        let
          val a = unfoldTypeDefs (eval [] a0)
          fun setel t = setElementedIn signatureCtx ctx t
          fun under (x, dom, body) =
            let val (x', body') = openBinder ctx x body (freeVars dom)
            in setElementedIn signatureCtx ((x', dom) :: ctx) body' end
        in
          case a of
            TSet => true
          | TNat => true
          | TProp => true
          | SmallUniverse _ => true
          | Sigma (x, d, b) => setel d andalso under (x, d, b)
          | TSum (l, r) => setel l andalso setel r
          | TList e => setel e
          | TTree e => setel e
          | Pi (x, d, b) => Option.isSome (smallLevelOf signatureCtx ctx d) andalso under (x, d, b)
          | TW (l, f) => setel l andalso smallArities signatureCtx ctx l f
          | _ => false
        end

  (* R4: every arity of W l f is a set (a small type), so the tree order is set-like *)
  and smallArities (signatureCtx: Context) (ctx: Context) (l: Term) (f: Term) : bool =
    case unfoldTypeDefs (eval [] f) of
      Lam (x, d, body) =>
        let val (x', body') = openBinder ctx x body (freeVars d)
        in Option.isSome (smallLevelOf signatureCtx ((x', d) :: ctx) body') end
    | _ =>
        (case eval [] (inferIn signatureCtx ctx f) of
           Pi (_, _, SmallUniverse _) => true
         | Pi (_, _, TProp) => true
         | _ => false)
      handle TypeError _ => false

  fun isPropositionIn signatureCtx ctx t =
    (case sortOfIn signatureCtx ctx t of TProp => true | _ => false)
    handle TypeError _ => false

  (* [WHY] #8231: the strict rules of MKTD2 (docs/reference/rules/mktd2_rules.tex, R1, R4, R5, R7) as a
     pass over a term the liberal checker has accepted. Strict is a restriction of liberal, and
     every type a term forms occurs in the term or in a definition it uses (whose body
     MKTD2Classification.constantFault judges, GitHub #349), except the types of
     Pair and Refl, which dataValue checks through their components (GitHub #211), so
     "liberal check + no violation" is the strict check, and the liberal rules stay unchanged.
     Motives of recursors and W arities are parts of their formers, not data values: they are
     walked, but R1 does not apply to them. Returns the violations, empty when strict.
     R7: a symbol type Pi (x1 : A1) ... B with strict B (and each Ai strict
     or itself a symbol type) is the type of an MKTD1A symbol. A term of such a type is never a
     value: it is applied until its type is strict, or it instantiates a symbol parameter. *)
  fun r1In signatureCtx ctx a what =
    if setElementedIn signatureCtx ctx a then []
    else ["R1: " ^ what ^ " over " ^ termToString a ^ ", whose elements are not all sets"]

  (* the rule of the binder itself: Pi (x : a). b' and fn (x : a) => body', opened into ctx' *)
  fun piOwnIn signatureCtx ctx ctx' a b' =
    if isPropositionIn signatureCtx ctx' b' then [] else r1In signatureCtx ctx a "a data function type"

  fun lamOwnIn signatureCtx ctx ctx' a body' =
    (let val ty = eval [] (inferIn signatureCtx ctx' body')
     in if isPropositionIn signatureCtx ctx' ty then []
        else case ty of
               Universe _ => ["R5: a function into " ^ largeTypeWord ^ " (a family of large types) over " ^ termToString a]
             | _ => r1In signatureCtx ctx a "a function"
     end) handle TypeError msg => ["unclassified function (" ^ msg ^ ")"]

  fun strictViolationsIn (signatureCtx: Context) (ctx: Context) (t: Term) : string list =
    let
      fun walk ctx t = strictViolationsIn signatureCtx ctx t
      fun bind ctx (x, a, body) =
        let val (x', body') = openBinder ctx x body (freeVars a)
        in ((x', a) :: ctx, body') end
      fun arity ctx (a, b) =
        if smallArities signatureCtx ctx a b then []
        else ["R4: a W arity is not a set (W " ^ termToString a ^ " " ^ termToString b ^ ")"]
      (* R7: an occurrence used as a value has a strict type; a type (of a sort) is not a value *)
      fun valueOk ctx u =
        (let val ty = eval [] (inferIn signatureCtx ctx u)
         in case ty of
              Universe _ => []
            | SmallUniverse _ => []
            | TProp => []
            | _ => if null (strictViolationsIn signatureCtx ctx ty) then []
                   else ["R7: " ^ termToString u ^ " : " ^ termToString ty ^ " is a symbol, used as a value"]
         end) handle TypeError msg => ["unclassified occurrence (" ^ msg ^ ")"]
      (* R5: a component of a pair, and the subject of refl, is a value. A type is one only when it is small. *)
      fun dataValue ctx u =
        (case eval [] (inferIn signatureCtx ctx u) of
           Universe _ =>
             if Option.isSome (smallLevelOf signatureCtx ctx u) then []
             else ["R5: the large type " ^ termToString u ^ " is used as a value"]
         | _ => [])
        handle TypeError msg => ["unclassified value (" ^ msg ^ ")"]
      fun appSpine (App (f, x)) = let val (h, xs) = appSpine f in (h, xs @ [x]) end
        | appSpine u = (u, [])
      (* the arguments of an application; an argument in a symbol-typed position instantiates a
         symbol parameter (a predicate abstraction or another symbol) *)
      (* the head of an application. A lambda head is an inlined lemma or abbreviation: each
         binder an argument consumes is instantiated, so only its domain is checked (a symbol or
         type-family domain is a parameter); the type of the whole application is checked by
         valueOk. *)
      fun headViolations ctx h nargs =
        case (h, nargs) of
          (Var _, _) => []
        | (Const _, _) => []
        | (Lam (x, a, body), n) =>
            if n = 0 then walk ctx h
            else
              let
                val (ctx', body') = bind ctx (x, a, body)
                val dom = if symbolTypeIn signatureCtx ctx a orelse typeFamilyTypeIn signatureCtx ctx a
                          then [] else walk ctx a
              in dom @ headViolations ctx' body' (n - 1) end
        | _ => walk ctx h
      and spineArgs ctx h args =
        let
          fun go _ [] = []
            | go ty (arg :: rest) =
                (case unfoldTypeDefs (eval [] ty) of
                   Pi (x, a, b) =>
                     (if symbolTypeIn signatureCtx ctx a orelse typeFamilyTypeIn signatureCtx ctx a
                      then symbolArg ctx arg else walk ctx arg)
                     @ go (subst x arg b) rest
                 | _ => List.concat (List.map (walk ctx) (arg :: rest)))
        in
          (go (inferIn signatureCtx ctx h) args)
          handle TypeError _ => List.concat (List.map (walk ctx) args)
        end
      and symbolArg ctx arg =
        case arg of
          Var _ => []
        | Const _ => []
        | Lam (x, a, body) => let val (ctx', body') = bind ctx (x, a, body) in walk ctx a @ symbolArg ctx' body' end
        | App _ =>
            let val (h, args) = appSpine arg
            in headViolations ctx h (List.length args) @ spineArgs ctx h args end
        | _ => walk ctx arg
      (* a motive or arity is part of its former: a symbol may stand there (R7) *)
      fun family ctx f =
        case f of
          Lam (x, a, body) => let val (ctx', body') = bind ctx (x, a, body) in walk ctx a @ walk ctx' body' end
        | _ => symbolArg ctx f
    in
      case t of
        Universe i => ["R5: " ^ largeTypeWord ^ " " ^ IntInf.toString i ^ " occurs in a term"]
      | Var _ => valueOk ctx t
      | Const _ => valueOk ctx t
      | Pi (x, a, b) =>
          let val (ctx', b') = bind ctx (x, a, b)
          in piOwnIn signatureCtx ctx ctx' a b' @ walk ctx a @ walk ctx' b' end
      | Lam (x, a, body) =>
          let val (ctx', body') = bind ctx (x, a, body)
          in lamOwnIn signatureCtx ctx ctx' a body' @ walk ctx a @ walk ctx' body' end
      | Sigma (x, a, b) => let val (ctx', b') = bind ctx (x, a, b) in walk ctx a @ walk ctx' b' end
      | Let (x, ty, e1, e2) =>
          let val (x', e2') = openBinder ctx x e2 (freeVars ty @ freeVars e1)
          in walk ctx ty @ walk ctx e1 @ walk ((x', ty) :: ctx) e2' end
      | TW (a, b) => arity ctx (a, b) @ walk ctx a @ family ctx b
      | Sup (a, b, x, s) => arity ctx (a, b) @ walk ctx a @ family ctx b @ walk ctx x @ walk ctx s
      | WRec (a, b, p, e, w) =>
          arity ctx (a, b) @ walk ctx a @ family ctx b @ family ctx p @ walk ctx e @ walk ctx w
      | NatRec (p, b, st, target) => family ctx p @ walk ctx b @ walk ctx st @ walk ctx target
      | ListRec (a, p, b, st, target) => walk ctx a @ family ctx p @ walk ctx b @ walk ctx st @ walk ctx target
      | TreeRec (a, p, l, b, target) => walk ctx a @ family ctx p @ walk ctx l @ walk ctx b @ walk ctx target
      | SumRec (a, b, p, l, r, v) => walk ctx a @ walk ctx b @ family ctx p @ walk ctx l @ walk ctx r @ walk ctx v
      | Transport (a, p, x, y, e, px) => walk ctx a @ family ctx p @ List.concat (List.map (walk ctx) [x, y, e, px])
      | Succ n => walk ctx n
      | Id (a, u, w) => List.concat (List.map (walk ctx) [a, u, w])
      | App _ =>
          let val (h, args) = appSpine t
          in headViolations ctx h (List.length args) @ spineArgs ctx h args @ valueOk ctx t end
      | Pair (u, w) => dataValue ctx u @ dataValue ctx w @ walk ctx u @ walk ctx w
      | Fst e => walk ctx e
      | Snd e => walk ctx e
      | TSum (a, b) => walk ctx a @ walk ctx b
      | InL (a, b, x) => List.concat (List.map (walk ctx) [a, b, x])
      | InR (a, b, x) => List.concat (List.map (walk ctx) [a, b, x])
      | TTree a => walk ctx a
      | Leaf (a, x) => walk ctx a @ walk ctx x
      | Branch (a, l, r) => List.concat (List.map (walk ctx) [a, l, r])
      | TList a => walk ctx a
      | Nil a => walk ctx a
      | Cons (a, h, tl) => List.concat (List.map (walk ctx) [a, h, tl])
      | Refl e => dataValue ctx e @ walk ctx e
      | _ => []
    end

  (* R7: Pi (x1 : A1) ... (xn : An). B, n >= 1, B strict, each Ai strict or a symbol type *)
  and symbolTypeIn (signatureCtx: Context) (ctx: Context) (t0: Term) : bool =
    case unfoldTypeDefs (eval [] t0) of
      Pi (x, a, b) =>
        (null (strictViolationsIn signatureCtx ctx a) orelse symbolTypeIn signatureCtx ctx a) andalso
        let
          val (x', b') = openBinder ctx x b (freeVars a)
          val ctx' = (x', a) :: ctx
        in
          (case unfoldTypeDefs (eval [] b') of
             Pi _ => symbolTypeIn signatureCtx ctx' b'
           | _ => false)
          orelse null (strictViolationsIn signatureCtx ctx' b')
        end
    | _ => false

  (* R5: the type of a type parameter of a schema: LargeType i, SmallType i (#8233), or a type family
     Pi (x : A). LargeType i over strict domains; an argument there instantiates the parameter *)
  and typeFamilyTypeIn (signatureCtx: Context) (ctx: Context) (a0: Term) : bool =
    case unfoldTypeDefs (eval [] a0) of
      Universe _ => true
    | SmallUniverse _ => true
    | Pi (x, d, b) =>
        null (strictViolationsIn signatureCtx ctx d) andalso
        let val (x', b') = openBinder ctx x b (freeVars d)
        in typeFamilyTypeIn signatureCtx ((x', d) :: ctx) b' end
    | _ => false

  (* R5, R7: the leading binders of a schema. Type parameters (A : LargeType i, or a type family
     B : Pi (x : A). LargeType i), read as "A type", come first. Symbol parameters
     (P : Class -> Prop), read as predicate symbols, may also follow data binders their type does
     not mention: then the quantifiers commute and the parameter moves to the front. The other
     binders are checked as by strictViolations. Returns ((parameter, "type" | "symbol") list,
     violations). *)
  and schemaPrefixIn (signatureCtx: Context) (ctx: Context) (data: string list) (t: Term)
      : (string * string) list * string list =
    let
      fun typeParam a = typeFamilyTypeIn signatureCtx ctx a
      fun kind a =
        if null data andalso typeParam a then SOME "type"
        else if not (List.exists (fn v => List.exists (fn w => w = v) (freeVars a)) data)
                andalso not (null (strictViolationsIn signatureCtx ctx a))
                andalso symbolTypeIn signatureCtx ctx a then SOME "symbol"
        else NONE
      fun binder (x, a, body) own =
        let
          val (x', body') = openBinder ctx x body (freeVars a)
          val ctx' = (x', a) :: ctx
        in
          case kind a of
            SOME k => let val (ps, vs) = schemaPrefixIn signatureCtx ctx' data body' in ((x', k) :: ps, vs) end
          | NONE =>
              let val (ps, vs) = schemaPrefixIn signatureCtx ctx' (x' :: data) body'
              in (ps, own ctx' body' @ strictViolationsIn signatureCtx ctx a @ vs) end
        end
    in
      case t of
        Pi (x, a, body) => binder (x, a, body) (fn ctx' => fn b' => piOwnIn signatureCtx ctx ctx' a b')
      | Lam (x, a, body) => binder (x, a, body) (fn ctx' => fn b' => lamOwnIn signatureCtx ctx ctx' a b')
      | _ => ([], strictViolationsIn signatureCtx ctx t)
    end

  fun strictSchemaIn (signatureCtx: Context) (ctx: Context) (t: Term) = schemaPrefixIn signatureCtx ctx [] t

  in
    (* A caller-supplied context is the signature for this invocation. Recursion
       below binders cannot promote local variables into constants. *)
    fun infer ctx t = withOneTable (fn () => (projectionSignature ctx; scoped ctx [t]; inferIn ctx ctx t))
    (* [WHY] The expected type has to be a type: conversion is right only for two types, or for two terms of one type
       (dependent_eval.ML). checkIn keeps that below, so it is tested only here. *)
    fun check ctx t expectedTy = withOneTable (fn () =>
      (projectionSignature ctx; scoped ctx [t, expectedTy]; ignore (sortOfIn ctx ctx expectedTy); checkIn ctx ctx t expectedTy))
    fun sortOf ctx a = withOneTable (fn () => (projectionSignature ctx; scoped ctx [a]; sortOfIn ctx ctx a))
    fun setElemented ctx a = withOneTable (fn () => (scoped ctx [a]; setElementedIn ctx ctx a))
    (* strict MKTD2 (#8231): violations of a term already accepted by check/infer in ctx *)
    fun strictViolations ctx t = withOneTable (fn () => (scoped ctx [t]; strictViolationsIn ctx ctx t))
    (* the same for a schema: returns its type and symbol parameters and the violations *)
    fun strictSchema ctx t = withOneTable (fn () => (scoped ctx [t]; strictSchemaIn ctx ctx t))
    (* R7: the type of an MKTD1A symbol (a constant with class arguments, used only applied) *)
    fun symbolType ctx t = withOneTable (fn () => (scoped ctx [t]; symbolTypeIn ctx ctx t))
  end

  (* Check declaration and return new context entry *)
  fun checkDecl (ctx: Context) (d: Decl) : Context =
    case d of
      ValDecl (name, ty, expr) =>
        let
          val _ = declaredNew ctx (name, ty)
          val _ = sortOf ctx ty
          val _ = check ctx expr ty
        in
          extend ctx (name, ty)
        end

    | FunDecl (name, params, retTy, body) =>
        let
          val _ = declarationName name
          (* Construct dependent Pi type from parameters *)
          val fullTy = List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) retTy params
          val _ = declaredNew ctx (name, fullTy)
          val _ = sortOf ctx fullTy
          val fullBody = List.foldr (fn ((p, pty), acc) => Lam (p, pty, acc)) body params
          val _ = check ctx fullBody fullTy
        in
          extend ctx (name, fullTy)
        end

    | TypeDecl (name, params, body) =>
        let
          val _ = declarationName name
          (* [WHY] #8079: the declared kind ends in the ACTUAL sort of `body`,
             not a hard-coded Universe 0 (which let a large type be declared
             small). *)
          (* Infer the parameter lambda through the same scope boundary as an
             ordinary term; building a raw bodyCtx would expose locals as constants. *)
          val fullBody = List.foldr (fn ((p, pty), acc) => Lam (p, pty, acc)) body params
          val fullTy = infer ctx fullBody
          val _ = declaredNew ctx (name, fullTy)
          fun requireSort [] result =
                (case eval [] result of Universe _ => () | SmallUniverse _ => () | TProp => ()
                 | _ => raise TypeError "TypeDecl body is not a type")
            | requireSort (_ :: rest) (Pi (_, _, result)) = requireSort rest result
            | requireSort _ _ = raise TypeError "TypeDecl parameter type mismatch"
          val _ = requireSort params fullTy
          val _ = sortOf ctx fullTy
        in
          extend ctx (name, fullTy)
        end

  (* ctx with one more symbol, a constant, an axiom or a proved theorem: its name is new and its type is a type. *)
  fun assume (ctx: Context) (name, ty) : Context =
    (declaredNew ctx (name, ty); ignore (sortOf ctx ty); extend ctx (name, ty))

  (* One definition in the context ctx: its symbol has a type; with every parameter (and the member) a class,
     or of its listed type, the body has the type of the defined side and no other free variable; and a
     membership definition is false for a proper-class member (#8193).
     [WHY] #8563: the body is checked as a closed function of its parameters, so they are local variables. As entries of the
     context they were constants too: Const "%1" had the type of the parameter, unfolding did not replace it, and a
     later symbol %1 of another type made a proposition equal to Nat, which with proof irrelevance proves False. *)
  fun checkDefinition (ctx: Context) (d: Definition) : unit =
    let
      fun fail m = raise TypeError ("definition " ^ definitionName d ^ ": " ^ m)
      val ty = definitionType d
      val body = definitionBody d
      val params = definitionParams d
      val listed = case d of DefMemberTyped (_, tys, _) => TClass :: tys | DefType (_, tys, _) => tys
                           | _ => List.map (fn _ => TClass) params
      val result = case d of DefTerm _ => ty | DefClass _ => TClass | DefOperator _ => TClass | _ => TProp
      fun over former t = List.foldr (fn ((p, pty), acc) => former (p, pty, acc)) t (ListPair.zip (params, listed))
      val _ = if List.null (freeVars ty) then () else fail "a parameter's type depends on another parameter"
      val _ = case List.filter (fn x => not (List.exists (fn p => p = x) params)) (freeVars body) of
                [] => ()
              | x :: _ => fail ("free variable " ^ x)
      val _ = (ignore (sortOf ctx ty);
               check ctx (over Lam body) (over Pi result))
              handle TypeError m => fail m
    in
      case membershipGuardViolation d of NONE => () | SOME reason => raise TypeError reason
    end

  (* Adds a definition to the ones conversion unfolds, and its symbol to ctx.
     [WHY] The symbol is new: no entry of ctx, no declaration of another signature and no other definition has its name,
     and no other definition mentions it (a context written by hand is not recorded, so this is looked up), so nothing
     already checked speaks of it. The body is checked in ctx, without the symbol, so it uses earlier symbols only and unfolding ends.
     Reading a file again gives the same definition, which is accepted and not added a second time. *)
  local
    val appendDefinition = takeAppendDefinition ()
  in
    fun define (ctx: Context) (d: Definition) : Context =
      let
        val c = definitionHead d
        val ty = definitionType d
        fun known () = (ignore (infer ctx (Const c)); true) handle TypeError _ => false
        val _ = declarationName c
        val _ = if Option.isSome (falseRule c) orelse c = "In" orelse List.exists (fn (n, _) => n = c) ctx orelse known ()
                then raise TypeError ("definition " ^ c ^ ": the name is already used") else ()
        fun mentions d' = List.exists (fn n => n = c) (constsOf (definitionBody d') @ constsOf (definitionType d'))
        (* for a definition that is not in the table yet *)
        fun unused () =
          if wasDeclared c then raise TypeError ("definition " ^ c ^ ": the name is already used in another signature")
          else case List.find mentions (definitionTable ()) of
                 NONE => ()
               | SOME d' => raise TypeError ("definition " ^ c ^ ": the name is already used in the definition of " ^ definitionHead d')
        val state = List.length (definitionTable ())
        val _ = checkDefinition ctx d
        (* false: another thread has added a definition since the check, which then does not count (withOneTable) *)
        fun enter () =
          List.length (definitionTable ()) = state andalso
          (case definitionsOf c of
             [] => (unused (); recordTypesUsed ctx d; appendDefinition d; true)
           | [d'] => d = d' orelse raise TypeError ("definition " ^ c ^ ": there is another definition of it")
           | _ => raise TypeError ("definition " ^ c ^ ": the name is already used"))
      in
        if alone enter then ctx @ [(c, ty)] else define ctx d
      end
  end

  (* Well-formedness of a whole context, read as a telescope in declaration
     order (the head of the list is declared first): every declared type must be
     a type in the context of the EARLIER entries only, and no name is declared
     twice.  A defined name needs the names that its definition uses: without them the context would hide
     what the definition assumes.  Returns the offending names with a reason.
     [WHY] Checking each entry against the full context (the previous rule) let
     a postulate refer to itself or to a later postulate, i.e. circular
     postulates were not rejected. *)
  fun illFormedContextEntries (ctx: Context) : (string * string) list =
    let
      fun entry c = Option.isSome (falseRule c) orelse List.exists (fn (n, _) => n = c) ctx
      fun missing name =
        List.find (not o entry) (List.concat (List.map (constsOf o definitionBody) (definitionsOf name)))
      fun go (_, [], acc) = List.rev acc
        | go (prev, (name, ty) :: rest, acc) =
            let
              val acc1 =
                if List.exists (fn (m, _) => m = name) prev
                then (name, "declared twice") :: acc
                else case missing name of
                       SOME c => (name, "its definition uses " ^ c ^ ", which the context does not declare") :: acc
                     | NONE => acc
              val acc2 =
                (declared (name, ty); ignore (sortOf (List.rev prev) ty); acc1)
                handle TypeError msg => (name, msg) :: acc1
            in
              go ((name, ty) :: prev, rest, acc2)
            end
    in
      go ([], ctx, [])
    end

end;
