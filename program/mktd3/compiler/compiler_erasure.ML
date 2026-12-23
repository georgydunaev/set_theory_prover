(**
  set_theory_prover/program/mktd3/compiler/compiler_erasure.ML
  From checked ODL definitions to the intermediate language: types and proofs are erased.

  Input: ODLModule.definitions, that is, definitions that DependentTypeChecker has accepted.
  This file does not check them again. It computes types only to decide what each term is:

    Kind   the inhabitants are types, propositions or families of them. Erased.
    Proof  the inhabitants are proofs (the type is a proposition). Erased.
    Data   the inhabitants are run-time values. Translated; `mlType` gives their type.

  The decision for an argument is made from the type of the function, not of the argument, so the
  caller and the function always agree. [WHY] One thing could break this agreement: a type
  parameter R, whose inhabitants are passed as data inside the function, replaced by a proposition
  at the call, where its inhabitants would be dropped. `typeArgument` rejects that call.

  An erased component of a pair disappears: Sigma (n : Nat) * P n becomes nat. An erased payload
  of a sum, list or tree becomes the unit value, because the constructor itself is information.
  Everything outside the subset raises Unsupported with the reason.
**)

structure CompilerErasure =
struct

  open DependentSyntax
  structure I = CompilerIR

  datatype Class = Kind | Proof | Data

  (* What became of a global definition. *)
  datatype Status =
      Erased of string                       (* a type or a proof; it has no run-time value *)
    | Ready of string list * I.Ty            (* type parameters, type of the translated value *)
    | Rejected of string                     (* outside the subset, with the reason *)

  (* ty is closed. value is the body as written, so the names of earlier globals occur in it and
     are unfolded only when a type depends on them. *)
  type GlobalInfo = {name: string, mlName: string, ty: Term, value: Term, status: Status}

  (* def: the value of a let-bound variable, which types may depend on. tyvar: the variable is a
     type parameter with this ML name. *)
  type Local = {name: string, ty: Term, def: Term option, tyvar: string option}
  type Env = {globals: GlobalInfo list, locals: Local list, reserved: string list, tick: unit -> unit}

  fun reject msg = raise I.Unsupported msg
  fun show t =
    let
      (* A use of an earlier definition is stored as let _module : type = value in _module. *)
      val s = termToString (case t of Let ("_module", _, v, _) => v | _ => t)
    in if size s <= 90 then s else String.substring (s, 0, 90) ^ " ..." end

  (* ---- Names ---- *)

  val keywords =
    ["abstype", "and", "andalso", "as", "before", "case", "datatype", "div", "do", "else", "end",
     "eqtype", "exception", "false", "fn", "fun", "functor", "handle", "if", "in", "include",
     "infix", "infixr", "let", "local", "mod", "nil", "nonfix", "not", "o", "of", "op", "open",
     "orelse", "print", "raise", "rec", "ref", "sharing", "sig", "signature", "struct",
     "structure", "then", "true", "type", "val", "where", "while", "with", "withtype",
     "main", "fst", "snd", "readNat", "showNat", "showUnit", "showPair", "showEither", "showList", "showTree"]

  (* ODL names may start with a capital letter, an underscore or a prime. CakeML variables may
     not, so they are changed here once for both targets. *)
  fun valueName s =
    case String.explode s of
      [] => "x"
    | [#"_"] => "x"
    | c :: cs =>
        if Char.isLower c then s
        else if Char.isUpper c then String.implode (Char.toLower c :: cs)
        else "v" ^ s

  fun newTypeVariable used x =
    let val letters = String.implode (List.filter Char.isAlphaNum (String.explode (valueName x)))
    in I.freshName (if x = "_" orelse letters = "" then "a" else letters) used end
  fun typeVariables (env : Env) = List.mapPartial #tyvar (#locals env)

  fun bind (env : Env) hint ty def tyvar : string * Env =
    let
      val {globals, locals, reserved, tick} = env
      val x = I.freshName (valueName hint) (reserved @ List.map #name locals)
    in (x, {globals = globals, reserved = reserved, tick = tick,
            locals = {name = x, ty = ty, def = def, tyvar = tyvar} :: locals}) end

  fun findLocal (env : Env) x = List.find (fn l => #name l = x) (#locals env)
  fun findGlobal (env : Env) x = List.find (fn g => #name g = x) (#globals env)

  (* ---- Types ---- *)

  val subst = DependentEval.subst

  (* Weak head normal form. Definitions are unfolded only in head position. *)
  fun whnf (env : Env) t =
    let
      val _ = #tick env ()
      fun iota r = case DependentEval.iotaStep r of SOME u => whnf env u | NONE => r
    in case t of
        Var x =>
          (case findLocal env x of
             SOME {def = SOME v, ...} => whnf env v
           | SOME _ => t
           | NONE => (case findGlobal env x of SOME g => whnf env (#value g) | NONE => t))
      | Let (x, _, v, b) => whnf env (subst x v b)
      | App (f, a) =>
          (case whnf env f of Lam (x, _, b) => whnf env (subst x a b) | f' => App (f', a))
      | Fst p => iota (Fst (whnf env p))
      | Snd p => iota (Snd (whnf env p))
      | NatRec (p, b, s, n) => iota (NatRec (p, b, s, whnf env n))
      | ListRec (a, p, b, s, l) => iota (ListRec (a, p, b, s, whnf env l))
      | SumRec (a, b, p, l, r, v) => iota (SumRec (a, b, p, l, r, whnf env v))
      | TreeRec (a, p, l, b, v) => iota (TreeRec (a, p, l, b, whnf env v))
      | Transport (a, p, x, y, e, px) => iota (Transport (a, p, x, y, whnf env e, px))
      | _ => t
    end

  (* The type of a term that the type checker has accepted, and the class of a type. *)
  fun typeOf (env : Env) t : Term =
    case t of
      Var x =>
        (case findLocal env x of
           SOME l => #ty l
         | NONE => (case findGlobal env x of
                      SOME g => #ty g | NONE => raise I.Internal ("unbound ODL name " ^ x)))
    | App (f, a) =>
        (case whnf env (typeOf env f) of
           Pi (x, _, b) => subst x a b
         | _ => raise I.Internal ("application of a non-function: " ^ show t))
    | Lam (x, a, b) =>
        let val (y, env') = bind env x a NONE NONE
        in Pi (y, a, typeOf env' (subst x (Var y) b)) end
    | Let (x, a, v, b) =>
        let val (y, env') = bind env x a (SOME v) NONE
        in subst y v (typeOf env' (subst x (Var y) b)) end
    | Pair (a, b) => Sigma ("_", typeOf env a, typeOf env b)
    | Fst p =>
        (case whnf env (typeOf env p) of
           Sigma (_, a, _) => a | _ => raise I.Internal ("fst of a non-pair: " ^ show t))
    | Snd p =>
        (case whnf env (typeOf env p) of
           Sigma (x, _, b) => subst x (Fst p) b
         | _ => raise I.Internal ("snd of a non-pair: " ^ show t))
    | NatLit _ => TNat
    | Succ _ => TNat
    | Nil a => TList a
    | Cons (a, _, _) => TList a
    | InL (a, b, _) => TSum (a, b)
    | InR (a, b, _) => TSum (a, b)
    | Leaf (a, _) => TTree a
    | Branch (a, _, _) => TTree a
    | NatRec (p, _, _, n) => App (p, n)
    | ListRec (_, p, _, _, l) => App (p, l)
    | SumRec (_, _, p, _, _, v) => App (p, v)
    | TreeRec (_, p, _, _, v) => App (p, v)
    | Refl x => Id (typeOf env x, x, x)
    | Transport (_, p, _, y, _, _) => App (p, y)
    | Const c => reject ("the constant " ^ c ^ " has no computational definition")
    | Sup _ => reject "W-types are not supported"
    | WRec _ => reject "W-types are not supported"
    (* For a type only the difference between propositions and other types matters. *)
    | _ => (case classify env t of Proof => TProp | _ => Universe 0)

  and classify (env : Env) ty : Class =
    case whnf env ty of
      Universe _ => Kind
    | SmallUniverse _ => Kind
    | TProp => Kind
    | Id _ => Proof
    | Pi (x, a, b) => #2 (classUnder env (x, a, b))
    | Sigma (x, a, b) => if classUnder env (x, a, b) = (Proof, Proof) then Proof else Data
    | TNat => Data
    | TList _ => Data
    | TTree _ => Data
    | TSum _ => Data
    | TW _ => Data
    | TSet => Data
    | TClass => Data
    | neutral => (case whnf env (typeOf env neutral) of TProp => Proof | _ => Data)

  and classUnder env (x, a, b) =
    let val (y, env') = bind env x a NONE NONE
    in (classify env a, classify env' (subst x (Var y) b)) end

  fun isUniverse env a =
    case whnf env a of Universe _ => true | SmallUniverse _ => true | _ => false
  (* Kinds whose inhabitants are types, not propositions: a family of them cannot be an ML type. *)
  fun endsInUniverse env a =
    case whnf env a of
      Pi (x, d, b) => let val (y, env') = bind env x d NONE NONE
                      in endsInUniverse env' (subst x (Var y) b) end
    | t => isUniverse env t

  (* The ML type of the values of a Data type. *)
  fun mlType (env : Env) ty : I.Ty =
    case whnf env ty of
      TNat => I.TyNat
    | TList a => I.TyList (component env a)
    | TTree a => I.TyTree (component env a)
    | TSum (a, b) => I.TySum (component env a, component env b)
    | Pi (x, a, b) =>
        let
          val (y, env') = bind env x a NONE NONE
          fun rest () = mlType env' (subst x (Var y) b)
        in case classify env a of
            Proof => rest ()
          | Data => I.TyFun (mlType env a, rest ())
          | Kind =>
              if endsInUniverse env a then
                reject ("a polymorphic function is used as a value, but Standard ML allows type " ^
                        "parameters only on definitions: " ^ show ty)
              else rest ()
        end
    | Sigma (x, a, b) =>
        let val (y, env') = bind env x a NONE NONE
            val b' = subst x (Var y) b
        in case (classify env a, classify env' b') of
            (Kind, _) => reject ("a pair with a type as component: " ^ show ty)
          | (_, Kind) => reject ("a pair with a type as component: " ^ show ty)
          | (Proof, _) => mlType env' b'
          | (_, Proof) => mlType env a
          | _ => I.TyPair (mlType env a, mlType env' b')
        end
    | Var x =>
        (case findLocal env x of
           SOME {tyvar = SOME v, ...} => I.TyVar v
         | _ => reject ("the type variable " ^ x ^ " is not a parameter of the definition"))
    | TSet => reject (setSortWord ^ " has no run-time representation")
    | TClass => reject "Class has no run-time representation"
    | TW _ => reject "W-types are not supported"
    | t => reject ("a type that is computed from a value: " ^ show t)

  and component env a =
    case classify env a of
      Proof => I.TyUnit
    | Data => mlType env a
    | Kind => reject ("types used as data: " ^ show a)

  (* The type parameters and the ML type of a definition. Type parameters may stand anywhere on
     the spine of the type: Nat -> Pi (R : LargeType 0) -> R -> R is nat -> 'r -> 'r. *)
  fun scheme (env : Env) ty : string list * I.Ty =
    case whnf env ty of
      Pi (x, a, b) =>
        let
          val class = classify env a
          val v = if class = Kind andalso isUniverse env a
                  then SOME (newTypeVariable (typeVariables env) x) else NONE
          val (y, env') = bind env x a NONE v
          val (vs, t) = scheme env' (subst x (Var y) b)
        in case (class, v) of
            (Data, _) => (vs, I.TyFun (mlType env a, t))
          | (_, SOME v) => (v :: vs, t)
          | _ => (vs, t)
        end
    | t => ([], component env t)

  (* ---- Terms ---- *)

  fun termSpine t =
    let fun go (App (f, a)) args = go f (a :: args)
          | go f args = (f, args)
    in go t [] end
  fun applyTerm f args = List.foldl (fn (a, g) => App (g, a)) f args

  fun typeArgument env a =
    case classify env a of
      Data => mlType env a
    | Proof => reject ("the proposition " ^ show a ^ " is used as a type argument")
    | Kind => reject ("the universe " ^ show a ^ " is used as a type argument")

  fun hintFor t =
    case t of
      TNat => "n" | TList _ => "xs" | TTree _ => "t" | TSum _ => "s" | Sigma _ => "p"
    | Pi _ => "f" | _ => "x"
  fun pickHint env x a = if x = "_" then hintFor (whnf env a) else x

  (* Translate t, whose type is the Data type ty. *)
  fun check (env : Env) t ty : I.Exp =
    case t of
      Lam (x, a, b) =>
        (case whnf env ty of
           Pi (y, _, r) =>
             let
               val (z, env') = bind env (pickHint env x a) a NONE NONE
               fun body () = check env' (subst x (Var z) b) (subst y (Var z) r)
             in case classify env a of
                 Data => I.Lam ((z, mlType env a), body ())
               | Proof => body ()
               | Kind => if endsInUniverse env a
                         then reject ("a polymorphic function inside an expression: " ^ show t)
                         else body ()
             end
         | _ => raise I.Internal ("lambda at a non-function type: " ^ show t))
    | Pair (a, b) =>
        (case whnf env ty of
           Sigma (y, ta, tb) =>
             let fun right () = check env b (subst y a tb)
             in case classUnder env (y, ta, tb) of
                 (Kind, _) => reject ("a pair with a type as component: " ^ show t)
               | (_, Kind) => reject ("a pair with a type as component: " ^ show t)
               | (Proof, _) => right ()
               | (_, Proof) => check env a ta
               | _ => I.Pair (check env a ta, right ())
             end
         | _ => raise I.Internal ("pair at a non-pair type: " ^ show t))
    | Let (x, a, v, b) =>
        #1 (letIn env (x, a, v) (fn (z, env') => (check env' (subst x (Var z) b) ty, TNat)))
    | App (Lam (x, a, b), v) =>
        #1 (letIn env (x, a, v) (fn (z, env') => (check env' (subst x (Var z) b) ty, TNat)))
    | _ => #1 (synth env t)

  (* let x : a = v. The body and its type come from k; the type returned here has v in place of x.
     An erased x leaves no trace in the result. *)
  and letIn env (x, a, v) k =
    let
      val class = classify env a
      val (z, env') = bind env (pickHint env x a) a (SOME v) NONE
      val (e, r) = k (z, env')
    in case class of
        Data => (I.Let ((z, mlType env a), check env v a, e), subst z v r)
      | _ => (e, subst z v r)
    end

  (* Translate a term of some Data type and return that type. *)
  and synth (env : Env) t : I.Exp * Term =
    let
      val (head, args) = termSpine t
      fun infer () = let val ty = typeOf env t in (check env t ty, ty) end
      (* Type arguments, translated data arguments, and the type of the application. *)
      fun walk ty [] = ([], [], ty)
        | walk ty (a :: rest) =
            (case whnf env ty of
               Pi (x, d, r) =>
                 let val (ts, es, res) = walk (subst x a r) rest
                 in case classify env d of
                     Data => (ts, check env a d :: es, res)
                   | Proof => (ts, es, res)
                   | Kind => if isUniverse env d then (typeArgument env a :: ts, es, res)
                             else (ts, es, res)
                 end
             | _ => raise I.Internal ("application of a non-function: " ^ show t))
      fun apply (e, ty) =
        case walk ty args of
          ([], es, res) => (I.applyAll e es, res)
        | _ => reject ("a local function is applied to a type: " ^ show t)
      fun global (g : GlobalInfo) =
        case #status g of
          Erased what => raise I.Internal (#name g ^ " is " ^ what ^ " but occurs as a value")
        | Rejected why => reject ("it uses " ^ #name g ^ ", which is not supported (" ^ why ^ ")")
        | Ready (vs, _) =>
            let val (ts, es, res) = walk (#ty g) args
            in if length ts = length vs then (I.applyAll (I.Global (#mlName g, ts)) es, res)
               else reject ("the polymorphic " ^ #name g ^ " is used without its type arguments")
            end
      (* The result type of a recursor must not depend on the value it inspects. *)
      fun resultType p carrier =
        let val (z, env') = bind env "z" carrier NONE NONE
        in mlType env' (App (p, Var z)) end
      (* Open one binder of a branch; a branch that is not a lambda is applied to the variable. *)
      fun openBranch env h hint ty =
        let
          val (z, env') = bind env (case h of Lam ("_", _, _) => hint | Lam (x, _, _) => x | _ => hint)
                            ty NONE NONE
          val body = case h of Lam (x, _, b) => subst x (Var z) b | _ => App (h, Var z)
        in ((z, component env ty), body, env') end
      fun atom () =
        case head of
          NatLit n => (I.Lit n, TNat)
        | Succ n => (I.Plus (check env n TNat, I.Lit 1), TNat)
        | Fst p =>
            let val (e, ty) = synth env p
            in case whnf env ty of
                Sigma (x, a, b) =>
                  (case classUnder env (x, a, b) of
                     (Data, Proof) => (e, a)
                   | (Data, Data) => (I.Fst e, a)
                   | _ => raise I.Internal ("an erased component occurs as a value: " ^ show t))
              | _ => raise I.Internal ("fst of a non-pair: " ^ show t)
            end
        | Snd p =>
            let val (e, ty) = synth env p
            in case whnf env ty of
                Sigma (x, a, b) =>
                  (case classUnder env (x, a, b) of
                     (Proof, Data) => (e, subst x (Fst p) b)
                   | (Data, Data) => (I.Snd e, subst x (Fst p) b)
                   | _ => raise I.Internal ("an erased component occurs as a value: " ^ show t))
              | _ => raise I.Internal ("snd of a non-pair: " ^ show t)
            end
        | Nil a => (I.Nil (component env a), TList a)
        | Cons (a, h, l) => (I.Cons (payload env h a, check env l (TList a)), TList a)
        | InL (a, b, v) => (I.InL (component env b, payload env v a), TSum (a, b))
        | InR (a, b, v) => (I.InR (component env a, payload env v b), TSum (a, b))
        | Leaf (a, v) => (I.Leaf (payload env v a), TTree a)
        | Branch (a, l, r) => (I.Branch (check env l (TTree a), check env r (TTree a)), TTree a)
        | NatRec (p, b, s, n) =>
            let
              val rt = resultType p TNat
              val (k, s1, env1) = openBranch env s "k" TNat
              val kv = Var (#1 k)
              val (i, s2, env2) = openBranch env1 s1 "acc" (App (p, kv))
            in (I.NatRec (rt, check env b (App (p, NatLit 0)),
                          (k, i, check env2 s2 (App (p, Succ kv))), check env n TNat), App (p, n))
            end
        | ListRec (a, p, b, s, l) =>
            let
              val rt = resultType p (TList a)
              val (h, s1, env1) = openBranch env s "h" a
              val (r, s2, env2) = openBranch env1 s1 "rest" (TList a)
              val (i, s3, env3) = openBranch env2 s2 "acc" (App (p, Var (#1 r)))
              val whole = Cons (a, Var (#1 h), Var (#1 r))
            in (I.ListRec (rt, check env b (App (p, Nil a)),
                           (h, r, i, check env3 s3 (App (p, whole))), check env l (TList a)),
                App (p, l))
            end
        | SumRec (a, b, p, l, r, v) =>
            let
              val _ = resultType p (TSum (a, b))
              val (x, l1, envL) = openBranch env l "x" a
              val (y, r1, envR) = openBranch env r "y" b
            in (I.CaseSum (check env v (TSum (a, b)),
                           (x, check envL l1 (App (p, InL (a, b, Var (#1 x))))),
                           (y, check envR r1 (App (p, InR (a, b, Var (#1 y)))))), App (p, v))
            end
        | TreeRec (a, p, l, b, v) =>
            let
              val tree = TTree a
              val rt = resultType p tree
              val (x, l1, envL) = openBranch env l "x" a
              val (lt, b1, env1) = openBranch env b "left" tree
              val (rtree, b2, env2) = openBranch env1 b1 "right" tree
              val (i, b3, env3) = openBranch env2 b2 "fromLeft" (App (p, Var (#1 lt)))
              val (j, b4, env4) = openBranch env3 b3 "fromRight" (App (p, Var (#1 rtree)))
              val whole = Branch (a, Var (#1 lt), Var (#1 rtree))
            in (I.TreeRec (rt, (x, check envL l1 (App (p, Leaf (a, Var (#1 x))))),
                           (lt, rtree, i, j, check env4 b4 (App (p, whole))), check env v tree),
                App (p, v))
            end
        | Var x => (I.Var x, typeOf env head)
        | _ => reject ("no run-time meaning: " ^ show head)
    in case (head, args) of
        (Var x, _) =>
          (case findLocal env x of
             SOME _ => apply (atom ())
           | NONE => (case findGlobal env x of
                        SOME g => global g | NONE => raise I.Internal ("unbound ODL name " ^ x)))
      | (Lam (x, a, b), v :: rest) => letApplied env (x, a, v, b) rest
      | (Let (x, a, v, b), _ :: _) => letApplied env (x, a, v, b) args
      | (Lam _, []) => infer ()
      | (Let _, []) => infer ()
      | (Pair _, []) => infer ()
      | _ => apply (atom ())
    end

  (* (let x : a = v in b) args *)
  and letApplied env (x, a, v, b) args =
    letIn env (x, a, v) (fn (z, env') => synth env' (applyTerm (subst x (Var z) b) args))

  and payload env v a =
    case classify env a of
      Proof => I.Unit
    | Data => check env v a
    | Kind => reject ("types used as data: " ^ show a)

  (* ---- Definitions ---- *)

  (* Peel the parameters. A function that is not written as a lambda is eta-expanded, so that its
     definition becomes `fun f x = ...`. [WHY] Not when a let stands before the function: the let
     would be computed again at every call. A type parameter must be peeled in any case. *)
  fun define (env : Env) body ty : I.Binder list * I.Exp * I.Ty =
    let
      fun stop () = ([], check env body ty, mlType env ty)
      fun doesWork (Let _) = true
        | doesWork (App (Lam _, _)) = true
        | doesWork _ = false
    in case whnf env ty of
        Pi (y, a, r) =>
          if doesWork body andalso null (#1 (scheme env ty)) then stop ()
          else
            let
              val class = classify env a
              val v = if class = Kind andalso isUniverse env a
                      then SOME (newTypeVariable (typeVariables env) y) else NONE
              val hint = case body of Lam ("_", _, _) => y | Lam (x, _, _) => x | _ => y
              val (z, env') = bind env (pickHint env hint a) a NONE v
              val body' = case body of Lam (x, _, b) => subst x (Var z) b | _ => App (body, Var z)
              val (ps, e, t) = define env' body' (subst y (Var z) r)
            in (if class = Data then (z, mlType env a) :: ps else ps, e, t) end
      | _ => stop ()
    end

  type Result = {info: GlobalInfo, def: I.Def option}

  (* Translate all definitions in order. A definition outside the subset gets the status Rejected;
     whether that is an error depends on whether the requested program needs it. *)
  fun eraseModule fuel (decls : (string * Term * Term) list) : Result list =
    let
      fun assign [] _ = []
        | assign ((name, _, _) :: rest) used =
            let val ml = I.freshName (valueName name) used in (name, ml) :: assign rest (ml :: used) end
      val names = assign decls keywords
      val reserved = keywords @ List.map #1 names @ List.map #2 names
      fun one ((name, ty, body), (done, globals)) =
        let
          val env = {globals = globals, locals = [], reserved = reserved,
                     tick = DependentEval.fuelCounter fuel}
          val mlName = case List.find (fn (n, _) => n = name) names of
                         SOME (_, m) => m | NONE => raise I.Internal "unnamed definition"
          val (status, def) =
            (case classify env ty of
               Kind => (Erased "a type", NONE)
             | Proof => (Erased "a proof", NONE)
             | Data =>
                 let
                   val (vs, t) = scheme env ty
                   val (params, e, result) = define env body ty
                 in (Ready (vs, t),
                     SOME {name = mlName, tyvars = vs, params = params, result = result, body = e})
                 end)
            handle I.Unsupported msg => (Rejected msg, NONE)
                 | DependentEval.EvalFuelExhausted n =>
                     (Rejected ("the type computation exceeds the budget of " ^ Int.toString n ^
                                " steps"), NONE)
          val info = {name = name, mlName = mlName, ty = ty, value = body, status = status}
        in ({info = info, def = def} :: done, info :: globals) end
    in List.rev (#1 (List.foldl one ([], []) decls)) end

end;
