(**
  set_theory_prover/program/mktd3/compiler/compiler_ir.ML
  The intermediate language of the compiler from ODL to Standard ML.

  Types, propositions and proofs are gone. What remains is a simply typed lambda calculus with
  natural numbers, pairs, sums, lists and trees. A global function may have type parameters, and
  every reference to it lists their values, so each expression has one type and `typeOf` can
  compute it. `checkProgram` runs after every pass: a pass that breaks typing stops the compiler.

  Structural recursors (NatRec, ListRec, TreeRec) exist until the lifting pass, which turns each
  of them into a recursive global function. CaseNat exists until `lower` replaces it by IfZero.
**)

structure CompilerIR =
struct

  (* Unsupported: the source lies outside the compiled subset. Internal: a pass is wrong. *)
  exception Unsupported of string
  exception Internal of string

  datatype Ty =
      TyNat
    | TyUnit                                 (* the place of an erased proof inside a data value *)
    | TyVar of string                        (* without the leading quote: TyVar "r" is 'r *)
    | TyFun of Ty * Ty
    | TyPair of Ty * Ty
    | TySum of Ty * Ty
    | TyList of Ty
    | TyTree of Ty

  type Binder = string * Ty

  datatype Exp =
      Var of string
    | Global of string * Ty list             (* a global and the values of its type parameters *)
    | Unit
    | Lit of IntInf.int
    | Plus of Exp * Exp
    | Times of Exp * Exp
    | Pred of Exp                            (* n - 1; only below a test that n is not zero *)
    | Lam of Binder * Exp
    | App of Exp * Exp
    | Let of Binder * Exp * Exp              (* let x = first in second *)
    | Pair of Exp * Exp
    | Fst of Exp
    | Snd of Exp
    | InL of Ty * Exp                        (* the type is that of the other summand *)
    | InR of Ty * Exp
    | Nil of Ty
    | Cons of Exp * Exp
    | Leaf of Exp
    | Branch of Exp * Exp
    | IfZero of Exp * Exp * Exp
    | CaseNat of Exp * Exp * (Binder * Exp)                       (* 0 | k + 1 *)
    | CaseList of Exp * Exp * (Binder * Binder * Exp)             (* [] | h :: t *)
    | CaseSum of Exp * (Binder * Exp) * (Binder * Exp)
    | CaseTree of Exp * (Binder * Exp) * (Binder * Binder * Exp)
    (* Recursors: result type, branches, target. The last binders of a step are the results of
       the recursive calls. *)
    | NatRec of Ty * Exp * (Binder * Binder * Exp) * Exp
    | ListRec of Ty * Exp * (Binder * Binder * Binder * Exp) * Exp
    | TreeRec of Ty * (Binder * Exp) * (Binder * Binder * Binder * Binder * Exp) * Exp

  (* A global definition: fun name params : result = body, or val name when params = []. *)
  type Def = {name: string, tyvars: string list, params: Binder list, result: Ty, body: Exp}

  fun member x xs = List.exists (fn y => y = x) xs
  fun funTy params result = List.foldr (fn ((_, a), b) => TyFun (a, b)) result params
  fun applyAll f args = List.foldl (fn (a, g) => App (g, a)) f args
  fun spine e =
    let fun go (App (f, a)) args = go f (a :: args)
          | go f args = (f, args)
    in go e [] end

  fun freshName base used =
    let fun loop i = let val c = base ^ Int.toString i in if member c used then loop (i + 1) else c end
    in if member base used then loop 1 else base end

  (* [WHY] The only traversal: the immediate subterms with the variables bound in each, and the
     function that puts changed subterms back. Free variables, substitution, size and the passes
     are written once on top of it, so a new constructor needs one line here. *)
  fun parts e : (string list * Exp) list * ((string list * Exp) list -> Exp) =
    let
      fun bad _ = raise Internal "parts: wrong number of subterms"
      fun one a f = ([([], a)], fn [(_, a')] => f a' | r => bad r)
      fun two a b f = ([([], a), ([], b)], fn [(_, a'), (_, b')] => f (a', b') | r => bad r)
    in case e of
        Plus (a, b) => two a b Plus
      | Times (a, b) => two a b Times
      | Pred a => one a Pred
      | Lam ((x, t), b) => ([([x], b)], fn [([y], b')] => Lam ((y, t), b') | r => bad r)
      | App (a, b) => two a b App
      | Let ((x, t), a, b) =>
          ([([], a), ([x], b)], fn [(_, a'), ([y], b')] => Let ((y, t), a', b') | r => bad r)
      | Pair (a, b) => two a b Pair
      | Fst a => one a Fst
      | Snd a => one a Snd
      | InL (t, a) => one a (fn a' => InL (t, a'))
      | InR (t, a) => one a (fn a' => InR (t, a'))
      | Cons (a, b) => two a b Cons
      | Leaf a => one a Leaf
      | Branch (a, b) => two a b Branch
      | IfZero (a, b, c) =>
          ([([], a), ([], b), ([], c)],
           fn [(_, a'), (_, b'), (_, c')] => IfZero (a', b', c') | r => bad r)
      | CaseNat (t, b, ((k, kt), s)) =>
          ([([], t), ([], b), ([k], s)],
           fn [(_, t'), (_, b'), ([k'], s')] => CaseNat (t', b', ((k', kt), s')) | r => bad r)
      | CaseList (t, b, ((h, ht), (l, lt), s)) =>
          ([([], t), ([], b), ([h, l], s)],
           fn [(_, t'), (_, b'), ([h', l'], s')] => CaseList (t', b', ((h', ht), (l', lt), s'))
            | r => bad r)
      | CaseSum (t, ((x, xt), a), ((y, yt), b)) =>
          ([([], t), ([x], a), ([y], b)],
           fn [(_, t'), ([x'], a'), ([y'], b')] => CaseSum (t', ((x', xt), a'), ((y', yt), b'))
            | r => bad r)
      | CaseTree (t, ((x, xt), a), ((l, lt), (r, rt), b)) =>
          ([([], t), ([x], a), ([l, r], b)],
           fn [(_, t'), ([x'], a'), ([l', r'], b')] =>
                CaseTree (t', ((x', xt), a'), ((l', lt), (r', rt), b'))
            | q => bad q)
      | NatRec (ty, b, ((k, kt), (i, it), s), t) =>
          ([([], b), ([k, i], s), ([], t)],
           fn [(_, b'), ([k', i'], s'), (_, t')] => NatRec (ty, b', ((k', kt), (i', it), s'), t')
            | r => bad r)
      | ListRec (ty, b, ((h, ht), (l, lt), (i, it), s), t) =>
          ([([], b), ([h, l, i], s), ([], t)],
           fn [(_, b'), ([h', l', i'], s'), (_, t')] =>
                ListRec (ty, b', ((h', ht), (l', lt), (i', it), s'), t')
            | r => bad r)
      | TreeRec (ty, ((x, xt), a), ((l, lt), (r, rt), (i, it), (j, jt), b), t) =>
          ([([x], a), ([l, r, i, j], b), ([], t)],
           fn [([x'], a'), ([l', r', i', j'], b'), (_, t')] =>
                TreeRec (ty, ((x', xt), a'), ((l', lt), (r', rt), (i', it), (j', jt), b'), t')
            | q => bad q)
      | _ => ([], fn _ => e)
    end

  fun mapParts f e = let val (ps, build) = parts e in build (List.map (fn (bs, b) => (bs, f b)) ps) end

  fun freeVars e =
    case e of
      Var x => [x]
    | _ => List.concat (List.map
             (fn (bs, b) => List.filter (fn y => not (member y bs)) (freeVars b)) (#1 (parts e)))
  fun occursIn x e = member x (freeVars e)

  fun globalsOf e =
    case e of
      Global (g, _) => [g]
    | _ => List.concat (List.map (globalsOf o #2) (#1 (parts e)))

  fun size e = List.foldl (fn ((_, b), n) => n + size b) 1 (#1 (parts e))

  fun hasRecursor e =
    case e of
      NatRec _ => true
    | ListRec _ => true
    | TreeRec _ => true
    | _ => List.exists (hasRecursor o #2) (#1 (parts e))

  (* Capture-avoiding substitution e [x := r]. *)
  fun subst x r e =
    let
      val rFree = freeVars r
      fun go e =
        case e of
          Var y => if x = y then r else e
        | _ =>
            let
              val (ps, build) = parts e
              fun part (bs, b) =
                if member x bs orelse not (occursIn x b) then (bs, b)
                else
                  let
                    fun rename [] b done = (List.rev done, go b)
                      | rename (y :: ys) b done =
                          if member y rFree then
                            let val y' = freshName y (x :: rFree @ freeVars b @ ys @ done)
                            in rename ys (subst y (Var y') b) (y' :: done) end
                          else rename ys b (y :: done)
                  in rename bs b [] end
            in build (List.map part ps) end
    in go e end

  fun substTy (env : (string * Ty) list) ty =
    let val s = substTy env in
    case ty of
      TyVar a => (case List.find (fn (b, _) => b = a) env of SOME (_, t) => t | NONE => ty)
    | TyFun (a, b) => TyFun (s a, s b)
    | TyPair (a, b) => TyPair (s a, s b)
    | TySum (a, b) => TySum (s a, s b)
    | TyList a => TyList (s a)
    | TyTree a => TyTree (s a)
    | TyNat => TyNat
    | TyUnit => TyUnit
    end

  (* The same expression with its type variables replaced. Every Ty in Exp is listed here. *)
  fun instantiate env e =
    let
      val s = substTy env
      fun b (x, t) = (x, s t)
      val e' = mapParts (instantiate env) e
    in case e' of
        Global (g, ts) => Global (g, List.map s ts)
      | Lam (x, a) => Lam (b x, a)
      | Let (x, a, c) => Let (b x, a, c)
      | InL (t, a) => InL (s t, a)
      | InR (t, a) => InR (s t, a)
      | Nil t => Nil (s t)
      | CaseNat (t, z, (k, a)) => CaseNat (t, z, (b k, a))
      | CaseList (t, z, (h, l, a)) => CaseList (t, z, (b h, b l, a))
      | CaseSum (t, (x, a), (y, c)) => CaseSum (t, (b x, a), (b y, c))
      | CaseTree (t, (x, a), (l, r, c)) => CaseTree (t, (b x, a), (b l, b r, c))
      | NatRec (ty, z, (k, i, a), t) => NatRec (s ty, z, (b k, b i, a), t)
      | ListRec (ty, z, (h, l, i, a), t) => ListRec (s ty, z, (b h, b l, b i, a), t)
      | TreeRec (ty, (x, a), (l, r, i, j, c), t) =>
          TreeRec (s ty, (b x, a), (b l, b r, b i, b j, c), t)
      | _ => e'
    end

  fun tyToString ty =
    case ty of
      TyNat => "nat"
    | TyUnit => "unit"
    | TyVar a => "'" ^ a
    | TyFun (a, b) => "(" ^ tyToString a ^ " -> " ^ tyToString b ^ ")"
    | TyPair (a, b) => "(" ^ tyToString a ^ " * " ^ tyToString b ^ ")"
    | TySum (a, b) => "(" ^ tyToString a ^ ", " ^ tyToString b ^ ") either"
    | TyList a => tyToString a ^ " list"
    | TyTree a => tyToString a ^ " tree"

  (* ---- The typing rules ---- *)

  type Signature = (string * (string list * Ty)) list     (* global, type parameters, type *)

  fun expect what wanted found =
    if wanted = found then ()
    else raise Internal (what ^ ": expected " ^ tyToString wanted ^ ", found " ^ tyToString found)

  fun typeOf (sign : Signature) (env : Binder list) e : Ty =
    let
      fun ty e = typeOf sign env e
      fun under bs e = typeOf sign (List.rev bs @ env) e
      fun need what t e = expect what t (ty e)
      fun nat what e = need what TyNat e
      fun bound what wanted ((_, found) : Binder) = expect what wanted found
    in case e of
        Var x => (case List.find (fn (y, _) => y = x) env of
                    SOME (_, t) => t
                  | NONE => raise Internal ("unbound variable " ^ x))
      | Global (g, ts) =>
          (case List.find (fn (h, _) => h = g) sign of
             NONE => raise Internal ("unknown global " ^ g)
           | SOME (_, (vs, t)) =>
               if length vs <> length ts then raise Internal ("wrong type arguments of " ^ g)
               else substTy (ListPair.zip (vs, ts)) t)
      | Unit => TyUnit
      | Lit n => if n >= 0 then TyNat else raise Internal "negative literal"
      | Plus (a, b) => (nat "sum" a; nat "sum" b; TyNat)
      | Times (a, b) => (nat "product" a; nat "product" b; TyNat)
      | Pred a => (nat "predecessor" a; TyNat)
      | Lam (x, b) => TyFun (#2 x, under [x] b)
      | App (f, a) =>
          (case ty f of
             TyFun (d, r) => (need "argument" d a; r)
           | t => raise Internal ("application of a value of type " ^ tyToString t))
      | Let (x, a, b) => (need "let" (#2 x) a; under [x] b)
      | Pair (a, b) => TyPair (ty a, ty b)
      | Fst p => (case ty p of TyPair (a, _) => a | _ => raise Internal "fst of a non-pair")
      | Snd p => (case ty p of TyPair (_, b) => b | _ => raise Internal "snd of a non-pair")
      | InL (r, a) => TySum (ty a, r)
      | InR (l, b) => TySum (l, ty b)
      | Nil t => TyList t
      | Cons (h, t) => let val a = ty h in (need "list tail" (TyList a) t; TyList a) end
      | Leaf a => TyTree (ty a)
      | Branch (l, r) =>
          (case ty l of
             TyTree a => (need "right subtree" (TyTree a) r; TyTree a)
           | _ => raise Internal "left subtree is not a tree")
      | IfZero (n, a, b) => let val t = ty a in (nat "test" n; need "else branch" t b; t) end
      | CaseNat (n, b, (k, s)) =>
          let val t = ty b
          in (nat "case" n; bound "predecessor binder" TyNat k;
              expect "successor branch" t (under [k] s); t) end
      | CaseList (l, b, (h, r, s)) =>
          let val t = ty b
          in (need "case" (TyList (#2 h)) l; bound "tail binder" (TyList (#2 h)) r;
              expect "cons branch" t (under [h, r] s); t) end
      | CaseSum (v, (x, a), (y, b)) =>
          let val t = under [x] a
          in (need "case" (TySum (#2 x, #2 y)) v; expect "right branch" t (under [y] b); t) end
      | CaseTree (v, (x, a), (l, r, b)) =>
          let val t = under [x] a
              val tree = TyTree (#2 x)
          in (need "case" tree v; bound "left binder" tree l; bound "right binder" tree r;
              expect "branch case" t (under [l, r] b); t) end
      | NatRec (t, b, (k, i, s), n) =>
          (nat "recursion" n; need "zero branch" t b; bound "index binder" TyNat k;
           bound "result binder" t i; expect "step" t (under [k, i] s); t)
      | ListRec (t, b, (h, r, i, s), l) =>
          (need "recursion" (TyList (#2 h)) l; need "nil branch" t b;
           bound "tail binder" (TyList (#2 h)) r; bound "result binder" t i;
           expect "step" t (under [h, r, i] s); t)
      | TreeRec (t, (x, a), (l, r, i, j, b), v) =>
          let val tree = TyTree (#2 x)
          in (need "recursion" tree v; expect "leaf branch" t (under [x] a);
              bound "left binder" tree l; bound "right binder" tree r;
              bound "left result" t i; bound "right result" t j;
              expect "branch step" t (under [l, r, i, j] b); t) end
    end

  fun signatureOf (defs : Def list) : Signature =
    List.map (fn {name, tyvars, params, result, ...} => (name, (tyvars, funTy params result))) defs

  (* Types every definition in the signature of the whole program (definitions may be recursive). *)
  fun checkProgram pass (defs : Def list) : unit =
    let val sign = signatureOf defs
    in List.app (fn {name, params, result, body, ...} =>
         expect "body" result (typeOf sign (List.rev params) body)
         handle Internal msg =>
           raise Internal ("after " ^ pass ^ ", definition " ^ name ^ ": " ^ msg)) defs end

end;
