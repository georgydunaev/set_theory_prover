(**
  set_theory_prover/program/mktd3/compiler/compiler_lifting.ML
  Structural recursors become recursive global functions; then dead code is removed.

  A recursor NatRec (b, (k, i, s), n) inside the definition f becomes

    fun fRec free... n = case n of 0 => b | k + 1 => s [i := fRec free... k]

  where free... are the variables of the surrounding definition that b and s use. If f is nothing
  but the recursor applied to its own parameters, f itself becomes the recursive function.
  If the branches are functions, their parameters become parameters of fRec, so that a recursion
  with an accumulator turns into an ordinary recursive function with several arguments.

  [WHY] If the step does not use i, no recursive call is generated. Standard ML is strict: an
  unused recursive result would still be computed, for instance a predecessor in linear time.
**)

structure CompilerLifting =
struct

  open CompilerIR

  fun occurrences x e =
    case e of
      Var y => if x = y then 1 else 0
    | _ => List.foldl (fn ((bs, b), n) => if member x bs then n else n + occurrences x b) 0
                      (#1 (parts e))

  (* Does x occur below a lambda? Then substituting a computation for x could repeat it. *)
  fun underLambda x e =
    case e of
      Lam (_, b) => occursIn x e andalso occursIn x b
    | _ => List.exists (fn (bs, b) => not (member x bs) andalso underLambda x b) (#1 (parts e))

  (* The result of a recursive call is inlined if that cannot repeat a computation. *)
  fun useCall isValue ((i, t), call) s =
    if not (occursIn i s) then s
    else if isValue orelse (occurrences i s = 1 andalso not (underLambda i s)) then subst i call s
    else Let ((i, t), call, s)

  fun lambdas (Lam (_, b)) = 1 + lambdas b
    | lambdas _ = 0
  fun isAtom (Var _) = true
    | isAtom (Global (_, _ :: _)) = true
    | isAtom (Global (_, [])) = true
    | isAtom _ = false

  (* The number of parameters that all branches of a recursor can take over. *)
  fun extraParameters t branches =
    let
      val counts = List.mapPartial (fn b => if isAtom b then NONE else SOME (lambdas b)) branches
      fun arity (TyFun (_, r)) = 1 + arity r
        | arity _ = 0
    in case counts of [] => 0 | c :: cs => Int.min (arity t, List.foldl Int.min c cs) end

  fun dropArrows 0 t = t
    | dropArrows n (TyFun (_, r)) = dropArrows (n - 1) r
    | dropArrows _ _ = raise Internal "recursor of a non-function type"
  fun takeArrows 0 _ = []
    | takeArrows n (TyFun (a, r)) = a :: takeArrows (n - 1) r
    | takeArrows _ _ = raise Internal "recursor of a non-function type"

  (* Apply a branch to variables, contracting its leading lambdas. *)
  fun open' (Lam ((x, _), b)) ((y, _) :: ys) = open' (subst x (Var y) b) ys
    | open' b ys = applyAll b (List.map (Var o #1) ys)

  fun binderNames e =
    List.concat (List.map (fn (bs, b) => bs @ binderNames b) (#1 (parts e)))

  fun branchesOf r =
    case r of
      NatRec (_, b, (_, _, s), _) => [b, s]
    | ListRec (_, b, (_, _, _, s), _) => [b, s]
    | TreeRec (_, (_, a), (_, _, _, _, b), _) => [a, b]
    | _ => raise Internal "branchesOf: not a recursor"
  fun resultOf r =
    case r of
      NatRec (t, _, _, _) => t | ListRec (t, _, _, _) => t | TreeRec (t, _, _, _) => t
    | _ => raise Internal "resultOf: not a recursor"
  fun targetOf r =
    case r of
      NatRec (_, _, _, n) => (n, TyNat)
    | ListRec (_, _, ((_, h), _, _, _), l) => (l, TyList h)
    | TreeRec (_, ((_, x), _), _, v) => (v, TyTree x)
    | _ => raise Internal "targetOf: not a recursor"

  (* The body of the recursive function: a case distinction on `target`, in which call k is the
     recursive call on the smaller value k. `extras` are the parameters taken from the branches. *)
  fun unroll r target extras isValue call =
    case r of
      NatRec (_, b, (k, i, s), _) =>
        CaseNat (target, open' b extras, (k, open' (useCall isValue (i, call (Var (#1 k))) s) extras))
    | ListRec (_, b, (h, l, i, s), _) =>
        CaseList (target, open' b extras,
                  (h, l, open' (useCall isValue (i, call (Var (#1 l))) s) extras))
    | TreeRec (_, (x, a), (lt, rt, i, j, b), _) =>
        CaseTree (target, (x, open' a extras),
          (lt, rt, open' (useCall isValue (i, call (Var (#1 lt)))
                           (useCall isValue (j, call (Var (#1 rt))) b)) extras))
    | _ => raise Internal "unroll: not a recursor"

  fun usesResult r =
    case r of
      NatRec (_, _, (_, (i, _), s), _) => occursIn i s
    | ListRec (_, _, (_, _, (i, _), s), _) => occursIn i s
    | TreeRec (_, _, (_, _, (i, _), (j, _), b), _) => occursIn i b orelse occursIn j b
    | _ => false
  fun isRecursor (NatRec _) = true
    | isRecursor (ListRec _) = true
    | isRecursor (TreeRec _) = true
    | isRecursor _ = false

  fun distinct [] = []
    | distinct (x :: xs) = x :: distinct (List.filter (fn y => y <> x) xs)

  (* used: all names of the program, extended by every new name. *)
  fun liftDef used ({name, tyvars, params, result, body} : Def) : Def list =
    let
      val new = ref ([] : Def list)
      fun fresh x = let val y = freshName x (!used) in (used := y :: !used; y) end
      val tys = List.map TyVar tyvars
      fun noCall _ = Unit                    (* for a step that does not use the result *)

      (* env: the variables in scope, outermost first. *)
      fun go env e =
        if isRecursor e then recursor env (inBranches env e)
        else inParts env e
      and inParts env e =
        case e of
          Lam (x, b) => Lam (x, go (env @ [x]) b)
        | Let (x, a, b) => Let (x, go env a, go (env @ [x]) b)
        | CaseNat (t, b, (k, s)) => CaseNat (go env t, go env b, (k, go (env @ [k]) s))
        | CaseList (t, b, (h, l, s)) => CaseList (go env t, go env b, (h, l, go (env @ [h, l]) s))
        | CaseSum (t, (x, a), (y, b)) =>
            CaseSum (go env t, (x, go (env @ [x]) a), (y, go (env @ [y]) b))
        | CaseTree (t, (x, a), (l, r, b)) =>
            CaseTree (go env t, (x, go (env @ [x]) a), (l, r, go (env @ [l, r]) b))
        | _ => mapParts (go env) e
      and inBranches env e =
        case e of
          NatRec (t, b, (k, i, s), n) => NatRec (t, go env b, (k, i, go (env @ [k, i]) s), go env n)
        | ListRec (t, b, (h, l, i, s), v) =>
            ListRec (t, go env b, (h, l, i, go (env @ [h, l, i]) s), go env v)
        | TreeRec (t, (x, a), (l, r, i, j, b), v) =>
            TreeRec (t, (x, go (env @ [x]) a), (l, r, i, j, go (env @ [l, r, i, j]) b), go env v)
        | _ => raise Internal "inBranches: not a recursor"
      and recursor env r =
        let val (target, targetTy) = targetOf r
        in
          if not (usesResult r) then unroll r target [] true noCall
          else
            let
              val t = resultOf r
              (* Free variables of the recursor itself, without those of its target. *)
              val closedOver = freeVars (unroll r Unit [] true (fn _ => Unit))
              val free = List.filter (fn (x, _) => member x closedOver) env
              val g = fresh (name ^ "Rec")
              (* [WHY] A local name only has to differ from what is bound or used inside r; `rename`
                 separates it from the globals at the end. *)
              val taken = List.map #1 env @ binderNames r
              val n = (freshName (case targetTy of TyNat => "n" | TyList _ => "xs" | _ => "t")
                         (List.map #1 free @ binderNames r), targetTy)
              val k = extraParameters t (branchesOf r)
              val extras = #1 (List.foldl (fn (a, (done, used)) =>
                  let val y = freshName "y" used in (done @ [(y, a)], y :: used) end)
                ([], #1 n :: taken) (takeArrows k t))
              fun call v = applyAll (Global (g, tys)) (List.map (Var o #1) free @ [v])
              val def = {name = g, tyvars = tyvars, params = free @ n :: extras,
                         result = dropArrows k t,
                         body = unroll r (Var (#1 n)) extras (k > 0) call}
            in (new := def :: !new; call target) end
        end

      (* Is the whole body one recursor on a parameter p, applied to exactly the parameters that
         follow p? Then the definition itself is the recursive function. *)
      fun ownRecursion () =
        let
          val (r, args) = spine body
          val k = length args
          val early = List.take (params, Int.max (0, length params - k))
          val late = List.drop (params, Int.max (0, length params - k))
        in
          if not (isRecursor r) then NONE
          else
            let val (target, _) = targetOf r
                val closedOver = freeVars (unroll r Unit [] true (fn _ => Unit))
            in case target of
                Var p =>
                  if List.exists (fn (x, _) => x = p) early
                     andalso args = List.map (Var o #1) late
                     andalso not (member p closedOver)
                     andalso not (List.exists (fn (x, _) => member x closedOver) late)
                     andalso usesResult r
                     andalso (k = 0 orelse extraParameters (resultOf r) (branchesOf r) = k)
                  then SOME (r, p, early, late) else NONE
              | _ => NONE
            end
        end

      val main =
        case ownRecursion () of
          SOME (r, p, early, late) =>
            let
              fun call v = applyAll (Global (name, tys))
                             (List.map (fn (x, _) => if x = p then v else Var x) early)
            in {name = name, tyvars = tyvars, params = params, result = result,
                body = unroll (inBranches params r) (Var p) late (late <> []) call} end
        | NONE => {name = name, tyvars = tyvars, params = params, result = result,
                   body = go params body}
    in List.rev (main :: !new) end

  fun lift (reserved : string list) (defs : Def list) : Def list =
    let val used = ref (reserved @ List.concat (List.map
          (fn (d : Def) => #name d :: List.map #1 (#params d) @ binderNames (#body d)) defs))
    in List.concat (List.map (liftDef used) defs) end

  (* CaseNat becomes a test for zero; the predecessor is written where it is used. *)
  fun lower e =
    case mapParts lower e of
      CaseNat (n, b, ((k, t), s)) =>
        if not (occursIn k s) then IfZero (n, b, s)
        else lowerWith (n, b, ((k, t), s))
    | e' => e'
  and lowerWith (n, b, ((k, t), s)) =
    case n of
      Var _ =>
        IfZero (n, b, if occurrences k s <= 2 then subst k (Pred n) s else Let ((k, t), Pred n, s))
    | _ =>
        let val x = freshName "n" (k :: freeVars b @ freeVars s)
        in Let ((x, TyNat), n, lowerWith (Var x, b, ((k, t), s))) end
  fun lowerAll (defs : Def list) : Def list =
    List.map (fn {name, tyvars, params, result, body} =>
      {name = name, tyvars = tyvars, params = params, result = result, body = lower body}) defs

  (* The definitions that the roots need, each after those it uses. *)
  fun reachable roots (defs : Def list) : Def list =
    let
      fun find g = case List.find (fn (d : Def) => #name d = g) defs of
                     SOME d => d | NONE => raise Internal ("undefined global " ^ g)
      fun visit path (g, done : Def list) =
        if List.exists (fn d => #name d = g) done then done
        else if member g path then raise Internal ("mutual recursion through " ^ g)
        else
          let val d = find g
              val uses = List.filter (fn h => h <> g) (distinct (globalsOf (#body d)))
          in List.foldl (visit (g :: path)) done uses @ [d] end
    in List.foldl (visit []) [] roots end

  (* Last pass: every binder gets a name that differs from all globals, reserved words and the
     variables in scope, so the printed program means what the intermediate program means. *)
  fun rename reserved (defs : Def list) : Def list =
    let
      val globals = reserved @ List.map #name defs
      fun under used (bs, b) =
        let fun each [] b used done = (List.rev done, go used b)
              | each (x :: xs) b used done =
                  let val y = freshName x used
                  in if y = x then each xs b (x :: used) (x :: done)
                     else let val z = freshName y (xs @ freeVars b @ used)
                          in each xs (subst x (Var z) b) (z :: used) (z :: done) end
                  end
        in each bs b used [] end
      and go used e = let val (ps, build) = parts e in build (List.map (under used) ps) end
      fun def {name, tyvars, params, result, body} =
        let
          val lam = List.foldr Lam body params
          fun peel 0 e ps = (List.rev ps, e)
            | peel n (Lam (p, b)) ps = peel (n - 1) b (p :: ps)
            | peel _ _ _ = raise Internal "rename: lost a parameter"
          val (params', body') = peel (length params) (go globals lam) []
        in {name = name, tyvars = tyvars, params = params', result = result, body = body'} end
    in List.map def defs end

end;
