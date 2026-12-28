(* program/mktd3/theories/term_to_obt.ML
   Pedestal terms in the notation of theory files (program/obt/obt_type_checker.ML). Used by mktd3_to_obt.ML, which writes
   whole files, and by the generator of the proof pages (mktd3/site/dependent_html_common.ML). Not trusted: it
   only writes text. Needs the MKTD3 pedestal files. *)

structure TermToObt =
struct
  open DependentSyntax
  structure K = DependentTypeChecker
  structure E = DependentEval

  exception NotTranslated of string

  (* ---- text ---- *)

  (* Text: words; List: ( ... ); one that is too long for a line is continued on indented lines *)
  datatype Out = Text of string | List of Out list
  fun flat (Text s) = s
    | flat (List xs) = "(" ^ String.concatWith " " (List.map flat xs) ^ ")"

  val lineWidth = 100
  fun pretty (column : int) (t : Out) : string =
    let val line = flat t
    in
      if column + size line <= lineWidth then line
      else
        case t of
            Text s => s
          | List [Text word, List [Text x, Text ":", a], Text sep, body] =>
              (* a binder: its body begins a line *)
              let val start = "(" ^ word ^ " (" ^ x ^ " : "
              in start ^ pretty (column + size start) a ^ ") " ^ sep ^ "\n" ^
                 StringCvt.padLeft #" " (column + 2) "" ^ pretty (column + 2) body ^ ")" end
          | List (x :: rest) =>
              let
                val margin = "\n" ^ StringCvt.padLeft #" " (column + 2) ""
                (* everything short stays on the line of the head *)
                fun first (room, x :: rest) =
                      let val w = flat x
                      in if size w + 1 <= room andalso size w <= 60
                         then let val (a, b) = first (room - size w - 1, rest) in (w :: a, b) end
                         else ([], x :: rest) end
                  | first (_, []) = ([], [])
                val w = pretty (column + 1) x
                val (head, rest) = if Char.contains w #"\n" then ([w], rest)
                                   else let val (a, b) = first (lineWidth - column - 1 - size w, rest) in (w :: a, b) end
              in "(" ^ String.concatWith " " head ^
                 String.concat (List.map (fn x => margin ^ pretty (column + 2) x) rest) ^ ")" end
          | List [] => "()"
    end

  (* ---- names ---- *)

  val keywords = ["Type", "Const", "Schema", "Thm", "Axm", "abbrevType", "abbrevFm", "abbrevTerm", "abbrevPrf", "End", "Formation", "Introduction", "Elimination", "Computation",
                  "Uniqueness", "type", "prop", "Class", "Forall", "Pi", "And", "Exists", "exists_intro", "exists_elim", "Sigma", "Id", "fn", "app", "pair", "fst", "snd",
                  "refl", "transport", "SetSort", "Nat", "succ", "nat_rec", "Sum", "inl", "inr", "sum_rec",
                  "List", "nil", "cons", "list_rec", "Tree", "leaf", "branch", "tree_rec", "W", "sup", "w_rec", "w_ind",
                  "Level", "max", "SmallType", "LargeType",
                  "False", "false_intro", "false_elim"]
  fun member x xs = List.exists (fn y => y = x) xs

  (* a name that the file can write and that is not in used *)
  fun nameFor (used : string list) (x : string) : string =
    let
      val letters = String.implode (List.filter (fn c => Char.isAlphaNum c orelse c = #"_" orelse c = #"'") (String.explode x))
      val base = if letters = "" orelse letters = "_" then "h"
                 else if Char.isAlpha (String.sub (letters, 0)) orelse String.sub (letters, 0) = #"_" then letters
                 else "x" ^ letters
      fun go n = let val y = base ^ Int.toString n in if member y used then go (n + 1) else y end
      (* a name like \Gamma_1 stays; if it is used already, its letters and digits get a number as every other name does *)
    in if DisplayName.is_new x andalso not (member x used) then x else if member base used then go 1 else base end

  (* ---- terms ---- *)

  (* Constants of the pedestal whose type is a proposition are axioms; the others are symbols with rules. *)
  (* abbrevs: the abbreviations of the term layer that are written as such, with their parameters and the
     types as the file writes them; expand: the term as the pedestal sees it, every abbreviation replaced
     (decision mktd3/no-repetition). Without abbreviations: [] and fn t => t. *)
  type State = { constants : K.Context, used : string list ref, needed : string list ref,
                 abbrevs : (string * (string * Term) list) list, expand : Term -> Term }

  (* write c for the part c of the context `all` that the terms use, directly or through its types and the definitions.
     [WHY] The type checker looks through its whole context at each question about a type, and `term` asks one for nearly
     every subterm: with all constants of the library, nine tenths of the export of the MKTD3 pages went there (#22). An
     entry that is missing can only make it refuse, never answer differently; then `write` gets the whole context. *)
  fun withPart (all : K.Context) (terms : Term list) (write : K.Context -> 'a) : 'a =
    let
      fun behind c =
        List.concat (List.map (E.constsOf o #2) (List.filter (fn (n, _) => n = c) all)) @
        List.concat (List.map (E.constsOf o E.definitionBody) (List.filter (fn d => E.definitionHead d = c) (E.definitionTable ())))
      fun close seen [] = List.filter (fn (n, _) => member n seen) all
        | close seen (c :: rest) = if member c seen then close seen rest else close (c :: seen) (behind c @ rest)
    in
      write (close [] (List.concat (List.map E.constsOf terms)))
      handle NotTranslated _ => write all | K.TypeError _ => write all
    end

  fun need (st : State) name = if member name (!(#needed st)) then () else #needed st := name :: !(#needed st)
  fun constantType (st : State) c =
    case List.find (fn (n, _) => n = c) (#constants st) of
        SOME (_, ty) => ty
      | NONE => raise NotTranslated ("the constant " ^ c ^ " has no type")
  fun isAxiom st c = (E.conv [] (K.sortOf (#constants st) (constantType st c)) TProp) handle K.TypeError _ => false

  (* the type in mktd3_types.obt of which the constant c is a rule *)
  fun ruleOf "false_intro" = SOME "False"
    | ruleOf "false_elim" = SOME "False"
    | ruleOf _ = NONE

  (* The premises of the rule of a symbol, the Pis written in its type, and the type of the result. The
     premises are named %1, %2, ... as the parameters of the pedestal's definitions are. *)
  fun signatureOf (st : State) c : (string * Term) list * Term =
    let
      fun go (i, Pi (x, a, b)) =
            let val p = "%" ^ Int.toString i
                val (ps, result) = go (i + 1, E.subst x (Var p) b)
            in ((p, a) :: ps, result) end
        | go (_, t) = ([], t)
    in if isAxiom st c andalso not (isSome (ruleOf c)) then ([], constantType st c) else go (1, constantType st c) end
  fun parameters st c = #1 (signatureOf st c)

  fun applied (f, xs) = List.foldl (fn (x, g) => App (g, x)) f xs
  fun unapplied t = let fun go (App (f, x)) xs = go f (x :: xs) | go f xs = (f, xs) in go t [] end
  fun atTerm (Lam (x, _, b)) u = E.subst x u b
    | atTerm f u = App (f, u)

  (* The pedestal does not see through a defined proposition where a proof is applied, so the bridge puts
     ((fn (v : T) => v) t) there, and (fst (pair f g)) for the first half of an equivalence. obt_type_checker.ML
     sees through definitions, so these are left out. identity f: the T, if f is fn (v : T) => v. *)
  fun strip t =
    case t of
        App (f, u) => if isSome (identity f) then strip u else t
      | Let (x, _, e, u) => if u = Var x then strip e else t
      | _ => t
  and identity f =
    case f of
        Lam (x, ty, b) => if strip b = Var x then SOME ty else NONE
      | Fst (Pair (a, _)) => identity a
      | Snd (Pair (_, b)) => identity b
      | _ => NONE

  (* ctx: the local variables, then the theorems of the file, then the constants. Local variables already
     have names the file can write. expected: the type, where it is known; a pair needs it. *)
  fun term (st : State) (ctx : K.Context) (t : Term) (expected : Term option) : Out =
    let
      fun name x = nameFor (!(#used st) @ List.map #1 ctx) x
      fun plain u = term st ctx u NONE
      (* the pedestal has one Pi and one Sigma; a theory file has Forall and And for propositions *)
      val X = #expand st
      fun isPropositionIn ctx ty = E.conv [] (K.sortOf ctx (X ty)) TProp
      val isProposition = isPropositionIn ctx
      fun pairType ty = if isProposition ty then "And" else "Sigma"
      fun at u a = term st ctx u (SOME a)
      fun form s xs = (need st s; List (Text s :: xs))
      (* (word (x : a) sep body) *)
      fun binder s x a sep b bodyType =
        let val y = if member x (E.freeVars b) then name x else "_"
        in form s [List [Text y, Text ":", plain a], Text sep,
                   term st ((y, X a) :: ctx) (E.subst x (Var y) b) (Option.map (fn f => f (Var y)) bodyType)] end
      (* (y. f y) *)
      fun family x a f = let val y = if member "%" (E.freeVars (f (Var "%"))) then name x else "_" in List [Text (y ^ "."), term st ((y, X a) :: ctx) (f (Var y)) NONE] end
      (* (y1. y2. ... f [y1, y2, ...]); binders: for each a name and its type, from the variables before it *)
      fun under binders f result =
        let
          fun go (inner, vs, []) = term st inner (f (List.rev vs)) (SOME (result (List.rev vs)))
            | go (inner, vs, (x, a) :: rest) =
                let val y = nameFor (!(#used st) @ List.map #1 inner) x
                in case go ((y, X (a (List.rev vs))) :: inner, Var y :: vs, rest) of
                       List (Text z :: body) => if String.isSuffix "." z then List (Text (y ^ ".") :: Text z :: body)
                                                else List [Text (y ^ "."), List (Text z :: body)]
                     | body => List [Text (y ^ "."), body] end
        in go (ctx, [], binders) end
      fun applied' s vs = List.foldl (fn (v, g) => atTerm g v) s vs
      (* an eliminator: its word, the type of its argument, the family, the cases (binders, pedestal term, type) and the argument *)
      fun eliminator word carrier p cases target =
        List (Text word :: family "w" carrier (atTerm p) ::
              List.map (fn (binders, s, result) =>
                if null binders then at s (result []) else under binders (applied' s) result) cases @ [at target carrier])
      fun always a (_ : Term list) = a
      fun intoPropositions p = case E.eval [] (K.infer ctx (X p)) of Pi (_, _, TProp) => true | _ => false
      fun piType f =
        case E.eval [] (K.infer ctx (X f)) of
            Pi p => p
          | u => (case Option.map (E.eval []) (E.lookupDefinition u) of
                      SOME (Pi p) => p | _ => raise NotTranslated ("not a function: " ^ termToString f))
      (* u, or the proposition it is defined as, is (Exists (x : a) * b); the pedestal has no name for it and writes
         for all C : Prop, (for all x : a, b -> C) -> C *)
      fun existsParts u =
        case u of
            Pi (c, TProp, Pi (k, Pi (x, a, Pi (h, b, Var r)), Var r')) =>
              if r = c andalso r' = c andalso k <> c andalso x <> c andalso h <> c
                 andalso not (member c (E.freeVars a) orelse member c (E.freeVars b)) andalso isPropositionIn ((x, a) :: ctx) b
              then SOME (x, a, b) else NONE
          | _ => NONE
      (* fn C k => k w p: w and the proof p about it *)
      fun existsIntro u =
        case u of
            Lam (c, TProp, Lam (k, Pi (x, a, Pi (h, b, Var r)), App (App (Var k', w), p))) =>
              if k' = k andalso not (List.exists (fn v => member c (E.freeVars v) orelse member k (E.freeVars v)) [w, p])
              then Option.map (fn parts => (parts, w, p)) (existsParts (Pi (c, TProp, Pi ("_", Pi (x, a, Pi (h, b, Var r)), Var c))))
              else NONE
          | _ => NONE
      (* e goal (fn x h => p): e, a proof of an Exists; goal, a proposition; p, its proof from x and h *)
      fun existsElim u =
        case u of
            App (App (e, goal), Lam (x, _, Lam (h, _, p))) =>
              let
                fun parts (0, _) = NONE
                  | parts (n, v) = (case existsParts v of SOME q => SOME q
                                      | NONE => Option.mapPartial (fn d => parts (n - 1, E.eval [] d)) (E.lookupDefinition v))
              in Option.map (fn q => (q, e, goal, x, h, p)) (parts (20, E.eval [] (K.infer ctx (X e)))) end
          | _ => NONE
      fun eliminated ((y, a, b), e, goal, x, h, p) =
        let
          (* the binders are the pedestal's; only their types are written with the parts of the Exists *)
          val case' = Lam (x, a, Lam (h, E.subst y (Var x) b, p))
        in
          need st "Exists";
          List [Text "exists_elim",
                under [(x, always a), (h, fn vs => E.subst y (hd vs) b)] (applied' case') (fn _ => goal), plain e]
        end
      fun abbreviation c = Option.map #2 (List.find (fn (n, _) => n = c) (#abbrevs st))
      fun substAll (names, vs) u = ListPair.foldl (fn (y, v, w) => E.subst y v w) u (names, vs)
      (* [WHY] Every parameter of an abbreviation is a premise without parameters in .obt, also one of
         a function type; so its argument is a term like any other, and the parameter may be passed on. *)
      fun argument a u = at u a
      (* (c x1 ... xk) for the abbreviation c with the parameters ps, then the further arguments *)
      fun abbreviationUse c ps xs =
        let
          val k = length ps
          val _ = if length xs < k then raise NotTranslated ("the abbreviation " ^ c ^ " without all its arguments") else ()
          val (own, rest) = (List.take (xs, k), List.drop (xs, k))
          fun go ([], [], _) = []
            | go ((x, a) :: more, u :: us, env) = argument (substAll (List.map #1 env, List.map #2 env) a) u :: go (more, us, env @ [(x, u)])
            | go _ = raise NotTranslated c
          val head = if k = 0 then Text c else List (Text c :: go (ps, own, []))
        in if null rest then head else application (applied (Const c, own)) rest head end
      and application f xs =
        let
          fun go (_, []) = []
            | go (g, x :: rest) = let val (_, a, _) = piType g in at x a :: go (App (g, x), rest) end
          val arguments = go (f, xs)
        in fn out => List (out :: arguments) end
    in
      case t of
          Var x => Text x
        | TProp => (need st "prop"; Text "prop")
        | TClass => (need st "Class"; Text "Class")
        | TSet => (need st "SetSort"; Text "SetSort")
        | TNat => (need st "Nat"; Text "Nat")
        | NatLit n => (need st "Nat"; Text (IntInf.toString n))
        | Succ n => (need st "Nat"; List [Text "succ", at n TNat])
        | NatRec (p, z, s, n) =>
            (need st "Nat";
             eliminator "nat_rec" TNat p
               [([], z, fn _ => App (p, NatLit 0)),
                ([("k", always TNat), ("h", fn vs => App (p, hd vs))], s, fn vs => App (p, Succ (hd vs)))] n)
        | TSum (a, b) => form "Sum" [plain a, plain b]
        | InL (a, b, u) => (need st "Sum"; List [Text "inl", plain a, plain b, at u a])
        | InR (a, b, u) => (need st "Sum"; List [Text "inr", plain a, plain b, at u b])
        | SumRec (a, b, p, l, r, u) =>
            (need st "Sum";
             eliminator "sum_rec" (TSum (a, b)) p
               [([("a", always a)], l, fn vs => App (p, InL (a, b, hd vs))),
                ([("b", always b)], r, fn vs => App (p, InR (a, b, hd vs)))] u)
        | TList a => form "List" [plain a]
        | Nil a => (need st "List"; List [Text "nil", plain a])
        | Cons (a, u, l) => (need st "List"; List [Text "cons", plain a, at u a, at l (TList a)])
        | ListRec (a, p, z, s, l) =>
            (need st "List";
             eliminator "list_rec" (TList a) p
               [([], z, fn _ => App (p, Nil a)),
                ([("a", always a), ("t", always (TList a)), ("h", fn vs => App (p, List.nth (vs, 1)))], s,
                 fn vs => App (p, Cons (a, hd vs, List.nth (vs, 1))))] l)
        | TTree a => form "Tree" [plain a]
        | Leaf (a, u) => (need st "Tree"; List [Text "leaf", plain a, at u a])
        | Branch (a, l, r) => (need st "Tree"; List [Text "branch", plain a, at l (TTree a), at r (TTree a)])
        | TreeRec (a, p, z, s, u) =>
            (need st "Tree";
             eliminator "tree_rec" (TTree a) p
               [([("a", always a)], z, fn vs => App (p, Leaf (a, hd vs))),
                ([("l", always (TTree a)), ("r", always (TTree a)), ("h", fn vs => App (p, hd vs)),
                  ("k", fn vs => App (p, List.nth (vs, 1)))], s,
                 fn vs => App (p, Branch (a, hd vs, List.nth (vs, 1))))] u)
        | TW (a, b) => (need st "W"; let val x = E.fresh "x" (E.freeVars b) in binder "W" x a "|" (atTerm b (Var x)) NONE end)
        | Sup (a, b, u, s) =>
            (need st "W";
             List [Text "sup", family "x" a (atTerm b), at u a, at s (Pi ("_", App (b, u), TW (a, b)))])
        | WRec (a, b, p, e, u) =>
            let
              val tree = TW (a, b)
              val y = E.fresh "y" (E.freeVars p)
              fun subtrees v = Pi ("_", App (b, v), tree)
            in
              need st "W";
              eliminator (if intoPropositions p then "w_ind" else "w_rec") tree p
                [([("a", always a), ("s", fn vs => subtrees (hd vs)),
                   ("h", fn vs => let val y = E.fresh y (E.freeVars (List.nth (vs, 1)))
                                  in Pi (y, App (b, hd vs), App (p, App (List.nth (vs, 1), Var y))) end)], e,
                  fn vs => App (p, Sup (a, b, hd vs, List.nth (vs, 1))))] u
            end
        | Universe i => universe st "LargeType" i
        | SmallUniverse i => universe st "SmallType" i
        | Pi (x, a, b) =>
            (case existsParts t of
                 SOME (y, a', b') => binder "Exists" y a' "*" b' NONE
               | NONE => binder (if isProposition t then "Forall" else "Pi") x a "->" b NONE)
        | Sigma (x, a, b) => binder (pairType t) x a "*" b NONE
        | Lam (x, a, b) =>
            (case existsIntro t of
                 SOME ((y, c, d), w, p) =>
                   (need st "Exists";
                    List [Text "exists_intro", family y c (fn v => E.subst y v d), at w c, at p (E.subst y w d)])
               | NONE =>
                   binder "fn" x a "=>" b
                     (case Option.map (E.eval []) expected of SOME (Pi (y, _, c)) => SOME (fn v => E.subst y v c) | _ => NONE))
        | Id (a, u, v) => form "Id" [plain a, at u a, at v a]
        | Refl u =>
            (need st "Id";
             List [Text "refl", term st ctx u (case Option.map (E.eval []) expected of SOME (Id (a, _, _)) => SOME a | _ => NONE)])
        | Transport (a, p, x, y, e, px) =>
            (need st "Id";
             List [Text "transport", plain a, family "z" a (atTerm p), at x a, at y a, at e (Id (a, x, y)), at px (App (p, x))])
        | Pair (a, b) =>
            let
              val (x, tyA, tyB) =
                case Option.map (E.eval []) expected of
                    SOME (Sigma s) => s
                  | _ => (case K.infer ctx (X t) of Sigma s => s | _ => raise NotTranslated "a pair without a pair type")
            in (need st (pairType (Sigma (x, tyA, tyB)));
                List [Text "pair", family x tyA (fn v => E.subst x v tyB), at a tyA, at b (E.subst x a tyB)]) end
        | Fst p => (need st (pairType (K.infer ctx (X p))); List [Text "fst", plain p])
        | Snd p => (need st (pairType (K.infer ctx (X p))); List [Text "snd", plain p])
        | Let (x, ty, a, b) =>
            (* as the pedestal: the value keeps its stated type *)
            let val v = App (Lam ("v", ty, Var "v"), a)
            in if b = Var x then at a ty else term st ctx (E.subst x v b) expected end
        | Const c => (case abbreviation c of SOME ps => abbreviationUse c ps [] | NONE => symbol st ctx t [])
        | App (f0, u0) =>
            (case (case unapplied t of (Const c, xs) => Option.map (fn ps => (c, ps, xs)) (abbreviation c) | _ => NONE) of
                 SOME (c, ps, xs) => abbreviationUse c ps xs
               | NONE =>
            if isSome (identity f0) then term st ctx u0 (identity f0) else
            case existsElim t of SOME e => eliminated e | NONE =>
            if isSome (existsElim f0) then application f0 [u0] (plain f0) else
            (case unapplied t of
                 (Const c, xs) =>
                   let
                     val n = length (parameters st c)
                     val k = Int.min (n, length xs)
                     val (own, rest) = (List.take (xs, k), List.drop (xs, k))
                     val head = symbol st ctx (Const c) own
                   in if null rest then head else application (applied (Const c, own)) rest head end
               | (f, xs) => application f xs (plain f)))
    end

  (* [WHY] The rules of one universe use those of the others, so a file gets all of them. *)
  and universe (st : State) word i = (List.app (need st) ["Level", "SmallType", "LargeType"]; List [Text word, Text (IntInf.toString i)])

  (* c with the arguments of its rule; a missing argument becomes a function *)
  and symbol st ctx (f as Const c) xs =
        let
          val ps = parameters st c
          val _ = need st (getOpt (ruleOf c, c))
          fun arguments (ty, x :: rest) =
                (case ty of Pi (y, a, b) => term st ctx x (SOME a) :: arguments (E.subst y x b, rest)
                          | _ => raise NotTranslated c)
            | arguments (_, []) = []
        in
          if length xs = length ps then
            (if null xs then Text c else List (Text c :: arguments (constantType st c, xs)))
          else
            let
              fun missing (ty, x :: rest, g) = (case ty of Pi (y, _, b) => missing (E.subst y x b, rest, App (g, x)) | _ => raise NotTranslated c)
                | missing (Pi (y, a, b), [], g) =
                    let val z = nameFor (!(#used st) @ List.map #1 ctx @ E.freeVars g @ E.freeVars b) y
                        val b' = E.subst y (Var z) b
                    in Lam (z, a, case b' of Pi _ => if length (#2 (unapplied g)) + 1 < length ps then missing (b', [], App (g, Var z))
                                                     else App (g, Var z)
                                           | _ => App (g, Var z)) end
                | missing (_, [], g) = g
            in term st ctx (missing (constantType st c, xs, f)) NONE end
        end
    | symbol _ _ t _ = raise NotTranslated (termToString t)
end;
