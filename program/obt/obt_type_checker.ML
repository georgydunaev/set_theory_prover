(**
  set_theory_prover/program/obt/obt_type_checker.ML
  Reads and checks theory files (.obt). It knows no type: a file declares its types and their rules,
  and the type checker applies these rules to the theorems of the file.

  [WHY] The .obt format is independent of the MKTD3 pedestal, general and simple. So this file
  loads nothing. The rules of a file are assumptions: the type checker sees that they are well formed, not
  that they are consistent. A theorem is proved from the rules above it.
  [WHY] Simplicity before speed: nothing is remembered between comparisons. Only the rules of a symbol are found through an index.
  Language and method: obt_type_checker.ML.dev.md.
**)

structure ObtTypeChecker =
struct
  exception ObtError of string

  (* ---- names of variables ---- *)

  (* [WHY] The names of program/shared/libs/display_name.ML, repeated because this file loads nothing;
     tests/test_obt_type_checker_obt.py compares the two. The second list: letters that alone are signs of the notation. *)
  val greekLetters =
    ["alpha", "beta", "gamma", "delta", "zeta", "eta", "theta", "kappa", "mu", "nu", "xi", "pi", "rho", "sigma", "tau",
     "upsilon", "phi", "chi", "psi", "Gamma", "Delta", "Theta", "Lambda", "Xi", "Upsilon", "Phi", "Psi", "Omega"]
  val greekSigns = ["epsilon", "iota", "lambda", "omega", "Pi", "Sigma"]

  (* a name that is shown as a letter with a subscript: \Gamma, \Gamma_1, \Gamma_{12}, A_{ij} *)
  fun displayName (name : string) : bool = Char.contains name #"\\" orelse Char.contains name #"{"

  fun wellFormedDisplayName (name : string) : bool =
    let
      fun inBraces short cs =
        case List.rev cs of
            #"}" :: s => not (null s) andalso List.all Char.isAlphaNum s andalso not (short andalso length s = 1)
          | _ => false
      fun subscript short (#"_" :: #"{" :: cs) = inBraces short cs
        | subscript short [#"_", c] = short andalso Char.isAlphaNum c
        | subscript _ _ = false
      fun letter cs alone names =
        List.exists (fn w => String.isPrefix w (String.implode cs) andalso
          (case List.drop (cs, size w) of [] => alone | rest => subscript true rest)) names
    in
      case String.explode name of
          #"\\" :: cs => letter cs true greekLetters orelse letter cs false greekSigns
        | c :: cs => Char.isAlpha c andalso subscript false cs
        | [] => false
    end
  val displayNameForm =
    " is no name: write \\Gamma, \\Gamma_1, \\Gamma_{12} or A_{ij}; epsilon, iota, lambda, omega, Pi and Sigma need a subscript"

  (* ---- terms ---- *)

  (* Sym (s, args): the symbol s with its arguments; an argument binds the names in front of it.
     Meta: a premise variable of a rule that is being applied, with the terms put for its arguments.
     Par: a premise variable of the rule that is being declared; it stands for itself. *)
  datatype Tm =
      Var of string
    | Sym of string * (string list * Tm) list
    | Meta of string * Tm list
    | Par of string * Tm list

  (* name (x1 : A1) ... : ty *)
  type Premise = { name : string, params : (string * Tm) list, ty : Tm }
  (* premises |- subject : ty, or premises |- subject = other : ty *)
  type Rule = { premises : Premise list, subject : Tm, other : Tm option, ty : Tm }

  datatype Block =
      TypeBlock of string * (string * Rule list) list      (* name, sections *)
    | ConstBlock of (string * Rule) list * Rule list        (* names with typing rules, computation rules *)
    | AxiomBlock of string * Premise list * Tm              (* name, parameters, statement *)
    | TheoremBlock of string * Tm * Tm                      (* name, statement, proof *)
    | SchemaBlock of string * Premise list * Tm * Tm        (* name, parameters, statement, proof *)
    | AbbrevBlock of string * string * Premise list * Tm option * Tm   (* abbrevType ..., name, parameters, type, body *)

  (* [WHY] Every binder that is opened gets a new name with %, which no file can write; so a
     substitution never captures a variable. *)
  val counter = ref 0
  fun fresh (x : string) : string =
    (counter := !counter + 1;
     hd (String.fields (fn c => c = #"%") x) ^ "%" ^ Int.toString (!counter))

  (* [WHY] Most premises have no parameters, so nothing is put in: the term itself, not a copy. *)
  fun subst ([] : (string * Tm) list) (t : Tm) : Tm = t
    | subst s t =
    case t of
        Var x => (case List.find (fn (y, _) => y = x) s of SOME (_, u) => u | NONE => t)
      | Sym (f, args) => Sym (f, List.map (substArg s) args)
      | Meta (m, args) => Meta (m, List.map (subst s) args)
      | Par (m, args) => Par (m, List.map (subst s) args)

  and substArg s ([], t) = ([], subst s t)
    | substArg s (xs, t) =
        let val ys = List.map fresh xs
        in (ys, subst (ListPair.zip (xs, List.map Var ys) @ s) t) end

  fun occurs (x : string) (t : Tm) : bool =
    case t of
        Var y => x = y
      | Sym (_, args) => List.exists (fn (ys, u) => not (List.exists (fn y => y = x) ys) andalso occurs x u) args
      | Meta (_, args) => List.exists (occurs x) args
      | Par (_, args) => List.exists (occurs x) args

  (* Equal up to the names of bound variables. *)
  fun same (t : Tm) (u : Tm) : bool =
    case (t, u) of
        (Var x, Var y) => x = y
      | (Sym (f, a), Sym (g, b)) => f = g andalso ListPair.allEq sameArg (a, b)
      | (Meta (m, a), Meta (n, b)) => m = n andalso ListPair.allEq (fn (x, y) => same x y) (a, b)
      | (Par (m, a), Par (n, b)) => m = n andalso ListPair.allEq (fn (x, y) => same x y) (a, b)
      | _ => false
  and sameArg ((xs, t), (ys, u)) =
    length xs = length ys andalso
    (let val zs = List.map (Var o fresh) xs
     in same (subst (ListPair.zip (xs, zs)) t) (subst (ListPair.zip (ys, zs)) u) end)

  (* [WHY] An element of (W (x : A) | (B x)) is no pair, so it is not written with the * of Sigma: each x
     is a constructor, and (B x) says how many subtrees it has. M is the coinductive form of W. *)
  fun takesBar w = w = "W" orelse w = "M"

  fun show (t : Tm) : string =
    let
      fun name x = hd (String.fields (fn c => c = #"%") x)
      fun numeral (Sym ("0", [])) : IntInf.int option = SOME 0
        | numeral (Sym ("succ", [([], n)])) = Option.map (fn k => k + 1) (numeral n)
        | numeral _ = NONE
      fun applied m args = if null args then m else "(" ^ String.concatWith " " (m :: List.map show args) ^ ")"
      fun binder s x a sep b = "(" ^ s ^ " (" ^ name x ^ " : " ^ show a ^ ") " ^ sep ^ " " ^ show b ^ ")"
    in
      case numeral t of
          SOME n => IntInf.toString n
        | NONE =>
            (case t of
                 Var x => name x
               | Meta (m, args) => applied m args
               | Par (m, args) => applied m args
               | Sym ("Sigma", [([], a), ([x], b)]) => binder "Sigma" x a "*" b
               | Sym ("fn", [([], a), ([x], b)]) => binder "fn" x a "=>" b
               | Sym ("app", [([], f), ([], a)]) => "(" ^ show f ^ " " ^ show a ^ ")"
               | Sym (s, [([], a), ([x], b)]) => binder s x a (if takesBar s then "|" else "->") b
               | Sym (s, []) => s
               | Sym (s, args) =>
                   "(" ^ String.concatWith " "
                           (s :: List.map (fn (xs, u) => String.concat (List.map (fn x => name x ^ ". ") xs) ^ show u) args) ^ ")")
    end

  (* ---- rules at work ---- *)

  (* The judgement `A is a type` is written A : type. It is not a term: no rule gives a type to it. *)
  val isType = Sym ("type", [])

  (* typings and equations: the rules so far, oldest first. sorts: ps |- S : type for every rule
     ps (P : S) |- P : type, so that every element of S is a type. inclusions: ps |- S = T for every rule
     ps (P : S) |- P : T, so that every element of S is an element of T. theorems: name and statement. *)
  (* [WHY] Rules by the symbol that they are about, in a red-black tree (Red (left, symbol, its rules, right)). Every term asks for the
     rules of its symbol, and a search through the whole list took most of the time of a file that uses many others. The rules of one
     symbol keep their order, the oldest first, so the same rules are tried in the same order as in the list. *)
  datatype Index = NoRules | Red of Index * string * Rule list * Index | Black of Index * string * Rule list * Index

  fun rulesOf (index : Index) (f : string) : Rule list =
    let
      fun at (l, g, rs, r) = case String.compare (f, g) of LESS => rulesOf l f | GREATER => rulesOf r f | EQUAL => rs
    in case index of NoRules => [] | Red node => at node | Black node => at node end

  fun balance (Red (Red (a, f, p, b), g, q, c), h, r, d) = Red (Black (a, f, p, b), g, q, Black (c, h, r, d))
    | balance (Red (a, f, p, Red (b, g, q, c)), h, r, d) = Red (Black (a, f, p, b), g, q, Black (c, h, r, d))
    | balance (a, f, p, Red (Red (b, g, q, c), h, r, d)) = Red (Black (a, f, p, b), g, q, Black (c, h, r, d))
    | balance (a, f, p, Red (b, g, q, Red (c, h, r, d))) = Red (Black (a, f, p, b), g, q, Black (c, h, r, d))
    | balance node = Black node

  (* a rule about no symbol stays outside *)
  fun indexed (index : Index) (rule as { subject = Sym (f, _), ... } : Rule) : Index =
        let
          fun into NoRules = Red (NoRules, f, [rule], NoRules)
            | into (Red (l, g, rs, r)) =
                (case String.compare (f, g) of
                     LESS => Red (into l, g, rs, r) | GREATER => Red (l, g, rs, into r) | EQUAL => Red (l, g, rs @ [rule], r))
            | into (Black (l, g, rs, r)) =
                (case String.compare (f, g) of
                     LESS => balance (into l, g, rs, r) | GREATER => balance (l, g, rs, into r) | EQUAL => Black (l, g, rs @ [rule], r))
        in case into index of Red node => Black node | tree => tree end
    | indexed index _ = index

  (* typingsOf, equationsOf: the same rules by symbol *)
  type Theory = { typings : Rule list, equations : Rule list, sorts : Rule list, inclusions : Rule list, theorems : (string * Tm) list,
                  typingsOf : Index, equationsOf : Index }

  (* What stands for each Meta: the names of its arguments and the term. *)
  type Solution = (string * (string list * Tm)) list
  exception Unsolved of string

  fun instantiate (sol : Solution) (t : Tm) : Tm =
    case t of
        Var _ => t
      | Sym (f, args) =>
          Sym (f, List.map (fn (xs, u) =>
            let val ys = List.map fresh xs
            in (ys, instantiate sol (subst (ListPair.zip (xs, List.map Var ys)) u)) end) args)
      | Par (m, args) => Par (m, List.map (instantiate sol) args)
      | Meta (m, args) =>
          (case List.find (fn (n, _) => n = m) sol of
               NONE => raise Unsolved m
             | SOME (_, (xs, u)) => subst (ListPair.zip (xs, List.map (instantiate sol) args)) u)

  (* vars: x : A. pars: the premises of the rule that is being declared. *)
  type Context = { vars : (string * Tm) list, pars : Premise list }
  fun extend ({ vars, pars } : Context) x a : Context = { vars = (x, a) :: vars, pars = pars }

  (* [WHY] Equations may go on for ever, or grow. The limit is per rule and per theorem. *)
  val limit = 100000
  val steps = ref 0
  fun step () =
    if !steps >= limit then raise ObtError ("gave up after " ^ Int.toString limit ^ " steps")
    else steps := !steps + 1

  (* [WHY] The rules of a symbol are tried one after another, and each infers the types of the arguments:
     without a memory, two rules double the steps at every level of nested arguments. An entry is what
     `infer` answered for this context and this term. The answer depends on the theory too, so the memory
     is emptied whenever the theory changes. Only the last answers are kept: every one is looked through. *)
  datatype Inferred = HasType of Context * Tm * Tm | NoType of Context * Tm * string
  val kept = 100
  val memory = ref ([] : Inferred list)
  fun remember entry =
    memory := (if length (!memory) < kept then entry :: !memory else List.take (entry :: !memory, kept))

  fun sameTyped (xs, ys) = ListPair.allEq (fn ((x, a), (y, b)) => x = y andalso same a b) (xs, ys)
  fun samePremise (p : Premise, q : Premise) =
    #name p = #name q andalso sameTyped (#params p, #params q) andalso same (#ty p) (#ty q)
  fun sameContext (c : Context, d : Context) =
    sameTyped (#vars c, #vars d) andalso ListPair.allEq samePremise (#pars c, #pars d)
  fun recall ctx t =
    let fun fits (c, u) = same u t andalso sameContext (c, ctx)
    in List.find (fn HasType (c, u, _) => fits (c, u) | NoType (c, u, _) => fits (c, u)) (!memory) end

  (* (x. y. (m x y)): what is put for m binds exactly the names of the argument *)
  fun direct (xs, Meta (_, us)) = ListPair.allEq (fn (x, Var y) => x = y | _ => false) (xs, us)
    | direct (xs, _) = null xs

  (* Find terms for the Metas of p that make it equal to t. NONE: not found. Equations left over are
     added to `later`: a Meta that is already solved, or whose arguments are not just variables.
     [WHY] t is computed only where its form differs from p. A complete computation may not end: for
     the class R of the sets that are not in themselves, the formula R in R contains itself. *)
  fun match (theory : Theory) (ctx : Context) (p : Tm, t : Tm)
            (bound : string list, state : Solution * (Context * Tm * Tm) list) =
    case matchForm theory ctx (p, t) (bound, state) of
        SOME st => SOME st
      | NONE =>
          (case (p, t) of
               (Sym _, Sym _) =>
                 (case reduce theory ctx t of SOME t' => match theory ctx (p, t') (bound, state) | NONE => NONE)
             | _ => NONE)

  (* the same, without computation at the root of t *)
  and matchForm theory ctx (p, t) (bound, state as (sol : Solution, later)) =
    case p of
        Meta (m, args) =>
          let
            val names = List.mapPartial (fn Var x => if List.exists (fn y => y = x) bound then SOME x else NONE | _ => NONE) args
            fun distinct [] = true
              | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
            val solvable = length names = length args andalso distinct names
                           andalso not (List.exists (fn (n, _) => n = m) sol)
          in
            if not solvable then SOME (sol, (ctx, p, t) :: later)
            else if List.exists (fn x => occurs x t andalso not (List.exists (fn y => y = x) names)) bound then NONE
            else SOME ((m, (names, t)) :: sol, later)
          end
      | Sym (f, args) =>
          (case t of
               Sym (g, args') =>
                 if f <> g orelse length args <> length args' then NONE
                 else
                   let
                     fun one ((under, ((xs, u), (ys, v))), SOME st) =
                           if length xs <> length ys then NONE
                           else
                             let val zs = List.map fresh ys      (* the names of the term, for the messages *)
                                 val vs = List.map Var zs
                             in match theory (under zs)
                                  (subst (ListPair.zip (xs, vs)) u, subst (ListPair.zip (ys, vs)) v) (zs @ bound, st) end
                       | one (_, NONE) = NONE
                     (* [WHY] A Meta that is solved already leaves an equation for later, and that needs the
                        types of the bound names: without them no computation rule applies to a name. *)
                     fun settled (_ :: _, Meta (m, _)) = List.exists (fn (n, _) => n = m) sol
                       | settled _ = false
                     val contexts = if List.all direct args andalso not (List.exists settled args)
                                    then List.map (fn _ => fn _ => ctx) args'
                                    else binders theory ctx t
                   in List.foldl one (SOME state) (ListPair.zip (contexts, ListPair.zip (args, args'))) end
             | _ => NONE)
      | _ => if same p t then SOME state else NONE

  (* One equation at the root of t, left to right.
     [WHY] An equation applies only where its premises hold. By its form alone, an equation
     (n : Nat) |- (f n) = 0 : Nat would also rewrite (f t) for a t of another type. *)
  and reduce (theory : Theory) (ctx : Context) (t : Tm) : Tm option =
    case t of
        Sym (f, _) =>
          let
            fun try [] = NONE
              | try ({ premises, subject, other = SOME u, ty } :: rest) =
                  (step ();
                   SOME (instantiate (solve theory ctx { premises = premises, subject = subject, other = NONE, ty = ty } t NONE) u)
                   handle ObtError m => if !steps >= limit then raise ObtError m else try rest)
              | try (_ :: rest) = try rest
          in try (rulesOf (#equationsOf theory) f) end
      | _ => NONE

  (* t and u have a common form: the same term, the same symbol with equal arguments, or this after
     some steps of computation at the root of t and of u, the fewest first. *)
  and equal (theory : Theory) (ctx : Context) (t : Tm) (u : Tm) : bool =
    let
      fun similar (a, b) =
        same a b orelse
        (case (a, b) of
             (Sym (f, xs), Sym (g, ys)) =>
               f = g andalso length xs = length ys andalso
               ListPair.all (fn (under, ((x, v), (y, w))) =>
                   length x = length y andalso
                   let val zs = List.map fresh x
                       val vs = List.map Var zs
                   in equal theory (under zs) (subst (ListPair.zip (x, vs)) v) (subst (ListPair.zip (y, vs)) w) end)
                 (binders theory ctx a, ListPair.zip (xs, ys))
           | (Par (m, xs), Par (n, ys)) =>
               m = n andalso ListPair.allEq (fn (v, w) => equal theory ctx v w) (xs, ys)
           | _ => false)
      (* ts, us: the forms of t and of u so far, newest first *)
      fun search (ts, us) =
        let
          val next = reduce theory ctx (hd ts)
          val next' = reduce theory ctx (hd us)
          val ts' = case next of SOME a => a :: ts | NONE => ts
          val us' = case next' of SOME b => b :: us | NONE => us
          val new =
            (case next of SOME a => List.map (fn b => (a, b)) (List.rev us') | NONE => []) @
            (case next' of SOME b => List.map (fn a => (a, b)) (List.rev ts) | NONE => [])
        in not (null new) andalso (List.exists similar new orelse search (ts', us')) end
    in step (); similar (t, u) orelse search ([t], [u]) end

  (* For each argument of t: the context inside it, given names for what it binds. The types of these
     names are in the typing rule of t. Without a type, no equation applies to the name. *)
  and binders theory ctx t : (string list -> Context) list =
    case t of
        Sym (f, args) =>
          let
            val plain = List.map (fn _ => fn _ => ctx) args
            fun inside sol (premises : Premise list) (_, Meta (m, _)) ys =
                  (case List.find (fn p => #name p = m) premises of
                       SOME { params, ... } =>
                         let val renamed = ListPair.zip (List.map #1 params, List.map Var ys)
                         in ListPair.foldl (fn ((_, a), y, c) => extend c y (instantiate sol (subst renamed a))) ctx (params, ys) end
                     | NONE => ctx)
              | inside _ _ _ _ = ctx
            fun try [] = plain
              | try ((r as { premises, subject = Sym (_, ps), ... } : Rule) :: rest) =
                  if not (List.all direct ps) then try rest
                  else
                    ((let val sol = solve theory ctx r t NONE
                      in List.map (inside sol premises) ps end)
                     handle ObtError m => if !steps >= limit then raise ObtError m else try rest)
              | try (_ :: rest) = try rest
          in if List.exists (fn (xs, _) => not (null xs)) args then try (rulesOf (#typingsOf theory) f) else plain end
      | _ => []

  (* Is every element of a a type? a, or a form of it, is an S of a rule ps (P : S) |- P : type. *)
  and isSort (theory : Theory) (ctx : Context) (a : Tm) : bool =
    let
      fun instance b (s : Rule) =
        (ignore (solve theory ctx s b NONE); true)
        handle ObtError m => if !steps >= limit then raise ObtError m else false
      fun go b = List.exists (instance b) (#sorts theory)
                 orelse (case reduce theory ctx b of SOME b' => go b' | NONE => false)
    in
      List.exists (fn { premises, subject, ... } : Rule => null premises andalso equal theory ctx a subject) (#sorts theory)
      orelse (List.exists (fn { premises, ... } : Rule => not (null premises)) (#sorts theory) andalso go a)
    end

  (* the T of the rules ps (P : S) |- P : T for which a, or a form of it, is an S *)
  and wider (theory : Theory) (ctx : Context) (a : Tm) : Tm list =
    let
      fun one ({ premises, subject, other = SOME u, ty } : Rule) =
            (SOME (instantiate (solve theory ctx { premises = premises, subject = subject, other = NONE, ty = ty } a NONE) u)
             handle ObtError m => if !steps >= limit then raise ObtError m else NONE)
        | one _ = NONE
    in
      step ();
      case List.mapPartial one (#inclusions theory) of
          [] => (case reduce theory ctx a of SOME a' => wider theory ctx a' | NONE => [])
        | found => found
    end

  (* is a a type that an inclusion can give? *)
  and isWide (theory : Theory) (a : Tm) : bool =
    case a of
        Sym (f, _) => List.exists (fn { other = SOME (Sym (g, _)), ... } : Rule => f = g | _ => false) (#inclusions theory)
      | _ => false

  and included theory ctx a b =
    List.exists (fn a' => equal theory ctx a' b orelse included theory ctx a' b) (wider theory ctx a)

  and infer (theory : Theory) (ctx : Context) (t : Tm) : Tm =
    case recall ctx t of
        SOME (HasType (_, _, a)) => a
      | SOME (NoType (_, _, m)) => raise ObtError m
      | NONE =>
          let val a = derive theory ctx t NONE handle ObtError m => (remember (NoType (ctx, t, m)); raise ObtError m)
          in remember (HasType (ctx, t, a)); a end
  and check theory ctx t a =
    ignore (derive theory ctx t (SOME a))
    handle ObtError m =>
      if !steps >= limit orelse not (isWide theory a) then raise ObtError m
      else if included theory ctx (infer theory ctx t handle ObtError _ => raise ObtError m) a handle ObtError _ => false then ()
      else
        (* [WHY] A name can be declared in a large universe and stand for a small type. A type that computes to
           an element of a universe is equal to it, so it is an element too. *)
        case reduce theory ctx t of SOME t' => check theory ctx t' a | NONE => raise ObtError m

  and derive theory ctx t expected =
    let
      val _ = step ()
      fun known a =
        case expected of
            SOME b =>
              if same b isType then
                (if same a isType orelse isSort theory ctx a then b
                 else raise ObtError (show t ^ " is not a type: it has type " ^ show a))
              else if same a isType then raise ObtError (show t ^ " is a type, expected an element of " ^ show b)
              else if equal theory ctx a b then b
              else raise ObtError (show t ^ " has type " ^ show a ^ ", expected " ^ show b)
          | NONE => a
    in
      case t of
          Var x =>
            (case List.find (fn (y, _) => y = x) (#vars ctx) of
                 SOME (_, a) => known a
               | NONE => raise ObtError ("unknown variable " ^ show t))
        | Meta (m, _) => raise Unsolved m
        | Par (m, args) =>
            (case List.find (fn p : Premise => #name p = m) (#pars ctx) of
                 NONE => raise ObtError ("unknown premise " ^ m)
               | SOME { params, ty, ... } =>
                   let
                     fun go ([], [], s) = known (subst s ty)
                       | go ((x, a) :: ps, u :: us, s) = (check theory ctx u (subst s a); go (ps, us, (x, u) :: s))
                       | go _ = raise ObtError (m ^ " has " ^ Int.toString (length params) ^ " argument(s)")
                   in go (params, args, []) end)
        | Sym (f, args) =>
            (case List.find (fn (n, _) => n = f andalso null args) (#theorems theory) of
                 SOME (_, a) => known a
               | NONE =>
                   let
                     fun try [] NONE = raise ObtError ("no rule gives a type to " ^ show t)
                       | try [] (SOME m) = raise ObtError m
                       | try (r :: rs) problem =
                           (case expected of
                                SOME b =>
                                  if same b isType then known (apply theory ctx r t NONE)
                                  else (apply theory ctx r t expected
                                        handle ObtError m =>
                                          if !steps >= limit orelse not (computes theory (#ty r)) orelse differ theory (#ty r, b)
                                          then raise ObtError m
                                          else known (apply theory ctx r t NONE))
                              | NONE =>
                                  if same (#ty r) isType then raise ObtError (show t ^ " is a type, expected an element of a type")
                                  else apply theory ctx r t NONE)
                           handle ObtError m => if !steps >= limit then raise ObtError m
                                                else try rs (if isSome problem then problem else SOME m)
                   in try (rulesOf (#typingsOf theory) f) NONE end)
    end

  (* [WHY] The type (Sort (imax u v)) of a rule has not the form of (Sort 0), but it can compute to it.
     Then the type is inferred first, and compared after that. *)
  and computes (theory : Theory) (t : Tm) : bool =
    case t of
        Sym (f, args) =>
          not (null (rulesOf (#equationsOf theory) f))
          orelse List.exists (computes theory o #2) args
      | _ => false

  (* two symbols that no equation rewrites, and not the same one *)
  and differ (theory : Theory) (Sym (f, _), Sym (g, _)) =
        let fun rewritten h = not (null (rulesOf (#equationsOf theory) h))
        in f <> g andalso not (rewritten f) andalso not (rewritten g) end
    | differ _ _ = false

  and apply theory ctx rule t expected =
    let val sol = solve theory ctx rule t expected
    in case expected of SOME b => b | NONE => instantiate sol (#ty rule) end

  (* What the premise variables of the rule stand for in t; every premise is checked. They come from the form of t, from the
     expected type, and from the types of the premises already found. *)
  and solve theory ctx ({ premises, subject, ty, ... } : Rule) t expected : Solution =
    let
      val state =
        case matchForm theory ctx (subject, t) ([], ([], [])) of
            SOME st => ref st
          | NONE => raise ObtError ("the form of " ^ show t ^ " is not " ^ show subject)
      val _ =
        case expected of
            NONE => ()
          | SOME b =>
              (case match theory ctx (ty, b) ([], !state) of
                   SOME st => state := st
                 | NONE => raise ObtError (show t ^ " has a type of the form " ^ show ty ^ ", expected " ^ show b))
      val stuck = ref (NONE : string option)
      (* a with its Metas, and b or a type that contains it *)
      fun fit ctx' ys a b =
        case match theory ctx' (a, b) (ys, !state) of
            SOME st => SOME st
          | NONE =>
              if not (isWide theory a) then NONE
              else List.foldl (fn (b', NONE) => fit ctx' ys a b' | (_, found) => found) NONE (wider theory ctx' b)
      (* true: the premise holds. false: it must wait for others. *)
      fun premise ({ name, params, ty, ... } : Premise) : bool =
        case List.find (fn (n, _) => n = name) (#1 (!state)) of
            NONE => false
          | SOME (_, (xs, body)) =>
              let
                val ys = List.map fresh (if length xs = length params then xs else List.map #1 params)
                val renamed = ListPair.zip (List.map #1 params, List.map Var ys)
                val ctx' =
                  ListPair.foldl (fn ((_, a), y, c) => extend c y (instantiate (#1 (!state)) (subst renamed a)))
                    ctx (params, ys)
                val u = subst (ListPair.zip (xs, List.map Var ys)) body
                val a = subst renamed ty
                val a' = SOME (instantiate (#1 (!state)) a) handle Unsolved _ => NONE
              in
                case a' of
                    SOME b => (check theory ctx' u b; true)
                  | NONE =>
                      let
                        fun typed u =
                          case (SOME (infer theory ctx' u) handle ObtError m => (stuck := SOME m; NONE)) of
                              NONE => false
                            | SOME b =>
                                (case fit ctx' ys a b of
                                     SOME st => (state := st; true)
                                   | NONE =>
                                       (case if isWide theory a then reduce theory ctx' u else NONE of
                                            SOME u' => typed u'
                                          | NONE => raise ObtError (show u ^ " has type " ^ show b ^ ", expected the form " ^ show a)))
                      in typed u end
              end
              handle Unsolved _ => false
      fun loop [] = ()
        | loop ps =
            let val waiting = List.filter (not o premise) ps
            in
              if length waiting < length ps then loop waiting
              else raise ObtError (case !stuck of
                SOME m => m
              | NONE => "cannot find " ^ String.concatWith ", " (List.map #name waiting) ^ " in " ^ show t)
            end
      val _ = loop premises
      val (sol, later) = !state
      val _ =
        List.app (fn (ctx, p, u) =>
          let val v = instantiate sol p
          in if equal theory ctx v u then () else raise ObtError ("in " ^ show t ^ ": " ^ show v ^ " is not " ^ show u) end) later
    in sol end

  fun checkIsType theory ctx a = check theory ctx a isType

  (* ---- declarations ---- *)

  (* Inside its own declaration a premise variable stands for itself. *)
  fun rigid (t : Tm) : Tm =
    case t of
        Var _ => t
      | Sym (f, args) => Sym (f, List.map (fn (xs, u) => (xs, rigid u)) args)
      | Meta (m, args) => Par (m, List.map rigid args)
      | Par (m, args) => Par (m, List.map rigid args)

  fun metas (t : Tm) : string list =
    case t of
        Var _ => []
      | Sym (_, args) => List.concat (List.map (metas o #2) args)
      | Meta (m, args) => m :: List.concat (List.map metas args)
      | Par (_, args) => List.concat (List.map metas args)

  fun distinctNames what [] = ()
    | distinctNames what (x :: xs) =
        if List.exists (fn y => y = x) xs then raise ObtError (what ^ " " ^ x ^ " is declared twice") else distinctNames what xs

  (* The symbol that a rule is about. *)
  fun about ({ subject = Sym (f, _), ... } : Rule) = f
    | about _ = raise ObtError "a rule must be about a symbol: its left side begins with one"

  (* The symbols that typing rules are about. *)
  fun typedSymbols (rs : Rule list) : string list =
    List.mapPartial (fn { subject = Sym (f, _), other = NONE, ... } : Rule => SOME f | _ => NONE) rs

  (* Does one of the names occur as a symbol in t? *)
  fun mentions (names : string list) (t : Tm) : bool =
    case t of
        Sym (f, args) => List.exists (fn n => n = f) names orelse List.exists (mentions names o #2) args
      | Meta (_, ts) => List.exists (mentions names) ts
      | Par (_, ts) => List.exists (mentions names) ts
      | Var _ => false

  (* The symbols of t, and those inside t: all but the one that t begins with. *)
  fun symbols (t : Tm) : string list =
    case t of Sym (f, _) => f :: innerSymbols t | _ => innerSymbols t
  and innerSymbols (t : Tm) : string list =
    case t of
        Sym (_, args) => List.concat (List.map (symbols o #2) args)
      | Meta (_, ts) => List.concat (List.map symbols ts)
      | Par (_, ts) => List.concat (List.map symbols ts)
      | Var _ => []

  (* [WHY] `type` is no symbol. With abbrevFm type := (Forall (P : prop) -> P), every type, such as Nat : type,
     would be a proof of that formula. *)
  val reserved = "type is no name for a symbol or a theorem: A : type says that A is a type"
  fun refuseVariableName f =
    if displayName f then raise ObtError (f ^ " is a name for a variable or a premise, not for a symbol or a theorem") else ()

  val empty : Theory = { typings = [], equations = [], sorts = [], inclusions = [], theorems = [], typingsOf = NoRules, equationsOf = NoRules }

  (* The context of the premises; their types must be types. *)
  fun declarePremises (known : Theory) (premises : Premise list) : Context =
    let
      fun param ((x, a), ctx) = (checkIsType known ctx (rigid a); extend ctx x (rigid a))
      fun premise ({ name, params, ty }, ctx : Context) =
        (distinctNames "the premise" (name :: List.map #name (#pars ctx));
         distinctNames "the variable" (List.map #1 params);
         let val inside = List.foldl param ctx params
         in if same ty isType then () else checkIsType known inside (rigid ty) end;
         { vars = [], pars = { name = name, params = List.map (fn (x, a) => (x, rigid a)) params, ty = rigid ty } :: #pars ctx })
    in List.foldl premise { vars = [], pars = [] } premises end

  (* Adds a rule. Its types must be types, and both sides of an equation must have the stated type. *)
  fun declareRule (section : string) (rule as { premises, subject, other, ty } : Rule)
                  (theory as { typings, equations, sorts, inclusions, theorems, typingsOf, equationsOf } : Theory) : Theory =
    case (List.rev premises, subject, other) of
        ({ name, params = [], ty = s } :: earlier, Meta (m, []), NONE) =>
          (* ps (P : S) |- P : type *)
          if name = m andalso same ty isType andalso section = "Elimination" andalso not (same s isType) then
            (ignore (declarePremises theory premises);
             case List.filter (fn n => not (List.exists (fn k => k = n) (metas s))) (List.map #name earlier) of
                 [] => { typings = typings, equations = equations, inclusions = inclusions, theorems = theorems, typingsOf = typingsOf, equationsOf = equationsOf,
                         sorts = sorts @ [{ premises = List.rev earlier, subject = s, other = NONE, ty = isType }] }
               | n :: _ => raise ObtError ("the rule uses " ^ n ^ ", which the type of " ^ m ^ " does not determine"))
          else if name = m andalso section = "Introduction" andalso not (same ty isType) andalso not (same s isType) then
            (* ps (P : S) |- P : T *)
            let
              val ctx = declarePremises theory premises
              val _ = checkIsType theory ctx (rigid ty)
              val known = metas s
            in
              case List.filter (fn n => not (List.exists (fn k => k = n) known)) (List.map #name earlier @ metas ty) of
                  [] => { typings = typings, equations = equations, sorts = sorts, theorems = theorems, typingsOf = typingsOf, equationsOf = equationsOf,
                          inclusions = inclusions @ [{ premises = List.rev earlier, subject = s, other = SOME ty, ty = isType }] }
                | n :: _ => raise ObtError ("the rule uses " ^ n ^ ", which the type of " ^ m ^ " does not determine")
            end
          else declareSymbolRule rule theory
      | _ => declareSymbolRule rule theory

  and declareSymbolRule (rule as { premises, subject, other, ty } : Rule)
                  (theory as { typings, equations, sorts, inclusions, theorems, typingsOf, equationsOf } : Theory) : Theory =
    let
      val known = theory
      val ctx = declarePremises known premises
      val _ = if same ty isType then () else checkIsType known ctx (rigid ty)
      (* [WHY] A name is a theorem or a symbol with rules, never both: its type must not change. *)
      val _ = if List.exists (fn (n, _) => n = about rule) theorems
              then raise ObtError (about rule ^ " is already a theorem") else ()
      val _ = if mentions ["type"] subject then raise ObtError reserved else ()
      val _ = case subject of Sym (f, _) => refuseVariableName f | _ => ()
    in
      case other of
          NONE =>
            (* [WHY] The names in a rule are declared. The left side of a typing rule gets its type by this rule alone, so no other
               check sees a misspelt name in it, and a theorem or a definition of that name below would change what the rule says.
               This does not show that the rules agree with each other: that is up to the author of the file. *)
            let val declared = typedSymbols typings @ List.map #1 theorems
            in case List.find (fn f => not (List.exists (fn g => g = f) declared)) (innerSymbols subject) of
                   NONE => { typings = typings @ [rule], equations = equations, sorts = sorts, inclusions = inclusions, theorems = theorems,
                             typingsOf = indexed typingsOf rule, equationsOf = equationsOf }
                 | SOME f => raise ObtError ("the left side of the rule uses " ^ f ^ ", which is not declared above")
            end
        | SOME u =>
            (check known ctx (rigid subject) (rigid ty);
             check known ctx (rigid u) (rigid ty);
             case List.filter (fn m => not (List.exists (fn n => n = m) (metas subject))) (metas u) of
                 [] => { typings = typings, equations = equations @ [rule], sorts = sorts, inclusions = inclusions, theorems = theorems,
                         typingsOf = typingsOf, equationsOf = indexed equationsOf rule }
               | m :: _ => raise ObtError ("the right side uses " ^ m ^ ", which the left side does not determine"))
    end

  (* kind: "rule" (assumed) or "theorem" (proved from the rules above it) *)
  type Verdict = { block : string, part : string, kind : string, problem : string option }

  (* [WHY] A block has its sections in the order of the reader: Introduction before Elimination. The rule
     ps (P : S) |- P : type of a universe S stands in Elimination, and the introduction rules may use an element of S as a
     type: (A : (SmallType u)) (B(x : A) : ...). So an Elimination section that begins with such a rule is taken directly
     after Formation. No rule changes by this, only the moment from which it can be used. *)
  fun checkingOrder (sections : (string * Rule list) list) =
    let
      fun saysThatElementsAreTypes ({ subject = Meta (_, []), other = NONE, ty, ... } :: _ : Rule list) = same ty isType
        | saysThatElementsAreTypes _ = false
      val (first, others) = List.partition
        (fn (s, rs) => s = "Formation" orelse (s = "Elimination" andalso saysThatElementsAreTypes rs)) sections
    in first @ others end

  (* what the blocks add to a theory, and the verdicts on them *)
  fun checkFrom (theory : Theory) (blocks : Block list) : Theory * Verdict list =
    let
      fun attempt f theory = (steps := 0; memory := []; (f theory, NONE)) handle ObtError m => (theory, SOME m)
      fun block (TypeBlock (name, sections), (theory, out)) =
            (* [WHY] A Type block declares a type: without a formation rule it would be a constant or an
               axiom written as a type, which Const and Axm declare. *)
            if not (List.exists (fn (s, rs) => s = "Formation" andalso not (null rs)) sections) then
              (theory, { block = name, part = "Type", kind = "rule",
                         problem = SOME ("the Type block " ^ name ^ " has no Formation rule: a constant is declared by Const, an axiom by Axm") } :: out)
            else
            (* [WHY] A second block for a declared type would add elements that the elimination rule of the
               first block does not cover, also when the two blocks stand in two used files. Only the Formation
               rules count: a constructor may be one of an earlier type too, as fn of Forall and of Pi. *)
            (case List.find (fn n => List.exists (fn m => m = n) (typedSymbols (#typings theory)))
                            (typedSymbols (List.concat (List.map #2 (List.filter (fn (s, _) => s = "Formation") sections)))) of
                SOME n => (theory, { block = name, part = "Type", kind = "rule", problem = SOME (n ^ " is already declared") } :: out)
              | NONE =>
            let
              fun rule section (r, (i, th, vs)) =
                let val (th', problem) = attempt (declareRule section r) th
                in (i + 1, th', { block = name, part = section ^ " " ^ Int.toString i, kind = "rule", problem = problem } :: vs) end
              fun sectionRules ((section, rules), (th, vs)) =
                let val (_, th', vs') = List.foldl (rule section) (1, th, vs) rules in (th', vs') end
            in List.foldl sectionRules (theory, out) (checkingOrder sections) end)
        | block (ConstBlock (typings, computations), (theory, out)) =
            let
              val names = List.map #1 typings
              val name = hd names
              fun declareTyping (name, typing : Rule) (th as { typings, equations, theorems, ... } : Theory) =
                (if List.exists (fn r => about r = name) (typings @ equations) orelse List.exists (fn (n, _) => n = name) theorems
                 then raise ObtError (name ^ " is already declared") else ();
                 if about typing <> name then raise ObtError ("the rule of the constant " ^ name ^ " is about " ^ about typing) else ();
                 if same (#ty typing) isType then raise ObtError (name ^ " is a type: a Type block with a Formation rule declares it") else ();
                 declareSymbolRule typing th)
              (* [WHY] A computation rule of a constant mentions one of the constants of the block:
                 otherwise the block would add rules to other symbols, which their own blocks state.
                 [WHY] The constants of one block are declared before its computation rules, so that
                 their rules may use each other (mutual recursion). *)
              fun declareComputation (r : Rule) (th : Theory) =
                (if mentions names (#subject r) then ()
                 else raise ObtError ("the left side does not mention the constant " ^ String.concatWith " or " names);
                 declareRule "Computation" r th)
              fun typing ((n, r), (th, out, ok)) =
                let val (th', p) = attempt (declareTyping (n, r)) th
                in (th', { block = n, part = "Typing", kind = "rule", problem = p } :: out, ok andalso not (isSome p)) end
              val (th1, out1, declared) = List.foldl typing (theory, out, true) typings
              fun computation (r, (i, th, vs)) =
                (* a computation rule of a constant that was not declared is not added *)
                let val (th', problem) = if not declared then (th, SOME ("a constant of the block " ^ name ^ " was not declared")) else attempt (declareComputation r) th
                in (i + 1, th', { block = name, part = "Computation " ^ Int.toString i, kind = "rule", problem = problem } :: vs) end
              val (_, th2, out2) = List.foldl computation (1, th1, out1) computations
            in (th2, out2) end
        | block (SchemaBlock (name, premises, st, proof), done) = schema ("Schema", "theorem", name, premises, st, SOME proof) done
        | block (AbbrevBlock ("abbrevPrf", name, [], SOME st, proof), done) =
            statement ("abbrevPrf", "theorem", name, st, SOME proof) done
        | block (AbbrevBlock ("abbrevPrf", name, premises, SOME st, proof), done) =
            schema ("abbrevPrf", "theorem", name, premises, st, SOME proof) done
        | block (AbbrevBlock (word, name, premises, ty, body), (theory, out)) =
            let
              (* [WHY] A formula, type or term abbreviation is a symbol with a typing rule and an equation
                 to its body: the type checker sees through it as through every definition. *)
              val subject = Sym (name, List.map (fn { name = p, params, ... } : Premise =>
                (List.map #1 params, Meta (p, List.map (Var o #1) params))) premises)
              val prop = Sym ("prop", [])
              fun add (th as { typings, equations, theorems, ... } : Theory) =
                let
                  val ctx = declarePremises th premises
                  fun isProposition a = (check th ctx (rigid a) prop; true) handle ObtError _ => false
                  val resultType =
                    case (word, ty) of
                        ("abbrevFm", NONE) => prop
                      | ("abbrevType", NONE) => isType
                      | ("abbrevTerm", SOME a) =>
                          (checkIsType th ctx (rigid a);
                           if isProposition a then raise ObtError ("the type of " ^ name ^ " is a proposition: abbrevPrf")
                           else if same a isType then raise ObtError ("the body of " ^ name ^ " is a type: abbrevType")
                           else a)
                      | _ => raise ObtError (word ^ " " ^ name ^ ": a type is stated for abbrevTerm and abbrevPrf only")
                  (* [WHY] A definition adds nothing to the theory only when its name is new and its body does not use
                     it: with abbrevFm L := (Forall (h : L) -> F), or with a second equation for a name, every
                     F has a proof. So the body is checked before the name is declared. *)
                  val _ = if List.exists (fn r => about r = name) (typings @ equations) orelse List.exists (fn (n, _) => n = name) theorems
                          then raise ObtError (name ^ " is already declared") else ()
                  val _ = check th ctx (rigid body) (rigid resultType)
                  val typing = { premises = premises, subject = subject, other = NONE, ty = resultType }
                  val th' = declareSymbolRule typing th
                  val _ = memory := []
                in declareSymbolRule { premises = premises, subject = subject, other = SOME body, ty = resultType } th' end
              val (theory', problem) = attempt add theory
            in (theory', { block = name, part = word, kind = "definition", problem = problem } :: out) end
        | block (AxiomBlock (name, [], st), done) = statement ("Axiom", "rule", name, st, NONE) done
        | block (AxiomBlock (name, premises, st), done) = schema ("Axiom", "rule", name, premises, st, NONE) done
        | block (TheoremBlock (name, st, pr), done) = statement ("Theorem", "theorem", name, st, SOME pr) done
      and schema (part, kind, name, premises, st, proof) (theory, out) =
            let
              (* [WHY] The proof is checked once, with the parameters standing for themselves. An instance
                 (name a b) then only needs its arguments checked: the schema is a rule that was proved.
                 An axiom with parameters is such a rule without a proof. *)
              val subject = Sym (name, List.map (fn { name = p, params, ... } : Premise =>
                (List.map #1 params, Meta (p, List.map (Var o #1) params))) premises)
              fun add (th as { typings, equations, theorems, ... } : Theory) =
                let
                  val _ = if List.exists (fn r => about r = name) (typings @ equations) orelse List.exists (fn (n, _) => n = name) theorems
                          then raise ObtError (name ^ " is already declared") else ()
                  val ctx = declarePremises th premises
                  val _ = checkIsType th ctx (rigid st)
                  val _ = case proof of SOME pr => check th ctx (rigid pr) (rigid st) | NONE => ()
                in declareSymbolRule { premises = premises, subject = subject, other = NONE, ty = st } th end
              val (theory', problem) = attempt add theory
            in (theory', { block = name, part = part, kind = kind, problem = problem } :: out) end
      and statement (part, kind, name, st, proof) (theory, out) =
            let
              val ctx = { vars = [], pars = [] }
              fun add (th as { typings, equations, sorts, inclusions, theorems, typingsOf, equationsOf } : Theory) =
                (if List.exists (fn r => about r = name) (typings @ equations)
                 then raise ObtError (name ^ " already has rules") else ();
                 if List.exists (fn (n, _) => n = name) theorems then raise ObtError (name ^ " is already declared") else ();
                 if name = "type" then raise ObtError reserved else ();
                 refuseVariableName name;
                 checkIsType th ctx st;
                 case proof of SOME pr => check th ctx pr st | NONE => ();
                 { typings = typings, equations = equations, sorts = sorts, inclusions = inclusions, theorems = (name, st) :: theorems,
                   typingsOf = typingsOf, equationsOf = equationsOf })
              val (theory', problem) = attempt add theory
            in (theory', { block = name, part = part, kind = kind, problem = problem } :: out) end
      val (theory', verdicts) = List.foldl block (theory, []) blocks
    in (theory', List.rev verdicts) end

  fun checkBlocks (blocks : Block list) : Verdict list = #2 (checkFrom empty blocks)

  (* ---- reader ---- *)

  datatype Token = Word of string | Num of IntInf.int | Mark of string

  (* [WHY] A numeral is written out as so many succ. *)
  val numeralLimit : IntInf.int = 100000

  fun tokenize (text : string) : (Token * int) list =
    let
      fun isName c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
      fun skip (#"\n" :: cs) = #"\n" :: cs
        | skip (_ :: cs) = skip cs
        | skip [] = []
      (* a name; after _ also a subscript in braces, which wellFormedDisplayName judges *)
      fun word acc (#"_" :: #"{" :: cs) = braces (#"{" :: #"_" :: acc) cs
        | word acc (c :: cs) = if isName c then word (c :: acc) cs else (String.implode (List.rev acc), c :: cs)
        | word acc [] = (String.implode (List.rev acc), [])
      and braces acc (#"}" :: cs) = word (#"}" :: acc) cs
        | braces acc (c :: cs) = if isName c then braces (c :: acc) cs else (String.implode (List.rev acc), c :: cs)
        | braces acc [] = (String.implode (List.rev acc), [])
      fun go _ [] = []
        | go n (#"\n" :: cs) = go (n + 1) cs
        | go n (#"#" :: cs) = go n (skip cs)
        | go n (#":" :: #"=" :: cs) = (Mark ":=", n) :: go n cs
        | go n (#"-" :: #">" :: cs) = (Mark "->", n) :: go n cs
        | go n (#"=" :: #">" :: cs) = (Mark "=>", n) :: go n cs
        | go n (#"=" :: #"C" :: #"O" :: #"M" :: #"P" :: #"=" :: cs) = (Mark "=COMP=", n) :: go n cs
        | go n (#"|" :: #"-" :: cs) = (Mark "|-", n) :: go n cs
        | go n (#"\"" :: cs) = literal n [] cs
        | go n (c :: cs) =
            if Char.isSpace c then go n cs
            else if Char.contains "():;.*|-" c then (Mark (String.str c), n) :: go n cs
            else if isName c orelse c = #"\\" then
              let
                val (w, rest) = if c = #"\\" then word [c] cs else word [] (c :: cs)
                val _ = if displayName w andalso not (wellFormedDisplayName w)
                        then raise ObtError ("line " ^ Int.toString n ^ ": " ^ w ^ displayNameForm) else ()
              in (if List.all Char.isDigit (String.explode w) then Num (valOf (IntInf.fromString w)) else Word w, n) :: go n rest end
            else raise ObtError ("line " ^ Int.toString n ^ ": unexpected character " ^ String.str c)
      (* [WHY] (operator, 2026-12-20) A string "ab" is a String: implode of the list of its bytes, each a
         UChar8 of 8 bits, the highest first: (implode (cons UChar8 (uchar8 b0 b1 b1 b0 b0 b0 b0 b1) ...
         (nil UChar8))), written as these tokens, so that neither reader needs a term of its own for it;
         the theory that uses it declares String, List, UChar8 and Bit (program/obt/std/string.obt).
         Escapes: \\, \" and \n. A string ends on its line. *)
      and literal n acc (#"\\" :: c :: cs) =
            if c = #"\\" orelse c = #"\"" then literal n (c :: acc) cs
            else if c = #"n" then literal n (#"\n" :: acc) cs
            else raise ObtError ("line " ^ Int.toString n ^ ": unknown escape \\" ^ String.str c)
        | literal n acc (#"\"" :: cs) =
            let
              fun bits k = List.map (fn w => (Word (if (k div w) mod 2 = 1 then "b1" else "b0"), n)) [128, 64, 32, 16, 8, 4, 2, 1]
              fun byte c = [(Mark "(", n), (Word "uchar8", n)] @ bits (Char.ord c) @ [(Mark ")", n)]
              val list = List.foldl (fn (c, rest) => [(Mark "(", n), (Word "cons", n), (Word "UChar8", n)] @ byte c @ rest @ [(Mark ")", n)])
                           [(Mark "(", n), (Word "nil", n), (Word "UChar8", n), (Mark ")", n)] acc
            in [(Mark "(", n), (Word "implode", n)] @ list @ [(Mark ")", n)] @ go n cs end
        | literal n _ (#"\n" :: _) = raise ObtError ("line " ^ Int.toString n ^ ": a string ends on its line")
        | literal n acc (c :: cs) = literal n (c :: acc) cs
        | literal n _ [] = raise ObtError ("line " ^ Int.toString n ^ ": a string ends on its line")
    in go 1 (String.explode text) end

  (* vars: bound names. metas: the premises of the rule, with their numbers of arguments.
     theorems: names that take no arguments of their own, so (name a) applies a function. *)
  type Names = { vars : string list, metas : (string * int) list, theorems : string list }

  (* cited: the theorems of the files that this one uses *)
  fun readAfter (cited : string list) (text : string) : Block list =
    let
      val toks = ref (tokenize text)
      fun peek () = case !toks of (t, _) :: _ => SOME t | [] => NONE
      (* the token k places ahead. [WHY] It walks k tokens, not all that are left: the length of the rest at
         every look ahead makes the time grow with the square of the size of the file. *)
      fun at k =
        let fun go (_, []) = NONE | go (0, (t, _) :: _) = SOME t | go (i, _ :: rest) = go (i - 1, rest)
        in go (k, !toks) end
      fun text' (SOME (Word w)) = w | text' (SOME (Num n)) = IntInf.toString n | text' (SOME (Mark m)) = m | text' NONE = "the end"
      fun fail what =
        raise ObtError ((case !toks of (_, n) :: _ => "line " ^ Int.toString n ^ ": " | [] => "") ^
                        "expected " ^ what ^ ", found " ^ text' (peek ()))
      fun advance () = toks := tl (!toks)
      fun mark m = if peek () = SOME (Mark m) then advance () else fail m
      fun keyword w = if peek () = SOME (Word w) then advance () else fail w
      fun name () = case peek () of SOME (Word w) => (advance (); w) | _ => fail "a name"

      fun bind xs ({ vars, metas, theorems } : Names) : Names = { vars = xs @ vars, metas = metas, theorems = theorems }
      fun numeral (0 : IntInf.int) = Sym ("0", []) | numeral n = Sym ("succ", [([], numeral (n - 1))])
      fun applied f [] = f
        | applied f (a :: rest) = applied (Sym ("app", [([], f), ([], a)])) rest

      fun term (names : Names) : Tm =
        case peek () of
            SOME (Num n) =>
              if n > numeralLimit then fail ("a numeral up to " ^ IntInf.toString numeralLimit) else (advance (); numeral n)
          | SOME (Mark "(") => (advance (); let val t = inner names in mark ")"; t end)
          | SOME (Word w) => (advance (); word names w)
          | _ => fail "a term"

      (* a name that is not the head of ( ... ) *)
      and word (names as { vars, metas, ... } : Names) w =
        if List.exists (fn x => x = w) vars then Var w
        else case List.find (fn (m, _) => m = w) metas of
                 SOME (_, 0) => Meta (w, [])
               | SOME (_, n) => raise ObtError ("'" ^ w ^ "' has " ^ Int.toString n ^ " argument(s): write (" ^ w ^ " ...)")
               | NONE => Sym (w, [])

      and arguments names =
        case peek () of
            SOME (Mark ")") => []
          | _ => let val a = argument names in a :: arguments names end

      (* (x. y. t), or t, or B: the name of a premise with n parameters stands for (x1. ... xn. (B x1 ... xn)) *)
      and argument (names as { vars, metas, ... } : Names) =
        case (peek (), at 1, at 2) of
            (SOME (Mark "("), SOME (Word _), SOME (Mark ".")) =>
              let val _ = advance () val a = abstraction names val _ = mark ")" in a end
          | (SOME (Word w), _, _) =>
              (case (List.exists (fn x => x = w) vars, List.find (fn (m, _) => m = w) metas) of
                   (false, SOME (_, n)) =>
                     if n = 0 then ([], term names)
                     else
                       (* [WHY] x%1 ... cannot be written in a file, so they capture nothing *)
                       let val _ = advance () val xs = List.tabulate (n, fn i => "x%" ^ Int.toString (i + 1))
                       in (xs, Meta (w, List.map Var xs)) end
                 | _ => ([], term names))
          | _ => ([], term names)

      and abstraction names =
        case (peek (), at 1) of
            (SOME (Word x), SOME (Mark ".")) =>
              let val _ = (advance (); advance ()) val (xs, t) = abstraction (bind [x] names)
              in distinctNames "the variable" (x :: xs); (x :: xs, t) end
          | _ => ([], openTerm names)

      (* [WHY] The parentheses of (x. t) also close t, so t is read with or without its own. *)
      and openTerm names =
        case (peek (), at 1) of
            (SOME (Word _), SOME (Mark ")")) => term names
          | (SOME (Word _), _) => inner names
          | _ => term names

      and inner (names as { vars, metas, theorems } : Names) =
        let
          fun plain args = List.map (fn ([], t) => t | _ => fail "an argument without a bound name") args
          fun function () = let val f = term names in applied f (plain (arguments names)) end
          fun form w =
            case (at 1, at 2, at 3) of
                (SOME (Mark "("), SOME (Word x), SOME (Mark ":")) =>      (* W (x : A) -> t *)
                  let
                    val _ = (advance (); advance (); advance (); advance ())
                    val a = term names
                    val _ = mark ")"
                    val separators = if takesBar w then ["|"] else ["->", "=>", "*"]
                    val _ = if List.exists (fn m => peek () = SOME (Mark m)) separators then advance ()
                            else fail (if takesBar w then "|" else "->, => or *")
                  in Sym (w, [([], a), ([x], term (bind [x] names))]) end
              | _ => (advance (); Sym (w, arguments names))
        in
          case peek () of
                SOME (Word w) =>
                  if List.exists (fn x => x = w) (vars @ theorems) then function ()
                  else
                    (case List.find (fn (m, _) => m = w) metas of
                         SOME (_, 0) => function ()
                       | SOME (_, n) =>
                           let val _ = advance () val args = plain (arguments names)
                           in if length args < n then fail (Int.toString n ^ " argument(s) of " ^ w)
                              else applied (Meta (w, List.take (args, n))) (List.drop (args, n)) end
                       | NONE => form w)
              | _ => function ()
        end

      (* ( NAME { ( x : A ) } : term ) *)
      fun premises (names : Names) : Premise list * Names =
        let
          fun isPremise () =
            case (peek (), at 1, at 2) of
                (SOME (Mark "("), SOME (Word _), SOME (Mark ":")) => true
              | (SOME (Mark "("), SOME (Word _), SOME (Mark "(")) =>
                  (case (at 3, at 4) of (SOME (Word _), SOME (Mark ":")) =>
                     (* a premise, unless it is a form such as (Pi (x : A) -> ...) *)
                     let
                       fun close k d = case at k of
                           SOME (Mark "(") => close (k + 1) (d + 1)
                         | SOME (Mark ")") => if d = 1 then k + 1 else close (k + 1) (d - 1)
                         | NONE => k
                         | _ => close (k + 1) d
                       fun after k = case at k of
                           SOME (Mark "(") => after (close k 0)
                         | SOME (Mark ":") => true
                         | _ => false
                     in after 2 end
                   | _ => false)
              | _ => false
          fun params names =
            if peek () = SOME (Mark "(") then
              let val _ = advance () val x = name () val _ = mark ":" val a = term names val _ = mark ")"
                  val (ps, names') = params (bind [x] names)
              in ((x, a) :: ps, names') end
            else ([], names)
        in
          if isPremise () then
            let
              val _ = advance ()
              val m = name ()
              val (ps, inside) = params names
              val _ = mark ":"
              val a = term inside
              val _ = mark ")"
              val { vars, metas, theorems } = names
              val (rest, names') = premises { vars = vars, metas = (m, length ps) :: metas, theorems = theorems }
            in ({ name = m, params = ps, ty = a } :: rest, names') end
          else ([], names)
        end

      fun rule shared names : Rule =
        let
          val (ps, names') = premises names
          val _ = if null ps then () else mark "|-"
          val t = term names'
          val other = if peek () = SOME (Mark "=COMP=") then (advance (); SOME (term names')) else NONE
          val _ = mark ":"
          val a = term names'
          val _ = mark ";"
        in { premises = shared @ ps, subject = t, other = other, ty = a } end

      val headings = ["Formation", "Introduction", "Elimination", "Computation", "Uniqueness"]
      fun heading () = case peek () of SOME (Word w) => List.exists (fn h => h = w) headings | _ => false

      fun typeBlock theorems =
        let
          val _ = keyword "Type"
          val n = name ()
          val (shared, names) = premises { vars = [], metas = [], theorems = theorems }
          fun rules () = if heading () orelse peek () = SOME (Word "End") then [] else let val r = rule shared names in r :: rules () end
          fun sections () = if heading () then let val h = name () val rs = rules () in (h, rs) :: sections () end else []
          val ss = sections ()
          val _ = (keyword "End"; mark ";")
          fun order (h, rs) = List.app (fn { other, ... } : Rule =>
            if isSome other <> (h = "Computation" orelse h = "Uniqueness")
            then raise ObtError (n ^ ", " ^ h ^ ": " ^ (if isSome other then "expected t : A, not an equation" else "expected an equation, t = u : A"))
            else ()) rs
          val _ = List.app order ss
        in TypeBlock (n, ss) end

      (* Const NAME typing-rule { and NAME typing-rule } [Computation {rule}] End ; each rule has its own premises *)
      fun constBlock theorems =
        let
          val _ = keyword "Const"
          val names = { vars = [], metas = [], theorems = theorems }
          fun typings () =
            let
              val n = name ()
              val typing = rule [] names
              val _ = if isSome (#other typing) then raise ObtError (n ^ ": expected the typing rule t : A, not an equation") else ()
            in
              if peek () = SOME (Word "and") then (advance (); (n, typing) :: typings ()) else [(n, typing)]
            end
          val ts = typings ()
          val n = #1 (hd ts)
          val computations =
            if peek () = SOME (Word "Computation") then
              let
                val _ = advance ()
                fun rules () = if peek () = SOME (Word "End") then [] else let val r = rule [] names in r :: rules () end
              in rules () end
            else []
          val _ = List.app (fn { other, ... } : Rule =>
            if isSome other then () else raise ObtError (n ^ ", Computation: expected an equation, t = u : A")) computations
          val _ = (keyword "End"; mark ";")
        in ConstBlock (ts, computations) end

      (* discouraged NAME : REASON use A ... allowed B ... ; and checked NAME : SYSTEM axioms A ... ; [WHY] They say what a
         page shows. No verdict depends on them, so they give no block; obt_labels.ML reads them (#8599, #8437). *)
      fun label () =
        let
          val _ = (advance (); ignore (name ()); mark ":")
          fun rest () =
            case peek () of
                SOME (Mark ";") => advance ()
              | SOME (Mark "-") => (advance (); rest ())
              | SOME (Word _) => (advance (); rest ())
              | _ => fail "a name or ;"
        in rest () end

      fun blocks theorems =
        case peek () of
            NONE => []
          | SOME (Word "Type") => let val b = typeBlock theorems in b :: blocks theorems end
          | SOME (Word "Const") => let val b = constBlock theorems in b :: blocks theorems end
          | SOME (Word "discouraged") => (label (); blocks theorems)
          | SOME (Word "checked") => (label (); blocks theorems)
          | SOME (Word "Schema") =>
              let
                val _ = advance ()
                val n = name ()
                val (ps, names) = premises { vars = [], metas = [], theorems = theorems }
                val _ = if null ps then fail "a parameter, ( NAME : ... )" else ()
                val _ = mark ":"
                val st = term names
                val _ = mark ":="
                val proof = term names
                val _ = mark ";"
              in SchemaBlock (n, ps, st, proof) :: blocks theorems end
          | SOME (Word w) =>
              if List.exists (fn k => k = w) ["abbrevType", "abbrevFm", "abbrevTerm", "abbrevPrf"] then
                let
                  val _ = advance ()
                  val n = name ()
                  val (ps, names) = premises { vars = [], metas = [], theorems = theorems }
                  val ty = if w = "abbrevTerm" orelse w = "abbrevPrf" then (mark ":"; SOME (term names)) else NONE
                  val _ = mark ":="
                  val body = term names
                  val _ = mark ";"
                  (* an abbrevPrf without parameters is a theorem, cited by its name *)
                  val theorems' = if w = "abbrevPrf" andalso null ps then n :: theorems else theorems
                in AbbrevBlock (w, n, ps, ty, body) :: blocks theorems' end
              else if w = "Axm" andalso (case at 2 of SOME (Mark "(") => true | _ => false) then
                let
                  (* Axm NAME (premise) ... : statement ; is cited with its arguments, as a schema *)
                  val _ = advance ()
                  val n = name ()
                  val (ps, names) = premises { vars = [], metas = [], theorems = theorems }
                  val _ = mark ":"
                  val st = term names
                  val _ = mark ";"
                in AxiomBlock (n, ps, st) :: blocks theorems end
              else if w <> "Thm" andalso w <> "Axm" then fail "Type, Const, Axm, Schema, Thm, discouraged, checked or an abbreviation"
              else
                let
                  val _ = advance ()
                  val n = name ()
                  val _ = if List.exists (fn m => m = n) theorems then raise ObtError (n ^ " is declared twice") else ()
                  val names = { vars = [], metas = [], theorems = theorems }
                  val _ = mark ":"
                  val st = term names
                  val b = if w = "Axm" then AxiomBlock (n, [], st)
                          else let val _ = mark ":=" in TheoremBlock (n, st, term names) end
                  val _ = mark ";"
                in b :: blocks (n :: theorems) end
          | _ => fail "Type, Const, Axm, Schema, Thm, discouraged, checked or an abbreviation"
    in blocks cited end

  fun read (text : string) : Block list = readAfter [] text
end;
