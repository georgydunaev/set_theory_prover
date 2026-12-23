(**
  set_theory_prover/program/obt/obt_termination.ML
  Termination checker of theory files: for each function of a file that the type checker of theory files
  accepts, whether computing it certainly ends. After obt_type_checker.ML and obt_files.ML.

  [WHY] An external tool: whether a function ends cannot be decided in general, so the answer is Ends or
  NotKnown, and no verdict of the type checker depends on it. What Ends claims, and why it holds:
  obt_termination.ML.dev.md.
**)

structure ObtTermination =
struct
  open ObtTypeChecker

  datatype Answer = Ends | NotKnown of string | Assumed

  (* one equation: the arguments of the left side, and the right side *)
  type Clause = (string list * Tm) list * Tm
  type Function = { name : string, clauses : Clause list }

  (* An arc (i, j, strict): argument j of the called function is argument i of the calling one, or strictly a part of it. *)
  type Arc = int * int * bool
  type Call = { from : int, to : int, arcs : Arc list }

  (* ---- the functions of a file ---- *)

  fun binderArgument ({ name, params, ... } : Premise) =
    let val xs = List.map #1 params in (xs, Meta (name, List.map Var xs)) end

  fun equations (TypeBlock (_, sections)) =
        List.concat (List.map (fn ("Computation", rs) => List.mapPartial equation rs | _ => []) sections)
    | equations (ConstBlock (_, rs)) = List.mapPartial equation rs
    | equations (AbbrevBlock (_, n, ps, _, body)) = [(n, (List.map binderArgument ps, body))]
    | equations (SchemaBlock (n, ps, _, proof)) = [(n, (List.map binderArgument ps, proof))]
    | equations (TheoremBlock (n, _, proof)) = [(n, ([], proof))]
    | equations (AxiomBlock _) = []
  and equation ({ subject = Sym (f, args), other = SOME u, ... } : Rule) = SOME (f, (args, u))
    | equation _ = NONE

  fun member (x : string) l = List.exists (fn y => y = x) l
  fun distinct l = List.rev (List.foldl (fn (x, seen) => if member x seen then seen else x :: seen) [] l)

  fun functions (blocks : Block list) : Function list =
    let val all = List.concat (List.map equations blocks)
    in List.map (fn n => { name = n, clauses = List.mapPartial (fn (m, c) => if m = n then SOME c else NONE) all })
         (distinct (List.map #1 all)) end

  (* ---- terms ---- *)

  (* premises are Meta in a rule and Par in a body *)
  fun premiseOf (Meta (m, ts)) = SOME (m, ts) | premiseOf (Par (m, ts)) = SOME (m, ts) | premiseOf _ = NONE

  fun premises (t : Tm) : string list =
    case t of
        Var _ => []
      | Sym (_, args) => List.concat (List.map (premises o #2) args)
      | Meta (m, ts) => m :: List.concat (List.map premises ts)
      | Par (m, ts) => m :: List.concat (List.map premises ts)

  (* Every use of a symbol, with its arguments; inside binders too. *)
  fun uses (t : Tm) : (string * (string list * Tm) list) list =
    case t of
        Var _ => []
      | Sym (f, args) => (f, args) :: List.concat (List.map (uses o #2) args)
      | Meta (_, ts) => List.concat (List.map uses ts)
      | Par (_, ts) => List.concat (List.map uses ts)

  (* the premises that a left side takes from under a binder that stands inside a form: functions kept in data *)
  fun keptFunctions (args : (string list * Tm) list) : string list =
    let
      fun inside (Sym (_, inner)) = List.concat (List.map (fn ([], u) => inside u | (_, u) => premises u) inner)
        | inside _ = []
      fun outside ([], t) = inside t
        | outside (_, t) = (case premiseOf t of SOME _ => [] | NONE => premises t)
    in List.concat (List.map outside args) end

  (* a function in a left side, with premises among its arguments: the rule looks at a computation *)
  fun computes isFunction (args : (string list * Tm) list) : string option =
    Option.map #1 (List.find (fn (f, inner) => isFunction f andalso not (null (List.concat (List.map (premises o #2) inner))))
                    (List.concat (List.map (uses o #2) args)))

  (* t is a part of the pattern p, and not p itself. [WHY] Only parts that no binder is around, and only below
     forms: a function would compute, so what stands below it is no part of its value. *)
  fun part isFunction (p : Tm) (t : Tm) : bool =
    case p of
        Sym (f, args) =>
          not (isFunction f) andalso
          List.exists (fn ([], u) => same u t orelse part isFunction u t | _ => false) args
      | _ => false

  (* ---- calls ---- *)

  fun arcs isFunction (patterns : (string list * Tm) list, arguments : (string list * Tm) list) : Arc list =
    let
      fun numbered l = ListPair.zip (List.tabulate (length l, fn i => i), l)
      fun arc (i, ([], p)) (j, ([], t)) =
            if same p t then SOME (i, j, false) else if part isFunction p t then SOME (i, j, true) else NONE
        | arc _ _ = NONE
    in List.concat (List.map (fn p => List.mapPartial (arc p) (numbered arguments)) (numbered patterns)) end

  (* the call a, then the call b *)
  (* [WHY] The arcs are kept in order, without repetition, so that equal calls are equal values. *)
  fun compose (a : Call, b : Call) : Call =
    let
      fun add ((i, j, s), []) = [(i, j, s)]
        | add ((i, j, s), (k, l, r) :: rest) =
            if i = k andalso j = l then (i, j, s orelse r) :: rest
            else if i < k orelse (i = k andalso j < l) then (i, j, s) :: (k, l, r) :: rest
            else (k, l, r) :: add ((i, j, s), rest)
      val joined = List.concat (List.map (fn (i, j, s) =>
        List.mapPartial (fn (k, l, r) => if j = k then SOME (i, l, s orelse r) else NONE) (#arcs b)) (#arcs a))
    in { from = #from a, to = #to b, arcs = List.foldl add [] joined } end

  (* [WHY] The number of composed calls can grow exponentially. *)
  val limit = 3000

  (* NONE: no chain of these calls goes on for ever. A chain that does repeats some composed call c = c c for ever
     (Lee, Jones, Ben-Amram, The size-change principle for program termination, 2001); if an argument gets
     strictly smaller at every c, it would get smaller for ever. *)
  fun endless (calls : Call list) : Call option =
    let
      fun bad (c : Call) =
        #from c = #to c andalso compose (c, c) = c andalso not (List.exists (fn (i, j, s) => s andalso i = j) (#arcs c))
      fun go (_, _, []) = NONE
        | go (n, known, c :: rest) =
            if List.exists (fn d => d = c) known then go (n, known, rest)
            else if bad c orelse n > limit then SOME c
            else go (n + 1, c :: known, List.mapPartial (fn d => if #to c = #from d then SOME (compose (c, d)) else NONE) calls @ rest)
      (* in order: composed with the call that passes every argument on *)
      fun start (c : Call) =
        let val last = List.foldl Int.max 0 (List.map #2 (#arcs c))
        in compose (c, { from = #to c, to = #to c, arcs = List.tabulate (last + 1, fn j => (j, j, false)) }) end
    in go (0, [], List.map start calls) end

  (* ---- answers ---- *)

  (* The groups of functions that call each other, the called ones first (Tarjan). *)
  fun groups (n : int, next : int -> int list) : int list list =
    let
      val index = Array.array (n, ~1) val low = Array.array (n, 0) val open' = Array.array (n, false)
      val count = ref 0 val stack = ref [] val out = ref []
      fun lower v k = if k < Array.sub (low, v) then Array.update (low, v, k) else ()
      fun visit v =
        (Array.update (index, v, !count); Array.update (low, v, !count); count := !count + 1;
         stack := v :: !stack; Array.update (open', v, true);
         List.app (fn w => if Array.sub (index, w) < 0 then (visit w; lower v (Array.sub (low, w)))
                           else if Array.sub (open', w) then lower v (Array.sub (index, w)) else ()) (next v);
         if Array.sub (low, v) = Array.sub (index, v) then
           let fun pop acc = case !stack of
                                 w :: rest => (stack := rest; Array.update (open', w, false); if w = v then w :: acc else pop (w :: acc))
                               | [] => acc
           in out := pop [] :: !out end
         else ())
    in
      List.app (fn v => if Array.sub (index, v) < 0 then visit v else ()) (List.tabulate (n, fn i => i));
      List.rev (!out)
    end

  fun answers (blocks : Block list) : (string * Answer) list =
    let
      val table = Vector.fromList (functions blocks)
      val size = Vector.length table
      fun find f = Option.map #1 (Vector.findi (fn (_, { name, ... } : Function) => name = f) table)
      fun isFunction f = isSome (find f)
      fun name i = #name (Vector.sub (table, i))
      fun clausesOf i = #clauses (Vector.sub (table, i))
      val calls = Vector.tabulate (size, fn i =>
        List.concat (List.map (fn (patterns, right) =>
          List.mapPartial (fn (g, args) => Option.map (fn j => (j, patterns, args)) (find g)) (uses right)) (clausesOf i)))
      fun next i = List.map #1 (Vector.sub (calls, i))
      val result = Array.array (size, Ends)
      (* a reason in the equations of the function i itself *)
      fun own i = List.mapPartial (fn (patterns, right) =>
        case computes isFunction patterns of
            SOME f => SOME ("a left side looks at the function " ^ f)
          | NONE =>
              let val kept = keptFunctions patterns
              in if List.exists (fn m => member m kept) (premises right) then SOME "it applies a function that is kept in data" else NONE end) (clausesOf i)
      fun decide group =
        let
          fun inside j = List.exists (fn k => k = j) group
          fun called i = List.mapPartial (fn j => if inside j then NONE else
            case Array.sub (result, j) of NotKnown _ => SOME ("it uses " ^ name j) | _ => NONE) (next i)
          val reasons = List.map (fn i => (i, own i @ called i)) group
          val recursive = List.concat (List.map (fn i =>
            List.mapPartial (fn (j, patterns, args) =>
              if inside j then SOME { from = i, to = j, arcs = arcs isFunction (patterns, args) } else NONE) (Vector.sub (calls, i))) group)
          val answer =
            case List.concat (List.map (fn (i, rs) => List.map (fn r => (i, r)) rs) reasons) of
                (i, r) :: _ => (fn j => if i = j then NotKnown r else
                  case List.find (fn (k, _) => k = j) reasons of SOME (_, r' :: _) => NotKnown r' | _ => NotKnown ("it uses " ^ name i))
              | [] => (case endless recursive of
                           NONE => (fn _ => Ends)
                         | SOME _ => (fn _ => NotKnown "it calls itself, and no argument is seen to get smaller every time"))
        in List.app (fn i => Array.update (result, i, answer i)) group end
      val _ = List.app decide (groups (size, next))
    in List.tabulate (size, fn i => (name i, Array.sub (result, i))) end

  (* The answers on the functions that the last of the files declares by computation rules, and on its constants without
     one. A constant is a function when a rule of its block begins with it. *)
  fun check (used : string list, text : string) : (string * Answer) list =
    let
      val files = ObtFiles.readAll (used @ [text])
      val found = answers (List.concat files)
      fun answer f = case List.find (fn (g, _) => g = f) found of SOME (_, a) => SOME a | NONE => NONE
      fun constant rules (c, _) =
        case answer c of
            SOME a => (c, a)
          | NONE => (c, if List.exists (fn { subject, ... } : Rule => List.exists (fn (f, _) => f = c) (uses subject)) rules
                        then NotKnown "a rule looks at it inside another function" else Assumed)
      fun declared (ConstBlock (typings, rules)) = List.map (constant rules) typings
        | declared (block as TypeBlock _) =
            List.mapPartial (fn f => Option.map (fn a => (f, a)) (answer f)) (distinct (List.map #1 (equations block)))
        | declared _ = []
      (* a symbol such as coe has rules in several blocks, and one answer *)
      fun once [] = [] | once ((f, a) :: rest) = (f, a) :: once (List.filter (fn (g, _) => g <> f) rest)
    in once (List.concat (List.map declared (List.last files))) end
end
