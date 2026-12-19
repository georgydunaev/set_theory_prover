(**
  set_theory_prover/program/obt/obt_extract.ML
  Writes a theory file (.obt) as an SML program: every computation rule becomes a clause of a
  function, every abbreviation, theorem and schema a function of its parameters. The program runs
  on obt_runtime.ML.

  [WHY] The extractor knows no type, as the checker knows none: the rules of the file say what
  computes. A symbol without a computation rule (an introduction form, a type, an axiom) stays as it
  is. The program is extracted only from a file the checker accepts (obelisk extract), so a rule is
  applied only to arguments of the types its premises name, and the premises are not looked at here.
  Language, method and differences from the checker: obt_extract.ML.dev.md.
**)
structure ObtExtract =
struct
  open ObtChecker
  exception ExtractError of string

  (* [WHY] A name of a theory file may hold any character; the SML name holds letters, digits
     and _ only, and two names never give the same SML name: each other character, _ too, is
     written as _ with its code and _. *)
  fun mangle (s : string) : string =
    String.translate (fn c => if Char.isAlphaNum c then str c else "_" ^ Int.toString (ord c) ^ "_") s
  fun symbolName s = "s_" ^ mangle s
  fun varName x = "v_" ^ mangle x
  fun metaName m = "m_" ^ mangle m

  (* the names that one argument binds; a name that a later one hides gets a name no term uses *)
  fun binderNames (xs : string list) : string list =
    let
      fun go (_, []) = []
        | go (i, x :: rest) =
            (if List.exists (fn y => y = x) rest then "hidden" ^ Int.toString i else varName x) :: go (i + 1, rest)
    in go (0, xs) end

  fun quote (s : string) = "\"" ^ String.toString s ^ "\""
  fun list (items : string list) = "[" ^ String.concatWith ", " items ^ "]"

  (* the number k of (succ ... (succ 0)) *)
  fun numeral (Sym ("0", [])) = SOME 0
    | numeral (Sym ("succ", [([], t)])) = Option.map (fn k => k + 1) (numeral t)
    | numeral _ = NONE

  (* the SML expression of type V for a term; `defined s`: s is computed by a function *)
  fun expr (defined : string -> bool) (t : Tm) : string =
    case t of
        Var x => "force " ^ varName x
      | Meta (m, []) => "force " ^ metaName m
      | Par (m, []) => "force " ^ metaName m
      | Meta (m, args) => "ap (force " ^ metaName m ^ ") " ^ list (List.map (thunk defined) args)
      | Par (m, args) => "ap (force " ^ metaName m ^ ") " ^ list (List.map (thunk defined) args)
      | Sym ("0", []) => if defined "0" then "(" ^ symbolName "0" ^ " [])" else "N 0"
      | Sym ("succ", [([], u)]) =>
          if defined "succ" then "(" ^ symbolName "succ" ^ " [" ^ thunk defined u ^ "])"
          else (case numeral t of SOME k => "N " ^ Int.toString k | NONE => "succ (" ^ thunk defined u ^ ")")
      | Sym (f, args) =>
          let val items = list (List.map (argument defined) args)
          in if defined f then "(" ^ symbolName f ^ " " ^ items ^ ")"
             else "C (" ^ quote f ^ ", " ^ items ^ ")" end

  (* the SML expression of type Th: computed when it is looked at *)
  and thunk defined (t : Tm) : string =
    case t of
        Var x => varName x
      | Meta (m, []) => metaName m
      | Par (m, []) => metaName m
      | _ => "delay (fn () => " ^ expr defined t ^ ")"

  and argument defined ([], t) = thunk defined t
    | argument defined (xs, t) =
        (* [WHY] (x. y. (k x y)) is k. A program in passing style hands k on so at every step; a new
           function each time would be a chain as long as the steps, gone through when k is used. *)
        if direct (xs, t) then (case t of Meta (m, _) => metaName m | _ => raise ExtractError "argument") else
        "now (L (" ^ Int.toString (length xs) ^ ", fn " ^ list (binderNames xs) ^ " => "
        ^ expr defined t ^ " | _ => raise Stuck \"arity\"))"

  (* The tests of a left side, from left to right: the Th named x has the symbol c with the
     arguments ys; the premise m is the Th x; the premise m, already bound, is equal to the Th x. *)
  datatype Step = Form of string * string * string list | Bind of string * string | Equal of string * string

  (* [WHY] A premise that occurs twice on the left side asks that the two arguments be equal: the
     rule (u : Level) |- (max u u) = u does not apply to (max 1 2). The program compares the values
     (ObtRuntime.same), which it can do for data and not for functions. *)
  fun steps (bound : string list ref) (x : string, p : Tm) : Step list =
    case p of
        Par (m, []) => steps bound (x, Meta (m, []))
      | Meta (m, []) =>
          if List.exists (fn y => y = m) (!bound) then [Equal (m, x)] else (bound := m :: !bound; [Bind (m, x)])
      | Sym (c, args) =>
          let val ys = List.tabulate (length args, fn i => x ^ "_" ^ Int.toString i)
          in Form (x, c, ys) :: argSteps bound (ListPair.zip (ys, args)) end
      | _ => raise ExtractError "the left side has a form that is not a pattern"

  (* an argument (x1. ... xk. (m x1 ... xk)) binds m to a function of k arguments *)
  and argSteps bound [] = []
    | argSteps bound ((y, (xs, p)) :: rest) =
        let
          val p' = case p of
                       Meta (m, us) => if ListPair.allEq (fn (x, Var z) => x = z | _ => false) (xs, us) then Meta (m, [])
                                       else raise ExtractError ("the argument of " ^ m ^ " on the left side is not its bound names")
                     | Par (m, us) => if ListPair.allEq (fn (x, Var z) => x = z | _ => false) (xs, us) then Meta (m, [])
                                      else raise ExtractError ("the argument of " ^ m ^ " on the left side is not its bound names")
                     | _ => if null xs then p else raise ExtractError "a pattern under a binder"
          val here = steps bound (y, p')
        in here @ argSteps bound rest end

  (* the SML expression of type V that makes the tests and then gives body; when one fails, that of the
     call `next`, which lacks its last argument *)
  fun render _ [] body = body
    | render next (Form (x, "0", []) :: rest) body =
        "(if isZero (force " ^ x ^ ") then " ^ render next rest body ^ " else " ^ next ^ ", args))"
    | render next (Form (x, "succ", [y]) :: rest) body =
        "(case predecessor (force " ^ x ^ ") of SOME " ^ y ^ " => " ^ render next rest body ^ " | NONE => " ^ next ^ ", args))"
    | render next (Form (x, c, ys) :: rest) body =
        "(case force " ^ x ^ " of C (" ^ quote c ^ ", " ^ list ys ^ ") => " ^ render next rest body ^ " | _ => " ^ next ^ ", args))"
    | render next (Bind (m, x) :: rest) body = "let val " ^ metaName m ^ " = " ^ x ^ " in " ^ render next rest body ^ " end"
    | render next (Equal (m, x) :: rest) body = "(if same (" ^ metaName m ^ ", " ^ x ^ ") then " ^ render next rest body ^ " else " ^ next ^ ", args))"

  (* one computation rule: its value, or that of the call `next` if it does not apply *)
  fun clause defined (next : string) ({ subject, other, ... } : Rule) : string =
    case (subject, other) of
        (Sym (_, args), SOME u) =>
          let val xs = List.tabulate (length args, fn i => "a" ^ Int.toString i)
              (* a right side that is an argument is computed by a tail call (ObtRuntime.forceTail) *)
              val body = case u of
                             Meta (m, []) => "forceTail " ^ metaName m
                           | Par (m, []) => "forceTail " ^ metaName m
                           | _ => expr defined u
          in "(case args of " ^ list xs ^ " => " ^ render next (argSteps (ref []) (ListPair.zip (xs, args))) body
             ^ " | _ => " ^ next ^ ", args))" end
      | _ => raise ExtractError "a computation rule whose left side is not a symbol"

  (* [WHY] Rules that compute on numbers one succ at a time: a symbol whose computation rules are
     these, up to its own name and the names of the premises, computes on integers
     (ObtRuntime.native). The notation fixes 0 and succ, and the rules fix the value on numbers. *)
  val arithmetic : (string * Rule list) list =
    List.map (fn (kind, text) =>
      case read ("Const f (m : Nat) (n : Nat) |- (f m n) : A ; Computation " ^ text ^ " End ;") of
          [ConstBlock (_, rules)] => (kind, rules)
        | _ => raise ExtractError "arithmetic")
      [("eq", "(f 0 0) =COMP= true : A ; (n : Nat) |- (f 0 (succ n)) =COMP= false : A ;\n"
              ^ "(m : Nat) |- (f (succ m) 0) =COMP= false : A ; (m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= (f m n) : A ;"),
       ("lt", "(n : Nat) |- (f 0 (succ n)) =COMP= true : A ; (f 0 0) =COMP= false : A ;\n"
              ^ "(m : Nat) |- (f (succ m) 0) =COMP= false : A ; (m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= (f m n) : A ;"),
       ("minus", "(m : Nat) |- (f m 0) =COMP= m : A ; (k : Nat) |- (f 0 (succ k)) =COMP= 0 : A ;\n"
                 ^ "(m : Nat) (k : Nat) |- (f (succ m) (succ k)) =COMP= (f m k) : A ;"),
       ("plus", "(n : Nat) |- (f 0 n) =COMP= n : A ; (m : Nat) (n : Nat) |- (f (succ m) n) =COMP= (succ (f m n)) : A ;")]

  (* the rule r of g is the rule p of f, with g for f and the premises renamed one to one *)
  fun alike (g : string) (p : Rule, r : Rule) : bool =
    let
      val pairs = ref ([] : (string * string) list)
      fun rename (m, n) =
        case (List.find (fn (a, _) => a = m) (!pairs), List.find (fn (_, b) => b = n) (!pairs)) of
            (NONE, NONE) => (pairs := (m, n) :: !pairs; true)
          | (SOME (_, b), SOME (a, _)) => a = m andalso b = n
          | _ => false
      fun go (Sym (a, xs), Sym (b, ys)) =
            (a = "f") = (b = g) andalso (a = "f" orelse a = b) andalso length xs = length ys
            andalso ListPair.all (fn ((xs', t), (ys', u)) => null xs' andalso null ys' andalso go (t, u)) (xs, ys)
        | go (Meta (m, []), Meta (n, [])) = rename (m, n)
        | go _ = false
    in
      case (p, r) of
          ({ subject = s, other = SOME u, ... }, { subject = s', other = SOME u', ... }) => go (s, s') andalso go (u, u')
        | _ => false
    end

  fun arithmeticKind (g : string) (rs : Rule list) : string option =
    Option.map #1 (List.find (fn (_, ps) => length ps = length rs andalso ListPair.all (alike g) (ps, rs)) arithmetic)

  datatype Definition =
      Rules of Rule list                      (* computation rules, in the order of the file *)
    | Body of Premise list * Tm               (* parameters and body *)

  fun definitions (blocks : Block list) : (string * Definition) list =
    let
      fun root ({ subject = Sym (f, _), ... } : Rule) = f
        | root _ = raise ExtractError "a computation rule whose left side is not a symbol"
      fun add (name, d) defs =
        case (List.find (fn (n, _) => n = name) defs, d) of
            (NONE, _) => defs @ [(name, d)]
          | (SOME (_, Rules rs), Rules rs') =>
              List.map (fn (n, e) => if n = name then (n, Rules (rs @ rs')) else (n, e)) defs
          | _ => raise ExtractError (name ^ " is defined twice")
      fun rules rs defs = List.foldl (fn (r, ds) => add (root r, Rules [r]) ds) defs rs
      fun block (TypeBlock (_, sections), defs) =
            List.foldl (fn ((s, rs), ds) => if s = "Computation" then rules rs ds else ds) defs sections
        | block (ConstBlock (_, rs), defs) = rules rs defs
        | block (TheoremBlock (name, _, proof), defs) = add (name, Body ([], proof)) defs
        | block (SchemaBlock (name, ps, _, proof), defs) = add (name, Body (ps, proof)) defs
        | block (AbbrevBlock (_, name, ps, _, body), defs) = add (name, Body (ps, body)) defs
        | block (AxiomBlock _, defs) = defs
    in List.foldl block [] blocks end

  (* The SML program of a theory file: a structure `name` with a function for every defined symbol,
     and `values`, the closed terms `terms` computed (a label and a term). *)
  fun program (name : string) (blocks : Block list) (terms : (string * Tm) list) : string =
    let
      val defs = definitions blocks
      fun defined s = List.exists (fn (n, _) => n = s) defs
      (* [WHY] name' (i, args) is the value by the rules from number i on, and a rule that does not apply calls it
         with the next number. A list of the rules as functions would be made anew at every call; and a
         function for each rule, which is not recursive, Poly/ML copies into every place that calls it, so
         that the code grows exponentially with the rules. *)
      fun function (s, Rules rs) =
            let
              val name = symbolName s
              fun call i = name ^ "' (" ^ Int.toString i
              fun alternatives (_, []) = "_ => C (" ^ quote s ^ ", args)"
                | alternatives (i, r :: rest) =
                    Int.toString i ^ " => " ^ clause defined (call (i + 1)) r ^ "\n    | " ^ alternatives (i + 1, rest)
            in
              name ^ " (args : Th list) : V =\n"
              ^ (case arithmeticKind s rs of
                     SOME kind => "    case native " ^ quote kind ^ " args of SOME v => v | NONE =>\n"
                   | NONE => "")
              ^ "    " ^ call 0 ^ ", args)\n  and " ^ name ^ "' (i : int, args : Th list) : V =\n    case i of\n      "
              ^ alternatives (0, rs)
            end
        | function (s, Body (ps, body)) =
            symbolName s ^ " " ^ list (List.map (metaName o #name) ps) ^ " : V = " ^ expr defined body ^ "\n"
            ^ "  | " ^ symbolName s ^ " _ = raise Stuck " ^ quote ("the arguments of " ^ s)
      val functions =
        case defs of
            [] => ""
          | _ => "  fun " ^ String.concatWith "\n  and " (List.map function defs) ^ "\n"
      val values =
        "  val values = " ^ list (List.map (fn (l, t) => "(" ^ quote l ^ ", fn () => " ^ expr defined t ^ ")") terms) ^ "\n"
    in
      "(* Written by obt_extract.ML from a theory file; runs on obt_runtime.ML. *)\n"
      ^ "structure " ^ name ^ " =\nstruct\n  open ObtRuntime\n" ^ functions ^ values ^ "end\n"
    end
end
