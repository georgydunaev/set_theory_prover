(**
  set_theory_prover/program/obt/obt_extract.ML
  Writes a theory file (.obt) as an SML program: every computation rule becomes a clause of a
  function, every abbreviation, theorem and schema a function of its parameters. The program runs
  on obt_runtime.ML.

  [WHY] The extractor knows no type, as the type checker knows none: the rules of the file say what
  computes. A symbol without a computation rule (an introduction form, a type, an axiom) stays as it
  is. The premises of a rule are not looked at here: the program is extracted only from a file the type checker accepts
  (obelisk extract), and obt_left_sides.ML refuses a rule whose left side does not show for which types it is.
  Language, method and differences from the type checker: obt_extract.ML.dev.md.
**)
structure ObtExtract =
struct
  open ObtTypeChecker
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

  (* [WHY] The escape \ddd for every character that is not plain: String.toString has short names for some
     of them, which the extractor of obt_type_checker.obt would have to list. *)
  fun quoteBytes (s : string) =
    "\"" ^ String.translate (fn c => if Char.isPrint c andalso c <> #"\"" andalso c <> #"\\" then str c
                                     else "\\" ^ StringCvt.padLeft #"0" 3 (Int.toString (ord c))) s ^ "\""

  fun quote (s : string) = "\"" ^ String.toString s ^ "\""
  fun list (items : string list) = "[" ^ String.concatWith ", " items ^ "]"

  (* the number k of (succ ... (succ 0)) *)
  fun numeral (Sym ("0", [])) : IntInf.int option = SOME 0
    | numeral (Sym ("succ", [([], t)])) = Option.map (fn k => k + 1) (numeral t)
    | numeral _ = NONE

  (* the bytes of a string literal, (implode (cons UChar8 (uchar8 b0 ...) ... (nil UChar8))) *)
  fun literal (defined : string -> bool) (t : Tm) : string option =
    let
      fun byte (bs, k) =
        case bs of
            [] => SOME (Char.chr k)
          | ([], Sym ("b0", [])) :: rest => byte (rest, 2 * k)
          | ([], Sym ("b1", [])) :: rest => byte (rest, 2 * k + 1)
          | _ => NONE
      fun bytes (Sym ("nil", [([], Sym ("UChar8", []))]), acc) = SOME (String.implode (List.rev acc))
        | bytes (Sym ("cons", [([], Sym ("UChar8", [])), ([], Sym ("uchar8", bs)), ([], rest)]), acc) =
            if length bs <> 8 then NONE
            else (case byte (bs, 0) of SOME c => bytes (rest, c :: acc) | NONE => NONE)
        | bytes _ = NONE
    in
      case t of
          Sym ("implode", [([], l)]) =>
            if List.exists defined ["implode", "cons", "nil", "uchar8", "b0", "b1"] then NONE else bytes (l, [])
        | _ => NONE
    end

  (* What the rules of a function do with one argument that they name: no rule needs it, a rule gives it
     as its value and no rule needs it otherwise, or a rule needs it in its right side.
     [WHY] An argument that is only given as the value is looked at once, by the tail call that ends the rule
     (ObtRuntime.forceTail): the program need not keep what it computes. Every other argument may be shared. *)
  datatype Use = Unused | Given | Kept

  fun useOf (u : Tm) (xs : string list, p : Tm) : Use =
    case (xs, p) of
        ([], Meta (m, [])) =>
          if List.exists (fn n => n = m) (metas u) then (case u of Meta (_, []) => Given | _ => Kept) else Unused
      | _ => Unused

  fun joinUse (Unused, v) = v
    | joinUse (Given, Kept) = Kept
    | joinUse (u, _) = u

  fun joinUses ([], vs) = vs
    | joinUses (us, []) = us
    | joinUses (u :: us, v :: vs) = joinUse (u, v) :: joinUses (us, vs)

  fun usesOf (rs : Rule list) : Use list =
    List.foldr (fn ({ subject = Sym (_, args), other = SOME u, ... } : Rule, vs) => joinUses (List.map (useOf u) args, vs)
                 | (_, vs) => vs) [] rs

  (* the word that makes the Th of an argument computed later (ObtRuntime) *)
  fun laterWord Given = "once" | laterWord _ = "delay"

  (* t is a value as it stands: a number, a string literal, or a symbol that no function computes with its
     arguments. (succ u) computes u, unless it is a number (ObtRuntime.succ). *)
  fun isForm (uses : string -> Use list option) (t : Tm) : bool =
    case t of
        Sym (f, args) => not (isSome (uses f))
                         andalso (case (f, args) of ("succ", [([], _)]) => isSome (numeral t) | _ => true)
      | _ => false

  (* the SML expression of type V for a term; `uses s`: what the function that computes s does with its
     arguments, NONE if no function computes s *)
  fun expr (uses : string -> Use list option) (t : Tm) : string =
    case t of
        Var x => "force " ^ varName x
      | Meta (m, []) => "force " ^ metaName m
      | Par (m, []) => "force " ^ metaName m
      | Meta (m, args) => "ap (force " ^ metaName m ^ ") " ^ list (List.map (thunk uses "delay") args)
      | Par (m, args) => "ap (force " ^ metaName m ^ ") " ^ list (List.map (thunk uses "delay") args)
      | Sym (f, args) =>
          (case (uses f, f, args) of
               (SOME us, _, _) => "(" ^ symbolName f ^ " " ^ list (arguments uses (us, args)) ^ ")"
             | (NONE, "0", []) => "N 0"
             | (NONE, "succ", [([], u)]) =>
                 (case numeral t of SOME k => "N " ^ IntInf.toString k | NONE => "succ (" ^ thunk uses "delay" u ^ ")")
             | _ =>
                 (case literal (isSome o uses) t of
                      SOME s => "S " ^ quoteBytes s
                    | NONE => "C (" ^ quote f ^ ", " ^ list (arguments uses ([], args)) ^ ")"))

  (* the SML expression of type Th: computed when it is looked at; `later` is delay or once.
     [WHY] A term that is a value is written with `now`: nothing is computed, and a list whose cells are all
     made is known to its end, so that ObtRuntime.knownString finds the string of it. *)
  and thunk uses (later : string) (t : Tm) : string =
    case t of
        Var x => varName x
      | Meta (m, []) => metaName m
      | Par (m, []) => metaName m
      | _ => if isForm uses t then "now (" ^ expr uses t ^ ")" else later ^ " (fn () => " ^ expr uses t ^ ")"

  and arguments _ (_, []) = []
    | arguments uses ([], a :: args) = argument uses "delay" a :: arguments uses ([], args)
    | arguments uses (u :: us, a :: args) = argument uses (laterWord u) a :: arguments uses (us, args)

  and argument uses later ([], t) = thunk uses later t
    | argument uses _ (xs, t) =
        (* [WHY] (x. y. (k x y)) is k. A program in passing style hands k on so at every step; a new
           function each time would be a chain as long as the steps, gone through when k is used. *)
        if direct (xs, t) then (case t of Meta (m, _) => metaName m | _ => raise ExtractError "argument") else
        "now (L (" ^ Int.toString (length xs) ^ ", fn xs => case xs of " ^ list (binderNames xs) ^ " => "
        ^ expr uses t ^ " | _ => raise Stuck \"arity\"))"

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
        (* a byte and a string are taken apart (ObtRuntime.apart) *)
        (if c = "implode" orelse c = "uchar8" then "(case apart (force " ^ x ^ ")" else "(case force " ^ x)
        ^ " of C (" ^ quote c ^ ", " ^ list ys ^ ") => " ^ render next rest body ^ " | _ => " ^ next ^ ", args))"
    | render next (Bind (m, x) :: rest) body = "let val " ^ metaName m ^ " = " ^ x ^ " in " ^ render next rest body ^ " end"
    | render next (Equal (m, x) :: rest) body = "(if same (" ^ metaName m ^ ", " ^ x ^ ") then " ^ render next rest body ^ " else " ^ next ^ ", args))"

  (* one computation rule: its value, or that of the call `next` if it does not apply *)
  fun clause uses (next : string) ({ subject, other, ... } : Rule) : string =
    case (subject, other) of
        (Sym (_, args), SOME u) =>
          let val xs = List.tabulate (length args, fn i => "a" ^ Int.toString i)
              (* a right side that is an argument gives its value by ObtRuntime.forceTail *)
              val body = case u of
                             Meta (m, []) => "forceTail " ^ metaName m
                           | Par (m, []) => "forceTail " ^ metaName m
                           | _ => expr uses u
          in "(case args of " ^ list xs ^ " => " ^ render next (argSteps (ref []) (ListPair.zip (xs, args))) body
             ^ " | _ => " ^ next ^ ", args))" end
      | _ => raise ExtractError "a computation rule whose left side is not a symbol"

  (* [WHY] Rules that compute on numbers one succ at a time, or on bytes one bit at a time: a symbol
     whose computation rules are these, up to its own name and the names of the premises, computes on
     unbounded integers, bytes and SML strings (ObtRuntime.native). The notation fixes 0, succ and the string literals, and the
     rules fix the value. In a pattern f is the symbol itself, and 'plus a symbol recognized as plus,
     which is before it in the list; any other symbol is itself. *)
  val patterns : (string * Rule list) list =
    List.map (fn (kind, text) =>
      case read ("Const f (m : Nat) (n : Nat) |- (f m n) : A ; Computation " ^ text ^ " End ;") of
          [ConstBlock (_, rules)] => (kind, rules)
        | _ => raise ExtractError "patterns")
      [("eq", "(f 0 0) =COMP= true : A ; (n : Nat) |- (f 0 (succ n)) =COMP= false : A ;\n"
              ^ "(m : Nat) |- (f (succ m) 0) =COMP= false : A ; (m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= (f m n) : A ;"),
       ("lt", "(n : Nat) |- (f 0 (succ n)) =COMP= true : A ; (f 0 0) =COMP= false : A ;\n"
              ^ "(m : Nat) |- (f (succ m) 0) =COMP= false : A ; (m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= (f m n) : A ;"),
       ("minus", "(m : Nat) |- (f m 0) =COMP= m : A ; (k : Nat) |- (f 0 (succ k)) =COMP= 0 : A ;\n"
                 ^ "(m : Nat) (k : Nat) |- (f (succ m) (succ k)) =COMP= (f m k) : A ;"),
       ("plus", "(n : Nat) |- (f 0 n) =COMP= n : A ; (m : Nat) (n : Nat) |- (f (succ m) n) =COMP= (succ (f m n)) : A ;"),
       ("times", "(n : Nat) |- (f 0 n) =COMP= 0 : A ; (m : Nat) (n : Nat) |- (f (succ m) n) =COMP= ('plus n (f m n)) : A ;"),
       ("andb", "(b : A) |- (f true b) =COMP= b : A ; (b : A) |- (f false b) =COMP= false : A ;"),
       ("ite", "(A : type) (a : A) (b : A) |- (f A true a b) =COMP= a : A ; (A : type) (a : A) (b : A) |- (f A false a b) =COMP= b : A ;"),
       ("bitValue", "(f b0) =COMP= 0 : A ; (f b1) =COMP= 1 : A ;"),
       ("shiftIn", "(n : Nat) (x : Bit) |- (f n x) =COMP= ('plus ('plus n n) ('bitValue x)) : A ;"),
       ("ord8", "(p : Bit) (q : Bit) (r : Bit) (s : Bit) (t : Bit) (u : Bit) (v : Bit) (w : Bit)\n"
                ^ "|- (f (uchar8 p q r s t u v w)) =COMP= ('shiftIn ('shiftIn ('shiftIn ('shiftIn ('shiftIn ('shiftIn ('shiftIn ('shiftIn 0 p) q) r) s) t) u) v) w) : A ;"),
       ("bitOf", "(n : Nat) (w : Nat) |- (f n w) =COMP= ('ite Bit ('lt n w) b0 b1) : A ;"),
       ("below", "(n : Nat) (w : Nat) |- (f n w) =COMP= ('ite Nat ('lt n w) n ('minus n w)) : A ;"),
       ("chr8", "(n : Nat) |- (f n) =COMP= (uchar8 ('bitOf n 128) ('bitOf ('below n 128) 64) ('bitOf ('below ('below n 128) 64) 32) ('bitOf ('below ('below ('below n 128) 64) 32) 16) ('bitOf ('below ('below ('below ('below n 128) 64) 32) 16) 8) ('bitOf ('below ('below ('below ('below ('below n 128) 64) 32) 16) 8) 4) ('bitOf ('below ('below ('below ('below ('below ('below n 128) 64) 32) 16) 8) 4) 2) ('bitOf ('below ('below ('below ('below ('below ('below ('below n 128) 64) 32) 16) 8) 4) 2) 1)) : A ;"),
       ("eqBytes", "(u : UChar8) (l : (List UChar8)) (v : UChar8) (m : (List UChar8))\n"
                   ^ "|- (f (cons UChar8 u l) (cons UChar8 v m)) =COMP= ('andb ('eq ('ord8 u) ('ord8 v)) (f l m)) : A ;\n"
                   ^ "(f (nil UChar8) (nil UChar8)) =COMP= true : A ;\n"
                   ^ "(u : UChar8) (l : (List UChar8)) |- (f (nil UChar8) (cons UChar8 u l)) =COMP= false : A ;\n"
                   ^ "(u : UChar8) (l : (List UChar8)) |- (f (cons UChar8 u l) (nil UChar8)) =COMP= false : A ;"),
       ("eqString", "(l : (List UChar8)) (m : (List UChar8)) |- (f (implode l) (implode m)) =COMP= ('eqBytes l m) : A ;"),
       ("orb", "(b : A) |- (f true b) =COMP= true : A ; (b : A) |- (f false b) =COMP= b : A ;"),
       ("ltBytes", "(f (nil UChar8) (nil UChar8)) =COMP= false : A ;\n"
                   ^ "(u : UChar8) (l : (List UChar8)) |- (f (nil UChar8) (cons UChar8 u l)) =COMP= true : A ;\n"
                   ^ "(u : UChar8) (l : (List UChar8)) |- (f (cons UChar8 u l) (nil UChar8)) =COMP= false : A ;\n"
                   ^ "(u : UChar8) (l : (List UChar8)) (v : UChar8) (m : (List UChar8))\n"
                   ^ "|- (f (cons UChar8 u l) (cons UChar8 v m)) =COMP= ('orb ('lt ('ord8 u) ('ord8 v)) ('andb ('eq ('ord8 u) ('ord8 v)) (f l m))) : A ;"),
       ("ltString", "(l : (List UChar8)) (m : (List UChar8)) |- (f (implode l) (implode m)) =COMP= ('ltBytes l m) : A ;"),
       ("codesBytes", "(f (nil Nat)) =COMP= (nil UChar8) : A ;\n"
                      ^ "(n : Nat) (l : (List Nat)) |- (f (cons Nat n l)) =COMP= (cons UChar8 ('chr8 n) (f l)) : A ;"),
       ("fromCodes", "(l : (List Nat)) |- (f l) =COMP= (implode ('codesBytes l)) : A ;"),
       ("charString", "(n : Nat) |- (f n) =COMP= (implode (cons UChar8 ('chr8 n) (nil UChar8))) : A ;"),
       ("append", "(A : type) (m : (List A)) |- (f A (nil A) m) =COMP= m : (List A) ;\n"
                  ^ "(A : type) (h : A) (t : (List A)) (m : (List A)) |- (f A (cons A h t) m) =COMP= (cons A h (f A t m)) : (List A) ;"),
       ("join", "(l : (List UChar8)) (m : (List UChar8)) |- (f (implode l) (implode m)) =COMP= (implode ('append UChar8 l m)) : A ;"),
       ("pack", "(f (nil Nat)) =COMP= (implode (nil UChar8)) : A ;\n"
                ^ "(n : Nat) (l : (List Nat)) |- (f (cons Nat n l)) =COMP= ('ite String ('lt n 256) ('join ('charString n) (f l)) (f l)) : A ;")]

  (* the patterns that ObtRuntime.native computes; the others are only part of them *)
  val nativeKinds = ["eq", "lt", "minus", "plus", "times", "ord8", "chr8", "eqString", "ltString", "fromCodes", "charString", "join", "pack"]

  (* [WHY] The symbols that ObtRuntime.native takes for introduction forms. If the file gives one of them
     computation rules, such as (succ (succ (succ n))) = n, a number is not the value by the rules. *)
  val forms = ["0", "succ", "true", "false", "b0", "b1", "uchar8", "nil", "cons", "implode"]

  (* the rule r of g is the rule p of f, with g for f and the premises renamed one to one; `known`:
     the symbols recognized so far, with their patterns *)
  fun alike (known : (string * string) list) (g : string) (p : Rule, r : Rule) : bool =
    let
      val pairs = ref ([] : (string * string) list)
      fun rename (m, n) =
        case (List.find (fn (a, _) => a = m) (!pairs), List.find (fn (_, b) => b = n) (!pairs)) of
            (NONE, NONE) => (pairs := (m, n) :: !pairs; true)
          | (SOME (_, b), SOME (a, _)) => a = m andalso b = n
          | _ => false
      fun symbol (a, b) =
        if a = "f" then b = g
        else b <> g andalso (if String.isPrefix "'" a then List.exists (fn (h, kind) => h = b andalso "'" ^ kind = a) known
                             else a = b)
      fun go (Sym (a, xs), Sym (b, ys)) =
            symbol (a, b) andalso length xs = length ys
            andalso ListPair.all (fn ((xs', t), (ys', u)) => null xs' andalso null ys' andalso go (t, u)) (xs, ys)
        | go (Meta (m, []), Meta (n, [])) = rename (m, n)
        | go _ = false
    in
      case (p, r) of
          ({ subject = s, other = SOME u, ... }, { subject = s', other = SOME u', ... }) => go (s, s') andalso go (u, u')
        | _ => false
    end

  (* [WHY] The value of a defined name is that of its body, so no value has the form that such a left side looks for. *)
  fun looksFor (isBody : string -> bool) (f : string) ({ subject, ... } : Rule) : unit =
    case List.find isBody (innerSymbols subject) of
        SOME g => raise ExtractError ("the left side of a rule for " ^ f ^ " looks for " ^ g ^ ", which is computed to its definition")
      | NONE => ()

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

  (* the symbols whose rules are those of a pattern, with its name *)
  fun recognized (defs : (string * Definition) list) : (string * string) list =
    List.foldl
      (fn ((kind, ps), known) =>
        List.mapPartial
          (fn (g, Rules rs) =>
                if length ps = length rs andalso ListPair.all (alike known g) (ps, rs) then SOME (g, kind) else NONE
            | _ => NONE) defs @ known)
      [] patterns

  fun symbols (t : Tm) : string list =
    case t of
        Var _ => []
      | Sym (f, args) => f :: List.concat (List.map (symbols o #2) args)
      | Meta (_, ts) => List.concat (List.map symbols ts)
      | Par (_, ts) => List.concat (List.map symbols ts)

  (* the symbols on the right sides of a definition: the functions that its function calls are among them *)
  fun called (Rules rs) = List.concat (List.map (fn { other = SOME u, ... } : Rule => symbols u | _ => []) rs)
    | called (Body (_, t)) = symbols t

  (* The SML program of definitions: a structure `name` with a function for every defined symbol,
     and `values`, the closed terms `terms` computed (a label and a term). *)
  fun written (name : string) (defs : (string * Definition) list) (terms : (string * Tm) list) : string =
    let
      val table = List.map (fn (n, Rules rs) => (n, usesOf rs) | (n, Body _) => (n, [])) defs
      fun isBody s = List.exists (fn (n, Body _) => n = s | _ => false) defs
      fun uses s = Option.map #2 (List.find (fn (n, _) => n = s) table)
      val natives = List.filter (fn (_, kind) => List.exists (fn k => k = kind) nativeKinds)
                      (if List.exists (isSome o uses) forms then [] else recognized defs)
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
                    let val text = clause uses (call (i + 1)) r before looksFor isBody s r
                    in Int.toString i ^ " => " ^ text ^ "\n    | " ^ alternatives (i + 1, rest) end
            in
              name ^ " (args : Th list) : V =\n"
              ^ (case List.find (fn (g, _) => g = s) natives of
                     SOME (_, kind) => "    case native " ^ quote kind ^ " args of SOME v => v | NONE =>\n"
                   | NONE => "")
              ^ "    " ^ call 0 ^ ", args)\n  and " ^ name ^ "' (i : int, args : Th list) : V =\n    case i of\n      "
              ^ alternatives (0, rs)
            end
        | function (s, Body (ps, body)) =
            symbolName s ^ " (xs : Th list) : V = case xs of " ^ list (List.map (metaName o #name) ps) ^ " => " ^ expr uses body ^ "\n"
            ^ "  | _ => raise Stuck " ^ quote ("the arguments of " ^ s)
      (* [WHY] The functions stand in groups `fun ... and ...`, each after those it calls: the back end of CakeML does not finish
         one group of hundreds of functions. A theory file declares a symbol before it uses it, so its order is kept, and a
         group ends where no function so far calls a later one. `reach`: the number of the last function called so far. *)
      val numbered = ListPair.zip (List.map #1 defs, List.tabulate (length defs, fn i => i))
      fun position s = Option.map #2 (List.find (fn (n, _) => n = s) numbered)
      fun texts (_, _, []) = []
        | texts (i, reach, (n, d) :: rest) =
            let val text = (if reach < i then "  fun " else "  and ") ^ function (n, d) ^ "\n"
            in text :: texts (i + 1, List.foldl Int.max reach (List.mapPartial position (called d)), rest) end
      val functions = String.concat (texts (0, ~1, defs))
      val values =
        "  val values = " ^ list (List.map (fn (l, t) => "(" ^ quote l ^ ", fn () => " ^ expr uses t ^ ")") terms) ^ "\n"
    in
      "(* Written by obt_extract.ML from a theory file; runs on obt_runtime.ML. *)\n"
      ^ "structure " ^ name ^ " =\nstruct\n  open ObtRuntime\n" ^ functions ^ values ^ "end\n"
    end

  (* the program of a whole theory file *)
  fun program (name : string) (blocks : Block list) (terms : (string * Tm) list) : string =
    written name (definitions blocks) terms

  (* the definitions that the symbols `entries` need, in the order of the file.
     [WHY] The symbols of both sides of a rule count, so that `recognized` finds here every function of them that it finds in the
     whole file. *)
  fun needed (entries : string list) (defs : (string * Definition) list) : (string * Definition) list =
    let
      fun mentioned (Rules rs) = List.concat (List.map (fn { subject, other, ... } => symbols subject @ (case other of SOME u => symbols u | NONE => [])) rs)
        | mentioned (Body (_, t)) = symbols t
      fun go ([], found) = found
        | go (f :: rest, found) =
            if List.exists (fn g => g = f) found then go (rest, found)
            else case List.find (fn (n, _) => n = f) defs of
                     SOME (_, d) => go (mentioned d @ rest, f :: found)
                   | NONE => go (rest, found)
      val found = go (entries, [])
    in List.filter (fn (n, _) => List.exists (fn g => g = n) found) defs end

  (* the program of the definitions of a theory file that the symbols `entries` and the terms need *)
  fun programOf (entries : string list) (name : string) (blocks : Block list) (terms : (string * Tm) list) : string =
    written name (needed (entries @ List.concat (List.map (symbols o #2) terms)) (definitions blocks)) terms
end
