(**
  set_theory_prover/program/experiments/obt_extract_typed.ML
  An experiment (#8455), not used by ./obelisk: writes a theory file as an SML program with SML types, beside
  obt/obt_extract.ML, whose programs know the one type ObtRuntime.V. Arguments stay lazy.

  [WHY] The types come from the typing rules that the file declares, and SML checks the program again: a
  mistake here is a type error of the program, not a wrong value of another type.
  Language, method, how to measure: obt_extract_typed.ML.dev.md.
**)
structure ObtExtractTyped =
struct
  open ObtTypeChecker
  (* the reason why a definition has no SML type *)
  exception Untyped of string

  (* What is done besides typing, each a switch so that it can be measured on its own.
     inline: a selector such as ite is written as a case where it is called, so its branches are no functions;
             the numbers of eq, lt, plus and minus are computed in place, as these functions look at both.
     tree:   the rules of a function are one tree of cases; otherwise they are tried one after the other, as
             ObtExtract does, and a rule that does not apply calls the next one. *)
  type Options = { inline : bool, tree : bool }

  datatype Ty = TV of string | TD of string * Ty list | TF of Ty list * Ty
  (* an argument: a type, which the program leaves out; a value, or a function of the names that it binds *)
  datatype Arg = Type of string | Value of Ty | Function of Ty list * Ty
  type Data = { name : string, params : int, cons : (string * Arg list) list }
  type Signature = { args : Arg list, result : Ty }

  fun find x l = Option.map #2 (List.find (fn (y, _) => y = x) l)
  fun member x l = List.exists (fn y => y = x) l
  val commas = String.concatWith ", "
  fun tuple [x] = "(" ^ x ^ ")" | tuple xs = "(" ^ commas xs ^ ")"
  fun number (_, []) = [] | number (i, x :: xs) = (i, x) :: number (i + 1, xs)

  (* ==== types ==== *)

  (* `datas`: the names of the typed data types with their number of parameters; `vars`: the names of types *)
  fun ty (datas : (string * int) list) (vars : string list) (t : Tm) : Ty =
    case t of
        Meta (a, []) => if member a vars then TV a else raise Untyped ("the type " ^ show t)
      | Par (a, []) => ty datas vars (Meta (a, []))
      | Sym (d, args) =>
          (case find d datas of
               SOME n => if length args = n andalso List.all (null o #1) args then TD (d, List.map (ty datas vars o #2) args)
                         else raise Untyped ("the type " ^ show t)
             | NONE => raise Untyped ("the type " ^ show t))
      | _ => raise Untyped ("the type " ^ show t)

  fun instance (s : (string * Ty) list) t =
    case t of
        TV a => getOpt (find a s, t)
      | TD (d, ts) => TD (d, List.map (instance s) ts)
      | TF (ts, u) => TF (List.map (instance s) ts, instance s u)

  fun isSort t = case t of Sym ("type", []) => true | _ => false

  (* the arguments of the subject of a typing rule, each a premise as it is *)
  fun arguments datas (premises : Premise list) (args : (string list * Tm) list) : Arg list =
    let
      val vars = List.mapPartial (fn { name, params, ty } => if null params andalso isSort ty then SOME name else NONE) premises
      fun arg (xs, p) =
        let
          val m = case p of Meta (m, _) => m | Par (m, _) => m | _ => raise Untyped "an argument of the typing rule is no premise"
          val { params, ty = a, ... } =
            case List.find (fn (q : Premise) => #name q = m) premises of SOME q => q | NONE => raise Untyped ("no premise " ^ m)
        in
          if length xs <> length params then raise Untyped ("the argument " ^ m)
          else case params of
                   [] => if isSort a then Type m else Value (ty datas vars a)
                 | _ => if isSort a then raise Untyped ("a family of types, " ^ m)
                        else Function (List.map (ty datas vars o #2) params, ty datas vars a)
        end
    in List.map arg args end

  fun typeNames args = List.mapPartial (fn Type a => SOME a | _ => NONE) args

  fun signature' datas ({ premises, subject, ty = a, ... } : Rule) : Signature =
    case subject of
        Sym (_, args) =>
          let val args' = arguments datas premises args
          in { args = args', result = ty datas (typeNames args') a } end
      | _ => raise Untyped "the typing rule is of no symbol"

  (* The data types: formed from types alone, and every introduction form gives (T A1 ... An) for different names Ai.
     `datas`: those that are supposed to be typed. *)
  fun data datas (T, n, intros : Rule list) : Data =
    let
      fun intro ({ premises, subject = Sym (c, args), ty = Sym (_, params), ... } : Rule) =
            let
              val names = List.map (fn ([], Meta (a, [])) => a | _ => raise Untyped (T ^ " is indexed: " ^ c)) params
              val args' = arguments datas premises args
              fun index (a, i, b :: bs) = if a = b then "p" ^ Int.toString i else index (a, i + 1, bs)
                | index (a, _, []) = raise Untyped (c ^ " holds the type " ^ a)
              fun rename (TV a) = TV (index (a, 0, names))
                | rename (TD (d, ts)) = TD (d, List.map rename ts)
                | rename (TF (ts, t)) = TF (List.map rename ts, rename t)
              fun repeated [] = false | repeated (x :: xs) = member x xs orelse repeated xs
              val _ = if repeated names orelse length names <> n then raise Untyped (T ^ " is indexed: " ^ c) else ()
              val _ = if List.all (fn a => member a (typeNames args')) names then () else raise Untyped (c ^ " does not name its types")
            in (c, List.map (fn Type a => Type (index (a, 0, names)) | Value t => Value (rename t)
                              | Function (ts, t) => Function (List.map rename ts, rename t)) args') end
        | intro _ = raise Untyped (T ^ ": an introduction rule")
    in { name = T, params = n, cons = List.map intro intros } end

  (* the data types that ObtTypedRuntime gives a representation of its own, if they are declared in this form *)
  val standard : (string * (string * Data)) list =
    let val p = TV "p0" val bit = Value (TD ("Bit", []))
        fun d (n, k, cs) = { name = n, params = k, cons = cs }
    in [("Bool", ("bool", d ("Bool", 0, [("true", []), ("false", [])]))),
        ("Nat", ("Nat", d ("Nat", 0, [("0", []), ("succ", [Value (TD ("Nat", []))])]))),
        ("Bit", ("Bit", d ("Bit", 0, [("b0", []), ("b1", [])]))),
        ("UChar8", ("UChar8", d ("UChar8", 0, [("uchar8", [bit, bit, bit, bit, bit, bit, bit, bit])]))),
        ("List", ("List", d ("List", 1, [("nil", [Type "p0"]), ("cons", [Type "p0", Value p, Value (TD ("List", [p]))])]))),
        ("String", ("String", d ("String", 0, [("implode", [Value (TD ("List", [TD ("UChar8", [])]))])])))]
    end
  fun isStandard (d : Data) = case find (#name d) standard of SOME (_, e) => d = e | NONE => false

  fun namesOf t = case t of TV _ => [] | TD (d, ts) => d :: List.concat (List.map namesOf ts) | TF (ts, u) => List.concat (List.map namesOf (u :: ts))
  fun held ({ cons, ... } : Data) =
    List.concat (List.map (fn (_, args) => List.concat (List.map (fn Type _ => [] | Value t => namesOf t | Function (ts, t) => namesOf (TF (ts, t))) args)) cons)

  (* The declarations of a file: typed data types, typed signatures, and the reasons for what is not typed. *)
  fun declarations (blocks : Block list) =
    let
      fun rulesOf wanted = List.concat (List.map (fn TypeBlock (_, ss) => List.concat (List.map #2 (List.filter (fn (s, _) => member s wanted) ss)) | _ => []) blocks)
      val computed = List.map #1 (ObtExtract.definitions blocks)
      val formed = List.mapPartial (fn { subject = Sym (T, args), ... } : Rule => SOME (T, length args) | _ => NONE) (rulesOf ["Formation"])
      fun intros T = List.filter (fn { ty = Sym (S, _), ... } : Rule => S = T | _ => false) (rulesOf ["Introduction"])
      (* [WHY] The greatest set of types that hold only one another: take out what is not typed until nothing changes. *)
      fun typedData (supposed, why) =
        let
          fun try (T, n) =
            (if length (List.filter (fn (S, _) => S = T) formed) > 1 then raise Untyped (T ^ " has several formation rules") else ();
             if member T computed orelse List.exists (fn { subject = Sym (c, _), ... } : Rule => member c computed | _ => true) (intros T)
             then raise Untyped (T ^ " computes") else ();
             (SOME (data supposed (T, n, intros T)), NONE)) handle Untyped w => (NONE, SOME (T, w))
          val tried = List.map try supposed
          val made = List.mapPartial #1 tried
          (* [WHY] ObtRuntime represents numbers, bytes and strings in its own way, whatever type has these forms: with
             another declaration than the standard one, or of a type that it holds, they are left to it. *)
          fun plain (d : Data) =
            if isStandard d then List.all (fn T => List.exists (fn e => #name e = T andalso isStandard e) made) (held d)
            else not (List.exists (fn (c, _) => member c ["0", "succ", "uchar8", "implode"]) (#cons d))
          val good = List.filter plain made
          val tried = tried @ List.map (fn d => (NONE, SOME (#name d, "it declares numbers, bytes or strings in another way"))) (List.filter (not o plain) made)
        in if length good = length supposed then (good, why)
           else typedData (List.map (fn { name, params, ... } => (name, params)) good, List.mapPartial #2 tried @ why) end
      val (datas, noData) = typedData (formed, [])
      val names = List.map (fn { name, params, ... } : Data => (name, params)) datas
      fun body (n, ps : Premise list, a) =
        [(n, { premises = ps, subject = Sym (n, List.map (fn { name, params, ... } => (List.map #1 params, Meta (name, List.map (Var o #1) params))) ps),
               other = NONE, ty = a } : Rule)]
      fun typings (ConstBlock (ts, _)) = ts
        | typings (TypeBlock (_, ss)) =
            List.concat (List.map (fn (s, rs) => if s = "Elimination" then List.mapPartial (fn r as { subject = Sym (f, _), ... } : Rule => SOME (f, r) | _ => NONE) rs else []) ss)
        | typings (TheoremBlock (n, a, _)) = body (n, [], a)
        | typings (SchemaBlock (n, ps, a, _)) = body (n, ps, a)
        | typings (AbbrevBlock (_, n, ps, SOME a, _)) = body (n, ps, a)
        | typings (AxiomBlock (n, ps, a)) = body (n, ps, a)
        | typings (AbbrevBlock _) = []
      val tried = List.map (fn (f, r) => (f, (SOME (signature' names r), "") handle Untyped w => (NONE, w))) (List.concat (List.map typings blocks))
    in
      { datas = datas, noData = noData,
        signatures = List.mapPartial (fn (f, (SOME s, _)) => SOME (f, s) | _ => NONE) tried,
        noSignature = List.mapPartial (fn (f, (NONE, w)) => SOME (f, w) | _ => NONE) tried }
    end

  (* ==== the names in SML ==== *)

  val standardForms = [("true", "true"), ("false", "false"), ("b0", "B0"), ("b1", "B1"), ("nil", "Nil"), ("cons", "Cons"),
                       ("implode", "Implode"), ("uchar8", "Bits")]

  (* What the writer knows: forms: an introduction form with its type and arguments; signatures; uses, natives and
     selectors: what ObtExtract.usesOf, ObtExtract.recognized and `selector` say of a function; universal: the functions without an SML type of their rules, which the
     structure Universal computes as ObtExtract writes them, on ObtRuntime.V; symbolic: the constants without
     computation rules, such as axioms, and all that reaches one.
     [WHY] Such a constant is a value of ObtRuntime.V, a symbol, and none of an SML type. *)
  type World = { options : Options, datas : Data list, forms : (string * (Data * Arg list)) list, signatures : (string * Signature) list,
                 uses : (string * ObtExtract.Use list) list, natives : (string * string) list,
                 selectors : (string * (int * (string * Tm) list * string option list)) list,
                 universal : string list, symbolic : string list }

  fun standardForm (w : World) c = case find c (#forms w) of SOME (d, _) => isStandard d | NONE => false
  fun formName w c =
    if standardForm w c then (case find c standardForms of SOME s => s | NONE => raise Untyped c) else "c_" ^ ObtExtract.mangle c
  fun typeName (w : World) T =
    case List.find (fn d : Data => #name d = T) (#datas w) of
        SOME d => if isStandard d then #1 (valOf (find T standard)) else "t_" ^ ObtExtract.mangle T
      | NONE => raise Untyped T

  fun tyText w t =
    case t of
        TV a => "'a_" ^ ObtExtract.mangle a
      | TD (d, []) => typeName w d
      | TD (d, ts) => "(" ^ commas (List.map (tyText w) ts) ^ ") " ^ typeName w d
      | TF (ts, u) => "(" ^ String.concatWith " * " (List.map (fn t => tyText w t ^ " Th") ts) ^ " -> " ^ tyText w u ^ ")"
  fun argText w a =
    case a of
        Type _ => NONE
      | Value t => SOME (tyText w t ^ " Th")
      | Function (ts, t) => SOME (tyText w (TF (ts, t)))

  (* ==== from SML types to the universal value and back ==== *)

  fun known (w : World) = List.map (fn { name, params, ... } : Data => (name, params)) (#datas w)

  (* the type t as a value of ObtRuntime.V, and the functions between it and ObtRuntime.V. `var a`: these three
     for a type variable. *)
  fun typeValue var t =
    case t of
        TV a => #1 (var a)
      | TD (d, ts) => "(ObtRuntime.now (ObtRuntime.C (" ^ ObtExtract.quote d ^ ", " ^ ObtExtract.list (List.map (typeValue var) ts) ^ ")))"
      | TF _ => raise Untyped "a type of functions as a value"
  fun conversion word var t =
    case t of
        TV a => (if word = "to" then #2 else #3) (var a)
      | TD (d, ts) => "(" ^ word ^ "_" ^ ObtExtract.mangle d ^ " (" ^ commas (List.map (converter var) ts) ^ "))"
      | TF _ => raise Untyped "a type of functions as a value"
  and converter var t = "(" ^ typeValue var t ^ ", " ^ conversion "to" var t ^ ", " ^ conversion "from" var t ^ ")"

  (* the SML function x (of a Function argument) as a Th of ObtRuntime, and back *)
  fun functionTo var (ts, t) x =
    let val xs = List.tabulate (length ts, fn i => "x" ^ Int.toString i)
    in "(ObtRuntime.now (ObtRuntime.L (" ^ Int.toString (length ts) ^ ", fn [" ^ commas xs ^ "] => " ^ conversion "to" var t ^ " (" ^ x ^ " "
       ^ tuple (ListPair.map (fn (y, u) => "argumentFrom " ^ conversion "from" var u ^ " " ^ y) (xs, ts)) ^ ") | _ => raise Stuck \"arity\")))" end
  fun functionFrom var (ts, t) x =
    let val xs = List.tabulate (length ts, fn i => "x" ^ Int.toString i)
    in "(fn " ^ tuple xs ^ " => " ^ conversion "from" var t ^ " (ObtRuntime.ap (ObtRuntime.force " ^ x ^ ") ["
       ^ commas (ListPair.map (fn (y, u) => "argumentTo " ^ conversion "to" var u ^ " " ^ y) (xs, ts)) ^ "]))" end

  fun none a = raise Untyped ("the type " ^ a ^ " is not known where it is needed as a value")

  (* the functions to_T and from_T of a data type that ObtTypedRuntime does not represent by itself *)
  fun conversions formName ({ name, params, cons } : Data) =
    let
      val own = List.tabulate (params, fn i => ("p" ^ Int.toString i, let val n = Int.toString i in ("t" ^ n, "to" ^ n, "from" ^ n) end))
      fun var a = valOf (find a own)
      val parameters = "(" ^ commas (List.map (fn (_, (a, b, c)) => "(" ^ commas [a, b, c] ^ ")") own) ^ ")"
      val T = ObtExtract.mangle name
      fun fields args = List.map (fn (i, a) => (a, "y" ^ Int.toString i)) (number (0, args))
      fun form (c, args) =
        formName c ^ (case List.filter (fn (Type _, _) => false | _ => true) (fields args) of [] => "" | xs => " " ^ tuple (List.map #2 xs))
      fun to (Type a, _) = #1 (var a)
        | to (Value t, x) = "argumentTo " ^ conversion "to" var t ^ " " ^ x
        | to (Function f, x) = functionTo var f x
      fun from (Type _, _) = NONE
        | from (Value t, x) = SOME ("argumentFrom " ^ conversion "from" var t ^ " " ^ x)
        | from (Function f, x) = SOME (functionFrom var f x)
      fun toCase (c, args) = form (c, args) ^ " => ObtRuntime.C (" ^ ObtExtract.quote c ^ ", [" ^ commas (List.map to (fields args)) ^ "])"
      fun fromCase (c, args) =
        "ObtRuntime.C (" ^ ObtExtract.quote c ^ ", [" ^ commas (List.map #2 (fields args)) ^ "]) => " ^ formName c
        ^ (case List.mapPartial from (fields args) of [] => "" | xs => " " ^ tuple xs)
      val bad = "_ => raise Stuck " ^ ObtExtract.quote ("no value of the type " ^ name)
    in "to_" ^ T ^ " " ^ parameters ^ " v = (case v of " ^ (case cons of [] => bad | _ => String.concatWith " | " (List.map toCase cons)) ^ ")\n"
       ^ "  and from_" ^ T ^ " " ^ parameters ^ " v = (case v of " ^ String.concatWith " | " (List.map fromCase cons @ [bad]) ^ ")" end

  (* ==== expressions ==== *)

  (* The place of a term: its value is wanted (Inside), or it is the value of the whole rule (Tail). *)
  datatype Place = Inside | Tail

  fun isValue (w : World) t =
    case t of
        Sym ("succ", [([], _)]) => if standardForm w "succ" then isSome (ObtExtract.numeral t) else true
      | Sym (c, _) => isSome (find c (#forms w))
      | _ => false

  (* the SML expression of the value of a term *)
  fun value (w : World) (place : Place) (t : Tm) : string =
    let
      fun name n = (case place of Tail => "forceTail " | Inside => "force ") ^ n
      fun applied m ts = "(" ^ ObtExtract.metaName m ^ " " ^ tuple (List.map (later w "delay") ts) ^ ")"
    in
      case t of
          Var x => "(" ^ name (ObtExtract.varName x) ^ ")"
        | Meta (m, []) => "(" ^ name (ObtExtract.metaName m) ^ ")"
        | Par (m, []) => value w place (Meta (m, []))
        | Meta (m, ts) => applied m ts
        | Par (m, ts) => applied m ts
        | Sym (f, args) =>
            (case (find f (#forms w), find f (#signatures w)) of
                 (SOME (_, kinds), _) => form w (f, kinds, args) t
               | (NONE, SOME s) => if member f (#symbolic w) then raise Untyped (f ^ " may give a constant without a computation rule") else
                                   if member f (#universal w) then universal w (f, s, args) else call w place (f, #args s, args)
               | (NONE, NONE) => raise Untyped ("it uses " ^ f))
    end

  and form w (c, kinds, args) t =
    case (standardForm w c, c, args) of
        (true, "0", _) => "(0 : Nat)"
      | (true, "succ", [(_, u)]) =>
          (case ObtExtract.numeral t of SOME k => "(" ^ IntInf.toString k ^ " : Nat)" | NONE => "(" ^ value w Inside u ^ " + 1)")
      | _ =>
          case (if c = "implode" andalso List.all (standardForm w) ["implode", "nil", "uchar8", "b0"] then ObtExtract.literal (fn _ => false) t else NONE) of
              SOME s => "(S " ^ ObtExtract.quoteBytes s ^ ")"
            | NONE => (case passed w (fn _ => "delay") (kinds, args) of
                           [] => formName w c
                         | xs => "(" ^ formName w c ^ " " ^ tuple xs ^ ")")

  and call (w : World) place (f, kinds, args) =
    let
      fun operation s = case args of [(_, a), (_, b)] => SOME ("(" ^ value w Inside a ^ s ^ value w Inside b ^ ")") | _ => NONE
      val inlined =
        if not (#inline (#options w)) then NONE else
        case (find f (#natives w), find f (#selectors w)) of
            (SOME "eq", _) => operation " = "
          | (SOME "lt", _) => operation " < "
          | (SOME "plus", _) => operation " + "
          | (SOME "minus", _) => Option.map (fn s => "(minusNat " ^ s ^ ")") (operation ", ")
          | (_, SOME (i, branches, names)) =>
              let
                fun argument m = case List.find (fn (n, _) => n = SOME m) (ListPair.zip (names, args)) of
                                     SOME (_, (_, a)) => a | NONE => raise Untyped f
                fun branch (c, u) = formName w c ^ " => "
                                    ^ (case u of Meta (m, _) => value w place (argument m) | Par (m, _) => value w place (argument m) | _ => value w place u)
              in SOME ("(case " ^ value w Inside (#2 (List.nth (args, i))) ^ " of " ^ String.concatWith " | " (List.map branch branches) ^ ")") end
          | _ => NONE
      val uses = getOpt (find f (#uses w), [])
      fun word i = if i < length uses then ObtExtract.laterWord (List.nth (uses, i)) else "delay"
    in
      case inlined of
          SOME s => s
        | NONE => "(" ^ ObtExtract.symbolName f ^ " " ^ tuple (passed w word (kinds, args)) ^ ")"
    end

  (* a call of the structure Universal *)
  and universal w (f, { args = kinds, result }, args) =
    let
      val _ = if length kinds = length args then () else raise Untyped "the number of arguments"
      val types = List.mapPartial (fn (Type a, (_, t)) => SOME (a, ty (known w) (metas t) t) | _ => NONE) (ListPair.zip (kinds, args))
      fun argument (Type a, _) = typeValue none (instance types (TV a))
        | argument (Value t, (_, u)) = "(argumentTo " ^ conversion "to" none (instance types t) ^ " (" ^ later w "delay" u ^ "))"
        | argument (Function (ts, t), (xs, u)) = functionTo none (List.map (instance types) ts, instance types t) (function w (xs, u))
    in "(" ^ conversion "from" none (instance types result) ^ " (Universal." ^ ObtExtract.symbolName f ^ " ["
       ^ commas (ListPair.map argument (kinds, args)) ^ "]))" end

  (* the arguments without the types, which must be SML types; `word i` as ObtExtract.laterWord *)
  and passed w word (kinds, args) =
    if length kinds <> length args then raise Untyped "the number of arguments" else
    List.mapPartial
      (fn (_, (Type _, (_, t))) => (ignore (ty (known w) (metas t) t); NONE)
        | (i, (Value _, (_, t))) => SOME (later w (word i) t)
        | (_, (Function _, (xs, t))) => SOME (function w (xs, t)))
      (number (0, ListPair.zip (kinds, args)))

  and later w word t =
    case t of
        Var x => ObtExtract.varName x
      | Meta (m, []) => ObtExtract.metaName m
      | Par (m, []) => ObtExtract.metaName m
      | _ => if isValue w t then "Now " ^ value w Inside t else word ^ " (fn () => " ^ value w Inside t ^ ")"

  and function w (xs, t) =
    if direct (xs, t) then (case t of Meta (m, _) => ObtExtract.metaName m | _ => raise Untyped "an argument")
    else "(fn " ^ tuple (ObtExtract.binderNames xs) ^ " => " ^ value w Inside t ^ ")"

  (* ==== rules ==== *)

  (* a rule that may still apply: the tests to be made (an SML name, the type of its value, a pattern), from
     left to right; the premises bound, with their SML names; the right side *)
  type Row = { tests : (string * Ty * Tm) list, bound : (string * string) list, right : Tm }

  (* The tests of the arguments `args` with the SML names `names`; the premises that are functions are bound.
     [WHY] A type argument is left out if it is a new name (of a function), or only repeats what the type of the
     argument says (of an introduction form); a rule that looks at it otherwise is not typed. *)
  fun opened bound (names, kinds, args) =
    let
      fun go ([], [], []) = ([], bound)
        | go (n :: ns, Type _ :: ks, _ :: ps) = go (ns, ks, ps)
        | go (n :: ns, Value t :: ks, (_, p) :: ps) = let val (ts, b) = go (ns, ks, ps) in ((n, t, p) :: ts, b) end
        | go (n :: ns, Function _ :: ks, (xs, p) :: ps) =
            let val (ts, b) = go (ns, ks, ps)
            in if direct (xs, p) then (case p of Meta (m, _) => (ts, (m, n) :: b) | _ => raise Untyped "a pattern under a binder")
               else raise Untyped "a pattern under a binder" end
        | go _ = raise Untyped "the number of arguments of a rule"
    in go (names, kinds, args) end

  fun row datas ({ args = kinds, ... } : Signature) names ({ subject, other, ... } : Rule) : Row =
    case (subject, other) of
        (Sym (_, args), SOME u) =>
          let
            fun types ([], []) = []
              | types (Type a :: ks, (_, Meta (b, [])) :: ps) =
                  let val rest = types (ks, ps)
                  in if List.exists (fn (_, t) => t = TV b) rest then raise Untyped "a rule for equal types" else (a, TV b) :: rest end
              | types (Type _ :: _, _) = raise Untyped "a rule looks at the form of a type"
              | types (_ :: ks, _ :: ps) = types (ks, ps)
              | types _ = raise Untyped "the number of arguments of a rule"
            val s = types (kinds, args)
            val kinds' = List.map (fn Value t => Value (instance s t) | k => k) kinds
            val (tests, bound) = opened [] (names, kinds', args)
          in { tests = tests, bound = bound, right = u } end
      | _ => raise Untyped "a computation rule whose left side is not a symbol"

  (* The rows as a tree of cases; `fail`: the SML expression for the case that none applies. [WHY] The next test is always the first one of the first rule that may still
     apply, so arguments are computed in the order in which ObtExtract tries the rules one after the other; what
     is known of an argument is not tested again. *)
  fun tree (w : World) (fail : string) (rows : Row list) : string =
    let
      fun bind { tests = (x, _, Meta (m, [])) :: rest, bound, right } =
            if isSome (find m bound) then raise Untyped "a premise that occurs twice on the left side"
            else bind { tests = rest, bound = (m, x) :: bound, right = right }
        | bind { tests = (x, t, Par (m, [])) :: rest, bound, right } = bind { tests = (x, t, Meta (m, [])) :: rest, bound = bound, right = right }
        | bind r = r
      fun names x n = List.tabulate (n, fn i => x ^ "_" ^ Int.toString i)
      (* what is left of a row when x has the form c with the arguments ys; NONE: the rule does not apply *)
      fun under (x, c, ys) ({ tests, bound, right } : Row) : Row option =
        let
          fun go ([], b) = SOME ([], b)
            | go ((test as (y, t, Sym (d, ps))) :: rest, b) =
                if y <> x then Option.map (fn (ts, b) => (test :: ts, b)) (go (rest, b))
                else if c <> d then NONE
                else
                  let
                    val kinds = #2 (valOf (find c (#forms w)))
                    val targs = case t of TD (_, targs) => targs | _ => raise Untyped "a pattern for a value of no data type"
                    val s = List.map (fn (i, a) => ("p" ^ Int.toString i, a)) (number (0, targs))
                    fun repeats (Type a, (_, p)) = ty (known w) (metas p) p = instance s (TV a)
                      | repeats _ = true
                    val _ = if ListPair.all repeats (kinds, ps) then () else raise Untyped "a rule looks at the type in an introduction form"
                    val (ts, b') = opened b (ys, List.map (fn Value u => Value (instance s u) | k => k) kinds, ps)
                  in Option.map (fn (rest', b'') => (ts @ rest', b'')) (go (rest, b')) end
            | go (test :: rest, b) = Option.map (fn (ts, b) => (test :: ts, b)) (go (rest, b))
        in Option.map (fn (ts, b) => { tests = ts, bound = b, right = right }) (go (tests, bound)) end
      fun looksAt x ({ tests, ... } : Row) = List.mapPartial (fn (y, _, Sym (c, _)) => if x = y then SOME c else NONE | _ => NONE) tests
      fun distinct [] = [] | distinct (x :: xs) = x :: distinct (List.filter (fn y => y <> x) xs)
      fun go [] = fail
        | go (r :: rs) =
            case bind r of
                { tests = [], bound, right } =>
                  let val used = metas right
                      val vals = List.map (fn (m, x) => "val " ^ ObtExtract.metaName m ^ " = " ^ x) (List.filter (fn (m, _) => member m used) (List.rev bound))
                  in case vals of [] => value w Tail right | _ => "let " ^ String.concatWith " " vals ^ " in " ^ value w Tail right ^ " end" end
              | r' as { tests = (x, _, Sym (c, _)) :: _, ... } =>
                  let
                    val rows = r' :: rs
                    val (d, _) = case find c (#forms w) of SOME f => f | NONE => raise Untyped ("a rule looks for " ^ c)
                    val seen = distinct (List.concat (List.map (looksAt x) rows))
                    val _ = if List.all (fn c => List.exists (fn (e, _) => e = c) (#cons d)) seen then () else raise Untyped "forms of two types"
                    val rest = if length seen = length (#cons d) then NONE else SOME (go (List.filter (null o looksAt x) rows))
                    fun branch c =
                      let val kinds = #2 (valOf (find c (#forms w)))
                          val ys = names x (length kinds)
                      in (c, List.mapPartial (fn (Type _, _) => NONE | (_, y) => SOME y) (ListPair.zip (kinds, ys)), go (List.mapPartial (under (x, c, ys)) rows)) end
                    val branches = List.map branch seen
                    val value' = "force " ^ x
                    fun pattern (c, [], body) = formName w c ^ " => " ^ body
                      | pattern (c, ys, body) = formName w c ^ " " ^ tuple ys ^ " => " ^ body
                    fun otherwise' none = case rest of SOME s => s | NONE => none
                  in
                    case (standardForm w c, #name d, branches) of
                        (true, "Nat", _) =>
                          let fun body c = case List.find (fn (e, _, _) => e = c) branches of SOME (_, _, s) => s | NONE => otherwise' "raise Match"
                          in "(case " ^ value' ^ " : Nat of 0 => " ^ body "0" ^ " | " ^ x ^ "_n => let val " ^ x ^ "_0 = Now (" ^ x ^ "_n - 1) in " ^ body "succ" ^ " end)" end
                      | (true, "String", [(_, [y], body)]) => "let val " ^ y ^ " = bytes (" ^ value' ^ ") in " ^ body ^ " end"
                      | (true, "UChar8", [(_, ys, body)]) => "let val " ^ tuple ys ^ " = bits (" ^ value' ^ ") in " ^ body ^ " end"
                      | _ => "(case " ^ value' ^ " of " ^ String.concatWith " | " (List.map pattern branches @ (case rest of SOME s => ["_ => " ^ s] | NONE => [])) ^ ")"
                  end
              | _ => raise Untyped "the left side has a form that is not a pattern"
    in go rows end

  (* A function that looks at one argument, of a type with forms without arguments, and gives another argument or
     such a form, such as ite, andb and notb: the argument looked at, the value for each form, the premises' names. *)
  fun selector forms (rs : Rule list) =
    let
      fun nullary t = case t of Sym (c, []) => isSome (find c forms) | _ => false
      fun looked args = List.mapPartial (fn (i, (_, Sym _)) => SOME i | _ => NONE) (number (0, args))
      fun one ({ subject = Sym (_, args), other = SOME u, ... } : Rule) =
            (case (looked args, u) of
                 ([i], _) =>
                   let val c = #2 (List.nth (args, i))
                       val names = List.map (fn ([], Meta (m, [])) => SOME m | _ => NONE) args
                       val given = case u of Meta (m, []) => List.exists (fn n => n = SOME m) names | _ => nullary u
                   in if nullary c andalso given then SOME (i, (case c of Sym (c, _) => c | _ => ""), u, names) else NONE end
               | _ => NONE)
        | one _ = NONE
    in
      case List.map one rs of
          SOME (i, c, u, names) :: rest =>
            let
              fun agree NONE = false
                | agree (SOME (j, _, _, names')) = i = j andalso names' = names
              val branches = (c, u) :: List.mapPartial (Option.map (fn (_, c, u, _) => (c, u))) rest
              val d = #1 (valOf (find c forms)) : Data
            in if List.all agree rest andalso List.map #1 (#cons d) = List.map #1 branches then SOME (i, branches, names) else NONE end
        | _ => NONE
    end

  (* the function of a definition, without `fun` *)
  fun written (w : World) (f, d) : string =
    let
      val { args, result } = case find f (#signatures w) of SOME s => s | NONE => raise Untyped "no typing rule"
      val names = List.tabulate (length args, fn i => "a" ^ Int.toString i)
      val monomorphic = null (typeNames args)
      fun parameter (a, x) = Option.map (fn t => if monomorphic then x ^ " : " ^ t else x) (argText w a)
      val name = ObtExtract.symbolName f
      val parameters = List.mapPartial parameter (ListPair.zip (args, names))
      fun head name parameters = name ^ " " ^ tuple parameters ^ (if monomorphic then " : " ^ tyText w result else "") ^ " =\n    "
      val stuck = "raise Stuck " ^ ObtExtract.quote f
      (* the value by the rules from number i on, the function name' *)
      fun next i = name ^ "' " ^ tuple (Int.toString i :: List.mapPartial (fn (Type _, _) => NONE | (_, x) => SOME x) (ListPair.zip (args, names)))
      (* the value by the rules, and the function that it needs *)
      fun byRules rs =
        let val rows = List.map (row (#datas w) { args = args, result = result } names) rs
        in if #tree (#options w) then (tree w stuck rows, "")
           else (next 0, "\n  and " ^ head (name ^ "'") ("i : int" :: parameters) ^ "case i of "
                         ^ String.concat (List.map (fn (i, r) => Int.toString i ^ " => " ^ tree w (next (i + 1)) [r] ^ "\n    | ") (number (0, rows))) ^ "_ => " ^ stuck) end
      val (body, more) =
        case d of
            ObtExtract.Rules rs =>
              let fun only s = (s, "")
              in case find f (#natives w) of
                     SOME "eq" => only "force a0 = (force a1 : Nat)"
                   | SOME "lt" => only "force a0 < (force a1 : Nat)"
                   | SOME "plus" => only "force a0 + (force a1 : Nat)"
                   | SOME "minus" => only "minusNat (force a0, force a1)"
                   | SOME "times" => only "timesNat (a0, a1)"
                   | SOME "ord8" => only "ord8 a0"
                   | SOME "eqString" => only "eqString (a0, a1)"
                   | SOME partial => let val (s, more) = byRules rs in ("(case " ^ partial ^ " a0 of SOME v => v | NONE => " ^ s ^ ")", more) end
                   | NONE => byRules rs
              end
          | ObtExtract.Body (ps, t) =>
              ((case ps of [] => "" | _ => "let " ^ String.concatWith " " (List.mapPartial
                 (fn (Type _, _) => NONE | (_, (p : Premise, x)) => SOME ("val " ^ ObtExtract.metaName (#name p) ^ " = " ^ x)) (ListPair.zip (args, ListPair.zip (ps, names)))) ^ " in ")
              ^ value w Tail t ^ (if null ps then "" else " end"), "")
    in head name parameters ^ body ^ more end

  (* The functions in groups that call one another, each after those that it calls (Tarjan).
     [WHY] In one group SML gives a function one type for all its calls, so ite would work for one type only. *)
  fun groups (calls : (string * string list) list) : string list list =
    let
      val next = ref 0 val stack = ref ([] : string list) val index = ref ([] : (string * int) list) val out = ref ([] : string list list)
      fun visit f : int =
        let
          val i = !next val _ = (next := i + 1; stack := f :: !stack; index := (f, i) :: !index)
          fun low (g, l) = case find g (!index) of NONE => Int.min (l, visit g) | SOME j => if member g (!stack) then Int.min (l, j) else l
          val l = List.foldl low i (valOf (find f calls))
          fun pop (g :: rest, group) = if g = f then (stack := rest; g :: group) else pop (rest, g :: group)
            | pop ([], group) = group
        in if l = i then out := pop (!stack, []) :: !out else (); l end
    in List.app (fn (f, _) => if isSome (find f (!index)) then () else ignore (visit f)) calls; List.rev (!out) end

  fun dataText w ({ name, params, cons } : Data) =
    let
      val vars = List.tabulate (params, fn i => "'a_p" ^ Int.toString i)
      fun con (c, args) = formName w c ^ (case List.mapPartial (argText w) args of [] => "" | ts => " of " ^ String.concatWith " * " ts)
    in (case vars of [] => "" | _ => "(" ^ commas vars ^ ") ") ^ typeName w name ^ " = "
       ^ (case cons of [] => "none_" ^ ObtExtract.mangle name | _ => String.concatWith " | " (List.map con cons)) end

  (* What is written of a file: how many definitions are typed, and the reason for each that is not. *)
  type Report = { typed : int, universal : (string * string) list }

  (* The program `name` of the definitions that `entries` and `terms` need. A term (label, A, t) gives a value of
     ObtRuntime.V in the list `values`. A definition that is not typed is written by ObtExtract, with all that it
     needs, to the structure Universal; one that calls it converts the arguments and the value.
     [WHY] Universal holds its own copy of the typed definitions that it needs, so values are converted in one place
     only, at a call from the typed part. *)
  fun program (options : Options) (entries : string list) (name : string) (blocks : Block list) (terms : (string * Tm * Tm) list) : string * Report =
    let
      val { datas, signatures, noSignature, ... } = declarations blocks
      val all = ObtExtract.definitions blocks
      val defs = ObtExtract.needed (entries @ List.concat (List.map (ObtExtract.symbols o #3) terms)) all
      val forms = List.concat (List.map (fn d : Data => List.map (fn (c, args) => (c, (d, args))) (#cons d)) datas)
      val rules = List.mapPartial (fn (f, ObtExtract.Rules rs) => SOME (f, rs) | _ => NONE) defs
      fun isTyped T = case List.find (fn d : Data => #name d = T) datas of SOME d => isStandard d | NONE => false
      val natives = if List.all (isTyped o #1) standard
                    then List.filter (fn (_, k) => member k ObtExtract.nativeKinds) (ObtExtract.recognized defs) else []
      val uses = List.map (fn (f, rs) => (f, ObtExtract.usesOf rs)) rules
      val selectors = List.mapPartial (fn (f, rs) => Option.map (fn s => (f, s)) (selector forms rs)) rules
      fun mentioned (ObtExtract.Rules rs) = List.concat (List.map (fn { other = SOME u, ... } : Rule => ObtExtract.symbols u | _ => []) rs)
        | mentioned (ObtExtract.Body (_, t)) = ObtExtract.symbols t
      val mentions = List.map (fn (f, d) => (f, mentioned d)) defs
      fun reaching found =
        case List.filter (fn (f, gs) => not (member f found) andalso List.exists (fn g => member g found) gs) mentions of
            [] => found | more => reaching (List.map #1 more @ found)
      val symbolic = reaching (List.filter (fn f => not (isSome (find f defs))) (List.map #1 signatures @ List.map #1 noSignature))
      fun world universal : World =
        { options = options, datas = datas, forms = forms, signatures = signatures, uses = uses, natives = natives,
          selectors = List.filter (fn (f, _) => not (member f universal)) selectors, universal = universal, symbolic = symbolic }
      (* [WHY] A definition that calls an untyped one may be typed: only the types of the call count. *)
      fun attempt why =
        let
          val w = world (List.map #1 why)
          val tried = List.mapPartial (fn (f, d) => if isSome (find f why) then NONE else SOME (f, (SOME (written w (f, d)), "") handle Untyped r => (NONE, r))) defs
          val bad = List.mapPartial (fn (f, (NONE, r)) => SOME (f, r) | _ => NONE) tried
        in case bad of [] => (w, List.map (fn (f, (s, _)) => (f, valOf s)) tried, why) | _ => attempt (bad @ why) end
      val (w, texts, why) = attempt (List.mapPartial (fn (f, _) => case find f noSignature of SOME r => SOME (f, r) | NONE => NONE) defs)
      val calls = List.mapPartial (fn (f, d) => if isSome (find f texts) then SOME (f, List.filter (fn g => isSome (find g texts)) (mentioned d)) else NONE) defs
      (* a term is computed by the typed part if it can be, and by Universal otherwise *)
      val values = List.map (fn (l, a, t) => (l, t, SOME ("(" ^ ObtExtract.quote l ^ ", fn () => " ^ conversion "to" none (ty (known w) [] a) ^ " " ^ value w Inside t ^ ")")
                                                    handle Untyped _ => NONE)) terms
      val untypedTerms = List.mapPartial (fn (l, t, NONE) => SOME (l, t) | _ => NONE) values
      (* an entry that is not typed gets its SML type by conversions *)
      fun entry f =
        if not (isSome (find f why)) then "" else
        case find f signatures of
            NONE => raise Untyped (f ^ ": " ^ valOf (find f why))
          | SOME (s as { args, ... }) =>
              let val names = List.tabulate (length args, fn i => "a" ^ Int.toString i)
                  val premises = List.map (fn (Value _, x) => ([], Var x) | _ => raise Untyped (f ^ " takes a type or a function")) (ListPair.zip (args, names))
              in "  fun " ^ ObtExtract.symbolName f ^ " " ^ tuple (List.map ObtExtract.varName names) ^ " = " ^ universal w (f, s, premises) ^ "\n" end
      val entryTexts = String.concat (List.map entry entries)
      val universalText =
        case (why, untypedTerms) of
            ([], []) => ""
          | _ => ObtExtract.written "Universal" (ObtExtract.needed (List.map #1 why @ List.concat (List.map (ObtExtract.symbols o #2) untypedTerms)) all) untypedTerms
      val own = List.filter (not o isStandard) datas
      fun dataOf T = valOf (List.find (fn d : Data => #name d = T) own)
      fun heldOwn d = List.filter (fn T => List.exists (fn e : Data => #name e = T) own) (held d)
      val conversionTexts =
        case (why, terms) of
            ([], []) => ""
          | _ => String.concat (List.map (fn g => "  fun " ^ String.concatWith "\n  and " (List.map (conversions (formName w) o dataOf) g) ^ "\n")
                                  (groups (List.map (fn d : Data => (#name d, heldOwn d)) own)))
    in
      ("(* Written by experiments/obt_extract_typed.ML from a theory file; runs on experiments/obt_typed_runtime.ML. *)\n"
       ^ universalText
       ^ "structure " ^ name ^ " =\nstruct\n  open ObtTypedRuntime\n"
       ^ (case own of [] => "" | _ => "  datatype " ^ String.concatWith "\n  and " (List.map (dataText w) own) ^ "\n")
       ^ conversionTexts
       ^ String.concat (List.map (fn g => "  fun " ^ String.concatWith "\n  and " (List.map (fn f => valOf (find f texts)) g) ^ "\n") (groups calls))
       ^ entryTexts
       ^ "  val values = " ^ ObtExtract.list (List.mapPartial #3 values) ^ (if null untypedTerms then "" else " @ Universal.values")
       ^ (if null terms then " : (string * (unit -> ObtRuntime.V)) list" else "") ^ "\nend\n",
       { typed = length texts, universal = why })
    end
end
