(**
  set_theory_prover/program/obt/obt_extract_typed.ML
  Writes what the function main of a theory file (.obt) needs as an SML program with SML types; it runs on
  obt_typed_runtime.ML. This is the usual translation. A file that has no such form is written by obt_extract.ML,
  whose programs know one type for all values.

  [WHY] The types come from the typing rules that the file declares, and the SML compiler checks the program again: a
  mistake here is a type error of the program, not a wrong value of another type.
  obt_extract_typed.obt holds the same translation, which must write the same text (tests/test_obt_extract_typed.py).
  Language and method: obt_extract_typed.ML.dev.md.
**)
structure ObtExtractTyped =
struct
  open ObtTypeChecker
  val mangle = ObtExtract.mangle
  val metaName = ObtExtract.metaName

  (* [WHY] What has no typed form is written as a mark with the reason, and `written` looks for the first one. No other part of
     a program holds this character: names are mangled and strings escaped. So no function here needs a second result. *)
  val mark = Char.chr 1
  fun marked s = Char.contains s mark
  fun refused (self, why) = str mark ^ self ^ ": " ^ why ^ str mark

  fun find x l = Option.map #2 (List.find (fn (y, _) => y = x) l)
  fun member x l = List.exists (fn y => y = x) l
  val commas = String.concatWith ", "
  fun numbered xs = ListPair.zip (List.tabulate (length xs, fn i => i), xs)

  (* an argument: a type, which the program leaves out; a value; or a function of the names that it binds *)
  datatype Kind = IsType | IsValue | IsFunction
  (* An introduction form: its type, how many forms this type has, its name in the program, its arguments.
     [WHY] Forms are found by name and number of arguments: two types may use one name, such as `entry`. *)
  type Form = { data : string, count : int, sml : string, kinds : Kind list }
  (* A function. first: the arguments that it looks at before anything else is computed; native: its pattern among ObtExtract.patterns;
     group: the number of its group `fun ... and ...` *)
  type Function = { kinds : Kind list, first : int list, uses : ObtExtract.Use list, native : string, group : int }
  (* types: the types formed from types alone. The rest changes: the name of what is written, its group, and the names of
     types on the left side of the rule. *)
  type World = { types : string list, forms : (string * Form) list, functions : (string * Function) list,
                 self : string, group : int, names : string list }

  fun key (c, args) = c ^ "/" ^ Int.toString (length args)
  fun rename (w : World) self group names : World =
    { types = #types w, forms = #forms w, functions = #functions w, self = self, group = group, names = names }

  (* ==== types ==== *)

  (* the types that obt_typed_runtime.ML represents itself, with the declaration that a file must give *)
  val standardTypes =
    [("Bool", "bool = yes | no"), ("Nat", "Nat = 0 | succ of (Nat Th)"), ("Bit", "Bit = B0 | B1"),
     ("UChar8", "UChar8 = Bits of (Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th)"),
     ("List", "('a_p0) List = Nil | Cons of ('a_p0 Th * ('a_p0) List Th)"), ("String", "String = Implode of ((UChar8) List Th)")]
  val standardForms =
    [("true/0", "yes"), ("false/0", "no"), ("0/0", "0"), ("succ/1", "succ"), ("b0/0", "B0"), ("b1/0", "B1"), ("uchar8/8", "Bits"),
     ("nil/1", "Nil"), ("cons/3", "Cons"), ("implode/1", "Implode")]

  fun typeName T = if T = "Bool" then "bool" else if isSome (find T standardTypes) then T else "t_" ^ mangle T
  fun formName (c, args) =
    case find (key (c, args)) standardForms of SOME s => s | NONE => "C_" ^ mangle c ^ "'" ^ Int.toString (length args)

  fun isSort t = case t of Sym ("type", []) => true | _ => false

  (* env: the names of types with their text *)
  fun tyText (w : World) env t =
    case t of
        Meta (a, []) => (case find a env of SOME s => s | NONE => refused (#self w, "a type that is a premise"))
      | Par (a, []) => tyText w env (Meta (a, []))
      | Sym (T, args) =>
          if member T (#types w)
          then (if null args then "" else "(" ^ commas (List.map (tyText w env o #2) args) ^ ") ") ^ typeName T
          else refused (#self w, "the type " ^ T)
      | _ => refused (#self w, "a type that is a premise")

  fun metaHead t = case t of Meta (m, _) => m | Par (m, _) => m | _ => ""
  fun premiseOf (premises : Premise list) (_ : string list, p) = List.find (fn q => #name q = metaHead p) premises

  fun kindOf premises arg =
    case premiseOf premises arg of
        SOME { params = [], ty, ... } => if isSort ty then IsType else IsValue
      | SOME _ => IsFunction
      | NONE => IsValue

  (* the types of the arguments of a typing rule, without those that are types themselves *)
  fun argTexts w env premises args =
    List.concat (List.map
      (fn arg =>
        case premiseOf premises arg of
            NONE => [refused (#self w, "an argument of the typing rule is no premise")]
          | SOME { params = [], ty, ... } => if isSort ty then [] else [tyText w env ty ^ " Th"]
          | SOME { params, ty, ... } =>
              if isSort ty then [refused (#self w, "a family of types")]
              else ["(" ^ String.concatWith " * " (List.map (fn (_, t) => tyText w env t ^ " Th") params) ^ " -> " ^ tyText w env ty ^ ")"]) args)

  fun argsOf t = case t of Sym (_, args) => args | _ => []
  fun headOf t = case t of Sym (f, _) => f | _ => ""
  fun metaOf (_ : string list, t) = case t of Meta (m, []) => m | Par (m, []) => m | _ => ""
  fun repeated [] = false | repeated (x :: xs) = x = "" orelse member x xs orelse repeated xs
  fun parameter i = "'a_p" ^ Int.toString i

  (* The declaration of the type T with n parameters and the introduction rules `intros`; "" if the runtime has it. *)
  fun dataText (w : World) (T, n, intros : Rule list) =
    let
      val keys = List.map (fn r => key (headOf (#subject r), argsOf (#subject r))) intros
      fun form (r as { premises, subject, ty, ... } : Rule) =
        let val names = List.map metaOf (argsOf ty)
            val env = List.map (fn (i, a) => (a, parameter i)) (numbered names)
        in formName (headOf subject, argsOf subject)
           ^ (if repeated names then refused (T, "an introduction rule for some of its types only") else "")
           ^ (if isSome (find (headOf subject) (#functions w)) then refused (T, "an introduction form that computes") else "")
           ^ (case find (key (headOf subject, argsOf subject)) (#forms w) of
                  SOME { data, ... } => if data = T then "" else refused (T, "a constructor of two types")
                | NONE => "")
           ^ (case argTexts w env premises (argsOf subject) of [] => "" | ts => " of (" ^ String.concatWith " * " ts ^ ")") end
      val text = (if n = 0 then "" else "(" ^ commas (List.tabulate (n, parameter)) ^ ") ") ^ typeName T ^ " = "
                 ^ (if null intros then "None_" ^ mangle T else String.concatWith " | " (List.map form intros))
    in
      if isSome (find T standardTypes) orelse List.exists (fn k => isSome (find k standardForms)) keys
      then if find T standardTypes = SOME text then "" else refused (T, "it declares truth values, numbers, lists or strings in another way")
      else text
    end

  (* ==== equality, for a rule with one premise twice ==== *)

  (* the function that compares two values of the type t *)
  fun sameText (w : World) env t =
    case t of
        Meta (a, []) => (case find a env of SOME s => s | NONE => refused (#self w, "a comparison of values of any type"))
      | Par (a, []) => sameText w env (Meta (a, []))
      | Sym (T, args) => if member T (#types w) then "(same_" ^ mangle T ^ " (" ^ commas (List.map (sameText w env o #2) args) ^ "))"
                         else refused (#self w, "the type " ^ T)
      | _ => refused (#self w, "a type that is a premise")

  (* the function same_T of a declared type *)
  fun sameFunction w (T, n, intros : Rule list) =
    let
      fun names x xs = "(" ^ commas (List.map (fn (i, _) => x ^ Int.toString i) xs) ^ ")"
      fun form ({ premises, subject, ty, ... } : Rule) =
        let
          val env = List.map (fn (i, a) => (metaOf a, "e" ^ Int.toString i)) (numbered (argsOf ty))
          val kept = numbered (List.filter (fn a => kindOf premises a <> IsType) (argsOf subject))
          fun compared (i, a) =
            (case premiseOf premises a of
                 SOME { params = [], ty, ... } => "sameTh " ^ sameText w env ty
               | _ => "noFunctions") ^ " (x" ^ Int.toString i ^ ", y" ^ Int.toString i ^ ")"
          val name = formName (headOf subject, argsOf subject)
          fun pattern x = if null kept then name else name ^ " " ^ names x kept
        in pattern "x" ^ " => (case y of " ^ pattern "y" ^ " => " ^ (if null kept then "yes" else String.concatWith " andalso " (List.map compared kept))
           ^ (if length intros = 1 then ")" else " | _ => no)") end
    in "same_" ^ mangle T ^ " (" ^ commas (List.tabulate (n, fn i => "e" ^ Int.toString i)) ^ ") (x, y) = "
       ^ (if null intros then "yes" else "(case x of " ^ String.concatWith " | " (List.map form intros) ^ ")") end

  (* ==== expressions ==== *)

  (* The place of a term: its value is wanted (Inside), or it is the value of the whole rule (Tail). *)
  datatype Place = Inside | Tail

  (* a value as it stands: nothing is computed *)
  fun isValue (w : World) t =
    case t of
        Sym ("succ", [_]) => isSome (ObtExtract.numeral t)
      | Sym (c, args) => isSome (find (key (c, args)) (#forms w))
      | _ => false

  fun names xs = "(" ^ commas xs ^ ")"

  (* the SML expression of the value of a term *)
  fun value (w : World) place t =
    let
      fun name x = (case place of Tail => "(forceTail " | Inside => "(force ") ^ x ^ ")"
      fun premise (m, []) = name (metaName m)
        | premise (m, ts) = "(" ^ metaName m ^ " " ^ names (List.map (later w "delay") ts) ^ ")"
    in
      case t of
          Var x => name (ObtExtract.varName x)
        | Meta p => premise p
        | Par p => premise p
        | Sym (f, args) =>
            case find f (#functions w) of
                SOME g => call w place (f, g, args)
              | NONE =>
                  case find (key (f, args)) (#forms w) of
                      SOME c => form w (c, args) t
                    | NONE => refused (#self w, f ^ " has no computation rule")
    end

  and form w ({ sml, kinds, ... } : Form, args) t =
    if sml = "0" then "(0 : Nat)"
    else if sml = "succ" then
      (case (ObtExtract.numeral t, args) of
           (SOME k, _) => "(" ^ IntInf.toString k ^ " : Nat)"
         | (NONE, (_, u) :: _) => "(" ^ value w Inside u ^ " + 1)"
         | (NONE, []) => "")
    else case ObtExtract.literal (fn _ => false) t of
             SOME s => "(S " ^ ObtExtract.quoteBytes s ^ ")"
           | NONE => (case passed w (kinds, [], [], args) of [] => sml | xs => "(" ^ sml ^ " " ^ names xs ^ ")")

  (* [WHY] A condition is an `if`: only one of the two is computed, as an argument that is looked at later, but without
     a cell for each. A call inside its own group (`fun ... and ...`) must be for the same types, because SML gives a function one type there. *)
  and call w place (f, { kinds, first, uses, native, group } : Function, args) =
    case (native, args) of
        ("ite", [_, (_, c), (_, a), (_, b)]) => "(if " ^ value w Inside c ^ " then " ^ value w place a ^ " else " ^ value w place b ^ ")"
      | ("andb", [(_, a), (_, b)]) => "(" ^ value w Inside a ^ " andalso " ^ value w place b ^ ")"
      | ("orb", [(_, a), (_, b)]) => "(" ^ value w Inside a ^ " orelse " ^ value w place b ^ ")"
      | _ =>
          let val types = List.mapPartial (fn (IsType, a) => SOME (metaOf a) | _ => NONE) (ListPair.zip (kinds, args))
          in "(" ^ ObtExtract.symbolName f ^ " " ^ names (passed w (kinds, first, uses, args))
             ^ (if null types orelse group <> #group w orelse types = #names w then "" else refused (#self w, "a function calls itself for another type")) ^ ")" end

  (* the arguments without the types; `first` and `uses` of the function that is called *)
  and passed w (kinds, first, uses, args) =
    let
      fun use i = if i < length uses then List.nth (uses, i) else ObtExtract.Kept
      fun argument (_, (IsType, _)) = NONE
        | argument (_, (IsFunction, a)) = SOME (function w a)
        | argument (i, (IsValue, (_, t))) =
            SOME (if member i first andalso not (isValue w t) then early w t else later w (ObtExtract.laterWord (use i)) t)
    in List.mapPartial argument (numbered (ListPair.zip (kinds, args))) end

  (* an argument that is computed before the call. [WHY] The function would compute it before anything else, so nothing changes but the cell. *)
  and early w t =
    case t of
        Sym _ => "Now " ^ value w Inside t
      | _ => later w "delay" t

  and later w word t =
    case t of
        Var x => ObtExtract.varName x
      | Meta (m, []) => metaName m
      | Par (m, []) => metaName m
      | _ => if isValue w t then "Now " ^ value w Inside t else word ^ " (fn () => " ^ value w Inside t ^ ")"

  and function w (xs, t) =
    if direct (xs, t) andalso metaHead t <> "" then metaName (metaHead t)
    else "(fn " ^ names (ObtExtract.binderNames xs) ^ " => " ^ value w Inside t ^ ")"

  (* ==== rules ==== *)

  (* a rule that may still apply: the tests to be made (an SML name and the argument of the left side), from left to right; the
     premises bound, with their SML names; the names of types on the left side; the premises; the right side *)
  type Row = { tests : (string * (string list * Tm)) list, bound : (string * string) list, names : string list, premises : Premise list, right : Tm }

  fun parts x n = List.tabulate (n, fn i => x ^ Int.toString i)
  fun opened (x, kinds, args) =
    List.mapPartial (fn ((IsType, _), _) => NONE | ((_, a), y) => SOME (y, a)) (ListPair.zip (ListPair.zip (kinds, args), parts x (length kinds)))

  fun row kinds ({ premises, subject, other, ... } : Rule) : Row =
    { tests = opened ("a", kinds, argsOf subject), bound = [], premises = premises,
      names = List.mapPartial (fn (IsType, a) => SOME (metaOf a) | _ => NONE) (ListPair.zip (kinds, argsOf subject)),
      right = case other of SOME u => u | NONE => subject }

  (* What is left of a row when x has the form c, whose arguments are named x_0, x_1, ...; NONE: the rule does not apply.
     [WHY] A type inside a pattern is not looked at: the file is checked, so it says what the type of x says. *)
  fun under w (x, c) ({ tests, bound, names, premises, right } : Row) : Row option =
    let
      fun go [] = SOME []
        | go ((y, (xs, p)) :: rest) =
            if y <> x then Option.map (fn ts => (y, (xs, p)) :: ts) (go rest)
            else case p of
                     Sym (d, ps) =>
                       if key (d, ps) <> c then NONE
                       else SOME (opened (x ^ "_", (case find c (#forms w) of SOME f => #kinds f | NONE => []), ps) @ rest)
                   | _ => SOME ((y, (xs, p)) :: rest)
    in Option.map (fn ts => { tests = ts, bound = bound, names = names, premises = premises, right = right }) (go tests) end

  (* the form that a row looks for at x *)
  fun wanted x ({ tests, ... } : Row) =
    case List.find (fn (y, _) => y = x) tests of SOME (_, (_, Sym (d, ps))) => SOME (key (d, ps)) | _ => NONE
  fun distinct [] = [] | distinct (x :: xs) = x :: distinct (List.filter (fn y => y <> x) xs)

  (* The rows of a function as a tree of cases. [WHY] The next test is always the first one of the first rule
     that may still apply, so arguments are computed in the order in which ObtExtract tries the rules one after the other; what
     is known of an argument is not tested again. *)
  fun tree (w : World) (rows : Row list) : string =
    case rows of
        [] => "(raise Stuck " ^ ObtExtract.quote (#self w) ^ ")"
      | { tests = [], bound, names, right, ... } :: _ =>
          let val used = metas right
              val vals = List.map (fn (m, x) => "val " ^ metaName m ^ " = " ^ x ^ " ") (List.filter (fn (m, _) => member m used) bound)
              val body = value (rename w (#self w) (#group w) names) Tail right
          in if null vals then body else "let " ^ String.concat vals ^ "in " ^ body ^ " end" end
      | { tests = (x, (xs, p)) :: tests, bound, names, premises, right } :: rest =>
          let
            fun bind m =
              case find m bound of
                  NONE => tree w ({ tests = tests, bound = (m, x) :: bound, names = names, premises = premises, right = right } :: rest)
                | SOME y =>
                    if not (null xs) then refused (#self w, "a comparison of functions")
                    else "(if sameTh " ^ (case List.find (fn q => #name q = m) premises of SOME { ty, ... } => sameText w [] ty | NONE => "") ^ " (" ^ y ^ ", " ^ x ^ ") then "
                         ^ tree w ({ tests = tests, bound = bound, names = names, premises = premises, right = right } :: rest) ^ " else " ^ tree w rest ^ ")"
          in
            case p of
                Meta (m, _) => bind m
              | Par (m, _) => bind m
              | Sym (c, args) => cases w x (key (c, args)) rows
              | Var _ => refused (#self w, "the left side has a form that is not a pattern")
          end

  and cases w x c rows =
    case find c (#forms w) of
        NONE => refused (#self w, "a rule looks for " ^ c)
      | SOME { data, count, ... } =>
          let
            val seen = distinct (List.mapPartial (wanted x) rows)
            fun rest () = tree w (List.filter (not o isSome o wanted x) rows)
            fun body c = if member c seen then tree w (List.mapPartial (under w (x, c)) rows) else rest ()
            fun kept c = case find c (#forms w) of
                             SOME { kinds, ... } => List.mapPartial (fn (IsType, _) => NONE | (_, y) => SOME y) (ListPair.zip (kinds, parts (x ^ "_") (length kinds)))
                           | NONE => []
            fun branch c =
              (case find c (#forms w) of SOME { sml, ... } => sml | NONE => "") ^ (case kept c of [] => "" | ys => " " ^ names ys) ^ " => " ^ body c
          in
            case data of
                "Bool" => "(if force " ^ x ^ " then " ^ body "true/0" ^ " else " ^ body "false/0" ^ ")"
              | "Nat" => "(case (force " ^ x ^ " : Nat) of 0 => " ^ body "0/0" ^ " | " ^ x ^ "_n => let val " ^ x ^ "_0 = Now (" ^ x ^ "_n - 1) in " ^ body "succ/1" ^ " end)"
              | "String" => "let val " ^ x ^ "_0 = bytes (force " ^ x ^ ") in " ^ body c ^ " end"
              | "UChar8" => "let val " ^ names (kept c) ^ " = bits (force " ^ x ^ ") in " ^ body c ^ " end"
              | _ => "(case force " ^ x ^ " of " ^ String.concatWith " | " (List.map branch seen)
                     ^ (if length seen = count then "" else " | _ => " ^ rest ()) ^ ")"
          end

  (* the text of a function that ObtTypedRuntime computes; the reasons are at ObtRuntime.native. `rules`: by the rules *)
  fun nativeText (kind, rules) =
    case kind of
        "eq" => "force a0 = (force a1 : Nat)"
      | "lt" => "force a0 < (force a1 : Nat)"
      | "plus" => "force a0 + (force a1 : Nat)"
      | "minus" => "minusNat (force a0, force a1)"
      | "times" => "timesNat (a0, a1)"
      | "ord8" => "ord8 a0"
      | "pack" => "pack a0"
      | "eqString" => "eqString (a0, a1)"
      | "ltString" => "ltString (a0, a1)"
      | "chr8" => "(case chr8 a0 of SOME v => v | NONE => " ^ rules ^ ")"
      | "fromCodes" => "(case fromCodes a0 of SOME v => v | NONE => " ^ rules ^ ")"
      | "charString" => "(case charString a0 of SOME v => v | NONE => " ^ rules ^ ")"
      | "join" => "(case join (a0, a1) of SOME v => v | NONE => " ^ rules ^ ")"
      | _ => rules

  (* The arguments that a function looks at first: those of a function of the runtime, or the first one that its first rule tests. *)
  fun firstOf kind (rs : Rule list) =
    let
      fun tested (_, _, []) = []
        | tested (i, seen, (_, p) :: ps) =
            case p of
                Sym _ => [i]
              | Meta (m, _) => if member m seen then [] else tested (i + 1, m :: seen, ps)
              | _ => []
    in
      if member kind ["eq", "lt", "plus", "minus", "eqString", "ltString", "join"] then [0, 1]
      else if member kind ["times", "ord8", "chr8", "pack"] then [0]
      else if member kind ["fromCodes", "charString"] then []
      else case rs of [] => [] | r :: _ => tested (0, [], argsOf (#subject r))
    end

  (* the function f of a definition with the typing rule r, without `fun` *)
  fun functionText (w : World) (f, d, r : Rule option) =
    case r of
        NONE => refused (f, "no typing rule")
      | SOME { premises, subject, ty, ... } =>
          let
            val args = argsOf subject
            val kinds = List.map (kindOf premises) args
            val types = List.mapPartial (fn (IsType, a) => SOME (metaOf a) | _ => NONE) (ListPair.zip (kinds, args))
            val env = List.map (fn a => (a, "'a")) types
            val texts = argTexts w env premises args
            val result = tyText w env ty
            val xs = List.map #1 (opened ("a", kinds, args))
            (* [WHY] CakeML accepts no name of a type variable here: a function for many types is written without its type. *)
            val head =
              ObtExtract.symbolName f ^ " "
              ^ (if null types then names (ListPair.map (fn (x, t) => x ^ " : " ^ t) (xs, texts)) ^ " : " ^ result
                 else names xs ^ String.concat (List.filter marked (texts @ [result]))) ^ " =\n    "
          in
            (if f = "main" andalso head <> "s_main (a0 : String Th) : String =\n    " then refused (f, "it is no function from String to String") else "")
            ^ head
            ^ (case d of
                   ObtExtract.Rules rs =>
                     let val rows = List.map (row kinds) rs
                     in (if List.exists (repeated o #names) rows then refused (f, "a rule looks at a type") else "")
                        ^ nativeText (case find f (#functions w) of SOME g => #native g | NONE => "", tree w rows) end
                 | ObtExtract.Body (_, t) =>
                     tree w [{ tests = opened ("a", kinds, args), bound = [], names = types, premises = premises, right = t }])
          end

  (* ==== the program ==== *)

  (* the typing rules of a file: a name with its rule *)
  fun typings (blocks : Block list) : (string * Rule) list =
    let
      fun body (n, ps : Premise list, a) =
        [(n, { premises = ps, subject = Sym (n, List.map (fn { name, params, ... } => (List.map #1 params, Meta (name, List.map (Var o #1) params))) ps),
               other = NONE, ty = a } : Rule)]
      fun block (ConstBlock (ts, _)) = ts
        | block (TypeBlock (_, ss)) = List.concat (List.map (fn (s, rs) => if s = "Elimination" then List.map (fn r => (headOf (#subject r), r)) rs else []) ss)
        | block (TheoremBlock (n, a, _)) = body (n, [], a)
        | block (SchemaBlock (n, ps, a, _)) = body (n, ps, a)
        | block (AbbrevBlock (_, n, ps, SOME a, _)) = body (n, ps, a)
        | block (AbbrevBlock _) = []
        | block (AxiomBlock (n, ps, a)) = body (n, ps, a)
    in List.concat (List.map block blocks) end

  fun section word blocks =
    List.concat (List.map (fn TypeBlock (_, ss) => List.concat (List.map (fn (s, rs) => if s = word then rs else []) ss) | _ => []) blocks)

  fun ruleSymbols ({ premises, subject, other, ty } : Rule) =
    ObtExtract.symbols subject @ (case other of SOME u => ObtExtract.symbols u | NONE => []) @ ObtExtract.symbols ty
    @ List.concat (List.map (fn { params, ty, ... } : Premise => ObtExtract.symbols ty @ List.concat (List.map (ObtExtract.symbols o #2) params)) premises)

  (* What each name needs: a function its rules and its typing rule, a type its introduction rules, an introduction form its type. *)
  fun needs defs formations intros types =
    List.map (fn (n, ObtExtract.Rules rs) => (n, List.concat (List.map ruleSymbols rs)) | (n, ObtExtract.Body (_, t)) => (n, ObtExtract.symbols t)) defs
    @ List.map (fn (n, r) => (n, ruleSymbols r)) types
    @ List.map (fn r => (headOf (#ty r), ruleSymbols r)) intros
    @ List.map (fn r => (headOf (#subject r), [headOf (#ty r)])) intros

  fun reached graph (names, found) =
    case names of
        [] => found
      | n :: rest =>
          if member n found then reached graph (rest, found)
          else reached graph (List.concat (List.mapPartial (fn (m, ns) => if m = n then SOME ns else NONE) graph) @ rest, n :: found)

  (* The numbers of the groups `fun ... and ...` of definitions, each with the names that it calls: the groups of ObtExtract.written. *)
  fun groups (calls : (string * string list) list) =
    let
      val positions = List.map (fn (i, (n, _)) => (n, i)) (numbered calls)
      fun go (_, _, _, []) = []
        | go (i, reach, g, (_, called) :: rest) =
            let val g' = if reach < i then g + 1 else g
            in g' :: go (i + 1, List.foldl Int.max reach (List.mapPartial (fn n => find n positions) called), g', rest) end
    in go (0, ~1, 0, calls) end

  (* texts with the numbers of their groups *)
  fun grouped (_, []) = ""
    | grouped (g, (h, text) :: rest) = (if g = h then "  and " else "  fun ") ^ text ^ "\n" ^ grouped (h, rest)

  (* After a function without arguments that is a group of its own: from here on its value is computed once, when it is first wanted.
     [WHY] A constant, such as a table that other functions search, was computed again at every use. *)
  fun remembered f = "  val cell = delay " ^ ObtExtract.symbolName f ^ "\n  fun " ^ ObtExtract.symbolName f ^ " () = force cell\n"
  fun functions (_, []) = ""
    | functions (g, (h, (f, rule : Rule option, text)) :: rest) =
        let val alone = g <> h andalso (case rest of (k, _) :: _ => k <> h | [] => true)
            val constant = case rule of SOME { subject, ... } => null (argsOf subject) | NONE => false
        in (if g = h then "  and " else "  fun ") ^ text ^ "\n" ^ (if alone andalso constant then remembered f else "") ^ functions (h, rest) end

  fun compares (_, ObtExtract.Rules rs) =
        let fun ms t = case t of Meta (m, _) => [m] | Par (m, _) => [m] | Sym (_, args) => List.concat (List.map (ms o #2) args) | Var _ => []
            fun values (r : Rule) = List.concat (List.map (fn a => case kindOf (#premises r) a of IsType => [] | _ => ms (#2 a)) (argsOf (#subject r)))
            fun twice (_, []) = false
              | twice (premises, m :: rest) =
                  member m rest andalso (case List.find (fn q => #name q = m) premises of SOME q => not (isSort (#ty q)) | NONE => false) orelse twice (premises, rest)
        in List.exists (fn r => twice (#premises r, values r)) rs end
    | compares _ = false

  (* the program of what main needs, with a mark for each part that has no typed form *)
  fun text name (blocks : Block list) =
    let
      val all = ObtExtract.definitions blocks
      val sigs = typings blocks
      val formations = section "Formation" blocks
      val intros = section "Introduction" blocks
      val needed = reached (needs all formations intros sigs) (["main"], [])
      val defs = List.filter (fn (n, _) => member n needed) all
      fun plain (r : Rule) = List.all (fn a => kindOf (#premises r) a = IsType) (argsOf (#subject r))
                             andalso length (List.filter (fn q => headOf (#subject q) = headOf (#subject r)) formations) = 1
                             andalso not (isSome (find (headOf (#subject r)) all))
      val datas =
        List.map (fn r => let val T = headOf (#subject r) in (T, length (argsOf (#subject r)), List.filter (fn i => headOf (#ty i) = T) intros) end)
          (List.filter (fn r => member (headOf (#subject r)) needed andalso plain r) formations)
      val known = ObtExtract.recognized defs
      val calls = List.map (fn (n, d) => (n, ObtExtract.called d)) defs
      val numbers = groups calls
      fun form T n ({ premises, subject, ... } : Rule) =
        (key (headOf subject, argsOf subject),
         { data = T, count = n, sml = formName (headOf subject, argsOf subject), kinds = List.map (kindOf premises) (argsOf subject) } : Form)
      fun function ((n, d), g) =
        let
          val rs = case d of ObtExtract.Rules rs => rs | _ => []
          val native = getOpt (find n known, "")
          val kinds = case find n sigs of SOME r => List.map (kindOf (#premises r)) (argsOf (#subject r)) | NONE => []
        in (n, { kinds = kinds, first = firstOf native rs, uses = ObtExtract.usesOf rs, native = native, group = g } : Function) end
      val w : World = { types = List.map #1 datas, forms = List.concat (List.map (fn (T, _, is) => List.map (form T (length is)) is) datas),
                        functions = ListPair.map function (defs, numbers), self = "", group = 0, names = [] }
      val declared = List.filter (fn (_, t) => t <> "") (List.map (fn d => (d, dataText (rename w (#1 d) 0 []) d)) datas)
      val own = List.map #1 declared
      val sames =
        if List.exists compares defs
        then grouped (0, ListPair.zip (groups (List.map (fn (T, _, is) => (T, List.concat (List.map ruleSymbols is))) own),
                                       List.map (fn d => sameFunction (rename w (#1 d) 0 []) d) own))
        else ""
    in
      "(* Written by obt_extract_typed.ML from a theory file; runs on obt_typed_runtime.ML. *)\n"
      ^ "structure " ^ name ^ " =\nstruct\n  open ObtTypedRuntime\n"
      ^ (if null own then "" else "  datatype " ^ String.concatWith "\n  and " (List.map #2 declared) ^ "\n")
      ^ sames
      ^ functions (0, ListPair.zip (numbers, List.map (fn (n, d) =>
          (n, find n sigs, functionText (rename w n (case find n (#functions w) of SOME g => #group g | NONE => 0) []) (n, d, find n sigs))) defs))
      ^ "end\n"
    end

  (* the program with types, or the first reason why there is none *)
  datatype Written = Program of string | NoTypes of string
  fun written name blocks =
    if not (List.exists (fn (n, _) => n = "main") (ObtExtract.definitions blocks)) then NoTypes "there is no function main" else
    let val t = text name blocks
    in case String.fields (fn c => c = mark) t of _ :: why :: _ => NoTypes why | _ => Program t end
end
