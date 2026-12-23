(**
  set_theory_prover/program/experiments/obt_extract_universal.ML
  An experiment (#8455), not used by ./obelisk: the programs of obt/obt_extract.ML, on the one type ObtRuntime.V, with
  the two optimizations of obt_extract_typed.ML that need no SML types, each a switch.

  [WHY] It is here to be measured: obt_extract_typed.ML does three things at once (types, one tree of cases,
  selectors in place), and only programs with every combination of them say what each one gains.
  With both switches off the program is that of ObtExtract, character by character (tests/test_obt_extract_typed.py).
**)
structure ObtExtractUniversal =
struct
  open ObtTypeChecker
  structure X = ObtExtract
  type Options = ObtExtractTyped.Options

  (* What the writer knows of the functions: their uses of arguments (ObtExtract.usesOf), and what is written in place. *)
  type World = { uses : string -> X.Use list option, natives : (string * string) list,
                 selectors : (string * (int * (string * Tm) list * string option list)) list }

  (* [WHY] ObtRuntime has no function for the number of a value alone: a native function takes it apart itself. *)
  val prelude =
    "  fun numberOf (N k) = k | numberOf v = (case number (now v) of SOME k => k | NONE => raise Stuck \"a number\")\n"
    ^ "  fun truth b = C (if b then \"true\" else \"false\", [])\n"

  (* ObtExtract.expr, with selectors, eq, lt, plus and minus in place. A selector whose argument has another form
     stops with Stuck, as in a typed program. *)
  fun expr (w : World) (tail : bool) (t : Tm) : string =
    case t of
        Var x => forced tail (X.varName x)
      | Meta (m, []) => forced tail (X.metaName m)
      | Par (m, []) => forced tail (X.metaName m)
      | Meta (m, args) => "ap (force " ^ X.metaName m ^ ") " ^ X.list (List.map (thunk w "delay") args)
      | Par (m, args) => expr w tail (Meta (m, args))
      | Sym (f, args) =>
          (case inPlace w tail (f, args) of
               SOME s => s
             | NONE =>
                 (case (#uses w f, f, args) of
                      (SOME us, _, _) => "(" ^ X.symbolName f ^ " " ^ X.list (arguments w (us, args)) ^ ")"
                    | (NONE, "0", []) => "N 0"
                    | (NONE, "succ", [([], u)]) =>
                        (case X.numeral t of SOME k => "N " ^ IntInf.toString k | NONE => "succ (" ^ thunk w "delay" u ^ ")")
                    | _ =>
                        (case X.literal (isSome o #uses w) t of
                             SOME s => "S " ^ X.quoteBytes s
                           | NONE => "C (" ^ X.quote f ^ ", " ^ X.list (arguments w ([], args)) ^ ")")))

  and forced tail x = (if tail then "forceTail " else "force ") ^ x

  and inPlace w tail (f, args) =
    let
      fun find x l = Option.map #2 (List.find (fn (y, _) => y = x) l)
      fun number t = "numberOf (" ^ expr w false t ^ ")"
      fun operation (result, s) = case args of [([], a), ([], b)] => SOME ("(" ^ result ^ " (" ^ number a ^ s ^ number b ^ "))") | _ => NONE
    in
      case (find f (#natives w), find f (#selectors w)) of
          (SOME "eq", _) => operation ("truth", " = ")
        | (SOME "lt", _) => operation ("truth", " < ")
        | (SOME "plus", _) => operation ("N", " + ")
        | (SOME "minus", _) => operation ("(fn (m, n) => N (if m > n then m - n else 0))", ", ")
        | (_, SOME (i, branches, names)) =>
            let
              fun argument m = case List.find (fn (n, _) => n = SOME m) (ListPair.zip (names, args)) of
                                   SOME (_, (_, a)) => a | NONE => raise X.ExtractError f
              fun branch (c, u) = "C (" ^ X.quote c ^ ", []) => "
                                  ^ (case u of Meta (m, _) => expr w tail (argument m) | Par (m, _) => expr w tail (argument m) | _ => expr w tail u)
            in SOME ("(case " ^ expr w false (#2 (List.nth (args, i))) ^ " of " ^ String.concatWith " | " (List.map branch branches)
                     ^ " | _ => raise Stuck " ^ X.quote f ^ ")") end
        | _ => NONE
    end

  and thunk w later t =
    case t of
        Var x => X.varName x
      | Meta (m, []) => X.metaName m
      | Par (m, []) => X.metaName m
      | _ => if X.isForm (#uses w) t then "now (" ^ expr w false t ^ ")" else later ^ " (fn () => " ^ expr w false t ^ ")"

  and arguments _ (_, []) = []
    | arguments w ([], a :: args) = argument w "delay" a :: arguments w ([], args)
    | arguments w (u :: us, a :: args) = argument w (X.laterWord u) a :: arguments w (us, args)

  and argument w later ([], t) = thunk w later t
    | argument w _ (xs, t) =
        if direct (xs, t) then (case t of Meta (m, _) => X.metaName m | _ => raise X.ExtractError "argument") else
        "now (L (" ^ Int.toString (length xs) ^ ", fn " ^ X.list (X.binderNames xs) ^ " => "
        ^ expr w false t ^ " | _ => raise Stuck \"arity\"))"

  (* ==== rules ==== *)

  (* a rule that may still apply: its tests, from left to right; the premises bound; the right side *)
  type Row = { tests : (string * string * string list) list, bound : (string * string) list, right : Tm }

  (* NONE: a premise occurs twice on the left side *)
  fun row ({ subject = Sym (_, args), other = SOME u, ... } : Rule) : Row option =
        let
          val xs = List.tabulate (length args, fn i => "a" ^ Int.toString i)
          val steps = X.argSteps (ref []) (ListPair.zip (xs, args))
        in if List.exists (fn X.Equal _ => true | _ => false) steps then NONE
           else SOME { tests = List.mapPartial (fn X.Form f => SOME f | _ => NONE) steps,
                       bound = List.mapPartial (fn X.Bind b => SOME b | _ => NONE) steps, right = u } end
    | row _ = raise X.ExtractError "a computation rule whose left side is not a symbol"

  (* The rows as a tree of cases, in the order of ObtExtractTyped.tree: the next test is the first one of the first
     rule that may still apply. `fail`: the expression if none applies. *)
  fun tree w fail (rows : Row list) : string =
    case rows of
        [] => fail
      | { tests = [], bound, right } :: _ =>
          let val used = metas right
              val vals = List.map (fn (m, x) => "val " ^ X.metaName m ^ " = " ^ x) (List.filter (fn (m, _) => List.exists (fn n => n = m) used) bound)
          in case vals of [] => expr w true right | _ => "let " ^ String.concatWith " " vals ^ " in " ^ expr w true right ^ " end" end
      | { tests = (x, _, _) :: _, ... } :: _ =>
          let
            fun at ({ tests, ... } : Row) = List.find (fn (y, _, _) => y = x) tests
            fun distinct [] = [] | distinct ((c, ys) :: rest) = (c, ys) :: distinct (List.filter (fn (d, _) => d <> c) rest)
            val seen = distinct (List.mapPartial (Option.map (fn (_, c, ys) => (c, ys)) o at) rows)
            fun without ({ tests, bound, right } : Row) = { tests = List.filter (fn (y, _, _) => y <> x) tests, bound = bound, right = right }
            fun under c = tree w fail (List.mapPartial (fn r => case at r of NONE => SOME r | SOME (_, d, _) => if c = d then SOME (without r) else NONE) rows)
            val rest = tree w fail (List.filter (not o isSome o at) rows)
            val value = "force " ^ x
            val numbers = List.filter (fn (c, _) => c = "0" orelse c = "succ") seen
            val apart = List.exists (fn (c, _) => c = "implode" orelse c = "uchar8") seen
            fun body c = if List.exists (fn (d, _) => d = c) seen then under c else rest
          in
            if null numbers then
              "(case " ^ (if apart then "apart (" ^ value ^ ")" else value) ^ " of "
              ^ String.concat (List.map (fn (c, ys) => "C (" ^ X.quote c ^ ", " ^ X.list ys ^ ") => " ^ under c ^ " | ") seen) ^ "_ => " ^ rest ^ ")"
            else if length numbers < length seen then raise X.ExtractError "forms of two types"
            else "(case predecessor (" ^ value ^ ") of SOME " ^ x ^ "_0 => " ^ body "succ" ^ " | NONE => if isZero (force " ^ x ^ ") then " ^ body "0" ^ " else " ^ rest ^ ")"
          end

  (* As ObtExtract.programOf. *)
  fun programOf (options : Options) (entries : string list) (name : string) (blocks : Block list) (terms : (string * Tm) list) : string =
    let
      val defs = X.needed (entries @ List.concat (List.map (X.symbols o #2) terms)) (X.definitions blocks)
      val table = List.map (fn (n, X.Rules rs) => (n, X.usesOf rs) | (n, X.Body _) => (n, [])) defs
      fun uses s = Option.map #2 (List.find (fn (n, _) => n = s) table)
      val natives = if List.exists (isSome o uses) X.forms then []
                    else List.filter (fn (_, kind) => List.exists (fn k => k = kind) X.nativeKinds) (X.recognized defs)
      val { datas, ... } = ObtExtractTyped.declarations blocks
      val forms = List.concat (List.map (fn d : ObtExtractTyped.Data => List.map (fn (c, args) => (c, (d, args))) (#cons d)) datas)
      val selectors = if #inline options then List.mapPartial (fn (f, X.Rules rs) => Option.map (fn s => (f, s)) (ObtExtractTyped.selector forms rs) | _ => NONE) defs else []
      val w : World = { uses = uses, natives = if #inline options then natives else [], selectors = selectors }
      fun function (s, X.Rules rs) =
            let
              val name = X.symbolName s
              val stuck = "C (" ^ X.quote s ^ ", args)"
              val native = case List.find (fn (g, _) => g = s) natives of
                               SOME (_, kind) => "    case native " ^ X.quote kind ^ " args of SOME v => v | NONE =>\n" | NONE => ""
              fun call i = name ^ "' (" ^ Int.toString i
              fun clause next ({ subject, other, ... } : Rule) =
                case (subject, other) of
                    (Sym (_, args), SOME u) =>
                      let val xs = List.tabulate (length args, fn i => "a" ^ Int.toString i)
                      in "(case args of " ^ X.list xs ^ " => " ^ X.render next (X.argSteps (ref []) (ListPair.zip (xs, args))) (expr w true u)
                         ^ " | _ => " ^ next ^ ", args))" end
                  | _ => raise X.ExtractError "a computation rule whose left side is not a symbol"
              fun alternatives (_, []) = "_ => " ^ stuck
                | alternatives (i, r :: rest) = Int.toString i ^ " => " ^ clause (call (i + 1)) r ^ "\n    | " ^ alternatives (i + 1, rest)
              fun oneByOne () = "    " ^ call 0 ^ ", args)\n  and " ^ name ^ "' (i : int, args : Th list) : V =\n    case i of\n      " ^ alternatives (0, rs)
              val rows = List.mapPartial row rs
              val counts = List.map (fn { subject = Sym (_, args), ... } : Rule => length args | _ => 0) rs
              fun asTree () =
                "    case args of " ^ X.list (List.tabulate (hd counts, fn i => "a" ^ Int.toString i)) ^ " => " ^ tree w stuck rows ^ "\n    | _ => " ^ stuck
            in
              name ^ " (args : Th list) : V =\n" ^ native
              ^ (if #tree options andalso length rows = length rs andalso List.all (fn n => n = hd counts) counts then asTree () else oneByOne ())
            end
        | function (s, X.Body (ps, body)) =
            X.symbolName s ^ " " ^ X.list (List.map (X.metaName o #name) ps) ^ " : V = " ^ expr w false body ^ "\n"
            ^ "  | " ^ X.symbolName s ^ " _ = raise Stuck " ^ X.quote ("the arguments of " ^ s)
    in
      "(* Written by obt_extract.ML from a theory file; runs on obt_runtime.ML. *)\n"
      ^ "structure " ^ name ^ " =\nstruct\n  open ObtRuntime\n"
      ^ (if #inline options then prelude else "")
      ^ (case defs of [] => "" | _ => "  fun " ^ String.concatWith "\n  and " (List.map function defs) ^ "\n")
      ^ "  val values = " ^ X.list (List.map (fn (l, t) => "(" ^ X.quote l ^ ", fn () => " ^ expr w false t ^ ")") terms) ^ "\nend\n"
    end
end
