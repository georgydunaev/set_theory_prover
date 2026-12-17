(**
  set_theory_prover/program/mktd3/theories/nbg_to_obt.ML
  Writes a .nbg file as a theory file (.obt): ./obelisk obt FILE.nbg -o FILE.obt

  .nbg text -> NBGSurfaceCompiler -> NBGKernelBridge, which gives kernel terms that the MKTD3 kernel has
  checked -> this file, which writes them in the notation of program/obt/obt_checker.ML, after the rules
  of the types and constants they use. obt_checker.ML then checks the result without the MKTD3 kernel.

  [WHY] Not trusted: a mistake here gives a file that obt_checker.ML rejects, or a theorem whose
  statement is there to read.
**)

structure NBGToObt =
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

  val keywords = ["Type", "Thm", "Axm", "End", "Formation", "Introduction", "Elimination", "Computation",
                  "Uniqueness", "type", "Prop", "Class", "Pi", "Sigma", "Id", "fn", "app", "pair", "fst", "snd",
                  "refl", "transport", "succ"]
  fun member x xs = List.exists (fn y => y = x) xs

  (* a name that the file can write and that is not in used *)
  fun nameFor (used : string list) (x : string) : string =
    let
      val letters = String.implode (List.filter (fn c => Char.isAlphaNum c orelse c = #"_" orelse c = #"'") (String.explode x))
      val base = if letters = "" orelse letters = "_" then "h"
                 else if Char.isAlpha (String.sub (letters, 0)) orelse String.sub (letters, 0) = #"_" then letters
                 else "x" ^ letters
      fun go n = let val y = base ^ Int.toString n in if member y used then go (n + 1) else y end
    in if member base used then go 1 else base end

  (* ---- terms ---- *)

  (* Constants of the kernel whose type is a proposition are axioms; the others are symbols with rules. *)
  type State = { constants : K.Context, used : string list ref, needed : string list ref }

  fun need (st : State) name = if member name (!(#needed st)) then () else #needed st := name :: !(#needed st)
  fun constantType (st : State) c =
    case List.find (fn (n, _) => n = c) (#constants st) of
        SOME (_, ty) => ty
      | NONE => raise NotTranslated ("the constant " ^ c ^ " has no type")
  fun isAxiom st c = (E.conv [] (K.sortOf (#constants st) (constantType st c)) TProp) handle K.TypeError _ => false

  (* The premises of the rule of a symbol, the Pis written in its type, and the type of the result. The
     premises are named %1, %2, ... as the parameters of the kernel's definitions are. *)
  fun signatureOf (st : State) c : (string * Term) list * Term =
    let
      fun go (i, Pi (x, a, b)) =
            let val p = "%" ^ Int.toString i
                val (ps, result) = go (i + 1, E.subst x (Var p) b)
            in ((p, a) :: ps, result) end
        | go (_, t) = ([], t)
    in if isAxiom st c then ([], constantType st c) else go (1, constantType st c) end
  fun parameters st c = #1 (signatureOf st c)

  fun applied (f, xs) = List.foldl (fn (x, g) => App (g, x)) f xs
  fun unapplied t = let fun go (App (f, x)) xs = go f (x :: xs) | go f xs = (f, xs) in go t [] end
  fun atTerm (Lam (x, _, b)) u = E.subst x u b
    | atTerm f u = App (f, u)

  (* The kernel does not see through a defined proposition where a proof is applied, so the bridge puts
     ((fn (v : T) => v) t) there, and (fst (pair f g)) for the first half of an equivalence. obt_checker.ML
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
      fun at u a = term st ctx u (SOME a)
      fun form s xs = (need st s; List (Text s :: xs))
      (* (word (x : a) sep body) *)
      fun binder s x a sep b bodyType =
        let val y = if member x (E.freeVars b) then name x else "_"
        in form s [List [Text y, Text ":", plain a], Text sep,
                   term st ((y, a) :: ctx) (E.subst x (Var y) b) (Option.map (fn f => f (Var y)) bodyType)] end
      (* (y. f y) *)
      fun family x a f = let val y = if member "%" (E.freeVars (f (Var "%"))) then name x else "_" in List [Text (y ^ "."), term st ((y, a) :: ctx) (f (Var y)) NONE] end
      fun piType f =
        case E.eval [] (K.infer ctx f) of
            Pi p => p
          | u => (case Option.map (E.eval []) (E.lookupDefinition u) of
                      SOME (Pi p) => p | _ => raise NotTranslated ("not a function: " ^ termToString f))
      fun application f xs =
        let
          fun go (_, []) = []
            | go (g, x :: rest) = let val (_, a, _) = piType g in at x a :: go (App (g, x), rest) end
          val arguments = go (f, xs)
        in (need st "Pi"; fn out => List (out :: arguments)) end
    in
      case t of
          Var x => Text x
        | TProp => (need st "Prop"; Text "Prop")
        | TClass => (need st "Class"; Text "Class")
        | Pi (x, a, b) => binder "Pi" x a "->" b NONE
        | Sigma (x, a, b) => binder "Sigma" x a "*" b NONE
        | Lam (x, a, b) =>
            (need st "Pi";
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
                  | _ => (case K.infer ctx t of Sigma s => s | _ => raise NotTranslated "a pair without a pair type")
            in (need st "Sigma";
                List [Text "pair", family x tyA (fn v => E.subst x v tyB), at a tyA, at b (E.subst x a tyB)]) end
        | Fst p => (need st "Sigma"; List [Text "fst", plain p])
        | Snd p => (need st "Sigma"; List [Text "snd", plain p])
        | Let (x, ty, a, b) =>
            (* as the kernel: the value keeps its stated type *)
            let val v = App (Lam ("v", ty, Var "v"), a)
            in if b = Var x then at a ty else term st ctx (E.subst x v b) expected end
        | Const _ => symbol st ctx t []
        | App (f0, u0) =>
            if isSome (identity f0) then term st ctx u0 (identity f0) else
            (case unapplied t of
                 (Const c, xs) =>
                   let
                     val n = length (parameters st c)
                     val k = Int.min (n, length xs)
                     val (own, rest) = (List.take (xs, k), List.drop (xs, k))
                     val head = symbol st ctx (Const c) own
                   in if null rest then head else application (applied (Const c, own)) rest head end
               | (f, xs) => application f xs (plain f))
        | _ => raise NotTranslated ("no rules are written for " ^ termToString t)
    end

  (* c with the arguments of its rule; a missing argument becomes a function *)
  and symbol st ctx (f as Const c) xs =
        let
          val ps = parameters st c
          val _ = need st c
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

  (* ---- rules of the constants ---- *)

  (* the definitions about c, as equations: parameter names and types, left side, right side, type *)
  fun equations (st : State) c =
    let
      val ps = parameters st c
      fun bind n = List.tabulate (n, fn i => ("%" ^ Int.toString (i + 1), #2 (List.nth (ps, i))))
      fun vars xs = List.map (Var o #1) xs
      fun inClass z x = App (App (Const "In", z), x)
      fun one d =
        if E.definitionHead d <> c then NONE
        else
          case d of
              E.DefPred (_, n, b) => SOME (bind n, applied (Const c, vars (bind n)), b)
            | E.DefOperator (_, n, b) => SOME (bind n, applied (Const c, vars (bind n)), b)
            | E.DefType (_, tys, b) => SOME (bind (length tys), applied (Const c, vars (bind (length tys))), b)
            | E.DefClass (_, b) => SOME ([], Const c, b)
            | E.DefMember (_, n, b) => SOME (("%0", TClass) :: bind n, inClass (Var "%0") (applied (Const c, vars (bind n))), b)
            | E.DefMemberTyped (_, tys, b) =>
                SOME (("%0", TClass) :: bind (length tys), inClass (Var "%0") (applied (Const c, vars (bind (length tys)))), b)
            | E.DefPairMember (_, n, b) =>
                SOME (("%x", TClass) :: ("%y", TClass) :: bind n,
                      inClass (App (App (Const "DOPair", Var "%x"), Var "%y")) (applied (Const c, vars (bind n))), b)
            | E.DefTerm (_, _, b) => SOME ([], Const c, b)
    in List.mapPartial one E.definitionTable end

  (* premises |- ... , with names the file can write for the parameters *)
  fun premises (st : State) ps =
    let
      fun go ([], ctx, names, out) = (List.rev out, ctx, names)
        | go ((x, a) :: rest, ctx, names, out) =
            let
              val base = case x of "%0" => "z" | "%x" => "x" | "%y" => "y"
                                 | _ => if String.isPrefix "%" x then String.str (String.sub ("ABCDEFG", valOf (Int.fromString (String.extract (x, 1, NONE))) - 1)) else x
              val y = nameFor (!(#used st) @ List.map #1 ctx) base
              val a' = List.foldl (fn ((u, v), t) => E.subst u (Var v) t) a names
            in go (rest, (y, a') :: ctx, names @ [(x, y)], List [Text y, Text ":", term st ctx a' NONE] :: out) end
    in go (ps, #constants st, [], []) end

  fun rule (st : State) ps conclusion =
    let
      val (out, ctx, names) = premises st ps
      fun rename t = List.foldl (fn ((u, v), t') => E.subst u (Var v) t') t names
      val before_ = String.concatWith " " (List.map flat out)
    in "    " ^ (if null ps then "" else before_ ^ "\n      |- ") ^ conclusion ctx rename (if null ps then 4 else 9) ^ " ;\n" end

  fun declaration (st : State) c : string =
      if isAxiom st c then "Axm " ^ c ^ " :\n  " ^ pretty 2 (term st (#constants st) (constantType st c) NONE) ^ " ;\n"
      else
        let
          val (ps, result) = signatureOf st c
          val typing = rule st ps (fn ctx => fn rename => fn column =>
            flat (term st ctx (rename (applied (Const c, List.map (Var o #1) ps))) NONE) ^ " : " ^
            flat (term st ctx (rename result) NONE))
          fun equation (xs, left, right) = rule st xs (fn ctx => fn rename => fn column =>
            let val a = K.infer ctx (rename left)
            in flat (term st ctx (rename left) NONE) ^ "\n         = " ^ pretty 11 (term st ctx (rename right) (SOME a)) ^
               " : " ^ flat (term st ctx a NONE) end)
          val es = List.map equation (equations st c)
        in
          "Type " ^ c ^ "\n  " ^ (if result = TProp then "Formation" else "Introduction") ^ "\n" ^ typing ^
          (if null es then "" else "  Computation\n" ^ String.concat es) ^ "End ;\n"
        end

  (* what a declaration mentions comes before it *)
  fun declarations (st : State) (forms : string list) : string list * string list =
    let
      val roots = List.rev (!(#needed st))
      fun visit (c, (done, out, types)) =
        if member c done then (done, out, types)
        else if member c forms then (c :: done, out, c :: types)
        else
          let
            val inner : State = { constants = #constants st, used = #used st, needed = ref [] }
            val text = declaration inner c
            val (done', out', types') = List.foldl visit (c :: done, out, types) (List.rev (!(#needed inner)))
          in (done', out' @ [text], types') end
      val (_, out, types) = List.foldl visit ([], [], []) roots
    in (out, types) end

  (* ---- a file ---- *)

  (* result: the theorems as text, what they need, and the theorems left out with the reason *)
  fun theorems (st : State) (decls : NBGSurfaceCompiler.CheckedTheorem list) =
    let
      fun one ({ name, theory, formula, proofTerm, ... } : NBGSurfaceCompiler.CheckedTheorem, (prev, names, out, problems)) =
        case NBGKernelBridge.elaborateExpectedWith prev (name, theory, formula, proofTerm) of
            (NONE, problem) => (prev, names, out, problems @ [(name, getOpt (problem, "rejected"))])
          | (SOME proof, _) =>
              let
                val statement = NBGKernelBridge.translateNBGTypeToDependent [] formula
                (* the bridge puts a cited theorem around the proof as a let; here it is cited by its name *)
                val ctx = List.map (fn (_, n, ty) => (n, ty)) names @ #constants st
                val count = length (List.filter (fn n => List.exists (fn (m, _, _) => m = n) prev) (distinct (NBGCompiler.freeExprVars proofTerm)))
                fun cite (0, t) = t
                  | cite (k, Let (n, _, _, t)) =
                      (case List.find (fn (m, _, _) => m = n) names of
                           SOME (_, n', _) => E.subst n (Var n') (cite (k - 1, t))
                         | NONE => raise NotTranslated ("the theorem " ^ n ^ " is cited but not translated"))
                  | cite _ = raise NotTranslated "the bridge changed the form of a proof that cites theorems"
                val n' = nameFor (!(#used st)) name
                val text =
                  "Thm " ^ n' ^ " :\n  " ^ pretty 2 (term st ctx statement NONE) ^ "\n  := " ^
                  pretty 5 (term st ctx (cite (count, proof)) (SOME statement)) ^ " ;\n"
              in
                #used st := n' :: !(#used st);
                (prev @ [(name, formula, proof)], (name, n', statement) :: names, out @ [text], problems)
              end
              handle NotTranslated m => (prev, names, out, problems @ [(name, "not translated: " ^ m)])
                   | K.TypeError m => (prev, names, out, problems @ [(name, "not translated: " ^ m)])
      and distinct [] = []
        | distinct (x :: xs) = x :: distinct (List.filter (fn y => y <> x) xs)
      val (_, _, out, problems) = List.foldl one ([], [], [], []) decls
    in (out, problems) end

  fun readFile path =
    let val i = TextIO.openIn path val s = TextIO.inputAll i in TextIO.closeIn i; s end

  (* the blocks of mktd3_types.obt: the name of the type, and its text with the comment above it *)
  fun blocks (text : string) : (string * string) list =
    let
      fun go ([], _) = []
        | go (line :: rest, lines) =
            if line = "End ;" then
              let
                val block = List.rev (line :: lines)
                val heading = valOf (List.find (String.isPrefix "Type ") block)
              in (List.nth (String.tokens Char.isSpace heading, 1), String.concatWith "\n" block ^ "\n") :: go (rest, []) end
            else go (rest, if line = "" then [] else line :: lines)
    in go (String.fields (fn c => c = #"\n") text, []) end

  (* typesFile: mktd3_types.obt. Writes target; the theorems left out, with the reason, are returned. *)
  fun translate { source : string, shown : string, typesFile : string, target : string } : int * (string * string) list =
    let
      val decls = NBGSurfaceCompiler.extractCheckedTheorems source
      val constants = NBGKernelBridge.crossCheckContext
      val st : State = { constants = constants, used = ref (keywords @ List.map #1 constants), needed = ref [] }
      val (out, problems) = theorems st decls
      val types = blocks (readFile typesFile)
      val (declared, needed) = declarations st (List.map #1 types @ ["fn"])
      val chosen = List.filter (fn (n, _) => member n ["Prop", "Class", "Pi"] orelse member n needed) types
      fun oneLine s = String.translate (fn #"\n" => " " | c => if Char.isPrint c then String.str c else "?") s
      val text =
        "# GENERATED FILE - DO NOT EDIT BY HAND.\n# From " ^ shown ^ " by ./obelisk obt (program/mktd3/theories/nbg_to_obt.ML).\n" ^
        "# Check:  ./obelisk compile FILE.obt     Show:  ./obelisk view FILE.obt\n" ^
        String.concat (List.map (fn (n, m) => "# Left out: " ^ n ^ ": " ^ oneLine m ^ "\n") problems) ^
        "\n# ---- types ----\n\n" ^ String.concatWith "\n" (List.map #2 chosen) ^
        "\n# ---- propositions, classes and axioms ----\n\n" ^ String.concatWith "\n" declared ^
        "\n# ---- theorems ----\n\n" ^ String.concatWith "\n" out
      val os = TextIO.openOut target
      val _ = (TextIO.output (os, text); TextIO.closeOut os)
    in (length out, problems) end
end;
