(**
  set_theory_prover/program/mktd3/theories/mktd3_to_obt.ML
  Writes a .mktd3 file as a theory file (.obt): ./obelisk obt FILE.mktd3 -o FILE.obt

  .mktd3 text -> ProofExpressionReader -> ProofExpressionToPedestal, which gives pedestal terms that the MKTD3 pedestal has
  checked -> this file, which writes them in the notation of program/obt/obt_type_checker.ML, after the rules
  of the types and constants they use. obt_type_checker.ML then checks the result without the MKTD3 pedestal.

  [WHY] Not trusted: a mistake here gives a file that obt_type_checker.ML rejects, or a theorem whose
  statement is there to read. Needs term_to_obt.ML, which writes the terms.
**)

structure Mktd3ToObt =
struct
  open TermToObt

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
            (* [WHY] applied to its parameters: an equation between two functions would not apply to (c x) *)
            | E.DefTerm (_, _, b) => SOME (ps, applied (Const c, vars ps), List.foldl (fn (x, f) => atTerm f x) b (vars ps))
    in List.mapPartial one (E.definitionTable ()) end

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

  (* A symbol with one equation c x1 ... xn := body is a definition: the type checker sees that its name is new and that its
     body has the type, and reports no rule for it. A class given by its members, (In z (c x)) =COMP= ..., is
     no definition in this sense: that there is such a class is an axiom, so it stays a rule. *)
  fun definition (st : State) c : string option =
    case List.filter (fn d => E.definitionHead d = c) (E.definitionTable ()) of
        [E.DefMember _] => NONE
      | [E.DefMemberTyped _] => NONE
      | [E.DefPairMember _] => NONE
      | [_] =>
          (case equations st c of
               [(xs, left, right)] =>
                 let
                   val (out, ctx, names) = premises st xs
                   fun rename t = List.foldl (fn ((u, v), t') => E.subst u (Var v) t') t names
                   val a = K.infer ctx (rename left)
                   (* [WHY] A type is written with its universe, as in abbrevTerm NatW : (LargeType 0): abbrevType would say
                      only that it is a type, and a rule that asks for its level would not apply. *)
                   val (word, stated) = case a of TProp => ("abbrevFm", "") | _ => ("abbrevTerm", " : " ^ flat (term st ctx a NONE))
                 in SOME (word ^ " " ^ String.concatWith " " (c :: List.map flat out) ^ stated ^ "\n  := " ^
                          pretty 5 (term st ctx (rename right) (SOME a)) ^ " ;\n") end
             | _ => NONE)
      | _ => NONE

  (* [WHY] A file that cites a theorem of the library does not contain its proof. The type checker needs an Axm for
     it, and the comment tells the reader which of these the library proves. *)
  val citedTheoremNote = "# A theorem of the MKTD3 library, assumed in this file:\n"
  fun provedByLibrary c = List.exists (fn (n, _) => n = c) ProofExpressionToPedestal.citedTheorems

  (* [WHY] (operator, 2026-12-27) A Type block has its five sections in one order, and an empty one says why it is empty.
     The record has a field for each, so a block without one cannot be written. *)
  datatype section = Rules of string list | NoRule of string
  fun type_block c {formation, introduction, elimination, computation, uniqueness} =
    let
      fun shown (heading, Rules rs) = "  " ^ heading ^ "\n" ^ String.concat rs
        | shown (heading, NoRule reason) = "  " ^ heading ^ "\n    # No rule" ^ reason ^ "\n"
    in
      "Type " ^ c ^ "\n" ^ String.concat (List.map shown
        [("Formation", formation), ("Introduction", introduction), ("Elimination", elimination),
         ("Computation", computation), ("Uniqueness", uniqueness)]) ^ "End ;\n"
    end
  (* a sort of the library: defined by equations, or known only by the axioms that mention it *)
  fun sort_block c typing [] =
        let val primitive = NoRule (": " ^ c ^ " has no definition; what holds of it is said by the axioms that mention it.")
        in type_block c {formation = Rules [typing], introduction = primitive, elimination = primitive,
             computation = NoRule ": a Computation rule says what an Elimination rule gives, and there is none.",
             uniqueness = NoRule ": without an Elimination rule an element has no parts to be put together again from."} end
    | sort_block c typing equations =
        let fun as_defined use = NoRule (" of its own: " ^ c ^ " stands for what the Computation rules give, and " ^ use)
        in type_block c {formation = Rules [typing], introduction = as_defined "is introduced as that is.",
             elimination = as_defined "is used as that is.", computation = Rules equations,
             uniqueness = as_defined "what is unique there is unique here."} end

  fun declaration (st : State) c : string =
      if isAxiom st c then (if provedByLibrary c then citedTheoremNote else "") ^ "Axm " ^ c ^ " :\n  " ^ pretty 2 (term st (#constants st) (constantType st c) NONE) ^ " ;\n"
      else case definition st c of SOME text => text | NONE =>
        let
          val (ps, result) = signatureOf st c
          val typing = rule st ps (fn ctx => fn rename => fn column =>
            flat (term st ctx (rename (applied (Const c, List.map (Var o #1) ps))) NONE) ^ " : " ^
            flat (term st ctx (rename result) NONE))
          fun equation (xs, left, right) = rule st xs (fn ctx => fn rename => fn column =>
            let val a = K.infer ctx (rename left)
            in flat (term st ctx (rename left) NONE) ^ "\n         =COMP= " ^ pretty 16 (term st ctx (rename right) (SOME a)) ^
               " : " ^ flat (term st ctx a NONE) end)
          val es = List.map equation (equations st c)
        in
          (* a sort is a type, with its formation rule; an element of another type is a constant *)
          (case result of TProp => sort_block c typing es | Universe _ => sort_block c typing es | SmallUniverse _ => sort_block c typing es
                        | _ => "Const " ^ c ^ "\n" ^ typing ^ (if null es then "" else "  Computation\n" ^ String.concat es) ^ "End ;\n")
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
            val inner : State = { constants = #constants st, used = #used st, needed = ref [], abbrevs = [], expand = fn t => t }
            val text = declaration inner c
            val (done', out', types') = List.foldl visit (c :: done, out, types) (List.rev (!(#needed inner)))
          in (done', out' @ [text], types') end
      val (_, out, types) = List.foldl visit ([], [], []) roots
    in (out, types) end

  (* ---- a file ---- *)

  (* result: the theorems as text, what they need, and the theorems left out with the reason *)
  fun theorems (st : State) (decls : ProofExpressionReader.CheckedTheorem list) =
    let
      fun one ({ name, theory, formula, proofTerm, ... } : ProofExpressionReader.CheckedTheorem, (prev, names, out, problems)) =
        case ProofExpressionToPedestal.elaborateExpectedWith prev (name, theory, formula, proofTerm) of
            (NONE, problem) => (prev, names, out, problems @ [(name, getOpt (problem, "rejected"))])
          | (SOME proof, _) =>
              let
                val statement = ProofExpressionToPedestal.translateNBGTypeToDependent [] formula
                (* the bridge puts a cited theorem around the proof as a let; here it is cited by its name *)
                val ctx = List.map (fn (_, n, ty) => (n, ty)) names @ #constants st
                val count = length (List.filter (fn n => List.exists (fn (m, _, _) => m = n) prev) (distinct (ProofExpressions.freeExprVars proofTerm)))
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

  (* typesFile: mktd3_types.obt. origin: where the theorems come from, for the heading of the file.
     Writes target; the theorems left out, with the reason, are returned. *)
  fun write { decls : ProofExpressionReader.CheckedTheorem list, origin : string, typesFile : string, target : string } : int * (string * string) list =
    let
      val constants = ProofExpressionToPedestal.crossCheckContext
      val st : State = { constants = constants, used = ref (keywords @ List.map #1 constants), needed = ref [], abbrevs = [], expand = fn t => t }
      val (out, problems) = theorems st decls
      val types = blocks (readFile typesFile)
      val (declared, needed) = declarations st (List.map #1 types @ ["fn"])
      val chosen = List.filter (fn (n, _) => member n ["prop", "Class", "Forall", "Pi"] orelse member n needed) types
      fun oneLine s = String.translate (fn #"\n" => " " | c => if Char.isPrint c then String.str c else "?") s
      val text =
        "# GENERATED FILE - DO NOT EDIT BY HAND.\n# From " ^ origin ^ " (program/mktd3/theories/mktd3_to_obt.ML).\n" ^
        "# Check:  ./obelisk compile FILE.obt     Show:  ./obelisk view FILE.obt\n" ^
        String.concat (List.map (fn (n, m) => "# Left out: " ^ n ^ ": " ^ oneLine m ^ "\n") problems) ^
        "\n# ---- types ----\n\n" ^ String.concatWith "\n" (List.map #2 chosen) ^
        "\n# ---- propositions, classes and axioms ----\n\n" ^ String.concatWith "\n" declared ^
        "\n# ---- theorems ----\n\n" ^ String.concatWith "\n" out
      val os = TextIO.openOut target
      val _ = (TextIO.output (os, text); TextIO.closeOut os)
    in (length out, problems) end

  fun translate { source : string, shown : string, typesFile : string, target : string } =
    write { decls = ProofExpressionReader.extractCheckedTheorems source, origin = shown ^ " by ./obelisk obt",
            typesFile = typesFile, target = target }

  (* A proof expression stated in SML, which has no written formula: it is the one ProofExpressions finds. *)
  fun library (name : string, proof : ProofExpressions.Expr) : ProofExpressionReader.CheckedTheorem =
    { name = name, theoryName = nameMKTD3, theory = ProofExpressions.MK_Impredicative, formula = ProofExpressions.typeCheckWithTheory ProofExpressions.MK_Impredicative [] proof,
      proofTerm = proof, proofSize = 0, normalizedSize = 0 }
end;
