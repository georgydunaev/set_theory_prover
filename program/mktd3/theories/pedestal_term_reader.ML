(**
  set_theory_prover/program/mktd3/theories/pedestal_term_reader.ML
  PLAN 11 step 4 (#8422): the term layer of .mktd3 files of the theory MKTD3. Declarations:
      theory MKTD3;   (theory MKTD2; in a .mktd2 file: the extension names the theory)
      use "file.mktd3";
      section "Name";   subsection "Name";
      type NAME;   (the place of the declaration of the type NAME of theories/mktd3_types.obt in the theory file)
      abbrevType NAME (x y : TERM) (z : TERM) := TERM;   (a type)
      abbrevFm likewise (a formula); abbrevTerm, abbrevPrf NAME (params) : TYPE := TERM;
      definition NAME (params) : TYPE := TERM;   (a new symbol, equal to its body; TYPE is Prop or Class)
      member definition NAME (params) (z : Class) := TERM;   (a new class symbol: z in NAME params == TERM)
      pair definition NAME (params) (x y : Class) := TERM;   (the same for its Dunaev pairs: DOPair x y in NAME params == TERM)
      constant NAME : TERM;
      axiom NAME : TERM;   (a constant, and the theorem of the same name that it proves)
      term theorem NAME : TERM := TERM;
      term theorem NAME : TERM by TACTIC DEPTH;
      discouraged NAME : REASON use A B allowed C D;   (a label, shared/libs/discouraged_usage.ML)
  TERM is the concrete syntax of DependentSyntax.Term read by TheoryReader, with its abbreviations
  and the ascription (typed T e), which is let val asT : T = e in asT end.
  Comments: # to the end of the line, and (* ... *). Invariants: pedestal_term_reader.ML.dev.md.

  [WHY] Not trusted: it reads text and runs searches; every statement and proof it returns is
  checked by DependentTypeChecker before it counts (checkEntries).
  [WHY] Loaded after the MKTD3 library, because the tactics are the library's search procedures
  (LibraryBase.routine, LibraryBase.classEquation).
**)

structure PedestalTermReader =
struct
  open DependentSyntax

  exception TermLayerError of string

  (* What the body of an abbreviation is (decision mktd3/no-repetition). *)
  datatype Kind = KType | KFm | KTerm | KPrf

  fun kindWord KType = "abbrevType"
    | kindWord KFm = "abbrevFm"
    | kindWord KTerm = "abbrevTerm"
    | kindWord KPrf = "abbrevPrf"

  fun kindOfWord "abbrevType" = SOME KType
    | kindOfWord "abbrevFm" = SOME KFm
    | kindOfWord "abbrevTerm" = SOME KTerm
    | kindOfWord "abbrevPrf" = SOME KPrf
    | kindOfWord _ = NONE

  fun kindName KType = "a type"
    | kindName KFm = "a formula"
    | kindName KTerm = "a class or object"
    | kindName KPrf = "a proof"

  (* What a definition gives: the symbol applied to its parameters, its members, or its Dunaev pairs. *)
  datatype Form = Equation | ByMembers | ByPairs
  (* the form and the rest of a declaration whose first word is w, if it is a definition *)
  fun definitionStart (w : string, rest : string) (next : string -> string * string) : (Form * string) option =
    case w of
        "definition" => SOME (Equation, rest)
      | "member" => (case next rest of ("definition", r) => SOME (ByMembers, r) | _ => NONE)
      | "pair" => (case next rest of ("definition", r) => SOME (ByPairs, r) | _ => NONE)
      | _ => NONE

  datatype Entry =
      Section of int * string                 (* depth 1 = section, 2 = subsection *)
    | Abbrev of { kind: Kind, name: string, params: (string * Term) list, ty: Term option, body: Term, file: string }
    | Definition of { name: string, definition: DependentEval.Definition, file: string }
    | Constant of string * Term
    | Theorem of { name: string, statement: Term, proof: Term, file: string }
    | Discouraged of string * DiscouragedUsage.Advice

  datatype ProofSource = ProofTokens of TheoryReader.Token vector | ByTactic of string * int

  fun fail (file : string) (m : string) = raise TermLayerError (file ^ ": " ^ m)

  (* The text without comments; a comment becomes one space, its newlines kept. *)
  fun stripComments (file : string) (text : string) : string =
    let
      fun go [] acc = String.implode (List.rev acc)
        | go (#"\"" :: cs) acc = str cs (#"\"" :: acc)
        | go (#"#" :: cs) acc = go (lineEnd cs) (#" " :: acc)
        | go (#"(" :: #"*" :: cs) acc = block cs (#" " :: acc)
        | go (c :: cs) acc = go cs (c :: acc)
      and str [] _ = fail file "unterminated string"
        | str (#"\"" :: cs) acc = go cs (#"\"" :: acc)
        | str (c :: cs) acc = str cs (c :: acc)
      and lineEnd [] = []
        | lineEnd (cs as #"\n" :: _) = cs
        | lineEnd (_ :: cs) = lineEnd cs
      and block [] _ = fail file "unterminated comment (* ... *)"
        | block (#"*" :: #")" :: cs) acc = go cs acc
        | block (#"\n" :: cs) acc = block cs (#"\n" :: acc)
        | block (_ :: cs) acc = block cs acc
    in go (String.explode text) [] end

  (* The declarations, each without its ";". *)
  fun declarations (file : string) (text : string) : string list =
    let
      fun trim s = Substring.string (Substring.dropr Char.isSpace (Substring.dropl Char.isSpace (Substring.full s)))
      fun go [] cur acc =
            if trim (String.implode (List.rev cur)) = "" then List.rev acc
            else fail file ("the last declaration has no ';': " ^ trim (String.implode (List.rev cur)))
        | go (#";" :: cs) cur acc = go cs [] (trim (String.implode (List.rev cur)) :: acc)
        | go (#"\"" :: cs) cur acc = inString cs (#"\"" :: cur) acc
        | go (c :: cs) cur acc = go cs (c :: cur) acc
      (* a ";" inside a string, as in a section title, ends nothing *)
      and inString [] _ _ = fail file "unterminated string"
        | inString (#"\"" :: cs) cur acc = go cs (#"\"" :: cur) acc
        | inString (c :: cs) cur acc = inString cs (c :: cur) acc
    in go (String.explode (stripComments file text)) [] [] end

  (* [WHY] A name like \Gamma_1 is for variables only (decision systems/display-names): a declared symbol or theorem gets
     its look from its page. *)
  fun declaredName (file : string) (n : string) : string =
    if DisplayName.may_occur n then fail file (n ^ ": such a name is for variables only") else n

  fun firstWord (s : string) : string * string =
    let
      val ss = Substring.dropl Char.isSpace (Substring.full s)
      val (w, rest) = Substring.splitl (not o Char.isSpace) ss
    in (Substring.string w, Substring.string (Substring.dropl Char.isSpace rest)) end

  fun quoted (file : string) (s : string) : string =
    let val n = String.size s
    in
      if n >= 2 andalso String.sub (s, 0) = #"\"" andalso String.sub (s, n - 1) = #"\""
      then String.substring (s, 1, n - 2)
      else fail file ("expected a name in quotes, got " ^ s)
    end

  (* type NAME: the pedestal has the type already, so the declaration only says where the theory file and the outline show its rules
     (decision systems/type-declarations). *)
  fun typeName (file : string) (s : string) : string =
    case String.tokens Char.isSpace s of
        [n] => if CharVector.all (fn c => Char.isAlphaNum c orelse c = #"_") n then n else fail file ("type " ^ s ^ ": expected the name of a type")
      | _ => fail file ("type " ^ s ^ ": expected one name")

  (* NAME : rest *)
  fun nameAndRest (file : string) (s : string) : string * string =
    let
      val (n, rest) = firstWord s
      val (c, rest2) = firstWord rest
    in
      if n = "" then fail file "expected a name"
      else if c = ":" then (declaredName file n, rest2)
      else if String.isPrefix ":" c then (declaredName file n, String.extract (rest, 1, NONE))
      else fail file ("expected ':' after " ^ n)
    end

  (* The tokens of a statement and the rest after it: ":=" TERM, or "by" TACTIC DEPTH. *)
  fun splitProof (file : string) (toks : TheoryReader.Token vector) =
    let
      val n = Vector.length toks
      fun at i = Vector.sub (toks, i)
      fun slice i j = VectorSlice.vector (VectorSlice.slice (toks, i, SOME (j - i)))
      fun find i depth =
        if i >= n then fail file "a theorem needs ':= PROOF' or 'by TACTIC DEPTH'"
        else
          case (at i, depth) of
              (TheoryReader.LPar, _) => find (i + 1) (depth + 1)
            | (TheoryReader.RPar, _) => find (i + 1) (depth - 1)
            | (TheoryReader.Assign, 0) => (slice 0 i, ProofTokens (slice (i + 1) n))
            | (TheoryReader.Word "by", 0) =>
                (case (i + 3 = n, if i + 2 < n then SOME (at (i + 1), at (i + 2)) else NONE) of
                     (true, SOME (TheoryReader.Word t, TheoryReader.Num d)) =>
                       (slice 0 i, ByTactic (t, IntInf.toInt d handle Overflow => fail file "the depth of a tactic is too large"))
                   | _ => fail file "expected 'by TACTIC DEPTH'")
            | _ => find (i + 1) depth
    in find 0 0 end
    handle Subscript => fail file "malformed theorem"

  (* [WHY] The statement decides the arguments of a search: classEquation takes the classes bound in
     front of an equation Id Class lhs rhs, routine takes the whole statement as its goal. *)
  fun runTactic (file : string) (name : string) (tactic : string) (depth : int) (statement : Term) : Term =
    let
      fun classBinders (Pi (x, TClass, body)) acc = classBinders body (x :: acc)
        | classBinders t acc = (List.rev acc, t)
    in
      (case tactic of
           "routine" => LibraryBase.routine depth statement
         | "classEquation" =>
             (case classBinders statement [] of
                  (xs, Id (TClass, lhs, rhs)) => LibraryBase.classEquation depth xs lhs rhs
                | _ => fail file (name ^ ": classEquation proves Pi (x ... : Class) -> (Id Class lhs rhs)"))
         | _ => fail file (name ^ ": unknown tactic " ^ tactic ^ " (known: routine, classEquation)"))
      handle Fail m => fail file (name ^ ": " ^ tactic ^ " " ^ Int.toString depth ^ " found no proof (" ^ m ^ ")")
    end

  (* [WHY] A statement or proof may leave out its outermost parentheses, as in
     Pi (A : Class) -> T; tokens that are more than one term are read as if in parentheses. *)
  fun parenthesise (toks : TheoryReader.Token vector) : TheoryReader.Token vector =
    let
      val n = Vector.length toks
      fun items i depth count =
        if i >= n then count
        else
          case Vector.sub (toks, i) of
              TheoryReader.LPar => items (i + 1) (depth + 1) (if depth = 0 then count + 1 else count)
            | TheoryReader.RPar => items (i + 1) (depth - 1) count
            | _ => items (i + 1) depth (if depth = 0 then count + 1 else count)
    in
      (* a let ... end is one term, whatever it contains at depth 0 *)
      if n > 0 andalso Vector.sub (toks, 0) = TheoryReader.Word "let" then toks
      else if items 0 0 0 > 1
      then Vector.concat [Vector.fromList [TheoryReader.LPar], toks, Vector.fromList [TheoryReader.RPar]]
      else toks
    end

  fun readTermTokens (file : string) (what : string) (toks : TheoryReader.Token vector) : Term =
    TheoryReader.readTokens (parenthesise toks)
    handle TheoryReader.TheoryReadError m => fail file (what ^ ": " ^ m)

  (* ---- Abbreviations ---- *)

  (* name, parameters, body with the parameters free; the body is already expanded *)
  type Abbreviation = string * string list * Term

  fun spine (App (f, a)) args = spine f (a :: args)
    | spine h args = (h, args)

  fun applyAll f args = List.foldl (fn (a, g) => App (g, a)) f args

  (* [WHY] Hereditary instantiation: a parameter given a family fn (x : A) => phi and applied in the
     body, as (P t), becomes phi with t for x, so expansion leaves no redex that the SML helpers
     never built. Binders of the body are renamed only where they would capture a free variable
     of an argument, so the result is the term the SML helper builds. *)
  fun instantiate (env : (string * Term) list) (t : Term) : Term =
    let
      val argFree = List.concat (List.map (fn (_, a) => DependentEval.freeVars a) env)
      fun lookup x = Option.map #2 (List.find (fn (y, _) => y = x) env)
      fun beta (Lam (y, _, b)) (e :: es) = beta (DependentEval.subst y e b) es
        | beta f es = applyAll f es
      (* the body of a binder of y: y hides a parameter of its name, and is renamed if it would
         capture a free variable of an argument *)
      (* [WHY] The name a binder of the body takes: the name of the family argument's own binder,
         when the body applies that family to it, as Exists S (fn (a : S) => phi) binds a, so that
         a statement shows the names its author wrote; else its own name. *)
      fun preferred y body =
        let
          fun famBinder (App (Var p, Var z)) =
                if z = y then
                  (case lookup p of SOME (Lam (a, _, _)) => SOME a | _ => NONE)
                else NONE
            | famBinder _ = NONE
          val found = ref NONE
          val _ = DependentSyntax.mapTerm
                    (fn u => (case (!found, famBinder u) of (NONE, SOME a) => found := SOME a | _ => (); NONE)) body
        in
          case !found of
              SOME a => if a <> y andalso a <> "_" andalso not (List.exists (fn v => v = a) (argFree @ DependentEval.freeVars body))
                        then a else y
            | NONE => y
        end
      fun under y0 body0 (k : string * Term -> Term) : Term =
        let
          val y = preferred y0 body0
          val body = if y = y0 then body0 else DependentEval.subst y0 (Var y) body0
          val env' = List.filter (fn (x, _) => x <> y) env
        in
          if List.exists (fn v => v = y) argFree then
            let val y' = DependentEval.fresh y (argFree @ DependentEval.freeVars body)
            in k (y', instantiate env' (DependentEval.subst y (Var y') body)) end
          else k (y, instantiate env' body)
        end
      fun f (u : Term) : Term option =
        case u of
            Var x => lookup x
          | App _ =>
              (case spine u [] of
                   (Var x, args) =>
                     (case lookup x of
                          SOME a => SOME (beta a (List.map go args))
                        | NONE => NONE)
                 | _ => NONE)
          | Pi (y, a, b) => SOME (under y b (fn (y', b') => Pi (y', go a, b')))
          | Sigma (y, a, b) => SOME (under y b (fn (y', b') => Sigma (y', go a, b')))
          | Lam (y, a, b) => SOME (under y b (fn (y', b') => Lam (y', go a, b')))
          | Let (y, ty, e1, e2) => SOME (under y e2 (fn (y', e2') => Let (y', go ty, go e1, e2')))
          | _ => NONE
      and go u = DependentSyntax.mapTerm f u
    in if List.null env then t else go t end

  (* Every use of an abbreviation replaced by its body; a use gives at least its parameters. *)
  fun expand (file : string) (abbrevs : Abbreviation list) (t : Term) : Term =
    let
      fun find c = List.find (fn (n, _, _) => n = c) abbrevs
      fun f (u : Term) : Term option =
        case spine u [] of
            (* [WHY] (typed T e) writes the type of e out: application needs the type of a
               function as a product as it stands; conversion unfolds definitions, application
               does not. *)
            (Const "typed", ty :: e :: rest) =>
              let
                val (ty', e') = (go ty, go e)
                val x = DependentEval.fresh "asT" (DependentEval.freeVars ty' @ DependentEval.freeVars e')
              in SOME (applyAll (Let (x, ty', e', Var x)) (List.map go rest)) end
          | (Const "typed", _) => fail file "typed takes a type and a term"
          | (Const c, args) =>
              (case find c of
                   NONE => NONE
                 | SOME (_, params, body) =>
                     let
                       val k = List.length params
                       val args' = List.map go args
                     in
                       if List.length args' < k then
                         fail file ("the abbreviation " ^ c ^ " takes " ^ Int.toString k ^ " arguments")
                       else
                         SOME (applyAll (instantiate (ListPair.zip (params, List.take (args', k))) body)
                                        (List.drop (args', k)))
                     end)
          | _ => NONE
      and go u = DependentSyntax.mapTerm f u
    in go t end

  (* NAME (x y : A) (z : B) := TERM, or NAME := TERM. The body is read as fn (x y : A) (z : B) => TERM,
     so that the parameters are variables, and the binders are taken off again. *)
  (* NAME (params) [: TYPE] := BODY: the name, the parameter names, the type and the body, each read
     under fn (params) => ..., so that the parameters are variables *)
  fun abbreviationSource (file : string) (text : string) : string * string list * Term option * Term =
    let
      val toks = TheoryReader.tokenize text
        handle TheoryReader.TheoryReadError m => fail file ("abbreviation: " ^ m)
      val n = Vector.length toks
      val name = case (if n > 0 then SOME (Vector.sub (toks, 0)) else NONE) of
                     SOME (TheoryReader.Word w) => declaredName file w
                   | _ => fail file "an abbreviation begins with its name"
      fun assignAt i = if i >= n then fail file (name ^ ": expected ':='")
                       else if Vector.sub (toks, i) = TheoryReader.Assign then i else assignAt (i + 1)
      val a = assignAt 1
      fun slice i j = VectorSlice.vector (VectorSlice.slice (toks, i, SOME (j - i)))
      (* the ":" of the type is the first one outside the parameter groups *)
      fun colonAt i depth =
        if i >= a then NONE
        else case Vector.sub (toks, i) of
                 TheoryReader.LPar => colonAt (i + 1) (depth + 1)
               | TheoryReader.RPar => colonAt (i + 1) (depth - 1)
               | TheoryReader.Colon => if depth = 0 then SOME i else colonAt (i + 1) depth
               | _ => colonAt (i + 1) depth
      val colon = colonAt 1 0
      val groups = slice 1 (getOpt (colon, a))
      val body = slice (a + 1) n
      (* the names of the groups: the words after an outermost "(" up to its ":" *)
      fun names i depth inNames acc =
        if i >= Vector.length groups then List.rev acc
        else case Vector.sub (groups, i) of
                 TheoryReader.LPar => names (i + 1) (depth + 1) (depth = 0) acc
               | TheoryReader.RPar => names (i + 1) (depth - 1) false acc
               | TheoryReader.Colon => names (i + 1) depth false acc
               | TheoryReader.Word w => names (i + 1) depth inNames (if inNames andalso depth = 1 then w :: acc else acc)
               | _ => names (i + 1) depth false acc
      val params = names 0 0 false []
      fun under what toks =
        if List.null params then readTermTokens file what toks
        else
          readTermTokens file what
            (Vector.concat [Vector.fromList [TheoryReader.LPar, TheoryReader.Word "fn"], groups,
                            Vector.fromList [TheoryReader.DArrow], parenthesise toks,
                            Vector.fromList [TheoryReader.RPar]])
      val ty = Option.map (fn c => under (name ^ " (type)") (slice (c + 1) a)) colon
    in (name, params, ty, under name body) end

  fun readAbbreviation (file : string) (abbrevs : Abbreviation list) (text : string)
        : Abbreviation * (string * Term) list * Term option =
    let
      val (name, params, ty, term) = abbreviationSource file text
      val _ = if List.exists (fn (m, _, _) => m = name) abbrevs
              then fail file ("the abbreviation " ^ name ^ " is defined twice") else ()
      fun peel 0 t acc = (List.rev acc, t)
        | peel k (Lam (x, ty, b)) acc = peel (k - 1) b ((x, ty) :: acc)
        | peel _ _ _ = fail file (name ^ ": malformed parameters")
      val k = List.length params
      val (typedParams, body) = peel k (expand file abbrevs term) []
      val ty' = Option.map (fn t => #2 (peel k (expand file abbrevs t) [])) ty
    in ((name, params, body), typedParams, ty') end

  (* The definition of a new symbol, with the parameters written %1, %2, ... and the member %0, as in
     DependentEval.Definition (of a pair: %x and %y). Not checked here: DependentTypeChecker.define does. *)
  fun readDefinition (file : string) (abbrevs : Abbreviation list) (form : Form) (text : string)
        : string * DependentEval.Definition =
    let
      val ((name, names, body), params, ty) = readAbbreviation file abbrevs text
      fun err m = fail file ("definition " ^ name ^ ": " ^ m)
      fun distinct [] = true
        | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
      val _ = if distinct names then () else err "two parameters have the same name"
      val (params', member') =
        case (form, ty, List.rev params) of
            (Equation, _, _) => (params, [])
          | (_, SOME _, _) => err "a member or pair definition states no type; its symbol is a class"
          | (ByMembers, NONE, (z, TClass) :: rest) => (List.rev rest, [(z, Var "%0")])
          | (ByMembers, _, _) => err "the last parameter of a member definition is the member, (z : Class)"
          | (ByPairs, NONE, (y, TClass) :: (x, TClass) :: rest) => (List.rev rest, [(x, Var "%x"), (y, Var "%y")])
          | (ByPairs, _, _) => err "the last two parameters of a pair definition are the pair, (x y : Class)"
      val tys = List.map #2 params'
      val n = List.length tys
      val classes = List.all (fn t => t = TClass) tys
      val template = DependentEval.instantiate body
        (member' @ ListPair.map (fn ((x, _), i) => (x, Var ("%" ^ Int.toString i))) (params', List.tabulate (n, fn i => i + 1)))
      open DependentEval
    in
      (name,
       case (form, ty) of
           (ByMembers, _) => if classes then DefMember (name, n, template) else DefMemberTyped (name, tys, template)
         | (ByPairs, _) => if classes then DefPairMember (name, n, template)
                           else err "the parameters of a pair definition are classes"
         | (Equation, SOME TProp) => if classes then DefPred (name, n, template) else DefType (name, tys, template)
         | (Equation, SOME TClass) =>
             if n = 0 then DefClass (name, template)
             else if classes then DefOperator (name, n, template)
             else err "the parameters of a class are classes; use 'member definition' for others"
         | (Equation, _) => err "states its type, Prop or Class: definition NAME (params) : TYPE := TERM")
    end

  fun dirOf (path : string) : string =
    case List.rev (String.fields (fn c => c = #"/") path) of
        _ :: rest => String.concatWith "/" (List.rev ("" :: rest))
      | [] => ""

  fun readFile (path : string) : string =
    TheorySource.read path handle IO.Io _ => raise TermLayerError ("cannot read " ^ path)

  (* The theory of a source file, named by its extension: MKTD3 for .mktd3, MKTD2 for .mktd2. *)
  fun theoryOfPath (p : string) : string =
    case OS.Path.ext p of
        SOME "mktd3" => "MKTD3"
      | SOME "mktd2" => "MKTD2"
      | _ => raise TermLayerError (p ^ ": the term layer reads .mktd3 and .mktd2 files")

  (* What decl gives for each declaration of a file and of the files it uses, in order; theory and
     use are handled here, and a used file is read once. *)
  fun walkFiles (path : string) (decl : string -> string -> 'a list) : 'a list =
    let
      val seen = ref ([] : string list)
      fun file (p : string) (including : string list) =
        if List.exists (fn q => q = p) including then raise TermLayerError ("'use' makes a cycle at " ^ p)
        else if List.exists (fn q => q = p) (!seen) then []
        else
          let
            val _ = seen := p :: !seen
            val decls = declarations p (readFile p)
            (* [WHY] FACTBOOK section 1, "One extension, one theory": the extension names the theory. *)
            val theory = theoryOfPath p
            fun one d =
              case firstWord d of
                  ("theory", _) => fail p "a file names its theory once, in its first declaration"
                | ("use", q) => file (dirOf p ^ quoted p q) (p :: including)
                | _ => decl p d
          in
            case decls of
                first :: rest =>
                  (case firstWord first of
                       ("theory", named) =>
                         if named = theory then List.concat (List.map one rest)
                         else fail p ("a ." ^ String.map Char.toLower theory ^ " file is of the theory " ^
                                      theory ^ ", not " ^ named)
                     | _ => fail p ("a file begins with its theory, as in 'theory " ^ theory ^ ";'"))
              | [] => fail p "an empty file"
          end
    in file path [] end

  fun tokens (p : string) (n : string) (t : string) =
    TheoryReader.tokenize t handle TheoryReader.TheoryReadError m => fail p (n ^ ": " ^ m)

  (* The entries of a file and of the files it uses, in order. *)
  fun readEntries (path : string) : Entry list =
    let
      val abbrevs = ref ([] : Abbreviation list)
      (* [WHY] A definition is checked and added while the file is read: the searches of 'by TACTIC' run during
         reading and may need it. The context holds the names before it, with their types. *)
      val context = ref LibraryBase.globalTheoremContext
      (* a constant or an axiom: a new name with its type; which ones the library may have is checked in verified_theorems.ML *)
      fun declare p rest =
        let
          val (n, t) = nameAndRest p rest
          val ty = expand p (!abbrevs) (readTermTokens p n (tokens p n t))
        in
          context := DependentTypeChecker.assume (!context) (n, ty)
                     handle DependentTypeChecker.TypeError m => fail p (n ^ ": " ^ m);
          (n, ty)
        end
      val labels = ref ([] : (string * DiscouragedUsage.Advice) list)
      fun discouraged p rest =
        let
          val (n, text) = nameAndRest p rest
          val l = (n, DiscouragedUsage.readAdvice text
                      handle DiscouragedUsage.DiscouragedError m => fail p ("discouraged " ^ n ^ ": " ^ m))
          val () = DiscouragedUsage.checkLabel (!labels) l
                   handle DiscouragedUsage.DiscouragedError m => fail p ("discouraged " ^ m)
        in labels := l :: !labels; [Discouraged l] end
      fun define p form text =
        let val (n, d) = readDefinition p (!abbrevs) form text
        in context := DependentTypeChecker.define (!context) d
                      handle DependentTypeChecker.TypeError m => fail p m;
           [Definition { name = n, definition = d, file = p }] end
      fun decl p d =
        case firstWord d of
            ("section", q) => [Section (1, quoted p q)]
          | ("subsection", q) => [Section (2, quoted p q)]
          | ("type", n) => (ignore (typeName p n); [])
          | ("constant", rest) => [Constant (declare p rest)]
          | ("axiom", rest) =>
              let val (n, st) = declare p rest
              in [Constant (n, st), Theorem { name = n, statement = st, proof = Const n, file = p }] end
          | ("discouraged", rest) => discouraged p rest
          | ("term", rest) =>
              (case firstWord rest of
                   ("theorem", rest2) =>
                     let
                       val (n, body) = nameAndRest p rest2
                       val (stToks, how) = splitProof p (tokens p n body)
                       val st = expand p (!abbrevs) (readTermTokens p n stToks)
                       val pr =
                         case how of
                             ProofTokens prToks => expand p (!abbrevs) (readTermTokens p (n ^ " (proof)") prToks)
                           | ByTactic (t, depth) => runTactic p n t depth st
                     in DependentTypeChecker.declaredNew (!context) (n, st)
                        handle DependentTypeChecker.TypeError m => fail p m;
                        context := !context @ [(n, st)];
                        [Theorem { name = n, statement = st, proof = pr, file = p }] end
                 | _ => fail p ("expected 'term theorem', got: term " ^ rest))
          | (w, rest) =>
              (case kindOfWord w of
                   SOME kind =>
                     let val (a as (n, _, body), params, ty) = readAbbreviation p (!abbrevs) rest
                     in abbrevs := a :: !abbrevs;
                        [Abbrev { kind = kind, name = n, params = params, ty = ty, body = body, file = p }]
                     end
                 | NONE => (case definitionStart (w, rest) firstWord of
                                SOME (form, text) => define p form text
                              | NONE => fail p ("unknown declaration '" ^ w ^ "'")))
    in walkFiles path decl end

  (* The declarations as the files write them, abbreviations not expanded, without the labels. An abbreviation's type and
     body are read under fn (params) => ..., so that the parameters are variables. *)
  datatype SourceEntry =
      SourceAbbrev of { kind: Kind, name: string, params: string list, ty: Term option, term: Term }
    | SourceDefinition of { name: string, form: Form, params: string list, ty: Term option, term: Term }
    | SourceConstant of string * Term
    | SourceTheorem of { name: string, statement: Term, proof: Term option }
    | SourceSection of int * string           (* as Section *)
    | SourceType of string

  fun sourceEntries (path : string) : (string * SourceEntry) list =
    let
      fun definition p form text =
        let val (n, params, ty, t) = abbreviationSource p text
        in [(p, SourceDefinition { name = n, form = form, params = params, ty = ty, term = t })] end
      fun decl p d =
        case firstWord d of
            ("section", q) => [(p, SourceSection (1, quoted p q))]
          | ("subsection", q) => [(p, SourceSection (2, quoted p q))]
          | ("type", n) => [(p, SourceType (typeName p n))]
          | ("constant", rest) =>
              let val (n, t) = nameAndRest p rest in [(p, SourceConstant (n, readTermTokens p n (tokens p n t)))] end
          | ("axiom", rest) =>
              let val (n, t) = nameAndRest p rest
              in [(p, SourceTheorem { name = n, statement = readTermTokens p n (tokens p n t), proof = SOME (Const n) })] end
          | ("term", rest) =>
              (case firstWord rest of
                   ("theorem", rest2) =>
                     let
                       val (n, body) = nameAndRest p rest2
                       val (stToks, how) = splitProof p (tokens p n body)
                       val proof = case how of
                                       ProofTokens prToks => SOME (readTermTokens p (n ^ " (proof)") prToks)
                                     | ByTactic _ => NONE
                     in [(p, SourceTheorem { name = n, statement = readTermTokens p n stToks, proof = proof })] end
                 | _ => [])
          | (w, rest) =>
              (case kindOfWord w of
                   SOME kind =>
                     let val (n, params, ty, t) = abbreviationSource p rest
                     in [(p, SourceAbbrev { kind = kind, name = n, params = params, ty = ty, term = t })] end
                 | NONE => (case definitionStart (w, rest) firstWord of SOME (form, text) => definition p form text | NONE => []))
    in walkFiles path decl end

  (* (file, declaration, term) for every term of sourceEntries *)
  fun sourceTerms (path : string) : (string * string * Term) list =
    List.concat (List.map
      (fn (p, SourceAbbrev { name, ty, term, ... }) => List.map (fn t => (p, name, t)) (getOpt (Option.map (fn u => [u]) ty, []) @ [term])
        | (p, SourceDefinition { name, ty, term, ... }) => List.map (fn t => (p, name, t)) (getOpt (Option.map (fn u => [u]) ty, []) @ [term])
        | (p, SourceConstant (n, t)) => [(p, n, t)]
        | (_, SourceSection _) => []
        | (_, SourceType _) => []
        | (p, SourceTheorem { name, statement, proof }) =>
            List.map (fn t => (p, name, t)) (statement :: getOpt (Option.map (fn u => [u]) proof, [])))
      (sourceEntries path))

  (* [WHY] (operator, 2026-12-20) The source of a theory with fewer records, such as MKTD2.mktd2: the
     declarations of path and of the files it uses, with only the theorems that keep accepts, the
     abbreviations and definitions that they use (directly or through others) and the headings that still
     have something under them. An abbreviation comes before its uses, so one pass from the end finds
     them. Comments are left out, and so are the labels "discouraged", whose names may be missing here. Whether the theorems belong to the theory is not decided here: the
     generator that calls this checks it. *)
  fun subsetSource (theory : string) (path : string) (keep : string -> bool) : string =
    let
      val decls = walkFiles path (fn _ => fn d => [d])
      fun isNameChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
      fun words d = String.tokens (not o isNameChar) d
      fun theoremName d =
        case firstWord d of
            ("term", rest) => (case firstWord rest of ("theorem", rest2) => SOME (#1 (firstWord rest2)) | _ => NONE)
          | ("axiom", rest) => SOME (#1 (firstWord rest))
          | _ => NONE
      fun abbreviationName d =
        case firstWord d of
            ("constant", rest) => SOME (#1 (firstWord rest))
          | (w, rest) =>
              (case (kindOfWord w, definitionStart (w, rest) firstWord) of
                   (SOME _, _) => SOME (#1 (firstWord rest))
                 | (NONE, SOME (_, text)) => SOME (#1 (firstWord text))
                 | (NONE, NONE) => NONE)
      fun heading d = case firstWord d of ("section", _) => SOME 1 | ("subsection", _) => SOME 2 | _ => NONE
      (* [WHY] The words of the proofs are many; only the names of abbreviations are collected, found by
         binary search in their sorted vector, and the needed ones are marked in an array beside it. *)
      fun insert (x, []) = [x]
        | insert (x, y :: ys) = if x < y then x :: y :: ys else if x = y then y :: ys else y :: insert (x, ys)
      val names = Vector.fromList (List.foldl insert [] (List.mapPartial abbreviationName decls))
      val needed = Array.array (Vector.length names, false)
      fun index w =
        let fun go (lo, hi) =
              if lo >= hi then NONE
              else let val mid = (lo + hi) div 2 val m = Vector.sub (names, mid)
                   in if w = m then SOME mid else if w < m then go (lo, mid) else go (mid + 1, hi) end
        in go (0, Vector.length names) end
      fun need d = List.app (fn w => case index w of SOME i => Array.update (needed, i, true) | NONE => ()) (words d)
      fun isNeeded n = case index n of SOME i => Array.sub (needed, i) | NONE => false
      (* from the end: (declaration, kept) for the theorems, the needed abbreviations and the headings *)
      fun back [] acc = acc
        | back (d :: ds) acc =
            (case (theoremName d, abbreviationName d) of
                 (SOME n, _) => if keep n then (need d; back ds ((d, true) :: acc)) else back ds acc
               | (_, SOME n) => if isNeeded n then (need d; back ds ((d, true) :: acc)) else back ds acc
               | _ => back ds ((d, false) :: acc))
      val marked = back (List.rev decls) []
      (* a heading stays when a kept declaration follows before the next heading of its level or above *)
      fun filled level rest =
        case rest of
            [] => false
          | (d, k) :: more =>
              (case heading d of
                   SOME l => if l <= level then false else filled level more
                 | NONE => k orelse filled level more)
      fun out [] = []
        | out ((d, k) :: rest) =
            (case heading d of
                 SOME l => if filled l rest then d :: out rest else out rest
               | NONE => if k then d :: out rest else out rest)
    in String.concatWith ";\n\n" (("theory " ^ theory) :: out marked) ^ ";\n" end

  (* The abbreviations of prelude.mktd3 that every display and every theory file writes in its own way: they are
     expanded there, while the other abbreviations keep their names. *)
  val notations = ["Impl", "And", "Not", "Exists", "ex_intro"]

  (* the abbreviations of a file and of the files it uses, read in order, the latest first *)
  fun abbreviationsOf (path : string) : Abbreviation list =
    let
      val abbrevs = ref ([] : Abbreviation list)
      fun decl p d =
        case firstWord d of
            (w, rest) =>
              (case kindOfWord w of
                   SOME _ => (abbrevs := #1 (readAbbreviation p (!abbrevs) rest) :: !abbrevs; [])
                 | NONE => [])
    in ignore (walkFiles path decl); !abbrevs end

  (* [WHY] An abbreviation is checked on its own, its parameters at their declared types, so that
     an error is reported where it is made and a body is of the kind its declaration names. *)
  fun checkAbbreviation (ctx : DependentTypeChecker.Context)
        ({ kind, name, params, ty, body, file } :
           { kind: Kind, name: string, params: (string * Term) list, ty: Term option, body: Term, file: string }) : unit =
    let
      fun err m = raise TermLayerError (file ^ ": " ^ kindWord kind ^ " " ^ name ^ ": " ^ m)
      val inner =
        List.foldl (fn ((x, t), c) => (ignore (DependentTypeChecker.sortOf c t); (x, t) :: c)) ctx params
        handle DependentTypeChecker.TypeError m => err ("a parameter: " ^ m)
      fun isUniverse t = case DependentEval.eval [] t of Universe _ => true | SmallUniverse _ => true | _ => false
      fun kindOfType t =
        if isUniverse t then KType
        else case DependentEval.eval [] t of
                 TProp => KFm
               | _ => (case DependentTypeChecker.sortOf inner t of TProp => KPrf | _ => KTerm)
      fun wrong actual = err ("the body is " ^ kindName actual ^ ", not " ^ kindName kind)
    in
      (case (kind, ty) of
           (KPrf, NONE) => err "states its statement: abbrevPrf NAME (params) : STATEMENT := PROOF"
         | (KTerm, NONE) => err "states its type: abbrevTerm NAME (params) : TYPE := TERM"
         | (KFm, SOME _) => err "states no type; a formula's type is Prop"
         | (KType, SOME _) => err "states no type; a type's type is a universe"
         | (_, SOME t) =>
             let val actual = kindOfType t
             in if actual <> kind then wrong actual else DependentTypeChecker.check inner body t end
         | (_, NONE) =>
             let val actual = kindOfType (DependentTypeChecker.infer inner body)
             in if actual <> kind then wrong actual else () end)
      handle DependentTypeChecker.TypeError m => err m
    end

  (* The abbreviations of entries checked in the context start, the constants and the theorems
     before them; the proofs of the theorems are not checked here. *)
  fun checkAbbreviations (start : DependentTypeChecker.Context) (entries : Entry list) : unit =
    ignore (List.foldl
      (fn (Abbrev a, ctx) => (checkAbbreviation ctx a; ctx)
        | (Definition { definition, ... }, ctx) => DependentTypeChecker.define ctx definition
        | (Constant (n, ty), ctx) => ctx @ [(n, ty)]
        | (Theorem { name, statement, ... }, ctx) => ctx @ [(name, statement)]
        | (Section _, ctx) => ctx
        | (Discouraged _, ctx) => ctx) start entries)

  (* Each theorem checked in the context start, the constants and the theorems before it.
     Returns the theorems, or raises TermLayerError naming the first that fails. *)
  fun checkEntries (start : DependentTypeChecker.Context) (entries : Entry list)
        : { name: string, statement: Term, proof: Term, file: string } list =
    let
      fun go _ [] acc = List.rev acc
        | go ctx (Section _ :: rest) acc = go ctx rest acc
        | go ctx (Discouraged _ :: rest) acc = go ctx rest acc
        | go ctx (Abbrev a :: rest) acc = (checkAbbreviation ctx a; go ctx rest acc)
        | go ctx (Definition { definition, file, ... } :: rest) acc =
            go (DependentTypeChecker.define ctx definition
                handle DependentTypeChecker.TypeError m => raise TermLayerError (file ^ ": " ^ m)) rest acc
        | go ctx (Constant (n, ty) :: rest) acc =
            go (DependentTypeChecker.assume ctx (n, ty)
                handle DependentTypeChecker.TypeError m => raise TermLayerError ("constant " ^ n ^ ": " ^ m)) rest acc
        | go ctx (Theorem (th as { name, statement, proof, file }) :: rest) acc =
            let
              (* the theorem of an axiom has the axiom itself as its proof: the constant is already in ctx *)
              val next = (ignore (DependentTypeChecker.sortOf ctx statement);
                          DependentTypeChecker.check ctx proof statement;
                          if proof = Const name then ctx else DependentTypeChecker.assume ctx (name, statement))
                         handle DependentTypeChecker.TypeError m => raise TermLayerError (file ^ ": " ^ name ^ ": " ^ m)
            in go next rest (th :: acc) end
    in go start entries [] end
end;
