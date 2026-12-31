(**
  program/mktd1/theories/mktd1_reader.ML
  PLAN 12 (#8480): the reader of .mktd1 files, the MKTD1A library as source text.
  Declarations, each ending with ";":
      theory MKTD1A;
      use "mktd1/theories/set_images.mktd1";   a library that this file needs (shared/libs/libraries.ML), before all else
      use "file.mktd1";                    the entries of a file in the same folder, as if they stood here
      section "Title";   subsection "Title";
      abbrevFm NAME (x y) := FORMULA;      abbrevTerm NAME (x y) := CLASS;
      definition NAME (x y) : LHS <--> RHS;
      definition NAME (x y) : LHS = RHS;
      definition NAME (x y) elem z : z in LHS <--> RHS;
      defAlias ALIAS := NAME;
      rule NAME [x y] (h1 : FORMULA) ... : FORMULA proof STEP; ... qed;
      lemma NAME : FORMULA proof STEP; ... STEP; qed;
  A STEP is one of
      take x y;                 the block is closed by forall x, forall y (allI)
      assume h : FORMULA;       a hypothesis, discharged at the end of the block (impI)
      have h : FORMULA by J;    a fact, J must prove FORMULA
      have h : FORMULA proof STEP; ... qed;   a fact proved by a block of its own
      note h = J;               a fact, the formula that J proves
      obtain v1 ... vn where h : FORMULA by J;   opens an existential (no take/assume after)
      show FORMULA by J;        the last step (or show FORMULA proof ... qed)
      cases J;                  instead of show: J proves A1 \/ ... \/ An, and for each Ai follows a branch
        case h; STEP; ... qed;  or  case h by J;    with the hypothesis h : Ai
      parts;                    instead of show: a branch "part; STEP; ... qed;" or "part by J;" for each part of
                                A <--> B, X = Y, X c= Y (the inclusions as forall z. z in X --> z in Y) or A1 /\ ... /\ An
      assume h k;   show by J;  the same without the formulas: the next premises, and what is left to show
  and a justification J is a word with its arguments: a fact or hypothesis h, a named theorem
  with its arguments (NAME [t1, t2] J1 J2: instance, then premises), a definition (unfold DEF [t1, t2], elem DEF [t1, t2] [z]) or
  a procedure of the table in word (use J [t1] J1, andI J1 J2, orE J F G, rewrite [h1, h2] J,
  compr [{y | phi}] [t], eqSub1 J, eqSub2 J, if_true {phi} [A, B], top, ...). Formulas and classes are written in the
  ASCII notation of NOTATION.txt and read by mktd1/ansii_parser.ML; "forall x y. phi" is short
  for "forall x. forall y. phi". Comments: # to the end of the line. Invariants: mktd1_reader.ML.dev.md.

  [WHY] Not trusted: it reads text and calls the forward kit (mktd1/library/seq_kit_base.ML); every
  theorem it returns is built by the pedestal (Thm), and its statement is compared with the stated one.
  [WHY] Loaded in the library chain (mktd1/library/foundations.ML) after mktd1/library/seq_kit.ML
  and mktd1/ansii_parser.ML, whose procedures it names; the later library files cite the lemmas it
  reads with Mktd1Reader.theorem.
**)
use "mktd1/library/seq_kit.ML";
use "mktd1/ansii_parser.ML";
use "mktd1/library/seq_kit_base.ML";
structure Mktd1Reader =
struct
  exception Mktd1Error of string
  fun fail (where_ : string) (m : string) = raise Mktd1Error (where_ ^ ": " ^ m)
  (* [WHY] The two formulas of a refusal stand on lines of their own, in this form: tools/error_messages.py finds them. *)
  fun expectedFound (expected : string) (found : string) : string = "\n  expected: " ^ expected ^ "\n  found: " ^ found

  datatype Entry =
      Section of int * string
    | Definition of { name : string, cert : PedestalDefinitions.def_cert, file : string }
    | Rule of { name : string, note : string, file : string }
    | Lemma of { name : string, statement : Truth.Expression, theorem : Thm, file : string }

  type Abbrev = { name : string, params : string list, body : string, raw : bool }
  type RuleDef =
    { name : string, cparams : (string * string list) list, premises : (string * string) list,
      concl : string, pieces : string list, abbrevs : Abbrev list, file : string }
  val rules : RuleDef list ref = ref []

  (* Sync already-registered TpSymbol and CpSymbol heads from PedestalDefinitions into AnsiiParser. *)
  fun syncDefinedHead (n : string) : unit =
    let
      fun ok s = String.size s > 0 andalso (Char.isAlpha (String.sub (s, 0)) orelse String.sub (s, 0) = #"_")
      fun shownByWord s = case symbol_notation_of s of SOME (After _) => true | _ => false
      val (_, body) = DefGen.strip_fora (PedestalDefinitions.lookup_formula n)
    in
      case body of
          EInject (HP (TpIff (EInject (HP (TpSymbol (s, inf, args))), _))) =>
            if ok s andalso not (shownByWord s) then AnsiiParser.declarePredicate (s, inf, length args) else ()
        | EInject (HP (TpIff (EInject (HP (TpIn (_, EInject (HC (CpSymbol (s, inf, args)))))), _))) =>
            if ok s then AnsiiParser.declareOperator (s, inf, length args) else ()
        | _ =>
            (case (SOME (SeqKitBase.dest_eq body) handle _ => NONE) of
                 SOME (EInject (HC (CpSymbol (s, inf, args))), _) =>
                   if ok s then AnsiiParser.declareOperator (s, inf, length args) else ()
               | _ => ())
    end handle _ => ()
  fun syncDefinedHeads () = List.app syncDefinedHead (PedestalDefinitions.list_registered_names ())
  val _ = syncDefinedHeads ()

  (* ---- text ---- *)

  fun stripComments (text : string) : string =
    let
      fun go [] acc = String.implode (List.rev acc)
        | go (#"\"" :: cs) acc = str cs (#"\"" :: acc)
        | go (#"#" :: cs) acc = go (lineEnd cs) acc
        | go (c :: cs) acc = go cs (c :: acc)
      and str [] acc = go [] acc
        | str (#"\"" :: cs) acc = go cs (#"\"" :: acc)
        | str (c :: cs) acc = str cs (c :: acc)
      and lineEnd [] = []
        | lineEnd (cs as #"\n" :: _) = cs
        | lineEnd (_ :: cs) = lineEnd cs
    in go (String.explode text) [] end

  (* without spaces at the ends, and every run of spaces and line breaks as one space *)
  fun trim s = String.concatWith " " (String.tokens Char.isSpace s)

  (* the pieces between the ";" outside strings *)
  fun pieces (text : string) : string list =
    let
      fun go [] cur acc = List.rev (if trim (String.implode (List.rev cur)) = "" then acc else trim (String.implode (List.rev cur)) :: acc)
        | go (#";" :: cs) cur acc = go cs [] (trim (String.implode (List.rev cur)) :: acc)
        | go (#"\"" :: cs) cur acc = inStr cs (#"\"" :: cur) acc
        | go (c :: cs) cur acc = go cs (c :: cur) acc
      and inStr [] cur acc = go [] cur acc
        | inStr (#"\"" :: cs) cur acc = go cs (#"\"" :: cur) acc
        | inStr (c :: cs) cur acc = inStr cs (c :: cur) acc
    in go (String.explode text) [] [] end

  fun firstWord (s : string) : string * string =
    let val ss = Substring.dropl Char.isSpace (Substring.full s)
        val (w, rest) = Substring.splitl (fn c => not (Char.isSpace c)) ss
    in (Substring.string w, trim (Substring.string rest)) end

  fun quoted where_ s =
    let val n = String.size s
    in if n >= 2 andalso String.sub (s, 0) = #"\"" andalso String.sub (s, n - 1) = #"\""
       then String.substring (s, 1, n - 2) else fail where_ ("expected a text in quotes, got " ^ s) end

  (* "a : b" -> (a, b) at the first ":" *)
  fun splitColon where_ s =
    case CharVector.findi (fn (_, c) => c = #":") s of
        SOME (i, _) => (trim (String.substring (s, 0, i)), trim (String.extract (s, i + 1, NONE)))
      | NONE => fail where_ ("expected ':' in " ^ s)

  (* "a by b" -> (a, b) at the last " by " *)
  fun splitBy where_ s =
    let
      val n = String.size s
      fun find i = if i < 0 then NONE else if String.substring (s, i, 4) = " by " then SOME i else find (i - 1)
    in case (if n >= 4 then find (n - 4) else NONE) of
           SOME i => (trim (String.substring (s, 0, i)), trim (String.extract (s, i + 4, NONE)))
         | NONE => fail where_ ("expected 'by' in " ^ s)
    end

  fun isNameChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  (* ---- formulas: abbreviations, then "forall x y." ---- *)

  (* [WHY] The words of a formula are found here and in the lexer (mktd1/ansii_parser.ML). A name like A_{ij} is one word in
     both, and /\ is a sign, not the beginning of a name (#8606). *)
  fun wordAt (cs : char list) : (string * char list) option =
    case (DisplayName.scan cs handle DisplayName.Malformed why => raise Mktd1Error why) of
        SOME found => SOME found
      | NONE =>
          let fun go (c :: r) w = if isNameChar c then go r (c :: w) else (w, c :: r) | go [] w = (w, [])
          in case go cs [] of ([], _) => NONE | (w, rest) => SOME (String.implode (List.rev w), rest) end
  (* the variable of a name; a badly formed name is refused *)
  fun variable where_ s = zero_name (DisplayName.check s handle DisplayName.Malformed why => fail where_ why)

  (* the words of s with name(a1, ..., an) replaced by the body of an abbreviation *)
  fun expandAbbrevs (abbrevs : Abbrev list) (s : string) : string =
    let
      fun args cs depth cur acc =
        case cs of
            [] => NONE
          | #")" :: rest => if depth = 0 then SOME (List.rev (trim (String.implode (List.rev cur)) :: acc), rest)
                            else args rest (depth - 1) (#")" :: cur) acc
          | #"," :: rest => if depth = 0 then args rest depth [] (trim (String.implode (List.rev cur)) :: acc)
                            else args rest depth (#"," :: cur) acc
          | c :: rest => args rest (if Char.contains "([{" c then depth + 1 else if Char.contains "]}" c then depth - 1 else depth) (c :: cur) acc
      fun subst (env : (string * string) list) (body : string) =
        let
          fun go [] acc = String.concat (List.rev acc)
            | go (#"/" :: #"\\" :: rest) acc = go rest ("/\\" :: acc)
            | go (cs as c :: cs') acc =
                case wordAt cs of
                    SOME (word, rest) =>
                      go rest ((case List.find (fn (p, _) => p = word) env of SOME (_, a) => "(" ^ a ^ ")" | NONE => word) :: acc)
                  | NONE => go cs' (String.str c :: acc)
        in go (String.explode body) [] end
      fun findAbbrev [] _ = NONE
        | findAbbrev ((a : Abbrev) :: earlier) w =
            if #name a = w then SOME (a, earlier) else findAbbrev earlier w
      fun go [] acc = String.concat (List.rev acc)
        | go (#"/" :: #"\\" :: rest) acc = go rest ("/\\" :: acc)
        | go (cs as c :: cs') acc =
            case wordAt cs of
                SOME (word, rest) =>
               (case (findAbbrev abbrevs word, rest) of
                    (SOME (a, earlier), #"(" :: more) =>
                      (case args more 0 [] [] of
                           SOME (actuals, after) =>
                             if length actuals = length (#params a) then
                               (* [WHY] the arguments are expanded with every abbreviation, the body with the
                                  earlier ones: Least(Comp(X), m) with Comp declared after Least *)
                               let val sub = subst (ListPair.zip (#params a, List.map (expandAbbrevs abbrevs) actuals)) (#body a)
                               in go after ("(" ^ (if #raw a then sub else expandAbbrevs earlier sub) ^ ")" :: acc) end
                             else raise Mktd1Error (word ^ " takes " ^ Int.toString (length (#params a)) ^ " arguments")
                         | NONE => raise Mktd1Error ("unclosed arguments of " ^ word))
                  | (SOME (a, earlier), _) =>
                      if null (#params a) then
                        go rest ("(" ^ (if #raw a then #body a else expandAbbrevs earlier (#body a)) ^ ")" :: acc)
                      else go rest (word :: acc)
                  | _ => go rest (word :: acc))
              | NONE => go cs' (String.str c :: acc)
    in go (String.explode s) [] end

  (* "forall x y. " -> "forall x. forall y. ", likewise exists *)
  fun expandBinders (s : string) : string =
    let
      val ws = String.tokens Char.isSpace s
      (* the quantifier may stand right after opening parentheses: "((forall" is "((" and "forall" *)
      fun split w = let val (ps, q) = Substring.splitl (fn c => c = #"(") (Substring.full w)
                    in (Substring.string ps, Substring.string q) end
      fun quant w = let val (_, q) = split w in q = "forall" orelse q = "exists" end
      fun isName w = case wordAt (String.explode w) of SOME (_, []) => true | _ => false
      fun go [] acc = String.concatWith " " (List.rev acc)
        | go (q :: rest) acc =
            if quant q then
              let
                fun vars (w :: r) vs =
                      if String.isSuffix "." w then SOME (List.rev (String.substring (w, 0, String.size w - 1) :: vs), r)
                      else if isName w then vars r (w :: vs) else NONE
                  | vars [] _ = NONE
              in case vars rest [] of
                     SOME (v :: vs, r) =>
                       go r (List.rev (q ^ " " ^ v ^ "." :: List.map (fn v => #2 (split q) ^ " " ^ v ^ ".") vs) @ acc)
                   | _ => go rest (q :: acc)
              end
            else go rest (q :: acc)
    in go ws [] end

  fun formula (abbrevs : Abbrev list) where_ (s : string) : Truth.Expression =
    AnsiiParser.parseTruthExpression (expandBinders (expandAbbrevs abbrevs s))
    handle AnsiiParser.AnsiiParseError m => fail where_ ("cannot read the formula " ^ s ^ ": " ^ m)
         | Mktd1Error m => fail where_ m
  fun class (abbrevs : Abbrev list) where_ (s : string) : Class.Expression =
    AnsiiParser.parseClassExpression (expandBinders (expandAbbrevs abbrevs s))
    handle AnsiiParser.AnsiiParseError m => fail where_ ("cannot read the class " ^ s ^ ": " ^ m)
         | Mktd1Error m => fail where_ m

  (* The text of a class, as formula and class read it again. [WHY] The printer writes the value of a constant as
     VStageGraph(b); the parser reads this as a symbol with the argument b, and wants (VStageGraph)(b). *)
  fun textOf (c : Class.Expression) : string =
    let
      fun constant w =
        (case AnsiiParser.parseClassExpression w of EInject (HC (CpSymbol (_, _, []))) => true | _ => false) handle _ => false
      fun go [] acc = String.concat (List.rev acc)
        | go (#"/" :: #"\\" :: rest) acc = go rest ("/\\" :: acc)
        | go (#"\\" :: #"/" :: rest) acc = go rest ("\\/" :: acc)
        | go (cs as c :: cs') acc =
            case wordAt cs of
                SOME (w, rest as #"(" :: _) => go rest ((if constant w then "(" ^ w ^ ")" else w) :: acc)
              | SOME (w, rest) => go rest (w :: acc)
              | NONE => go cs' (String.str c :: acc)
    in go (String.explode (AnsiiParser.printAnsiiClass c)) [] end

  fun sameFormula (a : Truth.Expression, b : Truth.Expression) = a = b orelse AnsiiParser.alphaEqTruth (a, b)

  (* A formula for a person, as one would write it in a file: "forall x y. x in A --> x c= y" and not
     (forall(x:Class)forall(y:Class)((x in A) --> (x c= y))). Classes are written as printAnsiiTruth writes them.
     [WHY] Only for messages, and untrusted; but a wrong one would mislead, so it is read again, and if that gives another
     formula, or none, the text of printAnsiiTruth is taken. *)
  fun readable (fm : Truth.Expression) : string =
    let
      fun bare s =       (* without the parentheses around the whole *)
        let
          val n = String.size s
          fun closes i d = if i >= n then n else
            case String.sub (s, i) of
                #"(" => closes (i + 1) (d + 1)
              | #")" => if d = 1 then i else closes (i + 1) (d - 1)
              | _ => closes (i + 1) d
        in if n > 1 andalso String.sub (s, 0) = #"(" andalso closes 0 0 = n - 1 then bare (String.substring (s, 1, n - 2)) else s end
      fun quantifier word b =
        let fun strip (EInject (HP hp)) =
                  (case (word, hp) of
                       ("forall", TpFora b') => again b'
                     | ("exists", TpExis b') => again b'
                     | _ => ([], EInject (HP hp)))
              | strip f = ([], f)
            and again (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))) =
                  if ty = TClass then let val (vs, f) = strip body in (AnsiiParser.printAnsiiClass (EVar v) :: vs, f) end
                  else fail "readable" "a bound variable that is no class"
            val (vs, body) = again b
        in word ^ " " ^ String.concatWith " " vs ^ ". " ^ #1 (text body) end
      (* the text, and how strongly it holds together: 0 forall and exists, 1 iff, 2 implies, 3 and, or, 4 not and the rest *)
      and text (f : Truth.Expression) : string * int =
        case f of
            EInject (HP (TpFora b)) => (quantifier "forall" b, 0)
          | EInject (HP (TpExis b)) => (quantifier "exists" b, 0)
          | EInject (HP (TpIff (a, b))) => (within 2 a ^ " <--> " ^ within 2 b, 1)
          | EInject (HP (TpImpl (a, b))) =>
              let val (right, k) = text b in (within 3 a ^ " --> " ^ (if k = 1 then "(" ^ right ^ ")" else right), 2) end
          | EInject (HP (TpConj (a :: b :: more))) => (String.concatWith " /\\ " (List.map (within 4) (a :: b :: more)), 3)
          | EInject (HP (TpDisj (a :: b :: more))) => (String.concatWith " \\/ " (List.map (within 4) (a :: b :: more)), 3)
          | EInject (HP (TpNeg a)) => ("~ " ^ within 4 a, 4)
          | EInject (HP TpBot) => ("Bot", 4)
          | _ =>
              (* x in A, A c= B, A = B: the two sides without the parentheses around them *)
              let fun sides sign (a, b) = side a ^ sign ^ side b
                  fun attempt dest sign = (SOME (sides sign (dest f))) handle SeqKitBase.SeqKitError _ => NONE
              in case (attempt SeqKitBase.dest_in " in ", attempt SeqKitBase.dest_sub " c= ", attempt SeqKitBase.dest_eq " = ") of
                     (SOME s, _, _) => (s, 4)
                   | (_, SOME s, _) => (s, 4)
                   | (_, _, SOME s) => (s, 4)
                   | _ => (bare (AnsiiParser.printAnsiiTruth f), 4)
              end
      and side c = bare (AnsiiParser.printAnsiiClass c)
      and within k f = let val (s, strength) = text f in if strength < k then "(" ^ s ^ ")" else s end
      (* [WHY] The printer writes a conditional as [| CIF ... FI |], a file as (CIF ... FI). *)
      fun round s =
        String.concat (List.map (fn (#"[", #"|") => "(" | (#"|", #"]") => ")" | (c, _) => String.str c) (pairs (String.explode s)))
      and pairs (#"[" :: #"|" :: more) = (#"[", #"|") :: pairs more
        | pairs (#"|" :: #"]" :: more) = (#"|", #"]") :: pairs more
        | pairs (c :: more) = (c, #" ") :: pairs more
        | pairs [] = []
      fun same s = sameFormula (formula [] "" s, fm) handle _ => false
      val plain = AnsiiParser.printAnsiiTruth fm
    in
      (let val short = #1 (text fm)
           val rounded = trim (round short)
       in if same rounded then rounded else if same short then short else plain end) handle _ => plain
    end

  (* ---- justifications ---- *)

  (* ATerms: the instances of a rule with an argument T(x), each with its variables: [A, x => {x}] *)
  datatype Arg = AProof of Thm | AClasses of Class.Expression list | AFormula of Truth.Expression
               | ATerms of (string list * Class.Expression) list

  (* the arguments of a word: (J), [t1, ..., tn], {phi} or a name *)
  fun argTexts where_ (s : string) : string list =
    let
      fun close opener closer cs depth cur =
        case cs of
            [] => fail where_ ("unclosed " ^ String.str opener ^ " in " ^ s)
          | c :: rest =>
              if c = closer andalso depth = 0 then (String.implode (List.rev (c :: cur)), rest)
              else if c = closer then close opener closer rest (depth - 1) (c :: cur)
              else if c = opener then close opener closer rest (depth + 1) (c :: cur)
              else close opener closer rest depth (c :: cur)
      fun go [] acc = List.rev acc
        | go (c :: cs) acc =
            if Char.isSpace c then go cs acc
            else if c = #"(" then let val (t, r) = close #"(" #")" cs 0 [c] in go r (t :: acc) end
            else if c = #"[" then let val (t, r) = close #"[" #"]" cs 0 [c] in go r (t :: acc) end
            else if c = #"{" then let val (t, r) = close #"{" #"}" cs 0 [c] in go r (t :: acc) end
            else case wordAt (c :: cs) handle Mktd1Error why => fail where_ why of
                     SOME (w, r) => go r (w :: acc)
                   | NONE => fail where_ ("unexpected " ^ String.str c ^ " in " ^ s)
    in go (String.explode s) [] end

  fun inner s = String.substring (s, 1, String.size s - 2)
  (* the items of [a, b, c], split at the commas outside brackets *)
  fun items (s : string) : string list =
    let
      fun go [] _ cur acc = List.rev (trim (String.implode (List.rev cur)) :: acc)
        | go (c :: cs) d cur acc =
            if c = #"," andalso d = 0 then go cs d [] (trim (String.implode (List.rev cur)) :: acc)
            else go cs (if c = #"(" orelse c = #"{" orelse c = #"[" then d + 1
                        else if c = #")" orelse c = #"}" orelse c = #"]" then d - 1 else d) (c :: cur) acc
    in List.filter (fn t => t <> "") (go (String.explode (inner s)) 0 [] []) end

  (* the context of a step: facts by name, the hypotheses gl (latest first) and the formula to show *)
  type Env = { facts : (string * Thm) list, gl : Truth.Expression list, goal : Truth.Expression, abbrevs : Abbrev list }

  val lift = SeqKitBase.lift
  val concl = SeqKitBase.concl

  (* Where the reader is in a proof: what is known there and what is left to show. A refusal prints it, and a session
     (mktd1/theories/mktd1_session.ML) answers with it.
     block: "FILE: LEMMA, have h"; ended: the steps are used up, though no qed closes the block; shown: what the show of the block has proved;
     branch: "case" or "part" if such a branch must follow *)
  type Place = { block : string, facts : (string * Thm) list, toShow : Truth.Expression option, ended : bool, shown : Truth.Expression option,
                 branch : string option }
  val place : Place option ref = ref NONE
  (* the facts that a name still means, the earliest first *)
  fun knownFacts (facts : (string * Thm) list) : (string * Truth.Expression) list =
    #1 (List.foldl (fn ((n, th), (kept, names)) =>
          if List.exists (fn m => m = n) names then (kept, names) else ((n, concl th) :: kept, n :: names)) ([], []) facts)
  (* the lines "  known NAME: FORMULA" and "  to show: FORMULA" after a refusal; tools/error_messages.py finds them *)
  fun placeText () : string =
    case !place of
        NONE => ""
      | SOME { facts, toShow, shown, ... } =>
          String.concat (List.map (fn (n, fm) => "\n  known " ^ n ^ ": " ^ readable fm) (knownFacts facts))
          ^ (case (shown, toShow) of (NONE, SOME fm) => "\n  to show: " ^ readable fm | _ => "")

  (* A fact in the words of the premise: the same formula, with the names that the premise gives to the variables of its
     quantifiers. [WHY] A rule compares formulas literally, and some lemmas bind generated names, which a text cannot
     write. Names bound by a class stay: no rule renames them. *)
  fun rebind premise fact =
    if concl fact = premise then fact
    else let
      open SeqKitBase
      fun hypOf th h = hyp (h :: gl_of th) h
    in case premise of
        EInject (HP (TpFora _)) =>
          let val (v, body) = dest_fora premise
              val w = DefGen.fresh_var ()
          in Steps.renamed [v] (allI w (rebind (Steps.substv w v body) (allE fact [EVar w]))) end
      | EInject (HP (TpExis _)) =>
          Steps.choose fact (fn w => fn h => exI premise w (rebind (Steps.witnessed premise w) h))
      | EInject (HP (TpImpl (a, b))) =>
          impI (rebind b (use (lift (a :: gl_of fact) fact) (rebind (#1 (dest_impl (concl fact))) (hypOf fact a))))
      | EInject (HP (TpConj ps)) => conjI (ListPair.map (fn (p, k) => rebind p (conjE k fact)) (ps, List.tabulate (length ps, fn i => i + 1)))
      | _ => fact
    end

  (* pedestal axioms with class-variable parameters, at fresh variables *)
  fun axiom (w : string) : Thm option =
    let open GlobVar
        val f = DefGen.fresh_lvar
    in case w of
           "PairSetAx" => SOME (PairSetAx (f ()) (f ()))
         | "HeredityAx" => SOME (HeredityAx (f ()) (f ()))
         | "SizeLimIff" => SOME (SizeLimIff (f ()))
         | "OmegaSetAx" => SOME (OmegaSetAx ())
         | "PowSetAx" => let val v = f () in SOME (SeqKitBase.allI v (PowSetAx (EVar v))) end
         | "EpsIndAx" => SOME Thm.EpsIndAx_closed
         | "TarskiAx" => SOME (Thm.TarskiAx ())
         | _ => NONE
    end

  fun defCert where_ (n : string) =
    if PedestalDefinitions.is_registered n then PedestalDefinitions.lookup_cert n else fail where_ ("no definition " ^ n)

  (* from f : A --> C, the proof of C under A :: gl *)
  fun under (gl : Truth.Expression list) (f : Thm) : Thm =
    let val (a, _) = SeqKitBase.dest_impl (concl f)
    in SeqKitBase.use f (SeqKitBase.hyp (a :: gl) a) end

  (* X c= Y from forall v. v in X --> v in Y *)
  fun inclusion where_ th =
    case DefGen.strip_fora (concl th) of
        ([v], body) =>
          let open SeqKitBase
              val (vx, vy) = dest_impl body
              val (_, x) = dest_in vx val (_, y) = dest_in vy
          in bwd (sub_iff x y v) th end
      | _ => fail where_ "subI: expected forall v. v in X --> v in Y"

  (* J may be proved in fewer hypotheses than the block has: a cited theorem has none, a fact has those of the place where it
     was made. [WHY] The rules below lift such a proof themselves, inside their one step; only where two proofs must have the
     same hypotheses is a step made of it (p in word, justified in block). *)
  fun proof where_ (env : Env) (s : string) : Thm =
    case argTexts where_ s of
        [] => fail where_ "an empty justification"
      | [single] =>
          if String.isPrefix "(" single then proof where_ env (inner single)
          else word where_ env single []
      (* rewrite [h1, ..., hn] J: J with the sides of the equations hi exchanged, giving the goal *)
      | ["rewrite", hs, j] =>
          if String.isPrefix "[" hs then
            let
              val eqs = List.map (proof where_ env) (items hs)
              val th = lift (#gl env) (proof where_ env j)
            in SeqKit.rewrite eqs (#goal env) th end
          else fail where_ "rewrite [facts] J"
      (* unfold DEF [t1, ..., tn] and elem DEF [t1, ..., tn] [z]: a definition is a name, not a proof *)
      | ["unfold", d, ts] => SeqKitBase.unf (defCert where_ d) (List.map (class (#abbrevs env) where_) (items ts))
      | ["elem", d, ts, z] =>
          (case List.map (class (#abbrevs env) where_) (items z) of
               [zz] => SeqKitBase.elem (defCert where_ d) (List.map (class (#abbrevs env) where_) (items ts)) zz
             | _ => fail where_ "elem DEF [t1, ..., tn] [z]")
      (* [WHY] exI, orI1 and orI2 without their formula, and the arguments of andI, bwd and these: the formula to show says
         what each part must prove, so exI, orI, botE and rewrite may stand inside them. A goal that does not fit is
         kept as it is; the formula that the whole step proves is compared in any case. *)
      | ["exI", ts, j] =>
          (case items ts of
               [t] => let val x = class (#abbrevs env) where_ t
                          val goal' = SeqKitBase.Steps.witnessed (#goal env) x
                            handle _ => fail where_ "exI [t] J without {phi}: the formula to show is no existential"
                      in SeqKitBase.exI (#goal env) x (lift (#gl env) (toShow where_ env goal' j)) end
             | _ => fail where_ "exI [t] J")
      | [w as "orI1", j] => disjunct where_ env w j
      | [w as "orI2", j] => disjunct where_ env w j
      | ["andI", a, b] =>
          (case SOME (SeqKitBase.dest_and (#goal env)) handle _ => NONE of
               SOME (l, r) => SeqKitBase.andI (lift (#gl env) (toShow where_ env l a)) (lift (#gl env) (toShow where_ env r b))
             | NONE => word where_ env "andI" (List.map (argument where_ env) [a, b]))
      | ["bwd", rule, j] =>
          let val th = argument where_ env rule
              val goal' = (case th of AProof i => #2 (SeqKitBase.dest_iff (concl i)) | _ => #goal env) handle _ => #goal env
          in word where_ env "bwd" [th, AProof (toShow where_ env goal' j)] end
      | w :: args => word where_ env w (List.map (argument where_ env) args)
  and toShow where_ ({ facts, gl, goal = _, abbrevs } : Env) goal (j : string) =
    proof where_ { facts = facts, gl = gl, goal = goal, abbrevs = abbrevs } j
  and disjunct where_ (env : Env) w j =
    let val (a, b) = SeqKitBase.dest_or (#goal env)
          handle _ => fail where_ (w ^ " J without {phi}: the formula to show is no disjunction of two")
        val (here, other, rule) = if w = "orI1" then (a, b, SeqKitBase.orI1) else (b, a, SeqKitBase.orI2)
    in rule other (lift (#gl env) (toShow where_ env here j)) end
  and argument where_ (env : Env) (a : string) : Arg =
    if String.isPrefix "[" a then
      let
        fun arrow t = let val (before_, after) = Substring.position " => " (Substring.full t)
                      in if Substring.isEmpty after then NONE
                         else SOME (Substring.string before_, trim (Substring.string (Substring.triml 4 after))) end
        fun term t = case arrow t of
            NONE => ([], class (#abbrevs env) where_ t)
          | SOME (xs, body) => (String.tokens Char.isSpace xs, class (#abbrevs env) where_ body)
        val ts = List.map term (items a)
      in if List.all (null o #1) ts then AClasses (List.map #2 ts) else ATerms ts end
    else if String.isPrefix "{" a then AFormula (formula (#abbrevs env) where_ (inner a))
    else if String.isPrefix "(" a then AProof (proof where_ env (inner a))
    else AProof (word where_ env a [])
  and word where_ (env : Env) (w : string) (args : Arg list) : Thm =
    let
      open SeqKit
      val gl = #gl env
      fun raw (AProof th) = th | raw _ = fail where_ (w ^ ": expected a proof argument")
      fun p a = lift gl (raw a)
      fun cs (AClasses ts) = ts | cs _ = fail where_ (w ^ ": expected [classes]")
      fun f (AFormula phi) = phi | f _ = fail where_ (w ^ ": expected {formula}")
      (* "andE3" -> SOME 3 *)
      fun memberNumber w =
        if String.isPrefix "andE" w andalso CharVector.all Char.isDigit (String.extract (w, 4, NONE))
        then Int.fromString (String.extract (w, 4, NONE)) else NONE
      fun named () =
        case List.find (fn (n, _) => n = w) (#facts env) of
            SOME (_, th) => SOME th
          | NONE =>
            if List.exists (fn n => n = w) (Thm.named_theorems ()) then SOME (Thm.check (Prf_id (PThm_prf w)))
            else case List.find (fn (n, _) => n = w) (!DefGen.cited) of
                     SOME (_, th) => SOME th
                   | NONE => axiom w
      (* [WHY] the usual mistake is a rule applied to a formula that differs from its premise in a bound
         name or in an unfolded definition: both are shown *)
      fun applied step rule fact = step rule fact
        handle Mktd1Error m => raise Mktd1Error m
             | _ => (case SeqKitBase.dest_impl (concl rule) of (premise, _) => step rule (rebind premise fact)) handle _ =>
               fail where_ (w ^ ": the rule does not apply to this fact\n  rule: " ^ readable (concl rule)
                                 ^ "\n  fact: " ^ readable (concl fact))
      (* a theorem or fact and its arguments, from left to right: [t1, ..., tn] instantiates it, J discharges its next premise *)
      fun apply th [] = th
        | apply th (AClasses ts :: more) = apply (allE th ts) more
        | apply th (a :: more) = apply (applied use th (p a)) more
    in
      case (w, args) of
          ("top", []) => A13 (cx gl)
        | ("not_bot", []) => negI (hyp [Bot] Bot)
        (* use J A1 ... An: the same for a theorem that is not a name *)
        | ("use", a :: more) => apply (raw a) more
        | ("fwd", [a, b]) => applied fwd (raw a) (p b)
        | ("bwd", [a, b]) => applied bwd (raw a) (p b)
        (* andI J1 ... Jn: the conjunction of the list; andE<k> J: its member number k, from 1 on *)
        | ("andI", _) => if null args then lift gl (conjI []) else conjI (List.map p args)
        | ("orI1", [b, a]) => orI1 (f b) (p a)
        | ("orI2", [b, a]) => orI2 (f b) (p a)
        (* orI {A1 \/ ... \/ An} J: J proves one of the members *)
        | ("orI", [fm, a]) =>
            (case f fm of
                 EInject (HP (TpDisj members)) => disjIn members (p a)
               | _ => fail where_ "orI {A1 \\/ ... \\/ An} J")
        (* orE J F1 ... Fn: J proves A1 \/ ... \/ An and Fi proves Ai --> C; with no members C is Bot *)
        | ("orE", d :: cases) => disjE (p d) (List.map (fn a => under gl (raw a)) cases)
        (* cases f g: f proves A --> C and g proves ~A --> C *)
        | ("cases", [a, b]) =>
            let val (x, _) = dest_impl (concl (raw a))
            in cases gl x (under gl (raw a)) (under gl (raw b)) end
        (* classical f: f proves ~C --> C *)
        | ("classical", [a]) =>
            let val (_, c) = dest_impl (concl (raw a))
            in cases gl c (hyp (c :: gl) c) (under gl (raw a)) end
        | ("inst", [a, ts]) => allE (raw a) (cs ts)
        | ("id", [a]) => impI (hyp (f a :: gl) (f a))
        (* negI f: f proves A --> Bot *)
        | ("negI", [a]) => negI (under gl (raw a))
        | ("negE", [a, b]) => negE (p a) (p b)
        | ("botE", [a]) => botE (p a) (#goal env)
        | ("botE", [a, c]) => botE (p a) (f c)
        | ("eqSym", [a]) => eqSym (raw a)
        | ("eqTrans", [a, b]) => eqTrans (p a) (p b)
        | ("eqI", [a, b]) => eqI (p a) (p b)
        | ("refl", [t]) => (case cs t of [x] => eqRefl gl x | _ => fail where_ "refl [t]")
        | ("in_set", [a]) => in_set (raw a)
        | ("iff", [a, b]) => DefGen.iff_intro (p a) (p b)
        | ("subE", [a, b]) => subE (p a) (p b)
        (* eqSub1 e, eqSub2 e: from e : X = Y, X c= Y and Y c= X *)
        | ("eqSub1", [a]) => eq_sub1 (raw a)
        | ("eqSub2", [a]) => eq_sub2 (raw a)
        (* compr [{y | phi}] [t]: t in {y | phi} <--> (t set /\ phi[t/y]) *)
        | ("compr", [k, t]) =>
            (case (cs k, cs t) of
                 ([kk], [tt]) => kappa_iff kk tt
               | _ => fail where_ "compr [{y | phi}] [t]")
        (* choice [{x | phi}]: (exists x. x set /\ phi) --> (eps x. phi) in {x | phi}, the axiom of global choice *)
        | ("choice", [k]) =>
            (case cs k of
                 [EInject (HC (CpKappa b))] => EpsChoiceAx b
               | _ => fail where_ "choice [{x | phi}]")
        (* subI f: f proves forall v. v in X --> v in Y *)
        | ("subI", [a]) => inclusion where_ (p a)
        | ("exI", [fm, t, a]) => (case cs t of [x] => exI (f fm) x (p a) | _ => fail where_ "exI {phi} [t] J")
        (* uniqueE J: J proves exists! y. phi; gives the two parts from which uniqueI makes it *)
        | ("uniqueE", [a]) =>
            (case concl (p a) of
                 EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (y, _), phi))))) =>
                   let val th = fwd (Thm.BinderDef "def_exists_unique_binder" y phi []) (p a)
                   in andI (andE1 th) (fwd (Thm.BinderDef "def_at_most_one_binder" y phi [DefGen.fresh_var ()]) (andE2 th)) end
               | _ => fail where_ "uniqueE J, with J : exists! y. phi")
        (* uniqueI {exists! y. phi} J1 J2: J1 proves exists y. phi and J2 forall y w. phi /\ phi[w/y] --> y = w *)
        | ("uniqueI", [fm, a, b]) =>
            (case (f fm, DefGen.strip_fora (concl (p b))) of
                 (EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (y, _), phi))))), ([_, w], _)) =>
                   bwd (Thm.BinderDef "def_exists_unique_binder" y phi [])
                       (andI (p a) (bwd (Thm.BinderDef "def_at_most_one_binder" y phi [w]) (p b)))
               | _ => fail where_ "uniqueI {exists! y. phi} J1 J2, with J2 : forall y w. phi /\\ phi[w/y] --> y = w")
        (* atMostI {! y. phi} J: the second part alone *)
        | ("atMostI", [fm, b]) =>
            (case (f fm, DefGen.strip_fora (concl (p b))) of
                 (EInject (HP (TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (TyVariable_id (y, _), phi))))), ([_, w], _)) =>
                   bwd (Thm.BinderDef "def_at_most_one_binder" y phi [w]) (p b)
               | _ => fail where_ "atMostI {! y. phi} J, with J : forall y w. phi /\\ phi[w/y] --> y = w")
        | ("if_true", [phi, ab]) => (case cs ab of [a, b] => CondFromCompr.if_true (f phi) a b | _ => fail where_ "if_true {phi} [A, B]")
        | ("if_false", [phi, ab]) => (case cs ab of [a, b] => CondFromCompr.if_false (f phi) a b | _ => fail where_ "if_false {phi} [A, B]")
        | _ =>
          (case (memberNumber w, args) of (SOME k, [a]) => conjE k (raw a) | _ =>
           case List.find (fn (r : RuleDef) => #name r = w) (!rules) of
               SOME r => applyRule where_ gl r args
             | NONE =>
                 (case named () of
                      SOME th => apply th args
                    | NONE => fail where_ ("unknown justification " ^ w ^ " with " ^ Int.toString (length args) ^ " argument(s)")))
    end

  (* ---- blocks: the proof of a lemma, of a rule, and of a have or show with its own proof ... qed ---- *)

  (* "head proof first" -> (head, first) *)
  and splitProof (s : string) : (string * string) option =
    case CharVector.findi (fn (i, _) => i + 7 <= String.size s andalso String.substring (s, i, 7) = " proof ") s of
        SOME (i, _) => SOME (trim (String.substring (s, 0, i)), trim (String.extract (s, i + 7, NONE)))
      | NONE => if String.isSuffix " proof" s then SOME (trim (String.substring (s, 0, String.size s - 6)), "") else NONE

  (* the steps of a block, from its first piece to its qed, run in the context gl0 with the facts
     facts0; returns the proof of head under gl0 and the pieces after qed *)
  and block (file : string) where_ (abbrevs : Abbrev list) (gl0 : Truth.Expression list)
            (facts0 : (string * Thm) list) (head : Truth.Expression) (pieces0 : string list) : Thm * string list =
    let
      fun env gl facts goal = { facts = facts, gl = gl, goal = goal, abbrevs = abbrevs }
      fun checked what fm th =
        if concl th = fm then th
        (* [WHY] The fact gets the bound names that were written, because bwd and rewrite compare them. *)
        else if sameFormula (concl th, fm) then rebind fm th
        else fail where_ (what ^ ": the justification proves another formula"
                          ^ expectedFound (readable fm) (readable (concl th)))
      (* the proof by J; an error of the pedestal or of a procedure is reported with the step and J *)
      fun proved gl facts goal what j =
        proof where_ (env gl facts goal) j
        handle Mktd1Error m => raise Mktd1Error m
             | e => fail where_ (what ^ " by " ^ trim j ^ ": " ^ exnMessage e)
      fun justified gl facts goal what j = lift gl (proved gl facts goal what j)
      (* [WHY] what is left to show after the takes and assumes: "assume h;" and "show by J;" read their formula from it, so
         that a formula stated one line above is not written again. NONE if the statement has another form. *)
      val target : Truth.Expression option ref = ref (SOME head)
      fun passTo step = target := (case !target of NONE => NONE | SOME fm => (SOME (step fm) handle _ => NONE))
      fun left_ what = case !target of SOME fm => fm | NONE => fail where_ (what ^ " without a formula: the statement does not give it")
      fun taken v fm =
        let val (u, body) = SeqKitBase.dest_fora fm
        in if u = variable where_ v then body
           else valOf (Truth_Expression_subst (SeqKitBase.lo (EVar (variable where_ v))) Nat.zero u body) end
      (* a have or show: by J, or a block of its own; without a formula, what is left to show *)
      fun claim gl facts what text rest =
        if String.isPrefix "by " text then
          let val fm = left_ what
          in (fm, checked what fm (justified gl facts fm what (String.extract (text, 3, NONE))), rest) end
        else if text = "proof" orelse String.isPrefix "proof " text then
          let val fm = left_ what
              val first = trim (String.extract (text, 5, NONE))
              val (th, after) = block file (where_ ^ ", " ^ what) abbrevs gl facts fm (if first = "" then rest else first :: rest)
          in (fm, th, after) end
        else
        case splitProof text of
            SOME (phi, first) =>
              let val fm = formula abbrevs where_ phi
                  val (th, after) = block file (where_ ^ ", " ^ what) abbrevs gl facts fm
                                          (if first = "" then rest else first :: rest)
              in (fm, th, after) end
          | NONE =>
              let val (phi, j) = splitBy where_ text
                  val fm = formula abbrevs where_ phi
              in (fm, checked what fm (justified gl facts fm what j), rest) end
      fun note steps facts toShow shown branch =
        place := SOME { block = where_, facts = facts, toShow = toShow, ended = null steps, shown = shown, branch = branch }
      fun go [] _ _ facts result = (note [] facts (!target) (Option.map concl result) NONE; fail where_ "no qed")
        | go (s :: rest) vars gl facts result =
            let val (w, more) = firstWord s
                val _ = note (s :: rest) facts (!target) (Option.map concl result) NONE
            in case (w, result) of
                   ("qed", SOME th) => (vars, gl, th, rest)
                 | ("qed", NONE) => fail where_ "no show step"
                 | (_, SOME _) => fail where_ ("a step after show: " ^ s)
                 | ("take", _) =>
                     let val vs = String.tokens Char.isSpace more
                     in List.app (fn v => passTo (taken v)) vs; go rest (vars @ vs) gl facts NONE end
                 | ("assume", _) =>
                     let
                       fun hypothesis (h, fm) (gl, facts) =
                         let val gl' = fm :: gl
                         in passTo (#2 o SeqKitBase.dest_impl);
                            (gl', (h, SeqKitBase.hyp gl' fm) :: facts) end
                       (* assume h k: the next premises *)
                       fun premises [] state = state
                         | premises (h :: hs) state =
                             premises hs (hypothesis (h, #1 (SeqKitBase.dest_impl (left_ ("assume " ^ h)))
                                                         handle Mktd1Error m => raise Mktd1Error m
                                                              | _ => fail where_ ("assume " ^ h ^ ": no premise is left")) state)
                       val (gl', facts') =
                         if CharVector.exists (fn c => c = #":") more
                         then let val (h, phi) = splitColon where_ more in hypothesis (h, formula abbrevs where_ phi) (gl, facts) end
                         else premises (String.tokens Char.isSpace more) (gl, facts)
                     in go rest vars gl' facts' NONE end
                 | ("have", _) =>
                     let val (h, text) = splitColon where_ more
                         val (_, th, after) = claim gl facts ("have " ^ h) text rest
                     in go after vars gl ((h, th) :: facts) NONE end
                 (* note h = J: a fact whose formula is the one J proves *)
                 | ("note", _) =>
                     (case CharVector.findi (fn (_, c) => c = #"=") more of
                          SOME (i, _) =>
                            let val h = trim (String.substring (more, 0, i))
                                val j = trim (String.extract (more, i + 1, NONE))
                            in go rest vars gl ((h, proved gl facts Bot ("note " ^ h) j) :: facts) NONE end
                        | NONE => fail where_ ("note h = J, got " ^ s))
                 (* obtain v1 ... vn where h : FORMULA by J: J proves exists v1 ... vn. psi, and the
                    rest of the block runs with the hypothesis psi at the new variables v1 ... vn *)
                 | ("obtain", _) => obtain rest vars gl facts more
                 | ("show", _) =>
                     let val (_, th, after) = claim gl facts "show" more rest
                     in go after vars gl facts (SOME th) end
                 (* cases J: J proves A1 \/ ... \/ An; a branch "case h" for each Ai shows what is left to show from h : Ai *)
                 | ("cases", _) =>
                     let val th = justified gl facts Bot "cases" more
                         val members = case concl th of
                                           EInject (HP (TpDisj ms)) => ms
                                         | f => fail where_ ("cases: no disjunction, " ^ readable f)
                         val goal = left_ "cases"
                         val (proofs, after) =
                           branches "case" gl facts (List.map (fn m => EInject (HP (TpImpl (m, goal)))) members) rest
                     in go after vars gl facts (SOME (SeqKitBase.disjE th (List.map (under gl) proofs))) end
                 (* parts: a branch "part" for each part of what is left to show *)
                 | ("parts", _) =>
                     let val (heads, join) = partsOf (left_ "parts")
                         val (proofs, after) = branches "part" gl facts heads rest
                     in go after vars gl facts (SOME (join proofs)) end
                 | _ => fail where_ ("unknown step " ^ w)
            end
      (* a branch: "case h; STEPS; qed", "part; STEPS; qed" or, with one step, "case h by J" and "part by J" *)
      and branches _ _ _ [] rest = ([], rest)
        | branches kw _ facts (fm :: _) [] = (note [] facts (SOME fm) NONE (SOME kw); fail where_ ("too few branches: " ^ kw ^ " expected"))
        | branches kw gl facts (fm :: fms) (s :: rest) =
            let
              val (w, more) = firstWord s
              val _ = note (s :: rest) facts (SOME fm) NONE (SOME kw)
              val _ = if w = kw then () else fail where_ ("expected the branch " ^ kw ^ ", got " ^ s)
              val (h, own) =
                if String.isPrefix "by " more then ("", ["show " ^ more, "qed"])
                else let val (h, r) = firstWord more in (h, if r = "" then [] else ["show " ^ r, "qed"]) end
              val first = if kw = "case" then if h = "" then fail where_ "case h" else ["assume " ^ h] else []
              val (th, after) = block file (where_ ^ ", " ^ s) abbrevs gl facts fm (first @ own @ rest)
              val (ths, last) = branches kw gl facts fms after
            in (th :: ths, last) end
      (* A <--> B: the two implications; X c= Y: forall v. v in X --> v in Y; X = Y: the two inclusions, each in this form;
         A1 /\ ... /\ An: the members *)
      and partsOf fm =
        let
          fun impl (a, b) = EInject (HP (TpImpl (a, b)))
          fun inside_ (x, y) =
            let val v = DefGen.fresh_var ()
            in EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, TClass),
                 impl (EInject (HP (TpIn (EVar v, x))), EInject (HP (TpIn (EVar v, y))))))))) end
          fun one f = (SOME (f fm)) handle _ => NONE
        in case (one SeqKitBase.dest_iff, one SeqKitBase.dest_eq, one SeqKitBase.dest_sub, fm) of
               (SOME (a, b), _, _, _) => ([impl (a, b), impl (b, a)], fn [x, y] => DefGen.iff_intro x y | _ => fail where_ "parts")
             | (_, SOME (x, y), _, _) => ([inside_ (x, y), inside_ (y, x)], fn [a, b] => SeqKitBase.eqI (inclusion where_ a) (inclusion where_ b)
                                                                           | _ => fail where_ "parts")
             | (_, _, SOME xy, _) => ([inside_ xy], fn [a] => inclusion where_ a | _ => fail where_ "parts")
             | (_, _, _, EInject (HP (TpConj ms))) => (ms, SeqKitBase.conjI)
             | _ => fail where_ ("parts: no parts of " ^ readable fm)
        end
      (* [WHY] exE_as discharges the witness hypothesis of the rest of the block, so no take or
         assume may follow: the hypotheses after the rest are those before obtain *)
      and obtain rest vars gl facts more =
        let
          val (head, text) = case CharVector.findi (fn (i, _) => i + 7 <= String.size more andalso String.substring (more, i, 7) = " where ") more of
                                 SOME (i, _) => (String.substring (more, 0, i), String.extract (more, i + 7, NONE))
                               | NONE => fail where_ ("obtain v where h : FORMULA by J, got obtain " ^ more)
          val ws = String.tokens Char.isSpace head
          val _ = if null ws then fail where_ ("obtain needs at least one variable: obtain " ^ more) else ()
          val (h, claimText) = splitBy where_ text
          val (h, stated, j) =
            if CharVector.exists (fn c => c = #":") h
            then let val (h, phi) = splitColon where_ h in (h, SOME (formula abbrevs where_ phi), claimText) end
            else (h, NONE, claimText)      (* "obtain v where h by J": the formula that J gives *)
          val ex = justified gl facts Bot ("obtain " ^ h) j
          val after = ref ([] : string list)
          (* opens the variables one by one; the last witness is the hypothesis h *)
          fun open_ [] gl' th =
                if (case stated of SOME fm => sameFormula (concl th, fm) | NONE => true) then
                  let val (vars', gl'', result, rest') =
                        go rest vars gl' ((h, th) :: facts) NONE
                  in if vars' = vars andalso gl'' = gl' then (after := rest'; result)
                     else fail where_ "take or assume after obtain"
                  end
                else fail where_ ("obtain " ^ h ^ ": the justification proves another formula")
            | open_ (w :: ws') gl' th =
                SeqKitBase.exE_as (variable where_ w) th (fn witness =>
                  let val gl'' = witness :: gl' in open_ ws' gl'' (SeqKitBase.hyp gl'' witness) end)
          val th = open_ ws gl ex
                   handle Mktd1Error m => raise Mktd1Error m
                        | e => fail where_ ("obtain " ^ h ^ ": " ^ exnMessage e)
        in (vars, gl, th, !after) end
      val (vars, gl, body, after) = go pieces0 [] gl0 facts0 NONE
      val own = length gl - length gl0
      val discharged = List.foldl (fn (_, th) => SeqKitBase.impI th) body (List.take (gl, own))
      val closed = List.foldr (fn (v, th) => SeqKitBase.allI (variable where_ v) th) discharged vars
    in
      if sameFormula (concl closed, head) then (closed, after)
      else fail where_ ("the steps prove another statement"
                        ^ expectedFound (readable head) (readable (concl closed)))
    end

  (* Apply a user-declared derived rule (Thm.alias) to class arguments and premise proofs. *)
  and applyRule where_ (gl : Truth.Expression list) (r : RuleDef) (args : Arg list) : Thm =
    let
      val k = length (#cparams r)
      val m = length (#premises r)
      val (ts, pArgs) =
        if k > 0 then
          (case args of
               AClasses ts :: rest => (List.map (fn t => ([], t)) ts, rest)
             | ATerms ts :: rest => (ts, rest)
             | _ => fail where_ (#name r ^ ": expected [t1, ..., tn] before premise proofs"))
        else
          (case args of
               AClasses [] :: rest => ([], rest)
             | _ => ([], args))
      val _ = if List.map (length o #2) (#cparams r) = List.map (length o #1) ts then ()
              else fail where_ (#name r ^ ": expected " ^ Int.toString k ^ " class argument(s), x => T for a parameter with an argument")
      val _ = if length pArgs = m then ()
              else fail where_ (#name r ^ ": expected " ^ Int.toString m ^ " premise proof(s)")
      val ths = List.map (fn AProof th => lift gl th | _ => fail where_ (#name r ^ ": expected a proof argument")) pArgs
      (* [WHY] The parameters come first and last, because an abbreviation sees only those after it: so it may mention them too. *)
      val params =
        ListPair.map (fn ((T, _), (xs, t)) => { name = T, params = xs, body = textOf t, raw = true }) (#cparams r, ts)
      val instAbbrevs = params @ #abbrevs r @ params
      val premFms = List.map (fn (_, phi) => formula instAbbrevs where_ phi) (#premises r)
      val _ = ListPair.app (fn (th, (h, expected)) =>
        if sameFormula (concl th, expected) then ()
        else fail where_ (#name r ^ ": premise " ^ h ^ " is " ^ readable expected ^ ", its proof proves "
                          ^ readable (concl th))) (ths, ListPair.zip (List.map #1 (#premises r), premFms))
      val goalFm = formula instAbbrevs where_ (#concl r)
      (* [WHY] What is refused after the rule was used belongs to the step that uses it, not to the last step inside the rule. *)
      val outside = !place
    in
      Thm.alias (#name r)
        (fn slots =>
           let val (th, _) = block (#file r) (where_ ^ ", rule " ^ #name r) instAbbrevs gl
                                   (ListPair.zip (List.map #1 (#premises r), slots)) goalFm (#pieces r)
           in place := outside; th end)
        ths
      handle Mktd1Error msg => raise Mktd1Error msg
           | e => fail where_ (#name r ^ ": " ^ exnMessage e)
    end

  (* the lemmas read so far, each as DefGen.verify returned it: its citation by name *)
  val read : (string * Thm) list ref = ref []

  (* a lemma is checked, then named in the pedestal (DefGen.verify), so later proofs cite it *)
  fun lemma (file : string) (abbrevs : Abbrev list) (name : string) (head : string) (pieces : string list) : Entry * string list =
    let
      val where_ = file ^ ": " ^ name
      val _ = place := NONE
      val statement = formula abbrevs where_ head
      val (closed, after) = block file where_ abbrevs [] [] statement pieces
      val _ = if null (SeqKitBase.gl_of closed) then () else fail where_ "hypotheses left open"
      val _ = read := (name, DefGen.verify name closed) :: !read
      val _ = place := NONE
    in (Lemma { name = name, statement = statement, theorem = closed, file = file }, after) end

  (* the theorem a .mktd1 file proved, as the library cites it (by name, PThm_prf) *)
  fun theorem (name : string) : Thm =
    case List.find (fn (n, _) => n = name) (!read) of
        SOME (_, th) => th
      | NONE => raise Mktd1Error ("no .mktd1 file has proved " ^ name)
  (* ---- conservative definitions (PedestalDefinitions) and derived rules (Thm.alias) ---- *)

  fun addBoundVar (seen : Variable list ref) (v : Variable) =
    if List.exists (fn u => Variable_eq u v) (!seen) then () else seen := !seen @ [v]

  fun collectBoundClass (seen : Variable list ref) (t : Class.Expression) : unit =
    case t of
        EInject (HC hc) =>
          (case hc of
               CpKappa b => collectBoundBinder seen b
             | CpEps b => collectBoundBinder seen b
             | CpEpsClass b => collectBoundBinder seen b
             | CpBinder (_, b) => collectBoundBinder seen b
             | CpSymbol (_, _, vals) => List.app (collectBoundVal seen) vals
             | _ => ())
      | EIf (p, a, b) => (collectBoundTruth seen p; collectBoundClass seen a; collectBoundClass seen b)
      | ESubst (body, va, v) => (addBoundVar seen v; collectBoundVal seen va; collectBoundClass seen body)
      | ELet (body, va, v) => (addBoundVar seen v; collectBoundVal seen va; collectBoundClass seen body)
      | _ => ()
  and collectBoundTruth (seen : Variable list ref) (f : Truth.Expression) : unit =
    case f of
        EInject (HP hp) =>
          (case hp of
               TpNeg p => collectBoundTruth seen p
             | TpImpl (p, q) => (collectBoundTruth seen p; collectBoundTruth seen q)
             | TpIff (p, q) => (collectBoundTruth seen p; collectBoundTruth seen q)
             | TpConj ps => List.app (collectBoundTruth seen) ps
             | TpDisj ps => List.app (collectBoundTruth seen) ps
             | TpFora b => collectBoundBinder seen b
             | TpExis b => collectBoundBinder seen b
             | TpBinder (_, b) => collectBoundBinder seen b
             | TpIn (a, b) => (collectBoundClass seen a; collectBoundClass seen b)
             | TpSymbol (_, _, vals) => List.app (collectBoundVal seen) vals
             | _ => ())
      | EIf (p, q, r) => (collectBoundTruth seen p; collectBoundTruth seen q; collectBoundTruth seen r)
      | ESubst (body, va, v) => (addBoundVar seen v; collectBoundVal seen va; collectBoundTruth seen body)
      | ELet (body, va, v) => (addBoundVar seen v; collectBoundVal seen va; collectBoundTruth seen body)
      | _ => ()
  and collectBoundBinder seen (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), phi))) =
    (addBoundVar seen v; collectBoundTruth seen phi)
  and collectBoundVal seen va =
    case va of
        EInject (HLO (VClass c)) => collectBoundClass seen c
      | EInject (HLO (VTruth p)) => collectBoundTruth seen p
      | _ => ()

  fun extraBoundFor where_ (forbidden : Variable list) (collect : Variable list ref -> 'a -> unit) (rhs : 'a) : Variable list =
    let
      val seen = ref ([] : Variable list)
      val () = collect seen rhs
      val clash = List.find (fn v => List.exists (fn p => Variable_eq p v) forbidden) (!seen)
    in
      case clash of
          SOME _ => fail where_ "a bound variable of the right-hand side has the same name as a parameter"
        | NONE => !seen
    end

  (* Split s at the first top-level occurrence (outside (), [], {}) of sep. *)
  fun splitTopSep (sep : string) (s : string) : (string * string) option =
    let
      val n = String.size s and m = String.size sep
      fun step c d =
        if c = #"(" orelse c = #"[" orelse c = #"{" then d + 1
        else if c = #")" orelse c = #"]" orelse c = #"}" then d - 1 else d
      fun go i d =
        if i + m > n then NONE
        else if d = 0 andalso String.substring (s, i, m) = sep then
          SOME (trim (String.substring (s, 0, i)), trim (String.extract (s, i + m, NONE)))
        else go (i + 1) (step (String.sub (s, i)) d)
    in go 0 0 end

  val builtinWords =
    List.map #1 AnsiiParser.builtinPredicates @ List.map #1 AnsiiParser.wordsAfterArgument @
    ["concentrated", "flat", "EmptySet", "V", "Sets", "ON", "omega", "Dom", "dom", "ran", "Power", "Pow", "Union",
     "Inter", "TaggedElement", "pr", "pr1", "pr2", "set0", "set1", "set2"]

  fun predeclareLhsHead where_ (isPred : bool) (params : string list) (abbrevs : Abbrev list) (lhsText : string) : unit =
    let
      open AnsiiParser
      (* [WHY] only a name of a variable has this display (shared/libs/display_name.ML); a symbol has its look from
         shared/libs/notation.ML *)
      fun declare (entry as (s, _, _)) =
        if DisplayName.is_new s then fail where_ (s ^ " is a name of a variable, not of a symbol")
        else if isPred then declarePredicate entry else declareOperator entry
      fun isBuiltin w = List.exists (fn b => b = w) builtinWords
      val toks = tokenize (expandAbbrevs abbrevs lhsText) handle _ => []
    in
      case (params, toks) of
          ([], [TOK_IDENT s]) => if isBuiltin s then () else declare (s, false, 0)
        | ([p1], [TOK_IDENT q1, TOK_IDENT s]) =>
            if p1 = q1 andalso not (isBuiltin s) then declare (s, true, 1) else ()
        | ([p1, p2], [TOK_IDENT q1, TOK_IDENT s, TOK_IDENT q2]) =>
            if p1 = q1 andalso p2 = q2 andalso not (isBuiltin s) then declare (s, true, 2) else ()
        | (_, TOK_IDENT s :: TOK_LPAREN :: rest) =>
            if not (null rest) andalso List.last rest = TOK_RPAREN andalso not (isBuiltin s)
            then declare (s, false, length params) else ()
        | _ => ()
    end

  fun parseParenParams where_ (s : string) : string list * string =
    if String.isPrefix "(" s then
      case CharVector.findi (fn (_, c) => c = #")") s of
          SOME (i, _) =>
            (String.tokens Char.isSpace (String.substring (s, 1, i - 1)),
             trim (String.extract (s, i + 1, NONE)))
        | NONE => fail where_ "unclosed parameter list"
    else ([], s)

  fun readDefinition (file : string) (abbrevs : Abbrev list) (rest : string) : Entry =
    let
      val (name, more0) = firstWord rest
      val where_ = file ^ ": " ^ name
      val (params, more1) = parseParenParams where_ more0
      val (elemOpt, more2) =
        let val (w, afterElem) = firstWord more1 in
          if w = "elem" then
            let val (z, afterZ) = firstWord afterElem in
              if z = "" then fail where_ "expected element variable after 'elem'"
              else (SOME z, afterZ)
            end
          else (NONE, more1)
        end
      val spec = if String.isPrefix ":" more2 then trim (String.extract (more2, 1, NONE))
                 else fail where_ ("expected ':' in definition " ^ name)
      val paramVars = List.map (variable where_) params
      val cert =
        (case elemOpt of
             SOME z =>
               (case splitTopSep "<-->" spec of
                    SOME (lhsIn, rhsText) =>
                      let
                        val prefix = z ^ " in "
                        val lhsClassText =
                          if String.isPrefix prefix lhsIn then trim (String.extract (lhsIn, String.size prefix, NONE))
                          else fail where_ ("membership definition LHS must begin with '" ^ prefix ^ "'")
                        val () = predeclareLhsHead where_ false params abbrevs lhsClassText
                        val lhsAst = class abbrevs where_ lhsClassText
                        val rhsAst = formula abbrevs where_ rhsText
                        val elemVar = variable where_ z
                        val extra = extraBoundFor where_ (paramVars @ [elemVar]) collectBoundTruth rhsAst
                      in
                        PedestalDefinitions.new_membership_class_definition
                          { name = name, params = paramVars, elem_var = elemVar, extra_bound = extra,
                            lhs_class = fn _ => lhsAst, rhs = fn _ => fn _ => fn _ => rhsAst }
                      end
                  | NONE => fail where_ "membership definition expects '<-->'")
           | NONE =>
               (case splitTopSep "<-->" spec of
                    SOME (lhsText, rhsText) =>
                      let
                        val () = predeclareLhsHead where_ true params abbrevs lhsText
                        val lhsAst = formula abbrevs where_ lhsText
                        val rhsAst = formula abbrevs where_ rhsText
                        val extra = extraBoundFor where_ paramVars collectBoundTruth rhsAst
                      in
                        PedestalDefinitions.new_pred_definition
                          { name = name, params = paramVars, extra_bound = extra,
                            lhs = fn _ => lhsAst, rhs = fn _ => fn _ => rhsAst }
                      end
                  | NONE =>
                      (case splitTopSep "=" spec of
                           SOME (lhsText, rhsText) =>
                             let
                               val () = predeclareLhsHead where_ false params abbrevs lhsText
                               val lhsAst = class abbrevs where_ lhsText
                               val rhsAst = class abbrevs where_ rhsText
                               val extra = extraBoundFor where_ paramVars collectBoundClass rhsAst
                             in
                               PedestalDefinitions.new_class_definition
                                 { name = name, params = paramVars, extra_bound = extra,
                                   lhs = fn _ => lhsAst, rhs = fn _ => fn _ => rhsAst }
                             end
                         | NONE => fail where_ "definition expects '<-->' (predicate) or '=' (class operator)")))
        handle PedestalDefinitions.PedestalDefinitionError m => fail where_ m
    in
      Definition { name = name, cert = cert, file = file }
    end

  fun readDefAlias (file : string) (rest : string) : unit =
    let
      val (aliasName, more) = firstWord rest
      val where_ = file ^ ": " ^ aliasName
      val target = if String.isPrefix ":=" more then trim (String.extract (more, 2, NONE))
                   else fail where_ "defAlias ALIAS := TARGET"
      val _ = PedestalDefinitions.register_alias aliasName (defCert where_ target)
              handle PedestalDefinitions.PedestalDefinitionError m => fail where_ m
    in () end

  (* discouraged NAME : REASON use A B allowed C D *)
  fun readDiscouraged (file : string) (rest : string) : unit =
    let
      val (name, more) = splitColon file rest
      val where_ = file ^ ": discouraged " ^ name
      val advice = DiscouragedUsage.readAdvice more handle DiscouragedUsage.DiscouragedError m => fail where_ m
    in
      DiscouragedUsage.label name advice
      handle DiscouragedUsage.DiscouragedError m => fail file ("discouraged " ^ m)
    end

  (* Collect pieces of a proof ... qed block up to its matching qed (handling nested blocks). *)
  fun collectRulePieces where_ (pieces0 : string list) : string list * string list =
    let
      fun opensProof s =
        Option.isSome (splitProof s)
        orelse (case String.tokens Char.isSpace s of ["part"] => true | ["case", _] => true | _ => false)
      fun go [] _ _ = fail where_ "no qed"
        | go (s :: rest) depth acc =
            let val (w, _) = firstWord s in
              if w = "qed" then
                if depth = 0 then (List.rev (s :: acc), rest)
                else go rest (depth - 1) (s :: acc)
              else go rest (if opensProof s then depth + 1 else depth) (s :: acc)
            end
    in go pieces0 0 [] end

  fun readRule (file : string) (abbrevs : Abbrev list) (rest : string) (ds : string list) : Entry * string list =
    let
      val (name, more0) = firstWord rest
      val where_ = file ^ ": rule " ^ name
      (* the parameters A B T(x y): spaces inside parentheses separate nothing *)
      fun parameters cs =
        let fun go [] _ w = [String.implode (List.rev w)]
              | go (c :: r) d w = if Char.isSpace c andalso d = 0 then String.implode (List.rev w) :: go r 0 []
                                  else go r (if c = #"(" then d + 1 else if c = #")" then d - 1 else d) (c :: w)
        in List.filter (fn w => w <> "") (go cs 0 []) end
      fun parameter w =
        case String.tokens (fn c => Char.isSpace c orelse c = #"(" orelse c = #")") w of
            T :: xs => (T, xs) | [] => fail where_ "a rule parameter without a name"
      val (cparams, more1) =
        if String.isPrefix "[" more0 then
          case CharVector.findi (fn (_, c) => c = #"]") more0 of
              SOME (i, _) =>
                (List.map parameter (parameters (String.explode (String.substring (more0, 1, i - 1)))),
                 trim (String.extract (more0, i + 1, NONE)))
            | NONE => fail where_ "unclosed '[' in rule class parameters"
        else ([], more0)
      fun grabPremises s acc =
        if String.isPrefix "(" s then
          let
            fun matchParen [] _ _ = fail where_ "unclosed '(' in rule premise"
              | matchParen (c :: cs) d cur =
                  if c = #")" andalso d = 0 then
                    (String.implode (List.rev cur), trim (String.implode cs))
                  else matchParen cs (if c = #"(" then d + 1 else if c = #")" then d - 1 else d) (c :: cur)
            val (inside, after) = matchParen (tl (String.explode s)) 0 []
            val (h, phi) = splitColon where_ inside
          in grabPremises after ((h, phi) :: acc) end
        else (List.rev acc, s)
      val (premises, more2) = grabPremises more1 []
      val more3 = if String.isPrefix ":" more2 then trim (String.extract (more2, 1, NONE))
                  else fail where_ "expected ':' before rule conclusion"
      val (conclText, first) =
        case splitProof more3 of
            SOME cf => cf
          | NONE => fail where_ "expected 'proof' in rule declaration"
      val allPieces = if first = "" then ds else first :: ds
      val (rulePieces, after) = collectRulePieces where_ allPieces
      val r : RuleDef =
        { name = name, cparams = cparams, premises = premises, concl = conclText,
          pieces = rulePieces, abbrevs = abbrevs, file = file }
      (* Check the rule body once at declaration time through Thm.alias on placeholder hypotheses. *)
      (* [WHY] A parameter T(x) stands for any term with x; the value (T)(x) of a class T is one without further laws. *)
      fun sample (T, xs) = (xs, List.foldl (fn (x, f) => EInject (CHValOf (f, EVar (variable where_ x)))) (EVar (variable where_ T)) xs)
      val samples = List.map sample cparams
      val sampleParams = ListPair.map (fn ((T, _), (xs, t)) =>
        { name = T, params = xs, body = textOf t, raw = true }) (cparams, samples)
      val sampleAbbrevs = sampleParams @ abbrevs @ sampleParams
      val premFms = List.map (fn (_, phi) => formula sampleAbbrevs where_ phi) premises
      val gl0 = List.rev premFms
      val samplePremises = List.map (fn fm => AProof (SeqKitBase.hyp gl0 fm)) premFms
      val sampleArgs =
        if null cparams then samplePremises
        else ATerms samples :: samplePremises
      val _ = applyRule where_ gl0 r sampleArgs
      fun shown (T, xs) = T ^ (if null xs then "" else "(" ^ String.concatWith " " xs ^ ")")
      val note =
        (if null cparams then "" else "[" ^ String.concatWith " " (List.map shown cparams) ^ "] ") ^
        (if null premises then "|- " else String.concatWith ", " (List.map #2 premises) ^ " ==> ") ^
        conclText
      val () = SeqKitBase.alias_notes := (name, note) :: !SeqKitBase.alias_notes
      val () = rules := r :: !rules
    in
      (Rule { name = name, note = note, file = file }, after)
    end

  (* ---- files ---- *)

  fun readFile (path : string) : string =
    let val is = TextIO.openIn path in TextIO.inputAll is before TextIO.closeIn is end
    handle IO.Io _ => raise Mktd1Error ("cannot read " ^ path)

  fun dirOf (path : string) : string =
    case List.rev (String.fields (fn c => c = #"/") path) of
        _ :: rest => String.concatWith "/" (List.rev ("" :: rest))
      | [] => ""

  (* abbrevFm NAME (x y) := BODY *)
  fun readAbbrev (abbrevs : Abbrev list ref) (p : string) (rest : string) : unit =
    let
      val (name, more) = firstWord rest
      val (params, body) =
        if String.isPrefix "(" more then
          case CharVector.findi (fn (_, c) => c = #")") more of
              SOME (i, _) => (String.tokens Char.isSpace (String.substring (more, 1, i - 1)), trim (String.extract (more, i + 1, NONE)))
            | NONE => fail p (name ^ ": unclosed parameters")
        else ([], more)
      (* [WHY] parameters are separated by spaces; "(A, x)" would make "A," a parameter that never matches *)
      val _ = if List.exists (CharVector.exists (fn c => c = #",")) params
              then fail p (name ^ ": parameters are separated by spaces, not commas") else ()
      val body = if String.isPrefix ":=" body then trim (String.extract (body, 2, NONE)) else fail p (name ^ ": expected :=")
    in abbrevs := { name = name, params = params, body = body, raw = false } :: !abbrevs end

  (* the entries of a file and of the files it uses, in order; a used file is read once *)
  fun readEntries (path : string) : Entry list =
    let
      val seen = ref ([] : string list)
      val abbrevs = ref ([] : Abbrev list)
      fun file (p : string) : Entry list =
        if List.exists (fn q => q = p) (!seen) then []
        else
          let
            val _ = seen := p :: !seen
            fun go [] = []
              | go (d :: ds) =
                  (case firstWord d of
                       ("theory", _) => fail p "a file names its theory once, in its first declaration"
                     | ("use", q) =>
                         if String.isPrefix "mktd1/" (quoted p q) then (Libraries.load (quoted p q); syncDefinedHeads (); go ds)
                         else file (dirOf p ^ quoted p q) @ go ds
                     | ("section", q) => Section (1, quoted p q) :: go ds
                     | ("subsection", q) => Section (2, quoted p q) :: go ds
                     | (kw, rest) =>
                         if kw = "abbrevFm" orelse kw = "abbrevTerm" then
                           (readAbbrev abbrevs p rest; go ds)
                         else if kw = "definition" then
                           readDefinition p (!abbrevs) rest :: go ds
                         else if kw = "defAlias" then
                           (readDefAlias p rest; go ds)
                         else if kw = "discouraged" then
                           (readDiscouraged p rest; go ds)
                         else if kw = "rule" then
                           let val (entry, after) = readRule p (!abbrevs) rest ds
                           in entry :: go after end
                         else if kw = "lemma" then
                           let
                             val (name, more) = splitColon p rest
                             val (head, first) = case splitProof more of
                                                     SOME hf => hf
                                                   | NONE => fail p (name ^ ": expected 'proof'")
                             val (entry, after) = lemma p (!abbrevs) name head (if first = "" then ds else first :: ds)
                           in entry :: go after end
                         else fail p ("unknown declaration " ^ kw))
          in
            case pieces (stripComments (readFile p)) of
                first :: rest => (case firstWord first of
                                      ("theory", "MKTD1A") => go rest
                                    | ("theory", other) => fail p ("a .mktd1 file is of theory MKTD1A, not " ^ other)
                                    | _ => fail p "a .mktd1 file begins with 'theory MKTD1A;'")
              | [] => fail p "an empty file"
          end
    in file path end

  (* a file of the library chain (mktd1/library/foundations.ML), read like
     CheckSelection.useIfNeeded loads an SML file: skipped after the file named by OBELISK_CHECK_UPTO *)
  (* [WHY] the files read by useIfNeeded, in the order of the library chain: the MKTD1A site
     generator writes them as one file, MKTD1A.mktd1, the "mktd1" download of the outline (#8483) *)
  val chain : string list ref = ref []
  val _ = Libraries.read := (fn path =>
    ((* [WHY] definitions made by SML files after the reader was loaded *)
     syncDefinedHeads ();
     ignore (readEntries path); chain := !chain @ [path]))
  fun useIfNeeded (path : string) : unit =
    if !CheckSelection.passedUpto then print ("[check-selection] skipped " ^ path ^ "\n")
    else (Libraries.load path;
          case CheckSelection.upto of SOME f => if f = path then CheckSelection.passedUpto := true else () | NONE => ())
end;
val _ = CheckSelection.theoryReader := Mktd1Reader.useIfNeeded;
