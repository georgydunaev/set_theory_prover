(**
  program/mktd1/theories/mktd1_reader.ML
  PLAN 12 step 1 (#8480): the reader of .mktd1 files, the MKTD1 library as source text.
  Declarations, each ending with ";":
      theory MKTD1;
      use "file.mktd1";
      section "Title";   subsection "Title";
      abbrevFm NAME (x y) := FORMULA;      abbrevTerm NAME (x y) := CLASS;
      lemma NAME : FORMULA proof STEP; ... STEP; qed;
  A STEP is one of
      take x y;                 the lemma is closed by forall x, forall y (allI)
      assume h : FORMULA;       a hypothesis, discharged at the end (impI)
      have h : FORMULA by J;    a fact, J must prove FORMULA
      show FORMULA by J;        the last step: the body of the statement
  and a justification J is a word with its arguments: a fact or hypothesis h, a named theorem
  with its instance (NAME [t1, t2]), or a procedure of the table below (use J1 J2, bwd J1 J2,
  rewrite [h1, h2] J, if_true {phi} [A, B], top, ...). Formulas and classes are written in the
  ASCII notation of NOTATION.txt and read by mktd1/ansii_parser.ML; "forall x y. phi" is short
  for "forall x. forall y. phi". Comments: # to the end of the line. Invariants: mktd1_reader.ML.dev.md.

  [WHY] Not trusted: it reads text and calls the forward kit (mktd1/library/seq_kit_base.ML); every
  theorem it returns is built by the kernel (Thm), and its statement is compared with the stated one.
  [WHY] Loaded after the MKTD1 library and mktd1/ansii_parser.ML, whose procedures it names.
**)

structure Mktd1Reader =
struct
  exception Mktd1Error of string
  fun fail (where_ : string) (m : string) = raise Mktd1Error (where_ ^ ": " ^ m)

  datatype Entry =
      Section of int * string
    | Lemma of { name : string, statement : Truth.Expression, theorem : Thm, file : string }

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

  type Abbrev = { name : string, params : string list, body : string }

  (* the words of s with name(a1, ..., an) replaced by the body of an abbreviation *)
  fun expandAbbrevs (abbrevs : Abbrev list) (s : string) : string =
    let
      fun args cs depth cur acc =
        case cs of
            [] => NONE
          | #")" :: rest => if depth = 0 then SOME (List.rev (trim (String.implode (List.rev cur)) :: acc), rest)
                            else args rest (depth - 1) (#")" :: cur) acc
          | #"(" :: rest => args rest (depth + 1) (#"(" :: cur) acc
          | #"," :: rest => if depth = 0 then args rest depth [] (trim (String.implode (List.rev cur)) :: acc)
                            else args rest depth (#"," :: cur) acc
          | c :: rest => args rest depth (c :: cur) acc
      fun subst (env : (string * string) list) (body : string) =
        let
          fun go [] acc = String.concat (List.rev acc)
            | go (cs as c :: _) acc =
                if isNameChar c then
                  let val (w, rest) = (List.take (cs, len cs), List.drop (cs, len cs))
                      val word = String.implode w
                  in go rest ((case List.find (fn (p, _) => p = word) env of SOME (_, a) => "(" ^ a ^ ")" | NONE => word) :: acc) end
                else go (tl cs) (String.str c :: acc)
          and len cs = let fun n (c :: r) k = if isNameChar c then n r (k + 1) else k | n [] k = k in n cs 0 end
        in go (String.explode body) [] end
      fun go [] acc = String.concat (List.rev acc)
        | go (cs as c :: _) acc =
            if isNameChar c then
              let
                fun wordLen (d :: r) k = if isNameChar d then wordLen r (k + 1) else k | wordLen [] k = k
                val k = wordLen cs 0
                val word = String.implode (List.take (cs, k))
                val rest = List.drop (cs, k)
              in
                case (List.find (fn (a : Abbrev) => #name a = word) abbrevs, rest) of
                    (SOME a, #"(" :: more) =>
                      (case args more 0 [] [] of
                           SOME (actuals, after) =>
                             if length actuals = length (#params a)
                             then go after ("(" ^ expandAbbrevs abbrevs (subst (ListPair.zip (#params a, actuals)) (#body a)) ^ ")" :: acc)
                             else raise Mktd1Error (word ^ " takes " ^ Int.toString (length (#params a)) ^ " arguments")
                         | NONE => raise Mktd1Error ("unclosed arguments of " ^ word))
                  | (SOME a, _) =>
                      if null (#params a) then go rest ("(" ^ expandAbbrevs abbrevs (#body a) ^ ")" :: acc)
                      else go rest (word :: acc)
                  | _ => go rest (word :: acc)
              end
            else go (tl cs) (String.str c :: acc)
    in go (String.explode s) [] end

  (* "forall x y. " -> "forall x. forall y. ", likewise exists *)
  fun expandBinders (s : string) : string =
    let
      val ws = String.tokens Char.isSpace s
      fun quant w = w = "forall" orelse w = "exists"
      fun go [] acc = String.concatWith " " (List.rev acc)
        | go (q :: rest) acc =
            if quant q then
              let
                fun vars (w :: r) vs =
                      if String.isSuffix "." w then SOME (List.rev (String.substring (w, 0, String.size w - 1) :: vs), r)
                      else if List.all isNameChar (String.explode w) then vars r (w :: vs) else NONE
                  | vars [] _ = NONE
              in case vars rest [] of
                     SOME (vs, r) => go r (List.rev (List.map (fn v => q ^ " " ^ v ^ ".") vs) @ acc)
                   | NONE => go rest (q :: acc)
              end
            else go rest (q :: acc)
    in go ws [] end

  fun formula (abbrevs : Abbrev list) where_ (s : string) : Truth.Expression =
    AnsiiParser.parseTruthExpression (expandBinders (expandAbbrevs abbrevs s))
    handle AnsiiParser.AnsiiParseError m => fail where_ ("cannot read the formula " ^ s ^ ": " ^ m)
         | Mktd1Error m => fail where_ m
  fun class (abbrevs : Abbrev list) where_ (s : string) : Class.Expression =
    AnsiiParser.parseClassExpression (expandAbbrevs abbrevs s)
    handle AnsiiParser.AnsiiParseError m => fail where_ ("cannot read the class " ^ s ^ ": " ^ m)
         | Mktd1Error m => fail where_ m

  fun sameFormula (a : Truth.Expression, b : Truth.Expression) = a = b orelse AnsiiParser.alphaEqTruth (a, b)

  (* ---- justifications ---- *)

  datatype Arg = AProof of Thm | AClasses of Class.Expression list | AFormula of Truth.Expression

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
            else let val (w, r) = (List.take (c :: cs, wl (c :: cs) 0), List.drop (c :: cs, wl (c :: cs) 0))
                 in if null w then fail where_ ("unexpected " ^ String.str c ^ " in " ^ s) else go r (String.implode w :: acc) end
      and wl (d :: r) k = if isNameChar d then wl r (k + 1) else k | wl [] k = k
    in go (String.explode s) [] end

  fun inner s = String.substring (s, 1, String.size s - 2)

  (* the context of a step: facts by name, the hypotheses gl (latest first) and the formula to show *)
  type Env = { facts : (string * Thm) list, gl : Truth.Expression list, goal : Truth.Expression, abbrevs : Abbrev list }

  val lift = SeqKitBase.lift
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
              fun fact n = case List.find (fn (m, _) => m = n) (#facts env) of
                               SOME (_, th) => lift (#gl env) th
                             | NONE => fail where_ ("rewrite: no fact " ^ n)
              val eqs = List.map fact (List.filter (fn t => t <> "") (List.map trim (String.fields (fn c => c = #",") (inner hs))))
              val th = proof where_ env j
            in SeqKitBase.bwd (EqSubst.eq_subst_fm eqs (#goal env) (SeqKitBase.concl th)) th end
          else fail where_ "rewrite [facts] J"
      | w :: args => word where_ env w (List.map (argument where_ env) args)
  and argument where_ (env : Env) (a : string) : Arg =
    if String.isPrefix "[" a then
      AClasses (List.map (class (#abbrevs env) where_) (List.filter (fn t => t <> "") (List.map trim (String.fields (fn c => c = #",") (inner a)))))
    else if String.isPrefix "{" a then AFormula (formula (#abbrevs env) where_ (inner a))
    else if String.isPrefix "(" a then AProof (proof where_ env (inner a))
    else AProof (word where_ env a [])
  and word where_ (env : Env) (w : string) (args : Arg list) : Thm =
    let
      fun p (AProof th) = th | p _ = fail where_ (w ^ ": expected a proof argument")
      fun cs (AClasses ts) = ts | cs _ = fail where_ (w ^ ": expected [classes]")
      fun f (AFormula phi) = phi | f _ = fail where_ (w ^ ": expected {formula}")
    in
      case (List.find (fn (n, _) => n = w) (#facts env), args) of
          (SOME (_, th), []) => th
        | _ =>
          (case (w, args) of
               ("top", []) => A13 (SeqKitBase.cx (#gl env))
             | ("not_bot", []) => SeqKitBase.negI (SeqKitBase.hyp [Bot] Bot)
             | ("use", [a, b]) => SeqKitBase.use (p a) (p b)
             | ("fwd", [a, b]) => SeqKitBase.fwd (p a) (p b)
             | ("bwd", [a, b]) => SeqKitBase.bwd (p a) (p b)
             | ("if_true", [phi, ab]) => (case cs ab of [a, b] => CondFromCompr.if_true (f phi) a b | _ => fail where_ "if_true {phi} [A, B]")
             | ("if_false", [phi, ab]) => (case cs ab of [a, b] => CondFromCompr.if_false (f phi) a b | _ => fail where_ "if_false {phi} [A, B]")
             | _ =>
                 (case (List.find (fn n => n = w) (Thm.named_theorems ()), args) of
                      (SOME _, []) => Thm.check (Prf_id (PThm_prf w))
                    | (SOME _, [ts]) => SeqKitBase.allE (Thm.check (Prf_id (PThm_prf w))) (cs ts)
                    | _ => fail where_ ("unknown justification " ^ w ^ " with " ^ Int.toString (length args) ^ " argument(s)")))
    end
  (* ---- lemmas ---- *)

  fun lemma (file : string) (abbrevs : Abbrev list) (name : string) (head : string) (steps : string list) : Entry =
    let
      val where_ = file ^ ": " ^ name
      val statement = formula abbrevs where_ head
      fun step (s : string, (vars, gl, facts, result)) =
        let val (w, rest) = firstWord s
        in case (w, result) of
               (_, SOME _) => fail where_ ("a step after show: " ^ s)
             | ("take", _) => (vars @ String.tokens Char.isSpace rest, gl, facts, NONE)
             | ("assume", _) =>
                 let val (h, phi) = splitColon where_ rest
                     val fm = formula abbrevs where_ phi
                     val gl' = fm :: gl
                 in (vars, gl', (h, SeqKitBase.hyp gl' fm) :: List.map (fn (n, th) => (n, lift gl' th)) facts, NONE) end
             | ("have", _) =>
                 let val (h, more) = splitColon where_ rest
                     val (phi, j) = splitBy where_ more
                     val fm = formula abbrevs where_ phi
                     val th = proof where_ { facts = facts, gl = gl, goal = fm, abbrevs = abbrevs } j
                 in if sameFormula (SeqKitBase.concl th, fm) then (vars, gl, (h, th) :: facts, NONE)
                    else fail where_ ("have " ^ h ^ ": the justification proves another formula")
                 end
             | ("show", _) =>
                 let val (phi, j) = splitBy where_ rest
                     val fm = formula abbrevs where_ phi
                     val th = lift gl (proof where_ { facts = facts, gl = gl, goal = fm, abbrevs = abbrevs } j)
                 in if sameFormula (SeqKitBase.concl th, fm) then (vars, gl, facts, SOME th)
                    else fail where_ "show: the justification proves another formula"
                 end
             | _ => fail where_ ("unknown step " ^ w)
        end
      val (vars, gl, _, result) = List.foldl step ([], [], [], NONE) steps
      val body = case result of SOME th => th | NONE => fail where_ "no show step"
      val discharged = List.foldl (fn (_, th) => SeqKitBase.impI th) body gl
      val closed = List.foldr (fn (v, th) => SeqKitBase.allI (zero_name v) th) discharged vars
    in
      if sameFormula (SeqKitBase.concl closed, statement) andalso null (SeqKitBase.gl_of closed)
      then Lemma { name = name, statement = statement, theorem = closed, file = file }
      else fail where_ "the steps prove another statement"
    end

  (* ---- files ---- *)

  fun readFile (path : string) : string =
    let val is = TextIO.openIn path in TextIO.inputAll is before TextIO.closeIn is end
    handle IO.Io _ => raise Mktd1Error ("cannot read " ^ path)

  fun dirOf (path : string) : string =
    case List.rev (String.fields (fn c => c = #"/") path) of
        _ :: rest => String.concatWith "/" (List.rev ("" :: rest))
      | [] => ""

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
                       ("theory", "MKTD1") => go ds
                     | ("theory", other) => fail p ("a .mktd1 file is of theory MKTD1, not " ^ other)
                     | ("use", q) => file (dirOf p ^ quoted p q) @ go ds
                     | ("section", q) => Section (1, quoted p q) :: go ds
                     | ("subsection", q) => Section (2, quoted p q) :: go ds
                     | (kw, rest) =>
                         if kw = "abbrevFm" orelse kw = "abbrevTerm" then
                           (abbrev p rest; go ds)
                         else if kw = "lemma" then
                           let
                             val (name, more) = splitColon p rest
                             (* the steps are the pieces up to the one that is qed *)
                             fun upToQed (x :: xs) acc = if x = "qed" then (List.rev acc, xs) else upToQed xs (x :: acc)
                               | upToQed [] _ = fail p (name ^ ": no qed")
                             val (head, firstStep) =
                               case CharVector.findi (fn (i, _) => i + 7 <= String.size more andalso String.substring (more, i, 7) = " proof ") more of
                                   SOME (i, _) => (trim (String.substring (more, 0, i)), trim (String.extract (more, i + 7, NONE)))
                                 | NONE => fail p (name ^ ": expected 'proof'")
                             val (steps, after) = upToQed (firstStep :: ds) []
                           in lemma p (!abbrevs) name head steps :: go after end
                         else fail p ("unknown declaration " ^ kw))
          in
            case pieces (stripComments (readFile p)) of
                first :: rest => (case firstWord first of
                                      ("theory", _) => go (first :: rest)
                                    | _ => fail p "a .mktd1 file begins with 'theory MKTD1;'")
              | [] => fail p "an empty file"
          end
      (* abbrevFm NAME (x y) := BODY *)
      and abbrev p rest =
        let
          val (name, more) = firstWord rest
          val (params, body) =
            if String.isPrefix "(" more then
              case CharVector.findi (fn (_, c) => c = #")") more of
                  SOME (i, _) => (String.tokens Char.isSpace (String.substring (more, 1, i - 1)), trim (String.extract (more, i + 1, NONE)))
                | NONE => fail p (name ^ ": unclosed parameters")
            else ([], more)
          val body = if String.isPrefix ":=" body then trim (String.extract (body, 2, NONE)) else fail p (name ^ ": expected :=")
        in abbrevs := { name = name, params = params, body = body } :: !abbrevs end
    in file path end
end;
