(**
  set_theory_prover/program/mktd3/nbg/nbg_surface_compiler.ML
  The Obelisk NBG Surface-Language Lexer, Parser & Verification Compiler.
  Architected & Implemented by Gemini 4 Argon (Ticket TKT-622).

  ARCHITECTURAL PRINCIPLE:
  In this programming language:
    1. Types of programming language objects are literally formulas of NBG (`NBGCompiler.Type`).
    2. Source code terms (`val` / `theorem` definitions) are literally formal proof objects
       (`NBGCompiler.Expr`) of NBG theorems.
    3. Each verified declaration `theorem name : Formula = ProofTerm;` is added to the
       typing environment so subsequent programs can compose previously proven theorems
       as typed library functions/lemmas!
    4. Supports switching between Stage I (`theory NBG_Predicative;`) and Stage II
       (`theory MK_Impredicative;`).
    5. `formula` and `class` declarations, theorem binders, `h[a, b]`, `let val`, `elim_in`,
       `intro_in` and `use` are abbreviations: they are expanded into (1) and (2) before any
       check, so they add no rule of proof (nbg_surface_compiler.ML.dev.md).
**)

structure NBGSurfaceCompiler =
struct

  open NBGCompiler

  datatype Token =
      TokVal
    | TokTheorem
    | TokFormula
    | TokTheory
    | TokForall
    | TokExists
    | TokFn
    | TokLam
    | TokTApp
    | TokPack
    | TokUnpack
    | TokAs
    | TokInKw
    | TokPair
    | TokFst
    | TokSnd
    | TokInl
    | TokInr
    | TokCase
    | TokOf
    | TokAbort
    | TokDNE
    | TokLEM
    | TokUnit
    | TokRefl
    | TokSym
    | TokTrans
    | TokRewrite
    | TokUnfold
    | TokFold
    | TokCompr
    | TokExt
    | TokHeredity
    | TokDunaevProj
    | TokSetPred
    | TokProperPred
    | TokPr1
    | TokPr2
    | TokPower
    | TokPow
    | TokUnion
    | TokSucc
    | TokTop
    | TokBot
    | TokInRel
    | TokSubRel
    | TokArrow
    | TokFatArrow
    | TokIff
    | TokAnd
    | TokOr
    | TokNeg
    | TokEq
    | TokColon
    | TokSemi
    | TokComma
    | TokDot
    | TokBar
    | TokLParen
    | TokRParen
    | TokLBrace
    | TokRBrace
    | TokLBrack
    | TokRBrack
    | TokLQuote
    | TokRQuote
    | TokLAnti
    | TokRAnti
    | TokHolds
    | TokLet
    | TokEnd
    | TokString of string
    | TokIdent of string
    | TokEOF

  exception LexError of string
  exception ParseError of string

  fun isAlphaNumOrUnder c =
    Char.isAlphaNum c orelse c = #"_" orelse c = #"'" orelse c = #"*"

  fun classifyWord (w: string) : Token =
    case w of
      "val" => TokVal
    | "Val" => TokVal
    | "theorem" => TokTheorem
    | "Theorem" => TokTheorem
    | "formula" => TokFormula
    | "Formula" => TokFormula
    | "type" => TokFormula
    | "Type" => TokFormula
    | "theory" => TokTheory
    | "Theory" => TokTheory
    | "forall" => TokForall
    | "exists" => TokExists
    | "fn" => TokFn
    | "Lam" => TokLam
    | "lam" => TokLam
    | "tapp" => TokTApp
    | "pack" => TokPack
    | "unpack" => TokUnpack
    | "as" => TokAs
    | "in_let" => TokInKw
    | "pair" => TokPair
    | "fst" => TokFst
    | "snd" => TokSnd
    | "inl" => TokInl
    | "inr" => TokInr
    | "case" => TokCase
    | "of" => TokOf
    | "abort" => TokAbort
    | "dne" => TokDNE
    | "lem" => TokLEM
    | "unit" => TokUnit
    | "refl" => TokRefl
    | "sym" => TokSym
    | "trans" => TokTrans
    | "rewrite" => TokRewrite
    | "unfold" => TokUnfold
    | "fold" => TokFold
    | "compr" => TokCompr
    | "ext" => TokExt
    | "heredity" => TokHeredity
    | "dunaev_proj" => TokDunaevProj
    | "Set" => TokSetPred
    | "ProperClass" => TokProperPred
    | "pr1" => TokPr1
    | "pr2" => TokPr2
    | "dunaev_fst" => TokPr1
    | "dunaev_snd" => TokPr2
    | "P" => TokPower
    | "Pow" => TokPow
    | "let" => TokLet
    | "end" => TokEnd
    | "U" => TokUnion
    | "Succ" => TokSucc
    | "Top" => TokTop
    | "Unit" => TokTop
    | "Bot" => TokBot
    | "Void" => TokBot
    | "Pi" => TokForall
    | "Sigma" => TokExists
    | "Holds" => TokHolds
    | "implies" => TokArrow
    | "in" => TokInRel
    | "c=" => TokSubRel
    | _ => TokIdent w

  fun classifyLatexEscape (w: string) : Token =
    case w of
      "in" => TokInRel
    | "subseteq" => TokSubRel
    | "cup" => TokIdent "u"
    | "cap" => TokIdent "n"
    | "Bot" => TokBot
    | "bot" => TokBot
    | "Top" => TokTop
    | "top" => TokTop
    | "forall" => TokForall
    | "exists" => TokExists
    | "iff" => TokIff
    | "leftrightarrow" => TokIff
    | "longleftrightarrow" => TokIff
    | "to" => TokArrow
    | "rightarrow" => TokArrow
    | "longrightarrow" => TokArrow
    | "Pi" => TokForall
    | "Sigma" => TokExists
    | "times" => TokAnd
    | "neg" => TokNeg
    | "lnot" => TokNeg
    | "land" => TokAnd
    | "lor" => TokOr
    | "emptyset" => TokIdent "0"
    | "omega" => TokIdent "omega"
    | "Pow" => TokPow
    | _ => raise LexError ("Unknown LaTeX escape command: \\" ^ w)

  (* Each token with the number of its line. *)
  fun tokenizeLines (src: string) : (Token * int) list =
    let
      val chars = String.explode src
      val line = ref 1
      fun newline () = line := !line + 1
      fun lexError m = raise LexError (m ^ " (line " ^ Int.toString (!line) ^ ")")
      fun skipLineComment [] = []
        | skipLineComment (#"\n" :: cs) = (newline (); cs)
        | skipLineComment (_ :: cs) = skipLineComment cs

      fun skipBlockComment [] = lexError "Unterminated block comment (* ... *)"
        | skipBlockComment (#"*" :: #")" :: cs) = cs
        | skipBlockComment (c :: cs) =
            (if c = #"\n" then newline () else (); skipBlockComment cs)

      fun readString acc (#"\"" :: cs) = (String.implode (List.rev acc), cs)
        | readString acc (c :: cs) =
            if c = #"\n" then lexError "Unterminated string" else readString (c :: acc) cs
        | readString _ [] = lexError "Unterminated string"

      fun readIdent acc [] = (String.implode (List.rev acc), [])
        | readIdent acc (#"-" :: c :: cs) =
            if Char.isAlpha c then readIdent (c :: #"-" :: acc) cs
            else (String.implode (List.rev acc), #"-" :: c :: cs)
        | readIdent acc (c :: cs) =
            if isAlphaNumOrUnder c then readIdent (c :: acc) cs
            else (String.implode (List.rev acc), c :: cs)

      fun loop [] acc = List.rev ((TokEOF, !line) :: acc)
        | loop (c :: cs) acc =
            if Char.isSpace c then (if c = #"\n" then newline () else (); loop cs acc)
            else if c = #"#" then loop (skipLineComment cs) acc
            else if c = #"(" andalso (case cs of #"*" :: _ => true | _ => false) then
              loop (skipBlockComment (List.tl cs)) acc
            else
              case (c, cs) of
                (#"-", #"-" :: #">" :: rest) => loop rest ((TokArrow, !line) :: acc)
              | (#"-", #">" :: rest) => loop rest ((TokArrow, !line) :: acc)
              | (#"=", #">" :: rest) => loop rest ((TokFatArrow, !line) :: acc)
              | (#"<", #"-" :: #"-" :: #">" :: rest) => loop rest ((TokIff, !line) :: acc)
              | (#"<", #"-" :: #">" :: rest) => loop rest ((TokIff, !line) :: acc)
              | (#"<", #"<" :: rest) => loop rest ((TokLQuote, !line) :: acc)
              | (#">", #">" :: rest) => loop rest ((TokRQuote, !line) :: acc)
              | (#"<", #"|" :: rest) => loop rest ((TokLQuote, !line) :: acc)
              | (#"|", #">" :: rest) => loop rest ((TokRQuote, !line) :: acc)
              | (#"[", #"[" :: rest) => loop rest ((TokLAnti, !line) :: acc)
              | (#"]", #"]" :: rest) => loop rest ((TokRAnti, !line) :: acc)
              | (#"[", #"|" :: rest) => loop rest ((TokLAnti, !line) :: acc)
              | (#"|", #"]" :: rest) => loop rest ((TokRAnti, !line) :: acc)
              | (#"/", #"\\" :: rest) => loop rest ((TokAnd, !line) :: acc)
              | (#"\\", #"/" :: rest) => loop rest ((TokOr, !line) :: acc)
              | (#"\\", d :: rest) =>
                  if Char.isAlpha d then
                    let
                      val (w, rest2) = readIdent [d] rest
                    in
                      loop rest2 ((classifyLatexEscape w, !line) :: acc)
                    end
                  else lexError ("Unexpected character after '\\': " ^ String.str d)
              | (#"c", #"=" :: rest) => loop rest ((TokSubRel, !line) :: acc)
              | (#"~", rest) => loop rest ((TokNeg, !line) :: acc)
              | (#"=", rest) => loop rest ((TokEq, !line) :: acc)
              | (#":", rest) => loop rest ((TokColon, !line) :: acc)
              | (#";", rest) => loop rest ((TokSemi, !line) :: acc)
              | (#",", rest) => loop rest ((TokComma, !line) :: acc)
              | (#".", rest) => loop rest ((TokDot, !line) :: acc)
              | (#"|", rest) => loop rest ((TokBar, !line) :: acc)
              | (#"(", rest) => loop rest ((TokLParen, !line) :: acc)
              | (#")", rest) => loop rest ((TokRParen, !line) :: acc)
              | (#"{", rest) => loop rest ((TokLBrace, !line) :: acc)
              | (#"}", rest) => loop rest ((TokRBrace, !line) :: acc)
              | (#"[", rest) => loop rest ((TokLBrack, !line) :: acc)
              | (#"]", rest) => loop rest ((TokRBrack, !line) :: acc)
              | (#"\"", rest) =>
                  let val (text, rest2) = readString [] rest
                  in loop rest2 ((TokString text, !line) :: acc) end
              | _ =>
                  if isAlphaNumOrUnder c then
                    let
                      val (w, rest) = readIdent [c] cs
                    in
                      loop rest ((classifyWord w, !line) :: acc)
                    end
                  else lexError ("Unexpected character: " ^ String.str c)
    in
      loop chars []
    end

  fun tokenize (src: string) : Token list = List.map #1 (tokenizeLines src)

  fun tokenToString tok =
    case tok of
      TokVal => "val"
    | TokTheorem => "theorem"
    | TokFormula => "formula"
    | TokTheory => "theory"
    | TokForall => "forall"
    | TokExists => "exists"
    | TokFn => "fn"
    | TokLam => "Lam"
    | TokTApp => "tapp"
    | TokPack => "pack"
    | TokUnpack => "unpack"
    | TokAs => "as"
    | TokInKw => "in_let"
    | TokPair => "pair"
    | TokFst => "fst"
    | TokSnd => "snd"
    | TokInl => "inl"
    | TokInr => "inr"
    | TokCase => "case"
    | TokOf => "of"
    | TokAbort => "abort"
    | TokDNE => "dne"
    | TokLEM => "lem"
    | TokUnit => "unit"
    | TokRefl => "refl"
    | TokSym => "sym"
    | TokTrans => "trans"
    | TokRewrite => "rewrite"
    | TokUnfold => "unfold"
    | TokFold => "fold"
    | TokCompr => "compr"
    | TokExt => "ext"
    | TokHeredity => "heredity"
    | TokDunaevProj => "dunaev_proj"
    | TokSetPred => "Set"
    | TokProperPred => "ProperClass"
    | TokPr1 => "pr1"
    | TokPr2 => "pr2"
    | TokPower => "P"
    | TokPow => "Pow"
    | TokLet => "let"
    | TokEnd => "end"
    | TokString s => "\"" ^ s ^ "\""
    | TokUnion => "U"
    | TokSucc => "Succ"
    | TokTop => "Top"
    | TokBot => "Bot"
    | TokInRel => "in"
    | TokSubRel => "c="
    | TokArrow => "->"
    | TokFatArrow => "=>"
    | TokIff => "<->"
    | TokAnd => "/\\"
    | TokOr => "\\/"
    | TokNeg => "~"
    | TokEq => "="
    | TokColon => ":"
    | TokSemi => ";"
    | TokComma => ","
    | TokDot => "."
    | TokBar => "|"
    | TokLParen => "("
    | TokRParen => ")"
    | TokLBrace => "{"
    | TokRBrace => "}"
    | TokLBrack => "["
    | TokRBrack => "]"
    | TokLQuote => "<<"
    | TokRQuote => ">>"
    | TokLAnti => "[["
    | TokRAnti => "]]"
    | TokHolds => "Holds"
    | TokIdent s => "Ident(" ^ s ^ ")"
    | TokEOF => "EOF"

  (* [WHY] The parser works on plain token lists, so an error does not know its place. A
     declaration is parsed on its own, and the fewest tokens left at any point of that parse
     mark the furthest token reached; parseDeclaration turns it into a line number. *)
  val fewestLeft = ref 0
  fun visit (toks: Token list) : unit =
    let val n = List.length toks
    in if n < !fewestLeft then fewestLeft := n else () end

  fun expect (expected: Token) (toks: Token list) : Token list =
    (visit toks;
    case toks of
      t :: rest =>
        if t = expected then rest
        else raise ParseError ("Expected '" ^ tokenToString expected ^ "', got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError ("Unexpected end of input, expected '" ^ tokenToString expected ^ "'"))

  fun expectIdent (toks: Token list) : string * Token list =
    case toks of
      TokIdent s :: rest => (s, rest)
    | TokSetPred :: rest => ("Set", rest)
    | TokUnion :: rest => ("U", rest)
    | t :: _ => raise ParseError ("Expected identifier, got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected end of input, expected identifier"

  (* "]" also where the lexer joined "]]" (as in [A, [B, C]]). *)
  fun expectRBrack (TokRAnti :: rest) : Token list = TokRBrack :: rest
    | expectRBrack toks = expect TokRBrack toks

  (* One or more names, as in (A B : Class). *)
  fun expectIdents (toks: Token list) : string list * Token list =
    let
      fun more acc (TokColon :: rest) = (List.rev acc, TokColon :: rest)
        | more acc ts = let val (x, rest) = expectIdent ts in more (x :: acc) rest end
      val (x, rest) = expectIdent toks
    in more [x] rest end

  fun parseSort (toks: Token list) : Sort * Token list =
    case toks of
      TokSetPred :: rest => (SetSort, rest)
    | TokIdent "Class" :: rest => (ClassSort, rest)
    | t :: _ => raise ParseError ("Expected sort 'Set' or 'Class', got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected EOF parsing sort"

  (* ========================================================================= *)
  (* Recursive-Descent Parser for NBG Terms, Formulas (Types), and Proofs      *)
  (* ========================================================================= *)

  (* [WHY] The parser does not know which names are defined, nor the kinds of their parameters,
     so it leaves marks that expandTerm and expandType replace:
       TEq (t, Const aliasTag)   a name t, or a use t = Fn (name, args), in the place of a formula
       Fn (argTag, [.., k])      an argument that is a formula: k = CKappa (noVar, phi) for phi,
                                 k = CKappa (u, phi) for u. phi; a class before k is the other
                                 reading of the same text, (A /\ B).
     noVar contains a space, so no source text can name it. *)
  val aliasTag = "__FORMULA_ALIAS__"
  val argTag = "__FORMULA_ARG__"
  val noVar = "no variable"
  fun aliasFormula (t: Term) : Type = TEq (t, Const aliasTag)
  (* elim_in (h) and intro_in (phi, hSet, hPhi) are EApp of these names until expandMembership. *)
  val elimInName = "elim in"
  val introInName = "intro in"

  fun encodeQuotedTerm (t: Term) : Term =
    case t of
      Fn ("__ANTIQUOTE_TERM__", [inner]) => inner
    | FVar x => CDOPair (Const "Q_FVar", Const x)
    | Const c => CDOPair (Const "Q_Const", Const c)
    | BVar i => CDOPair (Const "Q_BVar", Const (Int.toString i))
    | CEmpty => CDOPair (Const "Q_Empty", CEmpty)
    | CUniv => CDOPair (Const "Q_Univ", CEmpty)
    | COmega => CDOPair (Const "Q_Omega", CEmpty)
    | COn => CDOPair (Const "Q_On", CEmpty)
    | CSingleton a => CDOPair (Const "Q_Singleton", encodeQuotedTerm a)
    | CUPair (a, b) => CDOPair (Const "Q_UPair", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | COPair (a, b) => CDOPair (Const "Q_OPair", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | CDOPair (a, b) => CDOPair (Const "Q_DOPair", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | CPr1 p => CDOPair (Const "Q_Pr1", encodeQuotedTerm p)
    | CPr2 p => CDOPair (Const "Q_Pr2", encodeQuotedTerm p)
    | CBinUnion (a, b) => CDOPair (Const "Q_BinUnion", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | CBinInter (a, b) => CDOPair (Const "Q_BinInter", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | CDiff (a, b) => CDOPair (Const "Q_Diff", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | CUnion a => CDOPair (Const "Q_Union", encodeQuotedTerm a)
    | CInter a => CDOPair (Const "Q_Inter", encodeQuotedTerm a)
    | CPower a => CDOPair (Const "Q_Power", encodeQuotedTerm a)
    | CSucc a => CDOPair (Const "Q_Succ", encodeQuotedTerm a)
    | CKappa (x, phi) => CDOPair (Const "Q_Kappa", CDOPair (Const x, encodeQuotedFormula phi))
    | CEps (x, phi) => CDOPair (Const "Q_Eps", CDOPair (Const x, encodeQuotedFormula phi))
    | CIota (x, phi) => CDOPair (Const "Q_Iota", CDOPair (Const x, encodeQuotedFormula phi))
    | Fn (f, args) =>
        CDOPair (Const ("Q_Fn:" ^ f), List.foldr CDOPair CEmpty (List.map encodeQuotedTerm args))

  and encodeQuotedFormula (ty: Type) : Term =
    case ty of
      TProp => CDOPair (Const "Q_Prop", CEmpty)
    | TTop => CDOPair (Const "Q_Top", CEmpty)
    | TBottom => CDOPair (Const "Q_Bot", CEmpty)
    | TIn (a, b) => CDOPair (Const "Q_In", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | TEq (Fn ("__ANTIQUOTE_FORMULA__", [inner]), Const "__ANTIQUOTE_FORMULA__") => inner
    | TEq (t, Const "__FORMULA_ALIAS__") =>
        raise ParseError ("The name '" ^ termToString t ^ "' stands for a formula inside a quotation; write the formula out")
    | TEq (a, b) => CDOPair (Const "Q_Eq", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | TSub (a, b) => CDOPair (Const "Q_Sub", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | TSet a => CDOPair (Const "Q_Set", encodeQuotedTerm a)
    | TProper a => CDOPair (Const "Q_Proper", encodeQuotedTerm a)
    | TTrans a => CDOPair (Const "Q_Trans", encodeQuotedTerm a)
    | TOrd a => CDOPair (Const "Q_Ord", encodeQuotedTerm a)
    | TLimitOrd a => CDOPair (Const "Q_LimitOrd", encodeQuotedTerm a)
    | TNonemptyLimitOrd a => CDOPair (Const "Q_NonemptyLimitOrd", encodeQuotedTerm a)
    | TClassPreuniverse a => CDOPair (Const "Q_ClassPreuniverse", encodeQuotedTerm a)
    | TFamily (r,f,g,d) =>
        let val args = case d of NONE => CDOPair (encodeQuotedTerm f,encodeQuotedTerm g)
                           | SOME a => CDOPair (encodeQuotedTerm f,CDOPair (encodeQuotedTerm g,encodeQuotedTerm a))
        in CDOPair (Const ("Q_" ^ familyName (r,d)),args) end
    | TInd a => CDOPair (Const "Q_Ind", encodeQuotedTerm a)
    | THereditary a => CDOPair (Const "Q_Hereditary", encodeQuotedTerm a)
    | TPowerful a => CDOPair (Const "Q_Powerful", encodeQuotedTerm a)
    | TPairful a => CDOPair (Const "Q_Pairful", encodeQuotedTerm a)
    | TTight a => CDOPair (Const "Q_Tight", encodeQuotedTerm a)
    | TCardLess (a, b) => CDOPair (Const "Q_CardLess", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | TCardLessEq (a, b) => CDOPair (Const "Q_CardLessEq", CDOPair (encodeQuotedTerm a, encodeQuotedTerm b))
    | TClassUniverse a => CDOPair (Const "Q_ClassUniverse", encodeQuotedTerm a)
    | TUniverse a => CDOPair (Const "Q_Universe", encodeQuotedTerm a)
    | TFunc (f, a, b) => CDOPair (Const "Q_Func", CDOPair (encodeQuotedTerm f, CDOPair (encodeQuotedTerm a, encodeQuotedTerm b)))
    | TInjective (f, a, b) => CDOPair (Const "Q_Injective", CDOPair (encodeQuotedTerm f, CDOPair (encodeQuotedTerm a, encodeQuotedTerm b)))
    | TArrow (a, b) => CDOPair (Const "Q_Impl", CDOPair (encodeQuotedFormula a, encodeQuotedFormula b))
    | TProd (a, b) => CDOPair (Const "Q_And", CDOPair (encodeQuotedFormula a, encodeQuotedFormula b))
    | TOr (a, b) => CDOPair (Const "Q_Or", CDOPair (encodeQuotedFormula a, encodeQuotedFormula b))
    | TNeg a => CDOPair (Const "Q_Neg", encodeQuotedFormula a)
    | TIff (a, b) => CDOPair (Const "Q_Iff", CDOPair (encodeQuotedFormula a, encodeQuotedFormula b))
    | TPi (x, s, body) =>
        CDOPair (Const "Q_Forall", CDOPair (Const (x ^ ":" ^ sortToString s), encodeQuotedFormula body))
    | TSigma (x, s, body) =>
        CDOPair (Const "Q_Exists", CDOPair (Const (x ^ ":" ^ sortToString s), encodeQuotedFormula body))

  fun parseTerm (toks: Token list) : Term * Token list = (visit toks; parseTermAt toks)

  and parseTermAt (toks: Token list) : Term * Token list =
    case toks of
      TokIdent "0" :: rest => (CEmpty, rest)
    | TokIdent "Empty" :: rest => (CEmpty, rest)
    | TokIdent "V" :: rest => (CUniv, rest)
    | TokIdent "set1" :: rest => (Const "set1", rest)
    | TokIdent "set2" :: rest => (Const "set2", rest)
    | TokIdent "omega" :: rest => (COmega, rest)
    | TokIdent "On" :: rest => (COn, rest)
    | TokLQuote :: rest =>
        (* Stage III Quotation << Formula >> or << Term >> *)
        ((let
            val (phi, rest1) = parseFormula rest
            val _ =
              case phi of
                TEq (_, Const "__FORMULA_ALIAS__") => raise ParseError "Bare term in quote"
              | _ => ()
            val rest2 = expect TokRQuote rest1
          in
            (encodeQuotedFormula phi, rest2)
          end)
         handle ParseError _ =>
           let
             val (tm, rest1) = parseTerm rest
             val rest2 = expect TokRQuote rest1
           in
             (encodeQuotedTerm tm, rest2)
           end)
    | TokLAnti :: rest =>
        (* Stage III Antiquotation [[ Term ]] *)
        let
          val (tm, rest1) = parseTerm rest
          val rest2 = expect TokRAnti rest1
        in
          (Fn ("__ANTIQUOTE_TERM__", [tm]), rest2)
        end
    | TokPr1 :: TokLParen :: rest =>
        let
          val (p, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (CPr1 p, rest2)
        end
    | TokPr2 :: TokLParen :: rest =>
        let
          val (p, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (CPr2 p, rest2)
        end
    | TokPower :: TokLParen :: rest =>
        let
          val (a, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (CPower a, rest2)
        end
    | TokPow :: TokLParen :: rest => parseTermAt (TokPower :: TokLParen :: rest)
    | TokUnion :: TokLParen :: rest =>
        let
          val (a, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (CUnion a, rest2)
        end
    | TokUnion :: rest => (FVar "U", rest)
    | TokSucc :: TokLParen :: rest =>
        let
          val (a, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (CSucc a, rest2)
        end
    | TokLBrack :: rest =>
        (* Dunaev tagged pair: [A, B] or [A, B]_D *)
        let
          val (a, rest1) = parseTerm rest
          val rest2 = expect TokComma rest1
          val (b, rest3) = parseTerm rest2
          val rest4 = expectRBrack rest3
          val rest5 =
            case rest4 of
              TokIdent "_D" :: r => r
            | r => r
        in
          (CDOPair (a, b), rest5)
        end
    | TokLBrace :: TokIdent x :: TokBar :: rest =>
        (* Comprehension term: { x | Formula } *)
        let
          val (phi, rest1) = parseFormula rest
          val rest2 = expect TokRBrace rest1
        in
          (CKappa (x, phi), rest2)
        end
    | TokLBrace :: rest =>
        (* Singleton {a} or Unordered Pair {a, b} *)
        let
          val (a, rest1) = parseTerm rest
        in
          case rest1 of
            TokRBrace :: rest2 => (CSingleton a, rest2)
          | TokComma :: rest2 =>
              let
                val (b, rest3) = parseTerm rest2
                val rest4 = expect TokRBrace rest3
              in
                (CUPair (a, b), rest4)
              end
          | t :: _ => raise ParseError ("Expected '}' or ',' in brace term, got " ^ tokenToString t)
          | [] => raise ParseError "Unexpected EOF in brace term"
        end
    | TokLParen :: rest =>
        let
          val (a, rest1) = parseTerm rest
        in
          case rest1 of
            TokIdent "u" :: rest2 =>
              let
                val (b, rest3) = parseTerm rest2
                val rest4 = expect TokRParen rest3
              in
                (CBinUnion (a, b), rest4)
              end
          | TokIdent "n" :: rest2 =>
              let
                val (b, rest3) = parseTerm rest2
                val rest4 = expect TokRParen rest3
              in
                (CBinInter (a, b), rest4)
              end
          | TokIdent "*" :: rest2 =>
              let
                val (b, rest3) = parseTerm rest2
                val rest4 = expect TokRParen rest3
                val fvs = unionVars (freeVarsTerm a) (freeVarsTerm b)
                val p = freshVar "p" fvs
                val u = freshVar "u" (p :: fvs)
                val v = freshVar "v" (u :: p :: fvs)
              in
                (CKappa (p, TSigma (u, ClassSort, TSigma (v, ClassSort,
                  TProd (TProd (TIn (FVar u, a), TIn (FVar v, b)), TEq (FVar p, CDOPair (FVar u, FVar v)))))), rest4)
              end
          | TokAnd :: rest2 =>
              let
                val (b, rest3) = parseTerm rest2
                val rest4 = expect TokRParen rest3
                val fvs = unionVars (freeVarsTerm a) (freeVarsTerm b)
                val p = freshVar "p" fvs
                val u = freshVar "u" (p :: fvs)
                val v = freshVar "v" (u :: p :: fvs)
              in
                (CKappa (p, TSigma (u, ClassSort, TSigma (v, ClassSort,
                  TProd (TProd (TIn (FVar u, a), TIn (FVar v, b)), TEq (FVar p, CDOPair (FVar u, FVar v)))))), rest4)
              end
          | TokColon :: TokIdent "Class" :: TokRParen :: rest2 => (a, rest2)
          | TokColon :: TokSetPred :: TokRParen :: rest2 => (a, rest2)
          | TokRParen :: rest2 => (a, rest2)
          | t :: _ => raise ParseError ("Unexpected token in parenthesized term: " ^ tokenToString t)
          | [] => raise ParseError "Unexpected EOF in parenthesized term"
        end
    | TokIdent "pr" :: TokLParen :: rest =>
        let
          val (tag, afterTag) = parseTerm rest
          val args = expect TokLParen (expect TokRParen afterTag)
          val (graph, afterGraph) = parseTerm args
        in (Fn ("pr", [tag, graph]), expect TokRParen afterGraph) end
    | TokIdent f :: TokLParen :: rest =>
        let
          fun parseArgs acc r =
            let
              val (arg, r1) = parseArgument r
            in
              case r1 of
                TokComma :: r2 => parseArgs (arg :: acc) r2
              | TokRParen :: r2 => (List.rev (arg :: acc), r2)
              | t :: _ => raise ParseError ("Expected ',' or ')' in function term " ^ f ^ "(...), got " ^ tokenToString t)
              | [] => raise ParseError ("Unexpected EOF in function term " ^ f ^ "(...)")
            end
          val (args, restAfter) = parseArgs [] rest
        in
          (Fn (f, args), restAfter)
        end
    | TokIdent x :: rest => (FVar x, rest)
    | t :: _ => raise ParseError ("Expected NBG class/set term, got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected EOF parsing term"

  (* An argument of name(...): a class, a formula, or a formula with a variable, u. phi. *)
  and parseArgument (toks: Token list) : Term * Token list =
    let
      fun ends (TokComma :: _) = true
        | ends (TokRParen :: _) = true
        | ends _ = false
      fun asFormula () =
        let val (phi, rest) = parseFormula toks
        in (CKappa (noVar, phi), rest) end
      val asTerm = SOME (parseTerm toks) handle ParseError _ => NONE
    in
      case (toks, asTerm) of
        (TokIdent u :: TokDot :: rest, _) =>
          let val (phi, rest1) = parseFormula rest
          in (Fn (argTag, [CKappa (u, phi)]), rest1) end
      | (TokLParen :: _, SOME (t as CKappa _, rest)) =>
          if not (ends rest) then
            let val (k, rest1) = asFormula () in (Fn (argTag, [k]), rest1) end
          else
            ((let val (k, rest1) = asFormula ()
              in if ends rest1 then (Fn (argTag, [t, k]), rest1) else (t, rest) end)
             handle ParseError _ => (t, rest))
      | (_, SOME (t, rest)) =>
          if ends rest then (t, rest)
          else let val (k, rest1) = asFormula () in (Fn (argTag, [k]), rest1) end
      | (_, NONE) =>
          let val (k, rest1) = asFormula () in (Fn (argTag, [k]), rest1) end
    end

  and parseFormula (toks: Token list) : Type * Token list =
    parseIffFormula toks

  and parseIffFormula (toks: Token list) : Type * Token list =
    let
      val (lhs, rest1) = parseArrowFormula toks
    in
      case rest1 of
        TokIff :: rest2 =>
          let val (rhs, rest3) = parseIffFormula rest2
          in (TIff (lhs, rhs), rest3) end
      | _ => (lhs, rest1)
    end

  and parseArrowFormula (toks: Token list) : Type * Token list =
    let
      val (lhs, rest1) = parseOrFormula toks
    in
      case rest1 of
        TokArrow :: rest2 =>
          let val (rhs, rest3) = parseArrowFormula rest2
          in (TArrow (lhs, rhs), rest3) end
      | _ => (lhs, rest1)
    end

  and parseOrFormula (toks: Token list) : Type * Token list =
    let
      val (lhs, rest1) = parseAndFormula toks
    in
      case rest1 of
        TokOr :: rest2 =>
          let val (rhs, rest3) = parseOrFormula rest2
          in (TOr (lhs, rhs), rest3) end
      | _ => (lhs, rest1)
    end

  and parseAndFormula (toks: Token list) : Type * Token list =
    let
      val (lhs, rest1) = parseAtomFormula toks
    in
      case rest1 of
        TokAnd :: rest2 =>
          let val (rhs, rest3) = parseAndFormula rest2
          in (TProd (lhs, rhs), rest3) end
      | _ => (lhs, rest1)
    end

  and parseFamily r over toks =
    let val (f, tail) = parseTerm toks
        val (g, tail) = parseTerm (expect TokComma tail)
        val (domain, tail) = if over then
            let val (a, rest) = parseTerm (expect TokComma tail) in (SOME a, rest) end
          else (NONE,tail)
    in (TFamily (r,f,g,domain), expect TokRParen tail) end

  (* After forall / exists: (x y : Sort) (z : Sort) ... or x y : Sort, then "." and the body. *)
  and parseQuantifier make toks =
    let
      fun groups acc (TokLParen :: rest) =
            let val (xs, rest1) = expectIdents rest
                val (s, rest2) = parseSort (expect TokColon rest1)
            in groups (acc @ List.map (fn x => (x, s)) xs) (expect TokRParen rest2) end
        | groups acc rest = (acc, rest)
      val (vars, rest) =
        case toks of
          TokLParen :: _ => groups [] toks
        | _ =>
            let val (xs, rest1) = expectIdents toks
                val (s, rest2) = parseSort (expect TokColon rest1)
            in (List.map (fn x => (x, s)) xs, rest2) end
      val (body, rest1) = parseFormula (expect TokDot rest)
    in (List.foldr (fn ((x, s), b) => make (x, s, b)) body vars, rest1) end

  and parseAtomFormula (toks: Token list) : Type * Token list = (visit toks; parseAtomFormulaAt toks)

  and parseAtomFormulaAt (toks: Token list) : Type * Token list =
    case toks of
      TokTop :: rest => (TTop, rest)
    | TokBot :: rest => (TBottom, rest)
    | TokNeg :: rest =>
        let val (sub, rest1) = parseAtomFormula rest
        in (TArrow (sub, TBottom), rest1) end
    | TokSetPred :: TokLParen :: rest =>
        let
          val (t, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (TSet t, rest2)
        end
    | TokProperPred :: TokLParen :: rest =>
        let
          val (t, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (TProper t, rest2)
        end
    | TokIdent "FamEq" :: TokLParen :: rest => parseFamily FamilyEqual false rest
    | TokIdent "FamIn" :: TokLParen :: rest => parseFamily FamilyMember false rest
    | TokIdent "FamEqOver" :: TokLParen :: rest => parseFamily FamilyEqual true rest
    | TokIdent "FamInOver" :: TokLParen :: rest => parseFamily FamilyMember true rest
    | TokIdent "LimitOrd" :: TokLParen :: rest =>
        let val (a, tail) = parseTerm rest
        in (TLimitOrd a, expect TokRParen tail) end
    | TokIdent "NonemptyLimitOrd" :: TokLParen :: rest =>
        let val (a, tail) = parseTerm rest
        in (TNonemptyLimitOrd a, expect TokRParen tail) end
    | TokIdent "ClassPreuniverse" :: TokLParen :: rest =>
        let val (a, tail) = parseTerm rest
        in (TClassPreuniverse a, expect TokRParen tail) end
    | TokIdent "ClassUniverse" :: TokLParen :: rest =>
        let val (u, tail) = parseTerm rest
        in (TClassUniverse u, expect TokRParen tail) end
    | TokIdent "Universe" :: TokLParen :: rest =>
        let val (u, tail) = parseTerm rest
        in (TUniverse u, expect TokRParen tail) end
    | TokIdent "ProofsOf" :: TokLParen :: rest =>
        let
          val (innerRest, hasEnc) =
            case rest of
              TokIdent "Enc" :: TokLParen :: r => (r, true)
            | _ => (rest, false)
          val (innerRest2, hasQuote) =
            case innerRest of
              TokLQuote :: r => (r, true)
            | _ => (innerRest, false)
          val (phi, rest1) = parseFormula innerRest2
          val rest2 = if hasQuote then expect TokRQuote rest1 else rest1
          val rest3 = if hasEnc then expect TokRParen rest2 else rest2
          val rest4 = expect TokRParen rest3
        in
          (phi, rest4)
        end
    | TokIdent "Proved" :: TokLParen :: rest =>
        let
          val (innerRest, hasQuote) =
            case rest of
              TokLQuote :: r => (r, true)
            | _ => (rest, false)
          val (phi, rest1) = parseFormula innerRest
          val rest2 = if hasQuote then expect TokRQuote rest1 else rest1
          val rest3 = expect TokRParen rest2
        in
          (phi, rest3)
        end
    | TokLQuote :: rest =>
        ((let
            val (phi, rest1) = parseFormula rest
            val rest1' =
              case rest1 of
                TokColon :: TokIdent "Bool" :: r => r
              | TokColon :: TokIdent "Fm" :: r => r
              | TokColon :: TokIdent "Prop" :: r => r
              | _ => rest1
            val rest2 = expect TokRQuote rest1'
          in
            case rest2 of
              TokInRel :: rest3 =>
                let
                  val t1 = encodeQuotedFormula phi
                  val (t2, rest4) = parseTerm rest3
                in
                  (TIn (t1, t2), rest4)
                end
            | TokSubRel :: rest3 =>
                let
                  val t1 = encodeQuotedFormula phi
                  val (t2, rest4) = parseTerm rest3
                in
                  (TSub (t1, t2), rest4)
                end
            | TokEq :: rest3 =>
                ((let
                    val t1 = encodeQuotedFormula phi
                    val (t2, rest4) = parseTerm rest3
                    val isTermEq =
                      case (rest3, rest4) of
                        (TokLQuote :: _, _) => true
                      | (_, TokSemi :: _) => false
                      | _ => true
                  in
                    if isTermEq then (TEq (t1, t2), rest4)
                    else (phi, rest2)
                  end)
                 handle ParseError _ => (phi, rest2))
            | _ => (phi, rest2)
          end)
         handle ParseError _ =>
           let
             val (t1, rest1) = parseTerm toks
           in
             case rest1 of
               TokInRel :: rest2 =>
                 let val (t2, rest3) = parseTerm rest2
                 in (TIn (t1, t2), rest3) end
             | TokEq :: rest2 =>
                 let val (t2, rest3) = parseTerm rest2
                 in (TEq (t1, t2), rest3) end
             | TokSubRel :: rest2 =>
                 let val (t2, rest3) = parseTerm rest2
                 in (TSub (t1, t2), rest3) end
             | _ => raise ParseError "Expected relation ('in', '=', 'c=') after quoted term"
           end)
    | TokHolds :: TokLParen :: rest =>
        let
          val (thTerm, rest1) = parseTerm rest
          val rest2 = expect TokComma rest1
          val (arg2, rest3) = parseTerm rest2
        in
          case rest3 of
            TokComma :: rest4 =>
              let
                val (fmTerm, rest5) = parseTerm rest4
                val rest6 = expect TokRParen rest5
              in
                (TIn (CDOPair (arg2, fmTerm), thTerm), rest6)
              end
          | _ =>
              let
                val rest4 = expect TokRParen rest3
              in
                (TIn (CDOPair (CEmpty, arg2), thTerm), rest4)
              end
        end
    | TokLAnti :: rest =>
        let
          val (tm, rest1) = parseTerm rest
          val rest2 = expect TokRAnti rest1
        in
          (TEq (Fn ("__ANTIQUOTE_FORMULA__", [tm]), Const "__ANTIQUOTE_FORMULA__"), rest2)
        end
    | TokForall :: rest => parseQuantifier TPi rest
    | TokExists :: rest => parseQuantifier TSigma rest
    | TokLParen :: rest =>
        ((let
            val (phi, rest1) = parseFormula rest
          in
            case rest1 of
              TokColon :: TokIdent "Bool" :: TokRParen :: rest2 => (phi, rest2)
            | TokColon :: TokIdent "Fm" :: TokRParen :: rest2 => (phi, rest2)
            | TokColon :: TokIdent "Prop" :: TokRParen :: rest2 => (phi, rest2)
            | _ =>
                let val rest2 = expect TokRParen rest1
                in (phi, rest2) end
          end)
         handle ParseError _ =>
           let
             val (t1, rest1) = parseTerm toks
           in
             case rest1 of
               TokInRel :: rest2 =>
                 let val (t2, rest3) = parseTerm rest2
                 in (TIn (t1, t2), rest3) end
             | TokEq :: rest2 =>
                 let val (t2, rest3) = parseTerm rest2
                 in (TEq (t1, t2), rest3) end
             | TokSubRel :: rest2 =>
                 let val (t2, rest3) = parseTerm rest2
                 in (TSub (t1, t2), rest3) end
             | _ => raise ParseError "Expected relation ('in', '=', 'c=') after parenthesized term"
           end)
    | _ =>
        let
          val (t1, rest1) = parseTerm toks
        in
          case rest1 of
            TokIdent "class-preuniverse" :: rest2 => (TClassPreuniverse t1, rest2)
          | TokIdent "class-universe" :: rest2 => (TClassUniverse t1, rest2)
          | TokIdent "universe" :: rest2 => (TUniverse t1, rest2)
          | TokIdent "set" :: rest2 => (TSet t1, rest2)
          | TokInRel :: rest2 =>
              let val (t2, rest3) = parseTerm rest2
              in (TIn (t1, t2), rest3) end
          | TokEq :: rest2 =>
              let val (t2, rest3) = parseTerm rest2
              in (TEq (t1, t2), rest3) end
          | TokSubRel :: rest2 =>
              let val (t2, rest3) = parseTerm rest2
              in (TSub (t1, t2), rest3) end
          | t :: _ =>
              (case t1 of
                 FVar _ => (aliasFormula t1, rest1)
               | Fn _ => (aliasFormula t1, rest1)
               | _ => raise ParseError ("Expected relation ('in', '=', 'c=') after term, got '" ^ tokenToString t ^ "'"))
          | [] =>
              (case t1 of
                 FVar _ => (aliasFormula t1, rest1)
               | Fn _ => (aliasFormula t1, rest1)
               | _ => raise ParseError "Unexpected EOF after term in formula")
        end

  fun isAtomExprStart (tok: Token) : bool =
    case tok of
      TokIdent _ => true
    | TokLParen => true
    | TokUnit => true
    | TokFst => true
    | TokSnd => true
    | TokPair => true
    | TokTApp => true
    | TokPack => true
    | TokRefl => true
    | TokSym => true
    | TokTrans => true
    | TokRewrite => true
    | TokCompr => true
    | TokExt => true
    | TokHeredity => true
    | TokDunaevProj => true
    | TokInl => true
    | TokInr => true
    | TokAbort => true
    | TokDNE => true
    | TokLEM => true
    | TokUnfold => true
    | TokFold => true
    | TokLet => true
    | _ => false

  (* Parse Proof Expressions *)
  fun parseExpr (toks: Token list) : Expr * Token list =
    parseAppExpr toks

  and parseAppExpr (toks: Token list) : Expr * Token list =
    let
      val (head, rest1) = parseAtomExpr toks
      fun loopApps acc ts =
        case ts of
          t :: _ =>
            if isAtomExprStart t then
              let
                val (arg, rest2) = parseAtomExpr ts
              in
                loopApps (EApp (acc, arg)) rest2
              end
            else (acc, ts)
        | [] => (acc, [])
    in
      loopApps head rest1
    end

  (* A proof, and after it any number of [a, b, ...]: h[a, b] is tapp(tapp(h, a), b). *)
  and parseAtomExpr (toks: Token list) : Expr * Token list =
    let
      fun instances e ts =
        let val (t, rest) = parseTerm ts
        in case rest of
             TokComma :: rest1 => instances (ETApp (e, t)) rest1
           | _ => postfix (ETApp (e, t), expectRBrack rest)
        end
      and postfix (e, TokLBrack :: rest) = instances e rest
        | postfix (e, TokLAnti :: rest) = instances e (TokLBrack :: rest)
        | postfix result = result
    in visit toks; postfix (parseAtomExprAt toks) end

  (* phi = proof, or phi := proof, where `ends` accepts the next token.
     [WHY] "=" is also equality: in "B = A = sym(h)" the second one starts the proof, in
     "F = h" the first. The first "=" outside brackets with a whole formula before it and a
     whole proof after it is taken. *)
  and parseFormulaAndProof (ends: Token list -> bool) (toks: Token list) : Type * Expr * Token list =
    let
      fun attempt prefix rest =
        let val saved = !fewestLeft
            val result =
              (case parseFormula (List.rev (TokEOF :: prefix)) of
                 (phi, [TokEOF]) =>
                   let val (e, rest1) = parseExpr rest
                   in if ends rest1 then SOME (phi, e, rest1) else NONE end
               | _ => NONE)
              handle ParseError _ => NONE
        in fewestLeft := saved; result end
      fun depthOf t =
        case t of
          TokLParen => 1 | TokLBrace => 1 | TokLBrack => 1 | TokLQuote => 1 | TokLet => 1 | TokLAnti => 2
        | TokRParen => ~1 | TokRBrace => ~1 | TokRBrack => ~1 | TokRQuote => ~1 | TokEnd => ~1 | TokRAnti => ~2
        | _ => 0
      fun search _ _ [] = NONE
        | search depth prefix (t :: rest) =
            if depth < 0 orelse t = TokSemi then NONE
            else
              let
                val here =
                  if depth <> 0 then NONE
                  else case (t, rest) of
                         (TokColon, TokEq :: rest1) => attempt prefix rest1
                       | (TokEq, _) => attempt prefix rest
                       | _ => NONE
              in
                case here of
                  SOME _ => here
                | NONE => search (depth + depthOf t) (t :: prefix) rest
              end
    in
      case search 0 [] toks of
        SOME result => result
      | NONE =>  (* parse from left to right for the error message *)
          let
            val (phi, rest) = parseFormula toks
            val rest1 = case rest of TokColon :: TokEq :: r => r | _ => expect TokEq rest
            val (e, rest2) = parseExpr rest1
          in (phi, e, rest2) end
    end

  and parseLet (toks: Token list) : Expr * Token list =
    case toks of
      TokVal :: rest =>
        let
          fun ends (TokInRel :: _) = true
            | ends (TokVal :: _) = true
            | ends _ = false
          val (h, rest1) = expectIdent rest
          val (phi, e1, rest2) = parseFormulaAndProof ends (expect TokColon rest1)
          val (e2, rest3) = parseLet rest2
        in (EApp (ELam (h, phi, e2), e1), rest3) end
    | _ =>
        let val (e, rest) = parseExpr (expect TokInRel toks)
        in (e, expect TokEnd rest) end

  and parseAtomExprAt (toks: Token list) : Expr * Token list =
    case toks of
      TokUnit :: rest => (EUnit, rest)
    | TokLet :: (rest as TokVal :: _) => parseLet rest
    | TokIdent "elim_in" :: TokLParen :: rest =>
        let val (h, rest1) = parseExpr rest
        in (EApp (EVar elimInName, h), expect TokRParen rest1) end
    | TokIdent "intro_in" :: TokLParen :: rest =>
        let
          val (phi, rest1) = parseFormula rest
          val (hSet, rest2) = parseExpr (expect TokComma rest1)
          val (hPhi, rest3) = parseExpr (expect TokComma rest2)
        in (EApp (EVar introInName, EFold (EPair (hSet, hPhi), phi)), expect TokRParen rest3) end
    | TokFn :: rest =>
        let
          fun groups (TokLParen :: ts) =
                let val (xs, rest1) = expectIdents ts
                    val (phi, rest2) = parseFormula (expect TokColon rest1)
                    val (body, rest3) = more (expect TokRParen rest2)
                in (List.foldr (fn (x, b) => ELam (x, phi, b)) body xs, rest3) end
            | groups ts =
                let val (xs, rest1) = expectIdents ts
                    val (phi, rest2) = parseFormula (expect TokColon rest1)
                    val (body, rest3) = parseExpr (expect TokFatArrow rest2)
                in (List.foldr (fn (x, b) => ELam (x, phi, b)) body xs, rest3) end
          and more (ts as TokLParen :: _) = groups ts
            | more ts = parseExpr (expect TokFatArrow ts)
        in groups rest end
    | TokLam :: rest =>
        let
          fun groups (TokLParen :: ts) =
                let val (xs, rest1) = expectIdents ts
                    val (s, rest2) = parseSort (expect TokColon rest1)
                    val (body, rest3) = more (expect TokRParen rest2)
                in (List.foldr (fn (x, b) => ETLam (x, s, b)) body xs, rest3) end
            | groups ts =
                let val (xs, rest1) = expectIdents ts
                    val (s, rest2) = parseSort (expect TokColon rest1)
                    val (body, rest3) = parseExpr (expect TokFatArrow rest2)
                in (List.foldr (fn (x, b) => ETLam (x, s, b)) body xs, rest3) end
          and more (ts as TokLParen :: _) = groups ts
            | more ts = parseExpr (expect TokFatArrow ts)
        in groups rest end
    | TokTApp :: TokLParen :: rest =>
        let
          val (f, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (t, rest3) = parseTerm rest2
          val rest4 = expect TokRParen rest3
        in
          (ETApp (f, t), rest4)
        end
    | TokPack :: TokLParen :: rest =>
        let
          val (w, rest1) = parseTerm rest
          val rest2 = expect TokComma rest1
          val (prf, rest3) = parseExpr rest2
          val rest4 = expect TokComma rest3
          val (sigTy, rest5) = parseFormula rest4
          val rest6 = expect TokRParen rest5
        in
          (EPack (w, prf, sigTy), rest6)
        end
    | TokUnpack :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokAs rest1
          val rest3 = expect TokLParen rest2
          val (v, rest4) = expectIdent rest3
          val rest5 = expect TokComma rest4
          val (h, rest6) = expectIdent rest5
          val rest7 = expect TokRParen rest6
          val rest8 = expect TokInKw rest7
          val (e2, rest9) = parseExpr rest8
        in
          (EUnpack (e1, v, h, e2), rest9)
        end
    | TokPair :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (e2, rest3) = parseExpr rest2
          val rest4 = expect TokRParen rest3
        in
          (EPair (e1, e2), rest4)
        end
    | TokFst :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokRParen rest1
        in
          (EFst e1, rest2)
        end
    | TokSnd :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokRParen rest1
        in
          (ESnd e1, rest2)
        end
    | TokInl :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (rTy, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
        in
          (EInl (e1, rTy), rest4)
        end
    | TokInr :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (lTy, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
        in
          (EInr (e1, lTy), rest4)
        end
    | TokCase :: rest =>
        let
          val (scrut, rest1) = parseExpr rest
          val rest2 = expect TokOf rest1
          val rest3 = expect TokInl rest2
          val (x1, rest4) = expectIdent rest3
          val rest5 = expect TokFatArrow rest4
          val (e1, rest6) = parseExpr rest5
          val rest7 = expect TokBar rest6
          val rest8 = expect TokInr rest7
          val (x2, rest9) = expectIdent rest8
          val rest10 = expect TokFatArrow rest9
          val (e2, rest11) = parseExpr rest10
        in
          (ECase (scrut, x1, e1, x2, e2), rest11)
        end
    | TokAbort :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (ty, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
        in
          (EAbort (e1, ty), rest4)
        end
    | TokDNE :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (ty, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
        in
          (EDNE (e1, ty), rest4)
        end
    | TokLEM :: TokLParen :: rest =>
        let
          val (ty, rest1) = parseFormula rest
          val rest2 = expect TokRParen rest1
        in
          (ELEM ty, rest2)
        end
    | TokRefl :: TokLParen :: rest =>
        let
          val (t, rest1) = parseTerm rest
          val rest2 = expect TokRParen rest1
        in
          (ERefl t, rest2)
        end
    | TokSym :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokRParen rest1
        in
          (ESym e1, rest2)
        end
    | TokTrans :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (e2, rest3) = parseExpr rest2
          val rest4 = expect TokRParen rest3
        in
          (ETrans (e1, e2), rest4)
        end
    | TokRewrite :: TokLParen :: rest =>
        let
          val (eqPrf, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (uVar, rest3) = expectIdent rest2
          val rest4 = expect TokDot rest3
          val (tmplTy, rest5) = parseFormula rest4
          val rest6 = expect TokComma rest5
          val (basePrf, rest7) = parseExpr rest6
          val rest8 = expect TokRParen rest7
        in
          (ERewrite (eqPrf, uVar, tmplTy, basePrf), rest8)
        end
    | TokUnfold :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (ty, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
        in
          (EUnfold (e1, ty), rest4)
        end
    | TokFold :: TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
          val rest2 = expect TokComma rest1
          val (ty, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
        in
          (EFold (e1, ty), rest4)
        end
    | TokCompr :: TokLParen :: rest =>
        let
          val (xVar, rest1) = expectIdent rest
          val rest2 = expect TokDot rest1
          val (phi, rest3) = parseFormula rest2
          val rest4 = expect TokComma rest3
          val (zTerm, rest5) = parseTerm rest4
          val rest6 = expect TokRParen rest5
        in
          (EAxCompr (xVar, phi, zTerm), rest6)
        end
    | TokExt :: TokLParen :: rest =>
        let
          val (a, rest1) = parseTerm rest
          val rest2 = expect TokComma rest1
          val (b, rest3) = parseTerm rest2
          val rest4 = expect TokRParen rest3
        in
          (EAxExt (a, b), rest4)
        end
    | TokHeredity :: TokLParen :: rest =>
        let
          val (x, rest1) = parseTerm rest
          val rest2 = expect TokComma rest1
          val (y, rest3) = parseTerm rest2
          val rest4 = expect TokRParen rest3
        in
          (EAxHeredity (x, y), rest4)
        end
    | TokDunaevProj :: TokLParen :: rest =>
        let
          val (a, rest1) = parseTerm rest
          val rest2 = expect TokComma rest1
          val (b, rest3) = parseTerm rest2
          val rest4 = expect TokRParen rest3
        in
          (EAxDOPairProj (a, b), rest4)
        end
    | TokLParen :: rest =>
        let
          val (e1, rest1) = parseExpr rest
        in
          case rest1 of
            TokColon :: rest2 =>
              let
                val (annTy, rest3) = parseFormula rest2
                val rest4 = expect TokRParen rest3
              in
                (EFold (e1, annTy), rest4)
              end
          | _ =>
              let
                val rest2 = expect TokRParen rest1
              in
                (e1, rest2)
              end
        end
    | TokIdent x :: rest => (EVar x, rest)
    | t :: _ => raise ParseError ("Expected proof expression, got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected EOF parsing proof expression"

  (* ========================================================================= *)
  (* Declarations                                                              *)
  (* ========================================================================= *)

  datatype ParamKind = ClassParam | FormulaParam | PredicateParam

  (* The body of a formula phi is CKappa (noVar, phi), so one substitution serves both kinds. *)
  type Definition = { name: string, isFormula: bool, params: (string * ParamKind) list, body: Term }

  datatype SurfaceDecl =
      TheoryDirective of string * TheoryLevel
    | UseDecl of string
    | DefinitionDecl of Definition
    | TheoremDecl of { name: string, expectedFormula: Type, proofTerm: Expr }

  datatype Binder = SortBinder of string * Sort | HypothesisBinder of string * Type

  (* Names that parseTerm and parseAtomFormula read in their own way: a definition or a
     parameter with such a name could never be used. *)
  val builtinNames =
    ["0", "Empty", "V", "set1", "set2", "omega", "On", "pr", "Class", "Bool", "Fm", "Prop",
     "FamEq", "FamIn", "FamEqOver", "FamInOver", "LimitOrd", "NonemptyLimitOrd",
     "ClassPreuniverse", "ClassUniverse", "Universe", "ProofsOf", "Proved", "Enc", "_D", "*"]

  fun checkDefinable (name: string) : unit =
    if member name builtinNames then raise ParseError ("'" ^ name ^ "' is built in and cannot be defined") else ()

  (* [WHY] The six theories are told apart by name; the level says only which classes exist. NBGT is
     predicative, so it has the level of NBG; a ZFCT theorem is proved at that level and checkSetFormula
     looks at its statement; what MKTD2 adds is checked by NBGKernelBridge.elaborateDeclarations. *)
  fun theoryLevelNamed (thName: string) : TheoryLevel =
    if member thName [nameMKTD1, nameMKTD2, nameMKTD3] then StageIII_MetaQuotation else
    if thName = nameBASE then MK_TarskiUniverses else
    if thName = nameNBGT orelse thName = nameZFCT then NBG_Predicative else
    case thName of
      "NBG_Predicative" => NBG_Predicative
    | "NBG1" => NBG_Predicative
    | "NBG2" => NBG_Predicative
    | "NBG*" => NBG_Predicative
    | "NBG"  => NBG_Predicative
    | "NBGT1" => NBG_Predicative
    | "NBGT2" => NBG_Predicative
    | "NBGT*" => NBG_Predicative
    | "NBGTD1" => NBG_Predicative
    | "NBGTD2" => NBG_Predicative
    | "NBGTD*" => NBG_Predicative
    | "NBGTD"  => NBG_Predicative
    | "MK_Impredicative" => MK_Impredicative
    | "MK1" => MK_Impredicative
    | "MK2" => MK_Impredicative
    | "MK*" => MK_Impredicative
    | "MK"  => MK_Impredicative
    | "MK_TarskiUniverses" => MK_TarskiUniverses
    | "MKT1" => MK_TarskiUniverses
    | "MKT2" => MK_TarskiUniverses
    | "MKT*" => MK_TarskiUniverses
    | "MKT"  => MK_TarskiUniverses
    | "StageIII_MetaQuotation" => StageIII_MetaQuotation
    | "MKTD*" => StageIII_MetaQuotation
    | "MKTD"  => StageIII_MetaQuotation
    | _ => raise ParseError ("Unknown theory variant: " ^ thName ^ (" (expected one of " ^ String.concatWith ", " [nameNBGT, nameBASE, nameMKTD1, nameMKTD2, nameMKTD3, nameZFCT] ^ ", MKTD*, MKT1..2, MK1..2, NBGTD1..2, NBGT1..2, NBG1..2)"))

  (* A formula of ZFCT: the variables are bound and stand for sets, and no other term occurs.
     [WHY] The proof may use classes: NBG with a global choice class proves about sets only what
     ZFC proves (docs/explain/papers/nbgt/nbgt_and_zfct.tex, "Global choice as a class"). *)
  fun checkSetFormula (formula: Type) : unit =
    let
      fun bad what = raise TypeError (what ^ " in the statement: a theorem of " ^ nameZFCT ^
        " speaks only about sets (quantify over Set; the only terms are variables)")
      fun term bound t =
        case t of
          FVar x => if member x bound then () else bad ("the free variable " ^ x)
        | _ => bad ("the class term " ^ termToString t)
      fun formulaIn bound ty =
        case ty of
          TIn (a, b) => (term bound a; term bound b)
        | TEq (a, b) => (term bound a; term bound b)
        | TSub (a, b) => (term bound a; term bound b)
        | TArrow (p, q) => (formulaIn bound p; formulaIn bound q)
        | TProd (p, q) => (formulaIn bound p; formulaIn bound q)
        | TOr (p, q) => (formulaIn bound p; formulaIn bound q)
        | TIff (p, q) => (formulaIn bound p; formulaIn bound q)
        | TNeg p => formulaIn bound p
        | TBottom => ()
        | TTop => ()
        | TPi (x, SetSort, p) => formulaIn (x :: bound) p
        | TSigma (x, SetSort, p) => formulaIn (x :: bound) p
        | TPi (x, ClassSort, _) => bad ("a quantifier over all classes (" ^ x ^ ")")
        | TSigma (x, ClassSort, _) => bad ("a quantifier over all classes (" ^ x ^ ")")
        | _ => bad (typeToString ty)
    in formulaIn [] formula end

  (* The parameters of a definition: A, A : Class, P : Formula, P(x) : Formula. *)
  fun parseParams (toks: Token list) : (string * ParamKind) list * Token list =
    let
      fun param ts =
        let
          val (name, rest) = expectIdent ts
          val (isPredicate, rest1) =
            case rest of
              TokLParen :: rest0 =>
                let val (_, rest2) = expectIdent rest0 in (true, expect TokRParen rest2) end
            | _ => (false, rest)
        in
          case rest1 of
            TokColon :: TokFormula :: rest2 =>
              ((name, if isPredicate then PredicateParam else FormulaParam), rest2)
          | TokColon :: TokIdent "Class" :: rest2 =>
              if isPredicate then raise ParseError ("Parameter '" ^ name ^ "' with an argument must be ': Formula'")
              else ((name, ClassParam), rest2)
          | TokColon :: t :: _ =>
              raise ParseError ("Expected 'Class' or 'Formula' after parameter '" ^ name ^ "', got '" ^ tokenToString t ^ "'")
          | _ => ((name, if isPredicate then PredicateParam else ClassParam), rest1)
        end
      fun loop acc ts =
        let
          val (p as (name, _), rest) = param ts
          val _ = checkDefinable name
          val _ = if List.exists (fn (n, _) => n = name) acc
                  then raise ParseError ("Parameter '" ^ name ^ "' is declared twice") else ()
        in
          case rest of
            TokComma :: rest1 => loop (p :: acc) rest1
          | _ => (List.rev (p :: acc), expect TokRParen rest)
        end
    in
      case toks of
        TokLParen :: rest => loop [] rest
      | _ => ([], toks)
    end

  fun parseDefinition (isFormula: bool) (toks: Token list) : SurfaceDecl =
    let
      (* [WHY] The lexer reads "P" as the power class. Where P is a parameter of a definition,
         P means the parameter in that definition; the power class can be written Pow there. *)
      fun declaresP (TokPower :: TokColon :: TokFormula :: _) = true
        | declaresP (TokPower :: TokLParen :: _ :: TokRParen :: TokColon :: TokFormula :: _) = true
        | declaresP (TokEq :: _) = false
        | declaresP (_ :: rest) = declaresP rest
        | declaresP [] = false
      val toks =
        if declaresP toks then List.map (fn TokPower => TokIdent "P" | t => t) toks else toks
      val (name, rest1) =
        case toks of
          TokLParen :: rest =>
            let
              val (nm, rest0) = expectIdent rest
              val (_, rest2) = expectIdent (expect TokColon rest0)
            in (nm, expect TokRParen rest2) end
        | _ => expectIdent toks
      val _ = checkDefinable name
      val (params, rest2) = parseParams rest1
      val rest3 =
        case rest2 of
          TokColon :: TokIdent "Fm" :: rest => rest
        | TokColon :: TokIdent "Prop" :: rest => rest
        | _ => rest2
      val rest4 =
        case rest3 of
          TokColon :: TokEq :: rest => rest
        | _ => expect TokEq rest3
      val (body, rest5) =
        if isFormula then
          let val (phi, rest) = parseFormula rest4 in (CKappa (noVar, phi), rest) end
        else parseTerm rest4
      val _ = expect TokSemi rest5
    in
      DefinitionDecl { name = name, isFormula = isFormula, params = params, body = body }
    end

  (* theorem name (A B : Class) (h : phi) ... : psi = proof;
     The binders stand for the quantifiers and implications of the statement and for the
     Lam and fn of the proof. *)
  fun parseTheorem (toks: Token list) : SurfaceDecl =
    let
      fun binders acc (TokLParen :: ts) =
            let
              val (xs, rest) = expectIdents ts
              val rest1 = expect TokColon rest
              val (make, rest2) =
                case rest1 of
                  TokSetPred :: TokRParen :: rest3 => (fn x => SortBinder (x, SetSort), rest3)
                | TokIdent "Class" :: TokRParen :: rest3 => (fn x => SortBinder (x, ClassSort), rest3)
                | _ =>
                    let val (phi, rest3) = parseFormula rest1
                    in (fn x => HypothesisBinder (x, phi), expect TokRParen rest3) end
            in binders (acc @ List.map make xs) rest2 end
        | binders acc ts = (acc, ts)
      val (name, rest1) = expectIdent toks
      val (bs, rest2) = binders [] rest1
      fun ends (TokSemi :: _) = true
        | ends _ = false
      val (phi, proof, rest3) = parseFormulaAndProof ends (expect TokColon rest2)
      val _ = expect TokSemi rest3
      fun inStatement (SortBinder (x, s), body) = TPi (x, s, body)
        | inStatement (HypothesisBinder (_, h), body) = TArrow (h, body)
      fun inProof (SortBinder (x, s), body) = ETLam (x, s, body)
        | inProof (HypothesisBinder (x, h), body) = ELam (x, h, body)
    in
      TheoremDecl { name = name, expectedFormula = List.foldr inStatement phi bs,
                    proofTerm = List.foldr inProof proof bs }
    end

  (* One declaration, up to and including its ";". *)
  fun parseDeclaration (toks: Token list) : SurfaceDecl =
    case toks of
      TokTheory :: rest =>
        let
          val (thName, rest1) = expectIdent rest
          val _ = expect TokSemi rest1
        in TheoryDirective (thName, theoryLevelNamed thName) end
    | TokIdent "use" :: TokString path :: rest => (expect TokSemi rest; UseDecl path)
    | TokFormula :: rest => parseDefinition true rest
    | TokIdent "class" :: rest => parseDefinition false rest
    | TokTheorem :: rest => parseTheorem rest
    | TokVal :: rest => parseTheorem rest
    | t :: _ =>
        raise ParseError ("Expected 'theory', 'use', 'formula', 'class', 'theorem', or 'val' declaration, got '" ^
                          tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected end of input, expected a declaration"

  (* ========================================================================= *)
  (* Expansion of definitions                                                  *)
  (* ========================================================================= *)

  (* The children of a term or formula: tm on class terms, ty on formulas, under x on a formula
     in the scope of the bound variable x. *)
  fun mapTermChildren (tm: Term -> Term) (under: string -> Type -> Type) (t: Term) : Term =
    case t of
      Const _ => t
    | BVar _ => t
    | FVar _ => t
    | Fn (f, args) => Fn (f, List.map tm args)
    | CKappa (x, phi) => CKappa (x, under x phi)
    | CEps (x, phi) => CEps (x, under x phi)
    | CIota (x, phi) => CIota (x, under x phi)
    | CEmpty => t
    | CUniv => t
    | CSingleton a => CSingleton (tm a)
    | CUPair (a, b) => CUPair (tm a, tm b)
    | COPair (a, b) => COPair (tm a, tm b)
    | CDOPair (a, b) => CDOPair (tm a, tm b)
    | CPr1 a => CPr1 (tm a)
    | CPr2 a => CPr2 (tm a)
    | CBinUnion (a, b) => CBinUnion (tm a, tm b)
    | CBinInter (a, b) => CBinInter (tm a, tm b)
    | CDiff (a, b) => CDiff (tm a, tm b)
    | CUnion a => CUnion (tm a)
    | CInter a => CInter (tm a)
    | CPower a => CPower (tm a)
    | CSucc a => CSucc (tm a)
    | COmega => t
    | COn => t

  fun mapTypeChildren (tm: Term -> Term) (ty: Type -> Type) (under: string -> Type -> Type) (phi: Type) : Type =
    case phi of
      TProp => phi
    | TIn (a, b) => TIn (tm a, tm b)
    | TEq (a, b) => TEq (tm a, tm b)
    | TSet a => TSet (tm a)
    | TSub (a, b) => TSub (tm a, tm b)
    | TProper a => TProper (tm a)
    | TTrans a => TTrans (tm a)
    | TOrd a => TOrd (tm a)
    | TLimitOrd a => TLimitOrd (tm a)
    | TNonemptyLimitOrd a => TNonemptyLimitOrd (tm a)
    | TClassPreuniverse a => TClassPreuniverse (tm a)
    | TFamily (r, f, g, d) => TFamily (r, tm f, tm g, Option.map tm d)
    | TInd a => TInd (tm a)
    | THereditary a => THereditary (tm a)
    | TPowerful a => TPowerful (tm a)
    | TPairful a => TPairful (tm a)
    | TTight a => TTight (tm a)
    | TCardLess (a, b) => TCardLess (tm a, tm b)
    | TCardLessEq (a, b) => TCardLessEq (tm a, tm b)
    | TClassUniverse a => TClassUniverse (tm a)
    | TUniverse a => TUniverse (tm a)
    | TFunc (f, a, b) => TFunc (tm f, tm a, tm b)
    | TInjective (f, a, b) => TInjective (tm f, tm a, tm b)
    | TArrow (a, b) => TArrow (ty a, ty b)
    | TProd (a, b) => TProd (ty a, ty b)
    | TOr (a, b) => TOr (ty a, ty b)
    | TBottom => phi
    | TTop => phi
    | TNeg a => TNeg (ty a)
    | TIff (a, b) => TIff (ty a, ty b)
    | TPi (x, s, body) => TPi (x, s, under x body)
    | TSigma (x, s, body) => TSigma (x, s, under x body)

  (* [WHY] Inside the body of a definition, P(t) for a formula parameter P is
     TEq (Fn (applyTag, [t, FVar P]), Const applyTag). An argument for P is a term
     CKappa (u, phi), so substTermInTerm, which renames bound variables, substitutes it; then
     reduce replaces the application of CKappa (u, phi) to t by phi with t for u. *)
  val applyTag = "__FORMULA_APPLY__"
  fun applyFormula (f: Term, t: Term) : Type = TEq (Fn (applyTag, [t, f]), Const applyTag)

  fun reduceTerm (t: Term) : Term = mapTermChildren reduceTerm (fn _ => reduceType) t
  and reduceType (phi: Type) : Type =
    case phi of
      TEq (Fn ("__FORMULA_APPLY__", [t, CKappa (u, body)]), Const "__FORMULA_APPLY__") =>
        substTermInType u (reduceTerm t) (reduceType body)
    | _ => mapTypeChildren reduceTerm reduceType (fn _ => reduceType) phi

  (* What a name means: a bound variable hides a definition of the same name. A parameter
     carries its name in the stored body, "definition parameter" with a space between, which
     no source text can write; so arguments never mention a parameter by accident. *)
  datatype Meaning = Variable | Parameter of string * ParamKind | Defined of Definition | Unknown
  type Scope = { defs: Definition list, bound: (string * Meaning) list }

  fun meaning ({ defs, bound }: Scope) (x: string) : Meaning =
    case List.find (fn (y, _) => y = x) bound of
      SOME (_, m) => m
    | NONE => (case List.find (fn d => #name d = x) defs of SOME d => Defined d | NONE => Unknown)

  fun bind (x: string) ({ defs, bound }: Scope) : Scope = { defs = defs, bound = (x, Variable) :: bound }

  fun formulaOf (CKappa (_, phi)) : Type = phi
    | formulaOf t = raise ParseError ("Expected a formula, got the class " ^ termToString t)

  fun wrongKind (x: string) (isNow: string) (expected: string) =
    raise ParseError ("'" ^ x ^ "' is " ^ isNow ^ ", but " ^ expected ^ " is expected here")

  fun expandTerm (scope: Scope) (t: Term) : Term =
    case t of
      FVar x =>
        (case meaning scope x of
           Parameter (y, ClassParam) => FVar y
         | Parameter _ => wrongKind x "a formula" "a class"
         | Defined (d as { isFormula, ... }) =>
             if isFormula then wrongKind x "a formula" "a class" else useDefinition scope d []
         | _ => t)
    | Fn (f, args) =>
        if f = argTag then
          (case args of
             [a, _] => expandTerm scope a
           | _ => raise ParseError "A formula is given where a class is expected")
        else
          (case meaning scope f of
             Parameter (_, ClassParam) => raise ParseError ("The class '" ^ f ^ "' takes no arguments")
           | Parameter _ => wrongKind f "a formula" "a class"
           | Defined (d as { isFormula, ... }) =>
               if isFormula then wrongKind f "a formula" "a class" else useDefinition scope d args
           | _ =>
               if List.exists (fn Fn (g, [_]) => g = argTag | _ => false) args
               then raise ParseError ("'" ^ f ^ "' is not defined")
               else Fn (f, List.map (expandTerm scope) args))
    | _ => mapTermChildren (expandTerm scope) (fn x => expandType (bind x scope)) t

  and expandType (scope: Scope) (phi: Type) : Type =
    case phi of
      TEq (t, Const "__FORMULA_ALIAS__") =>
        let
          val (x, args) =
            case t of
              FVar x => (x, [])
            | Fn (f, args) => (f, args)
            | _ => raise ParseError ("Expected a formula, got the class " ^ termToString t)
        in
          case (meaning scope x, args) of
            (Parameter (y, FormulaParam), []) => applyFormula (FVar y, CEmpty)
          | (Parameter (y, PredicateParam), [a]) => applyFormula (FVar y, expandTerm scope a)
          | (Parameter (_, ClassParam), _) => wrongKind x "a class" "a formula"
          | (Parameter (_, FormulaParam), _) => raise ParseError ("The formula '" ^ x ^ "' takes no arguments")
          | (Parameter (_, PredicateParam), _) => raise ParseError ("'" ^ x ^ "' takes one argument")
          | (Defined (d as { isFormula, ... }), _) =>
              if isFormula then formulaOf (useDefinition scope d args) else wrongKind x "a class" "a formula"
          | _ =>
              raise ParseError ("Expected relation ('in', '=', 'c=') after term '" ^ x ^
                                "', or a defined formula name")
        end
    | _ => mapTypeChildren (expandTerm scope) (expandType scope) (fn x => expandType (bind x scope)) phi

  and useDefinition (scope: Scope) ({ name, params, body, ... }: Definition) (args: Term list) : Term =
    if List.length params <> List.length args then
      raise ParseError ("'" ^ name ^ "' takes " ^ Int.toString (List.length params) ^ " argument(s), got " ^
                        Int.toString (List.length args))
    else
      reduceTerm
        (ListPair.foldl (fn ((p, kind), arg, b) => substTermInTerm p (expandArgument scope name kind arg) b)
           body (params, args))

  and expandArgument (scope: Scope) (name: string) (kind: ParamKind) (arg: Term) : Term =
    let
      fun wrong expected = raise ParseError ("An argument of '" ^ name ^ "' must be " ^ expected)
      (* the reading of the argument as a formula *)
      val arg' = case arg of Fn ("__FORMULA_ARG__", [_, k]) => Fn (argTag, [k]) | _ => arg
    in
      case (kind, arg') of
        (ClassParam, Fn ("__FORMULA_ARG__", _)) =>
          (case arg of
             Fn (_, [a, _]) => expandTerm scope a
           | _ => wrong "a class, not a formula")
      | (ClassParam, _) => expandTerm scope arg
      | (FormulaParam, Fn ("__FORMULA_ARG__", [CKappa (u, phi)])) =>
          if u = noVar then CKappa (noVar, expandType scope phi)
          else wrong "a formula without a variable in front"
      | (FormulaParam, FVar _) => CKappa (noVar, expandType scope (aliasFormula arg))
      | (FormulaParam, Fn _) => CKappa (noVar, expandType scope (aliasFormula arg))
      | (FormulaParam, _) => wrong "a formula, not a class"
      | (PredicateParam, Fn ("__FORMULA_ARG__", [CKappa (u, phi)])) =>
          if u = noVar then wrong "a formula with its variable, as in 'u. u in A'"
          else CKappa (u, expandType (bind u scope) phi)
      | (PredicateParam, FVar x) =>
          (case meaning scope x of
             Parameter (y, PredicateParam) => FVar y
           | Defined { isFormula = true, params = [(p, ClassParam)], body, ... } =>
               let val phi = formulaOf body
                   val u = freshVar "u" (freeVarsType phi)
               in CKappa (u, substTermInType p (FVar u) phi) end
           | _ => wrong "a formula with its variable, as in 'u. u in A'")
      | (PredicateParam, _) => wrong "a formula with its variable, as in 'u. u in A'"
    end

  fun expandExpr (scope: Scope) (e: Expr) : Expr =
    let
      val ex = expandExpr scope
      val ty = expandType scope
      val tm = expandTerm scope
      fun under x = expandType (bind x scope)
    in
      case e of
        EVar _ => e
      | EAxiom (n, phi) => EAxiom (n, ty phi)
      | EUnit => e
      | ELam (x, phi, b) => ELam (x, ty phi, ex b)
      | EApp (f, a) => EApp (ex f, ex a)
      | EPair (a, b) => EPair (ex a, ex b)
      | EFst a => EFst (ex a)
      | ESnd a => ESnd (ex a)
      | EInl (a, phi) => EInl (ex a, ty phi)
      | EInr (a, phi) => EInr (ex a, ty phi)
      | ECase (a, x1, e1, x2, e2) => ECase (ex a, x1, ex e1, x2, ex e2)
      | EAbort (a, phi) => EAbort (ex a, ty phi)
      | EDNE (a, phi) => EDNE (ex a, ty phi)
      | ELEM phi => ELEM (ty phi)
      | EIffIntro (a, b) => EIffIntro (ex a, ex b)
      | EIffElimL a => EIffElimL (ex a)
      | EIffElimR a => EIffElimR (ex a)
      | ETLam (x, s, b) => ETLam (x, s, expandExpr (bind x scope) b)
      | ETApp (f, t) => ETApp (ex f, tm t)
      | EPack (t, a, phi) => EPack (tm t, ex a, ty phi)
      | EUnpack (a, x, h, b) => EUnpack (ex a, x, h, expandExpr (bind x scope) b)
      | ERefl t => ERefl (tm t)
      | ESym a => ESym (ex a)
      | ETrans (a, b) => ETrans (ex a, ex b)
      | ERewrite (a, x, phi, b) => ERewrite (ex a, x, under x phi, ex b)
      | EUnfold (a, phi) => EUnfold (ex a, ty phi)
      | EFold (a, phi) => EFold (ex a, ty phi)
      | EAxCompr (x, phi, t) => EAxCompr (x, under x phi, tm t)
      | EAxExt (a, b) => EAxExt (tm a, tm b)
      | EAxSetDef a => EAxSetDef (tm a)
      | EAxHeredity (a, b) => EAxHeredity (tm a, tm b)
      | EAxPairing (a, b) => EAxPairing (tm a, tm b)
      | EAxUnion a => EAxUnion (tm a)
      | EAxPower a => EAxPower (tm a)
      | EAxInfinity => e
      | EAxFoundation a => EAxFoundation (tm a)
      | EAxLimitationOfSize a => EAxLimitationOfSize (tm a)
      | EAxGlobalChoice (x, phi) => EAxGlobalChoice (x, under x phi)
      | EAxGlobalChoiceExt (x, phi, psi) => EAxGlobalChoiceExt (x, under x phi, under x psi)
      | EAxDOPairProj (a, b) => EAxDOPairProj (tm a, tm b)
    end

  (* A parsed definition, expanded and closed, ready to be used by later declarations. *)
  fun storeDefinition (defs: Definition list) ({ name, isFormula, params, body }: Definition) : Definition =
    let
      val _ =
        if List.exists (fn d => #name d = name) defs
        then raise ParseError ("'" ^ name ^ "' is already defined") else ()
      val stored = List.map (fn (p, kind) => (name ^ " " ^ p, kind)) params
      val scope = { defs = defs,
                    bound = ListPair.map (fn ((p, kind), (q, _)) => (p, Parameter (q, kind))) (params, stored) }
      val body' =
        case body of
          CKappa (x, phi) =>
            if x = noVar then CKappa (noVar, expandType scope phi) else expandTerm scope body
        | _ => expandTerm scope body
    in
      case List.filter (fn x => not (List.exists (fn (q, _) => q = x) stored)) (freeVarsTerm body') of
        [] => { name = name, isFormula = isFormula, params = stored, body = body' }
      | xs =>
          raise ParseError ("The definition of '" ^ name ^ "' uses " ^ String.concatWith ", " xs ^
                            " without a quantifier; declare parameters, as in " ^ name ^
                            "(" ^ String.concatWith ", " xs ^ "), or define the name first")
    end

  (* ========================================================================= *)
  (* Membership in { x | phi }                                                 *)
  (* ========================================================================= *)

  (* elim_in(h), for h : z in { x | phi }, proves Set(z) /\ phi(z); intro_in(z in { x | phi },
     hSet, hPhi) proves the membership. Both become the comprehension axiom compr(x. phi, z);
     the first needs the type of h, hence the walk with its contexts. *)
  fun expandMembership theory (sctx: SortContext) (ctx: Context) (e: Expr) : Expr =
    let
      val used = freeExprVars e
      val ex = expandMembership theory sctx ctx
      fun typeOf e1 = typeCheckWithSortAndTheory theory sctx ctx e1
      fun classOf form phi =
        case phi of
          TIn (z, CKappa (x, body)) => (z, x, body)
        | _ => raise TypeError (form ^ " needs a membership 'z in { x | ... }', got: " ^ typeToString phi)
    in
      if not (member elimInName used orelse member introInName used) then e
      else
        case e of
          EApp (EVar "elim in", h) =>
            let
              val h' = ex h
              val (z, x, body) = classOf "elim_in" (typeOf h')
            in EApp (EFst (EAxCompr (x, body, z)), h') end
        | EApp (EVar "intro in", EFold (proofs, phi)) =>
            let val (z, x, body) = classOf "intro_in" phi
            in EApp (ESnd (EAxCompr (x, body, z)), ex proofs) end
        | ELam (x, phi, b) => ELam (x, phi, expandMembership theory sctx ((x, phi) :: ctx) b)
        | EApp (f, a) => EApp (ex f, ex a)
        | EPair (a, b) => EPair (ex a, ex b)
        | EFst a => EFst (ex a)
        | ESnd a => ESnd (ex a)
        | EInl (a, phi) => EInl (ex a, phi)
        | EInr (a, phi) => EInr (ex a, phi)
        | ECase (a, x1, e1, x2, e2) =>
            let
              val a' = ex a
            in
              case typeOf a' of
                TOr (phi1, phi2) =>
                  ECase (a', x1, expandMembership theory sctx ((x1, phi1) :: ctx) e1,
                             x2, expandMembership theory sctx ((x2, phi2) :: ctx) e2)
              | phi => raise TypeError ("case expects a disjunction, got: " ^ typeToString phi)
            end
        | EAbort (a, phi) => EAbort (ex a, phi)
        | EDNE (a, phi) => EDNE (ex a, phi)
        | EIffIntro (a, b) => EIffIntro (ex a, ex b)
        | EIffElimL a => EIffElimL (ex a)
        | EIffElimR a => EIffElimR (ex a)
        | ETLam (x, s, b) => ETLam (x, s, expandMembership theory ((x, s) :: sctx) ctx b)
        | ETApp (f, t) => ETApp (ex f, t)
        | EPack (t, a, phi) => EPack (t, ex a, phi)
        | EUnpack (a, x, h, b) =>
            let
              val a' = ex a
            in
              case typeOf a' of
                TSigma (y, s, body) =>
                  EUnpack (a', x, h, expandMembership theory ((x, s) :: sctx)
                                       ((h, substTermInType y (FVar x) body) :: ctx) b)
              | phi => raise TypeError ("unpack expects an existential formula, got: " ^ typeToString phi)
            end
        | ESym a => ESym (ex a)
        | ETrans (a, b) => ETrans (ex a, ex b)
        | ERewrite (a, x, phi, b) => ERewrite (ex a, x, phi, ex b)
        | EUnfold (a, phi) => EUnfold (ex a, phi)
        | EFold (a, phi) => EFold (ex a, phi)
        | _ => e
    end

  datatype CheckedProgramReport =
      SurfaceCompileSuccess of {
        theory: TheoryLevel,
        verifiedTheorems: { name: string, formula: Type, proofSize: int, normalizedSize: int } list
      }
    | SurfaceCompileFailure of string

  type CheckedTheorem = {
    name: string, theoryName: string, theory: TheoryLevel, formula: Type, proofTerm: Expr,
    proofSize: int, normalizedSize: int
  }

  (* [WHY] Consumers that invoke the dependent kernel need the resolved statement
     and proof from the same parse, and the theory at this declaration, not the
     final theory directive of the file. The callback is internal to compilation;
     extractCheckedTheorems returns its results only after the whole file passes. *)
  type CompileState = {
    theoryName: string, theory: TheoryLevel, ctx: Context, defs: Definition list,
    infos: { name: string, formula: Type, proofSize: int, normalizedSize: int } list,
    files: string list
  }

  (* The tokens of each declaration, with their lines; every list ends with TokEOF. *)
  fun splitDeclarations (toks: (Token * int) list) : (Token * int) list list =
    let
      fun loop cur acc ((TokSemi, n) :: rest) = loop [] (List.rev ((TokEOF, n) :: (TokSemi, n) :: cur) :: acc) rest
        | loop [] acc [(TokEOF, _)] = List.rev acc
        | loop cur acc [(TokEOF, n)] = List.rev (List.rev ((TokEOF, n) :: cur) :: acc)
        | loop cur acc (t :: rest) = loop (t :: cur) acc rest
        | loop _ acc [] = List.rev acc
    in loop [] [] toks end

  (* "dir/../a/./f.nbg" -> "a/f.nbg": two spellings of one path are one file. *)
  fun normalPath (path: string) : string =
    let
      fun step (".", acc) = acc
        | step ("..", acc as (d :: ds)) = if d = ".." orelse d = "" then ".." :: acc else ds
        | step (part, acc) = part :: acc
    in String.concatWith "/" (List.rev (List.foldl step [] (String.fields (fn c => c = #"/") path))) end

  fun pathFrom (file: string) (path: string) : string =
    let
      fun directory [] = ""
        | directory (c :: cs) = if c = #"/" then String.implode (List.rev (c :: cs)) else directory cs
    in
      normalPath (if String.isPrefix "/" path then path
                  else directory (List.rev (String.explode file)) ^ path)
    end

  fun readSource (path: string) : string =
    let
      val inStream = TextIO.openIn path
      val content = TextIO.inputAll inStream handle e => (TextIO.closeIn inStream; raise e)
    in TextIO.closeIn inStream; content end

  (* How much a theory can prove: each level contains the ones before it. *)
  fun strength (level: TheoryLevel) : int =
    case level of
      NBG_Predicative => 0
    | MK_Impredicative => 1
    | MK_TarskiUniverses => 2
    | StageIII_MetaQuotation => 3

  (* file: the file being read, "" for a string. including: the files whose `use` led here. *)
  fun compileSource (emit: CheckedTheorem -> unit) (file: string, including: string list)
                    (src: string) (start: CompileState) : CompileState =
    let
      fun place n = (if List.null including then "line " else file ^ ", line ") ^ Int.toString n
      fun located n f =
        f ()
        handle ParseError m => raise ParseError (m ^ " (" ^ place n ^ ")")
             | TypeError m => raise TypeError (m ^ " (" ^ place n ^ ")")

      fun parse chunk =
        let
          val toks = List.map #1 chunk
          val total = List.length toks
          val _ = fewestLeft := total
        in
          parseDeclaration toks
          handle ParseError m =>
            let val at = Int.min (total - !fewestLeft, total - 1)
            in raise ParseError (m ^ " (" ^ place (#2 (List.nth (chunk, at))) ^ ")") end
        end

      fun checkNoDefinitionAsProof (defs: Definition list) (e: Expr) : unit =
        case List.find (fn d => member (#name d) (freeExprVars e)) defs of
          SOME { name, isFormula, body, ... } =>
            raise TypeError (
              if isFormula then
                "Cannot use formula definition '" ^ name ^ " = " ^ typeToString (formulaOf body) ^
                "' as a proof term! Defining a formula only defines a TYPE; to prove it, " ^
                "you must construct a proof term inhabiting '" ^ typeToString (formulaOf body) ^
                "' using kernel primitives."
              else "Cannot use the class '" ^ name ^ "' as a proof term")
        | NONE => ()

      fun declare ({ theoryName, theory, ctx, defs, infos, files }: CompileState) decl : CompileState =
        case decl of
          TheoryDirective (newName, level) =>
            (* [WHY] A theorem may cite every earlier one, so a later part of a file must not
               name a weaker theory than an earlier part. *)
            if strength level < strength theory then
              raise ParseError "A file cannot change to a weaker theory: its later theorems could cite the earlier ones"
            else { theoryName = newName, theory = level, ctx = ctx, defs = defs, infos = infos, files = files }
        | DefinitionDecl d =>
            { theoryName = theoryName, theory = theory, ctx = ctx, defs = storeDefinition defs d :: defs, infos = infos, files = files }
        | UseDecl path =>
            let
              val full = pathFrom file path
              val here = { theoryName = theoryName, theory = theory, ctx = ctx, defs = defs, infos = infos, files = files }
            in
              if member full (file :: including) then raise ParseError ("'use \"" ^ path ^ "\"' makes a cycle")
              else if member full files then here
              else
                let
                  val text = readSource full
                    handle IO.Io _ => raise ParseError ("Cannot read the file \"" ^ full ^ "\"")
                  val after = compileSource emit (full, file :: including) text here
                in
                  (* [WHY] Operator 2026-12-17: for simplicity a file uses only files of its own theory;
                     nothing is carried from one theory to another. The names are
                     compared, because two theories may have one level here. *)
                  if #theoryName after <> theoryName then
                    raise ParseError ("\"" ^ path ^ "\" is a file of the theory " ^ #theoryName after ^
                                      ", this is a file of the theory " ^ theoryName ^
                                      "; a file uses only files of its own theory")
                  else
                  { theoryName = theoryName, theory = theory, ctx = #ctx after, defs = #defs after, infos = #infos after,
                    files = full :: #files after }
                end
            end
        | TheoremDecl { name, expectedFormula, proofTerm } =>
            let
              val scope = { defs = defs, bound = [] }
              val _ = checkNoDefinitionAsProof defs proofTerm
              val resolvedExpected = expandType scope expectedFormula
              val _ = if theoryName = nameZFCT then checkSetFormula resolvedExpected else ()
              val resolvedProof = expandMembership theory [] ctx (expandExpr scope proofTerm)
              val actualTy = typeCheckWithTheory theory ctx resolvedProof
              val _ =
                if convType (resolvedExpected, actualTy) then ()
                else raise TypeError ("Theorem '" ^ name ^ "' proof type mismatch:\n  Claimed: " ^
                                      typeToString resolvedExpected ^ "\n  Proved:  " ^
                                      typeToString actualTy)
              val normPrf = normalizeExpr resolvedProof
              val _ =
                if convType (resolvedExpected, typeCheckWithTheory theory ctx normPrf) then ()
                else raise TypeError ("Subject reduction failure after normalization in '" ^ name ^ "'")
              val info = {
                name = name, formula = resolvedExpected,
                proofSize = proofSize resolvedProof, normalizedSize = proofSize normPrf
              }
              val _ = emit {
                name = name, theoryName = theoryName, theory = theory, formula = resolvedExpected, proofTerm = resolvedProof,
                proofSize = #proofSize info, normalizedSize = #normalizedSize info
              }
            in
              { theoryName = theoryName, theory = theory, ctx = (name, resolvedExpected) :: ctx, defs = defs,
                infos = info :: infos, files = files }
            end

      fun step (chunk, st) =
        let val decl = parse chunk
        in located (case chunk of (_, n) :: _ => n | [] => 0) (fn () => declare st decl) end
    in
      (* [WHY] Operator 2026-12-17: the formulas and proofs of a .nbg file mean what its theory says,
         so the file names the theory first; there is no default. *)
      case splitDeclarations (tokenizeLines src) of
        (first as (TokTheory, _) :: _) :: rest =>
          (case parse first of
             TheoryDirective (name, level) =>
               List.foldl step
                 { theoryName = name, theory = level, ctx = #ctx start, defs = #defs start, infos = #infos start, files = #files start }
                 rest
           | _ => start)
      | ((_, n) :: _) :: _ =>
          raise ParseError ("A .nbg file begins with its theory, as in 'theory MKTD3;' (" ^ place n ^ ")")
      | _ => raise ParseError ("A .nbg file begins with its theory, as in 'theory MKTD3;' (" ^ place 1 ^ ")")
    end

  fun compileSurfaceWith (emit: CheckedTheorem -> unit) (file: string) (src: string) : CheckedProgramReport =
    let
      val result = compileSource emit (normalPath file, []) src
        { theoryName = "", theory = NBG_Predicative, ctx = initialNBGContext, defs = [], infos = [], files = [] }
    in
      SurfaceCompileSuccess { theory = #theory result, verifiedTheorems = List.rev (#infos result) }
    end
    handle LexError msg => SurfaceCompileFailure ("LexError: " ^ msg)
         | ParseError msg => SurfaceCompileFailure ("ParseError: " ^ msg)
         | TypeError msg => SurfaceCompileFailure ("TypeError: " ^ msg)

  fun compileSurfaceString src = compileSurfaceWith (fn _ => ()) "" src

  fun checkedTheorems (file: string) (src: string) : CheckedTheorem list =
    let
      val checked = ref ([] : CheckedTheorem list)
      val report = compileSurfaceWith (fn th => checked := th :: !checked) file src
    in
      case report of
        SurfaceCompileSuccess _ => List.rev (!checked)
      | SurfaceCompileFailure err => raise TypeError err
    end

  fun extractCheckedTheoremsFromString (src: string) : CheckedTheorem list = checkedTheorems "" src

  fun extractCheckedTheorems (path: string) : CheckedTheorem list = checkedTheorems path (readSource path)

  fun compileSurfaceFile (path: string) : CheckedProgramReport =
    compileSurfaceWith (fn _ => ()) path (readSource path)

  val compileFile = compileSurfaceFile

  (* [WHY] Export the same resolved proof terms that compilation checked;
     reparsing raw declarations would lose formula aliases in annotations. *)
  fun extractVerifiedTheoremTerms (path: string) : (string * Expr) list =
    List.map (fn (th: CheckedTheorem) => (#name th, #proofTerm th))
      (extractCheckedTheorems path)

end;
