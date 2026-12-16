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
    | "Pow" => TokPower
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
    | "Pow" => TokPower
    | _ => raise LexError ("Unknown LaTeX escape command: \\" ^ w)

  fun tokenize (src: string) : Token list =
    let
      val chars = String.explode src
      fun skipLineComment [] = []
        | skipLineComment (#"\n" :: cs) = cs
        | skipLineComment (_ :: cs) = skipLineComment cs

      fun skipBlockComment [] = raise LexError "Unterminated block comment (* ... *)"
        | skipBlockComment (#"*" :: #")" :: cs) = cs
        | skipBlockComment (_ :: cs) = skipBlockComment cs

      fun readIdent acc [] = (String.implode (List.rev acc), [])
        | readIdent acc (#"-" :: c :: cs) =
            if Char.isAlpha c then readIdent (c :: #"-" :: acc) cs
            else (String.implode (List.rev acc), #"-" :: c :: cs)
        | readIdent acc (c :: cs) =
            if isAlphaNumOrUnder c then readIdent (c :: acc) cs
            else (String.implode (List.rev acc), c :: cs)

      fun loop [] acc = List.rev (TokEOF :: acc)
        | loop (c :: cs) acc =
            if Char.isSpace c then loop cs acc
            else if c = #"#" then loop (skipLineComment cs) acc
            else if c = #"(" andalso (case cs of #"*" :: _ => true | _ => false) then
              loop (skipBlockComment (List.tl cs)) acc
            else
              case (c, cs) of
                (#"-", #"-" :: #">" :: rest) => loop rest (TokArrow :: acc)
              | (#"-", #">" :: rest) => loop rest (TokArrow :: acc)
              | (#"=", #">" :: rest) => loop rest (TokFatArrow :: acc)
              | (#"<", #"-" :: #"-" :: #">" :: rest) => loop rest (TokIff :: acc)
              | (#"<", #"-" :: #">" :: rest) => loop rest (TokIff :: acc)
              | (#"<", #"<" :: rest) => loop rest (TokLQuote :: acc)
              | (#">", #">" :: rest) => loop rest (TokRQuote :: acc)
              | (#"<", #"|" :: rest) => loop rest (TokLQuote :: acc)
              | (#"|", #">" :: rest) => loop rest (TokRQuote :: acc)
              | (#"[", #"[" :: rest) => loop rest (TokLAnti :: acc)
              | (#"]", #"]" :: rest) => loop rest (TokRAnti :: acc)
              | (#"[", #"|" :: rest) => loop rest (TokLAnti :: acc)
              | (#"|", #"]" :: rest) => loop rest (TokRAnti :: acc)
              | (#"/", #"\\" :: rest) => loop rest (TokAnd :: acc)
              | (#"\\", #"/" :: rest) => loop rest (TokOr :: acc)
              | (#"\\", d :: rest) =>
                  if Char.isAlpha d then
                    let
                      val (w, rest2) = readIdent [d] rest
                    in
                      loop rest2 (classifyLatexEscape w :: acc)
                    end
                  else raise LexError ("Unexpected character after '\\': " ^ String.str d)
              | (#"c", #"=" :: rest) => loop rest (TokSubRel :: acc)
              | (#"~", rest) => loop rest (TokNeg :: acc)
              | (#"=", rest) => loop rest (TokEq :: acc)
              | (#":", rest) => loop rest (TokColon :: acc)
              | (#";", rest) => loop rest (TokSemi :: acc)
              | (#",", rest) => loop rest (TokComma :: acc)
              | (#".", rest) => loop rest (TokDot :: acc)
              | (#"|", rest) => loop rest (TokBar :: acc)
              | (#"(", rest) => loop rest (TokLParen :: acc)
              | (#")", rest) => loop rest (TokRParen :: acc)
              | (#"{", rest) => loop rest (TokLBrace :: acc)
              | (#"}", rest) => loop rest (TokRBrace :: acc)
              | (#"[", rest) => loop rest (TokLBrack :: acc)
              | (#"]", rest) => loop rest (TokRBrack :: acc)
              | _ =>
                  if isAlphaNumOrUnder c then
                    let
                      val (w, rest) = readIdent [c] cs
                    in
                      loop rest (classifyWord w :: acc)
                    end
                  else raise LexError ("Unexpected character: " ^ String.str c)
    in
      loop chars []
    end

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

  fun expect (expected: Token) (toks: Token list) : Token list =
    case toks of
      t :: rest =>
        if t = expected then rest
        else raise ParseError ("Expected '" ^ tokenToString expected ^ "', got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError ("Unexpected end of input, expected '" ^ tokenToString expected ^ "'")

  fun expectIdent (toks: Token list) : string * Token list =
    case toks of
      TokIdent s :: rest => (s, rest)
    | TokSetPred :: rest => ("Set", rest)
    | TokUnion :: rest => ("U", rest)
    | t :: _ => raise ParseError ("Expected identifier, got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected end of input, expected identifier"

  fun parseSort (toks: Token list) : Sort * Token list =
    case toks of
      TokSetPred :: rest => (SetSort, rest)
    | TokIdent "Class" :: rest => (ClassSort, rest)
    | t :: _ => raise ParseError ("Expected sort 'Set' or 'Class', got '" ^ tokenToString t ^ "'")
    | [] => raise ParseError "Unexpected EOF parsing sort"

  (* ========================================================================= *)
  (* Recursive-Descent Parser for NBG Terms, Formulas (Types), and Proofs      *)
  (* ========================================================================= *)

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

  fun parseTerm (toks: Token list) : Term * Token list =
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
                TEq (Const _, Const "__FORMULA_ALIAS__") => raise ParseError "Bare term in quote"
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
          val rest4 = expect TokRBrack rest3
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
              val (arg, r1) = parseTerm r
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

  and parseAtomFormula (toks: Token list) : Type * Token list =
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
    | TokForall :: TokLParen :: rest =>
        let
          val (v, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (s, rest3) = parseSort rest2
          val rest4 = expect TokRParen rest3
          val rest5 = expect TokDot rest4
          val (body, rest6) = parseFormula rest5
        in
          (TPi (v, s, body), rest6)
        end
    | TokForall :: rest =>
        let
          val (v, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (s, rest3) = parseSort rest2
          val rest4 = expect TokDot rest3
          val (body, rest5) = parseFormula rest4
        in
          (TPi (v, s, body), rest5)
        end
    | TokExists :: TokLParen :: rest =>
        let
          val (v, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (s, rest3) = parseSort rest2
          val rest4 = expect TokRParen rest3
          val rest5 = expect TokDot rest4
          val (body, rest6) = parseFormula rest5
        in
          (TSigma (v, s, body), rest6)
        end
    | TokExists :: rest =>
        let
          val (v, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (s, rest3) = parseSort rest2
          val rest4 = expect TokDot rest3
          val (body, rest5) = parseFormula rest4
        in
          (TSigma (v, s, body), rest5)
        end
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
              (case t1 of
                 FVar aliasName =>
                   ((let val (t2, rest3) = parseTerm rest2
                     in (TEq (t1, t2), rest3) end)
                    handle ParseError _ =>
                      (TEq (Const ("__FORMULA_ALIAS__:" ^ aliasName), Const "__FORMULA_ALIAS__"), rest1))
               | _ =>
                   let val (t2, rest3) = parseTerm rest2
                   in (TEq (t1, t2), rest3) end)
          | TokSubRel :: rest2 =>
              let val (t2, rest3) = parseTerm rest2
              in (TSub (t1, t2), rest3) end
          | t :: _ =>
              (case t1 of
                 FVar aliasName =>
                   (TEq (Const ("__FORMULA_ALIAS__:" ^ aliasName), Const "__FORMULA_ALIAS__"), rest1)
               | _ => raise ParseError ("Expected relation ('in', '=', 'c=') after term, got '" ^ tokenToString t ^ "'"))
          | [] =>
              (case t1 of
                 FVar aliasName =>
                   (TEq (Const ("__FORMULA_ALIAS__:" ^ aliasName), Const "__FORMULA_ALIAS__"), rest1)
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

  and parseAtomExpr (toks: Token list) : Expr * Token list =
    case toks of
      TokUnit :: rest => (EUnit, rest)
    | TokFn :: TokLParen :: rest =>
        let
          val (x, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (argTy, rest3) = parseFormula rest2
          val rest4 = expect TokRParen rest3
          val rest5 = expect TokFatArrow rest4
          val (body, rest6) = parseExpr rest5
        in
          (ELam (x, argTy, body), rest6)
        end
    | TokFn :: rest =>
        let
          val (x, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (argTy, rest3) = parseFormula rest2
          val rest4 = expect TokFatArrow rest3
          val (body, rest5) = parseExpr rest4
        in
          (ELam (x, argTy, body), rest5)
        end
    | TokLam :: TokLParen :: rest =>
        let
          val (x, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (s, rest3) = parseSort rest2
          val rest4 = expect TokRParen rest3
          val rest5 = expect TokFatArrow rest4
          val (body, rest6) = parseExpr rest5
        in
          (ETLam (x, s, body), rest6)
        end
    | TokLam :: rest =>
        let
          val (x, rest1) = expectIdent rest
          val rest2 = expect TokColon rest1
          val (s, rest3) = parseSort rest2
          val rest4 = expect TokFatArrow rest3
          val (body, rest5) = parseExpr rest4
        in
          (ETLam (x, s, body), rest5)
        end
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

  datatype SurfaceDecl =
      TheoryDirective of TheoryLevel
    | FormulaDecl of { name: string, formula: Type }
    | TheoremDecl of { name: string, expectedFormula: Type, proofTerm: Expr }

  fun expectAssignEq (toks: Token list) : Token list =
    case toks of
      TokEq :: r => r
    | TokColon :: TokEq :: r => r
    | _ => expect TokEq toks

  fun parseProgram (toks: Token list) : SurfaceDecl list =
    let
      fun loop (TokEOF :: _) acc = List.rev acc
        | loop [] acc = List.rev acc
        | loop (TokTheory :: rest) acc =
            let
              val (thName, rest1) = expectIdent rest
              val rest2 = expect TokSemi rest1
              val lvl =
                if thName = nameMKTD1 orelse thName = nameMKTD3 then StageIII_MetaQuotation else
                case thName of
                  "NBG_Predicative" => NBG_Predicative
                | "NBG1" => NBG_Predicative
                | "NBG2" => NBG_Predicative
                | "NBG*" => NBG_Predicative
                | "NBG"  => NBG_Predicative
                | "NBGT1" => MK_TarskiUniverses
                | "NBGT2" => MK_TarskiUniverses
                | "NBGT*" => MK_TarskiUniverses
                | "NBGT"  => MK_TarskiUniverses
                | "NBGTD1" => StageIII_MetaQuotation
                | "NBGTD2" => StageIII_MetaQuotation
                | "NBGTD*" => StageIII_MetaQuotation
                | "NBGTD"  => StageIII_MetaQuotation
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
                | _ => raise ParseError ("Unknown theory variant: " ^ thName ^ (" (expected one of " ^ nameMKTD1 ^ ", " ^ nameMKTD3 ^ ", MKTD*, MKT1..2, MK1..2, NBGTD1..2, NBGT1..2, NBG1..2)"))
            in
              loop rest2 (TheoryDirective lvl :: acc)
            end
        | loop (TokFormula :: rest) acc =
            let
              val (name, rest1) =
                case rest of
                  TokLParen :: r0 =>
                    let
                      val (nm, r1) = expectIdent r0
                      val r2 = expect TokColon r1
                      val (_, r3) = expectIdent r2
                      val r4 = expect TokRParen r3
                    in
                      (nm, r4)
                    end
                | _ => expectIdent rest
              val rest2 =
                case rest1 of
                  TokEq :: r => r
                | TokColon :: TokEq :: r => r
                | TokColon :: TokIdent "Fm" :: TokEq :: r => r
                | TokColon :: TokIdent "Fm" :: TokColon :: TokEq :: r => r
                | TokColon :: TokIdent "Prop" :: TokEq :: r => r
                | TokColon :: TokIdent "Prop" :: TokColon :: TokEq :: r => r
                | _ => expectAssignEq rest1
              val (fTy, rest3) = parseFormula rest2
              val rest4 = expect TokSemi rest3
            in
              loop rest4 (FormulaDecl { name = name, formula = fTy } :: acc)
            end
        | loop (TokTheorem :: rest) acc =
            let
              val (name, rest1) = expectIdent rest
              val rest2 = expect TokColon rest1
              val (expectedFormula, rest3) = parseFormula rest2
              val rest4 = expectAssignEq rest3
              val (proofTerm, rest5) = parseExpr rest4
              val rest6 = expect TokSemi rest5
            in
              loop rest6 (TheoremDecl { name = name, expectedFormula = expectedFormula, proofTerm = proofTerm } :: acc)
            end
        | loop (TokVal :: rest) acc =
            let
              val (name, rest1) = expectIdent rest
              val rest2 = expect TokColon rest1
              val (expectedFormula, rest3) = parseFormula rest2
              val rest4 = expectAssignEq rest3
              val (proofTerm, rest5) = parseExpr rest4
              val rest6 = expect TokSemi rest5
            in
              loop rest6 (TheoremDecl { name = name, expectedFormula = expectedFormula, proofTerm = proofTerm } :: acc)
            end
        | loop (t :: _) _ =
            raise ParseError ("Expected 'theory', 'formula', 'theorem', or 'val' declaration, got '" ^ tokenToString t ^ "'")
    in
      loop toks []
    end

  datatype CheckedProgramReport =
      SurfaceCompileSuccess of {
        theory: TheoryLevel,
        verifiedTheorems: { name: string, formula: Type, proofSize: int, normalizedSize: int } list
      }
    | SurfaceCompileFailure of string

  type CheckedTheorem = {
    name: string, theory: TheoryLevel, formula: Type, proofTerm: Expr,
    proofSize: int, normalizedSize: int
  }

  (* [WHY] Consumers that invoke the dependent kernel need the resolved statement
     and proof from the same parse, and the theory at this declaration, not the
     final theory directive of the file. The callback is internal to compilation;
     extractCheckedTheorems returns its results only after the whole file passes. *)
  fun compileSurfaceStringWith (emit: CheckedTheorem -> unit) (src: string) : CheckedProgramReport =
    let
      val toks = tokenize src
      val decls = parseProgram toks
      fun checkFormulaNotUsedAsProof fNames (e: Expr) : unit =
        let
          val fvs = freeExprVars e
        in
          case List.find (fn (fnName, _) => member fnName fvs) fNames of
            SOME (fnName, fTy) =>
              raise TypeError (
                "Cannot use formula definition '" ^ fnName ^ " = " ^ typeToString fTy ^
                "' as a proof term! Defining a formula only defines a TYPE; to prove it, " ^
                "you must construct a proof term inhabiting '" ^ typeToString fTy ^
                "' using kernel primitives."
              )
          | NONE => ()
        end
      fun resolveFormulaAliases fNames (ty: Type) : Type =
        case ty of
          TEq (Const s, Const "__FORMULA_ALIAS__") =>
            let
              val prefix = "__FORMULA_ALIAS__:"
              val aliasName =
                if String.isPrefix prefix s then
                  String.extract (s, String.size prefix, NONE)
                else s
            in
              case List.find (fn (n, _) => n = aliasName) fNames of
                SOME (_, fTy) => fTy
              | NONE =>
                  raise ParseError ("Expected relation ('in', '=', 'c=') after term '" ^ aliasName ^ "', or a defined formula name")
            end
        | TArrow (a, b) => TArrow (resolveFormulaAliases fNames a, resolveFormulaAliases fNames b)
        | TProd (a, b) => TProd (resolveFormulaAliases fNames a, resolveFormulaAliases fNames b)
        | TOr (a, b) => TOr (resolveFormulaAliases fNames a, resolveFormulaAliases fNames b)
        | TNeg a => TNeg (resolveFormulaAliases fNames a)
        | TIff (a, b) => TIff (resolveFormulaAliases fNames a, resolveFormulaAliases fNames b)
        | TPi (v, s, body) => TPi (v, s, resolveFormulaAliases fNames body)
        | TSigma (v, s, body) => TSigma (v, s, resolveFormulaAliases fNames body)
        | _ => ty

      fun resolveExprAliases fNames (e: Expr) : Expr =
        case e of
          ELam (v, ty, body) => ELam (v, resolveFormulaAliases fNames ty, resolveExprAliases fNames body)
        | EApp (e1, e2) => EApp (resolveExprAliases fNames e1, resolveExprAliases fNames e2)
        | EPair (e1, e2) => EPair (resolveExprAliases fNames e1, resolveExprAliases fNames e2)
        | EFst e1 => EFst (resolveExprAliases fNames e1)
        | ESnd e1 => ESnd (resolveExprAliases fNames e1)
        | EInl (e1, ty) => EInl (resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | EInr (e1, ty) => EInr (resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | ECase (s, x1, e1, x2, e2) => ECase (resolveExprAliases fNames s, x1, resolveExprAliases fNames e1, x2, resolveExprAliases fNames e2)
        | EAbort (e1, ty) => EAbort (resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | EDNE (e1, ty) => EDNE (resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | ELEM ty => ELEM (resolveFormulaAliases fNames ty)
        | ETLam (v, s, body) => ETLam (v, s, resolveExprAliases fNames body)
        | ETApp (e1, t) => ETApp (resolveExprAliases fNames e1, t)
        | EPack (w, e1, ty) => EPack (w, resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | EUnpack (e1, v, h, e2) => EUnpack (resolveExprAliases fNames e1, v, h, resolveExprAliases fNames e2)
        | ESym e1 => ESym (resolveExprAliases fNames e1)
        | ETrans (e1, e2) => ETrans (resolveExprAliases fNames e1, resolveExprAliases fNames e2)
        | ERewrite (eq, u, ty, b) => ERewrite (resolveExprAliases fNames eq, u, resolveFormulaAliases fNames ty, resolveExprAliases fNames b)
        | EUnfold (e1, ty) => EUnfold (resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | EFold (e1, ty) => EFold (resolveExprAliases fNames e1, resolveFormulaAliases fNames ty)
        | EAxCompr (x, ty, z) => EAxCompr (x, resolveFormulaAliases fNames ty, z)
        | _ => e

      fun step [] curTheory _ _ acc =
            SurfaceCompileSuccess { theory = curTheory, verifiedTheorems = List.rev acc }
        | step (TheoryDirective newTh :: ds) _ ctx fNames acc =
            step ds newTh ctx fNames acc
        | step (FormulaDecl { name, formula } :: ds) curTheory ctx fNames acc =
            let
              val resolvedF = resolveFormulaAliases fNames formula
            in
              step ds curTheory ctx ((name, resolvedF) :: fNames) acc
            end
        | step (TheoremDecl { name, expectedFormula, proofTerm } :: ds) curTheory ctx fNames acc =
            let
              val _ = checkFormulaNotUsedAsProof fNames proofTerm
              val resolvedExpected = resolveFormulaAliases fNames expectedFormula
              val resolvedProof = resolveExprAliases fNames proofTerm
              val actualTy = typeCheckWithTheory curTheory ctx resolvedProof
            in
              if convType (resolvedExpected, actualTy) then
                let
                  val normPrf = normalizeExpr resolvedProof
                  val normTy = typeCheckWithTheory curTheory ctx normPrf
                  val _ =
                    if convType (resolvedExpected, normTy) then ()
                    else raise TypeError ("Subject reduction failure after normalization in '" ^ name ^ "'")
                  val info = {
                    name = name,
                    formula = resolvedExpected,
                    proofSize = proofSize resolvedProof,
                    normalizedSize = proofSize normPrf
                  }
                  val _ = emit {
                    name = name, theory = curTheory, formula = resolvedExpected,
                    proofTerm = resolvedProof, proofSize = #proofSize info,
                    normalizedSize = #normalizedSize info
                  }
                in
                  step ds curTheory ((name, resolvedExpected) :: ctx) fNames (info :: acc)
                end
              else
                raise TypeError ("Theorem '" ^ name ^ "' proof type mismatch:\n  Claimed: " ^
                                 typeToString resolvedExpected ^ "\n  Proved:  " ^
                                 typeToString actualTy)
            end
    in
      step decls NBG_Predicative initialNBGContext [] []
    end
    handle LexError msg => SurfaceCompileFailure ("LexError: " ^ msg)
         | ParseError msg => SurfaceCompileFailure ("ParseError: " ^ msg)
         | TypeError msg => SurfaceCompileFailure ("TypeError: " ^ msg)

  fun compileSurfaceString src = compileSurfaceStringWith (fn _ => ()) src

  fun extractCheckedTheoremsFromString (src: string) : CheckedTheorem list =
    let
      val checked = ref ([] : CheckedTheorem list)
      val report = compileSurfaceStringWith (fn th => checked := th :: !checked) src
    in
      case report of
        SurfaceCompileSuccess _ => List.rev (!checked)
      | SurfaceCompileFailure err => raise TypeError err
    end

  fun extractCheckedTheorems (path: string) : CheckedTheorem list =
    let
      val inStream = TextIO.openIn path
      val content = TextIO.inputAll inStream
        handle e => (TextIO.closeIn inStream; raise e)
      val _ = TextIO.closeIn inStream
    in
      extractCheckedTheoremsFromString content
    end

  fun compileSurfaceFile (path: string) : CheckedProgramReport =
    let
      val inStream = TextIO.openIn path
      val content = TextIO.inputAll inStream
      val _ = TextIO.closeIn inStream
    in
      compileSurfaceString content
    end

  val compileFile = compileSurfaceFile

  (* [WHY] Export the same resolved proof terms that compilation checked;
     reparsing raw declarations would lose formula aliases in annotations. *)
  fun extractVerifiedTheoremTerms (path: string) : (string * Expr) list =
    List.map (fn (th: CheckedTheorem) => (#name th, #proofTerm th))
      (extractCheckedTheorems path)

  fun extractDefinedFormulas (path: string) : (string * Type) list =
    let
      val inStream = TextIO.openIn path
      val content = TextIO.inputAll inStream
      val _ = TextIO.closeIn inStream
      val toks = tokenize content
      val decls = parseProgram toks
      fun collect [] acc = List.rev acc
        | collect (TheoryDirective _ :: ds) acc = collect ds acc
        | collect (FormulaDecl { name, formula } :: ds) acc =
            collect ds ((name, formula) :: acc)
        | collect (TheoremDecl _ :: ds) acc = collect ds acc
    in
      collect decls []
    end
    handle _ => []

end;
