(**
  set_theory_prover/program/ansii_parser.ML
  Colorless ANSII Formula & Class Expression Lexer, Recursive-Descent Parser,
  Formatter, and Alpha-Equivalence Engine for MKTD1-system (MKTD1-framework, MKTD1-theory).

  PORTABILITY INVARIANT (User Directive #16):
    Written in strict portable Standard ML (SML'97) compatible with both
    CakeML (v2000+) and Poly/ML (v5.7.1+). Zero raw non-ASCII bytes.

  DESIGN SPECIFICATION (GL-059):
    - Consumes colorless ANSII strings (and strips any optional ANSI escape codes
      if present, while requiring zero ANSI color codes for disambiguation).
    - Requires whitespace-delimited " in " and " notin " tokens for membership
      and non-membership, preventing any collision with identifiers containing
      "in" (such as "Ind", "injective", "Inter", "iota").
    - Enforces Class (TClass / OpClass) as the default type of all variables and
      class comprehensions {x | phi(x)}.
**)

signature ANSII_PARSER =
sig
  exception AnsiiParseError of string

  datatype token =
      TOK_LPAREN
    | TOK_RPAREN
    | TOK_LBRACK
    | TOK_RBRACK
    | TOK_LBRACE
    | TOK_RBRACE
    | TOK_PIPE
    | TOK_COMMA
    | TOK_COLON
    | TOK_DOT
    | TOK_SEMI
    | TOK_AT
    | TOK_SLASH
    | TOK_EQ
    | TOK_NEQ
    | TOK_LT
    | TOK_LE
    | TOK_LEQ_ALT
    | TOK_SUB
    | TOK_IN
    | TOK_NOTIN
    | TOK_NEG
    | TOK_BANG
    | TOK_AND
    | TOK_OR
    | TOK_IMPL
    | TOK_IFF
    | TOK_UNION_BIN
    | TOK_INTER_BIN
    | TOK_LQUOTE
    | TOK_RQUOTE
    | TOK_LANTI
    | TOK_RANTI
    | TOK_EXISTS_UNIQ
    | TOK_IDENT of string

  val stripAnsi : string -> string
  val unicodeToAnsii : string -> string
  val tokenize : string -> token list
  val tokenToString : token -> string

  val parseClassExpression : string -> Class.Expression
  val parseClassExpre : string -> Class.Expre
  val parseTruthExpression : string -> Truth.Expression
  val parseTruthExpre : string -> Truth.Expre
  val parseFmExpre : string -> Fm_Expre

  val printAnsiiClass : Class.Expression -> string
  val printAnsiiTruth : Truth.Expression -> string

  val alphaEqClass : Class.Expression * Class.Expression -> bool
  val alphaEqTruth : Truth.Expression * Truth.Expression -> bool
end;

structure AnsiiParser :> ANSII_PARSER =
struct

  exception AnsiiParseError of string

  datatype token =
      TOK_LPAREN
    | TOK_RPAREN
    | TOK_LBRACK
    | TOK_RBRACK
    | TOK_LBRACE
    | TOK_RBRACE
    | TOK_PIPE
    | TOK_COMMA
    | TOK_COLON
    | TOK_DOT
    | TOK_SEMI
    | TOK_AT
    | TOK_SLASH
    | TOK_EQ
    | TOK_NEQ
    | TOK_LT
    | TOK_LE
    | TOK_LEQ_ALT
    | TOK_SUB
    | TOK_IN
    | TOK_NOTIN
    | TOK_NEG
    | TOK_BANG
    | TOK_AND
    | TOK_OR
    | TOK_IMPL
    | TOK_IFF
    | TOK_UNION_BIN
    | TOK_INTER_BIN
    | TOK_LQUOTE
    | TOK_RQUOTE
    | TOK_LANTI
    | TOK_RANTI
    | TOK_EXISTS_UNIQ
    | TOK_IDENT of string

  fun tokenToString tok =
    case tok of
      TOK_LPAREN => "("
    | TOK_RPAREN => ")"
    | TOK_LBRACK => "["
    | TOK_RBRACK => "]"
    | TOK_LBRACE => "{"
    | TOK_RBRACE => "}"
    | TOK_PIPE => "|"
    | TOK_COMMA => ","
    | TOK_COLON => ":"
    | TOK_DOT => "."
    | TOK_SEMI => ";"
    | TOK_AT => "@"
    | TOK_SLASH => "/"
    | TOK_EQ => "="
    | TOK_NEQ => "!="
    | TOK_LT => "<"
    | TOK_LE => "<="
    | TOK_LEQ_ALT => "=<="
    | TOK_SUB => "c="
    | TOK_IN => "in"
    | TOK_NOTIN => "notin"
    | TOK_NEG => "~"
    | TOK_BANG => "!"
    | TOK_AND => "/\\"
    | TOK_OR => "\\/"
    | TOK_IMPL => "->"
    | TOK_IFF => "<->"
    | TOK_UNION_BIN => "u+"
    | TOK_INTER_BIN => "n+"
    | TOK_LQUOTE => "<|"
    | TOK_RQUOTE => "|>"
    | TOK_LANTI => "[|"
    | TOK_RANTI => "|]"
    | TOK_EXISTS_UNIQ => "exists!"
    | TOK_IDENT s => "IDENT(" ^ s ^ ")"

  (* Strip any ANSI escape sequences \027[...m so input is guaranteed colorless *)
  fun stripAnsi (s: string) : string =
    let
      val cs = String.explode s
      fun skipCSI [] = []
        | skipCSI (c :: rest) =
            if (c >= #"@" andalso c <= #"~") then strip rest
            else skipCSI rest
      and strip [] = []
        | strip (c :: #"[" :: rest) =
            if c = cEsc then skipCSI rest else c :: strip (#"[" :: rest)
        | strip (c :: rest) = c :: strip rest
    in
      String.implode (strip cs)
    end

  fun isIdentStart (c: char) : bool =
    Char.isAlpha c orelse c = #"_"

  fun isIdentCont (c: char) : bool =
    Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  fun scanIdent (cs: char list) : (string * char list) =
    let
      fun loop acc [] = (String.implode (List.rev acc), [])
        | loop acc (#"-" :: c2 :: rest) =
            if Char.isAlpha c2 then loop (c2 :: #"-" :: acc) rest
            else (String.implode (List.rev acc), #"-" :: c2 :: rest)
        | loop acc (c :: rest) =
            if isIdentCont c then loop (c :: acc) rest
            else (String.implode (List.rev acc), c :: rest)
    in
      loop [] cs
    end

  fun scanDigits (cs: char list) : (string * char list) =
    let
      fun loop acc [] = (String.implode (List.rev acc), [])
        | loop acc (c :: rest) =
            if Char.isDigit c then loop (c :: acc) rest
            else (String.implode (List.rev acc), c :: rest)
    in
      loop [] cs
    end

  fun tokenize (rawInput: string) : token list =
    let
      val clean = stripAnsi rawInput
      val cs = String.explode clean
      fun lex [] acc = List.rev acc
        | lex (c :: rest) acc =
            if Char.isSpace c then
              lex rest acc
            else
              case (c :: rest) of
                #"<" :: #"-" :: #"-" :: #">" :: tail => lex tail (TOK_IFF :: acc)
              | #"<" :: #"-" :: #">" :: tail => lex tail (TOK_IFF :: acc)
              | #"-" :: #"-" :: #">" :: tail => lex tail (TOK_IMPL :: acc)
              | #"-" :: #">" :: tail => lex tail (TOK_IMPL :: acc)
              | #"=" :: #"<" :: #"=" :: tail => lex tail (TOK_LEQ_ALT :: acc)
              | #"<" :: #"=" :: tail => lex tail (TOK_LE :: acc)
              | #"!" :: #"=" :: tail => lex tail (TOK_NEQ :: acc)
              | #"c" :: #"=" :: tail => lex tail (TOK_SUB :: acc)
              | #"u" :: #"+" :: tail => lex tail (TOK_UNION_BIN :: acc)
              | #"n" :: #"+" :: tail => lex tail (TOK_INTER_BIN :: acc)
              | #"/" :: #"\\" :: tail => lex tail (TOK_AND :: acc)
              | #"\\" :: #"/" :: tail => lex tail (TOK_OR :: acc)
              | #"<" :: #"|" :: tail => lex tail (TOK_LQUOTE :: acc)
              | #"|" :: #">" :: tail => lex tail (TOK_RQUOTE :: acc)
              | #"[" :: #"|" :: tail => lex tail (TOK_LANTI :: acc)
              | #"|" :: #"]" :: tail => lex tail (TOK_RANTI :: acc)
              | #"(" :: tail => lex tail (TOK_LPAREN :: acc)
              | #")" :: tail => lex tail (TOK_RPAREN :: acc)
              | #"[" :: tail => lex tail (TOK_LBRACK :: acc)
              | #"]" :: tail => lex tail (TOK_RBRACK :: acc)
              | #"{" :: tail => lex tail (TOK_LBRACE :: acc)
              | #"}" :: tail => lex tail (TOK_RBRACE :: acc)
              | #"|" :: tail => lex tail (TOK_PIPE :: acc)
              | #"," :: tail => lex tail (TOK_COMMA :: acc)
              | #":" :: tail => lex tail (TOK_COLON :: acc)
              | #"." :: tail => lex tail (TOK_DOT :: acc)
              | #";" :: tail => lex tail (TOK_SEMI :: acc)
              | #"@" :: tail => lex tail (TOK_AT :: acc)
              | #"/" :: tail => lex tail (TOK_SLASH :: acc)
              | #"=" :: tail => lex tail (TOK_EQ :: acc)
              | #"<" :: tail => lex tail (TOK_LT :: acc)
              | #"~" :: tail => lex tail (TOK_NEG :: acc)
              | #"!" :: tail => lex tail (TOK_BANG :: acc)
              | _ =>
                  if isIdentStart c then
                    let
                      val (word, tail) = scanIdent (c :: rest)
                    in
                      case (word, tail) of
                        ("exists", #"!" :: tail2) => lex tail2 (TOK_EXISTS_UNIQ :: acc)
                      | ("in", _) => lex tail (TOK_IN :: acc)
                      | ("notin", _) => lex tail (TOK_NOTIN :: acc)
                      | ("cup", _) => lex tail (TOK_UNION_BIN :: acc)
                      | ("cap", _) => lex tail (TOK_INTER_BIN :: acc)
                      | _ => lex tail (TOK_IDENT word :: acc)
                    end
                  else if Char.isDigit c then
                    let
                      val (num, tail) = scanDigits (c :: rest)
                    in
                      lex tail (TOK_IDENT num :: acc)
                    end
                  else
                    raise AnsiiParseError ("Unexpected character in ANSII input: " ^ String.str c)
    in
      lex cs []
    end

  (* Helper constructors for MKTD1-system AST *)
  fun mkVar (s: string) : Variable =
    case s of
      "alpha" => GlobVar.valpha
    | "beta"  => GlobVar.vbeta
    | "gamma" => GlobVar.vgamma
    | "phi"   => GlobVar.vphi
    | "psi"   => GlobVar.vpsi
    | "chi"   => GlobVar.vchi
    | "Gamma" => GlobVar.vGamma
    | _       => zero_name s

  fun mkClassVar (s: string) : Class.Expression =
    EVar (mkVar s)

  fun mkTruthVar (s: string) : Truth.Expression =
    EVar (mkVar s)

  fun mkTyFromName (s: string) : Huge.Col.Expression =
    case s of
      "Class" => TClass
    | "Set" => TSet
    | "Family" => TFamily
    | "Truth" => TTruth
    | "Bool" => TBool
    | "Fm" => TTruth_Expression
    | _ => TClass

  fun mkFora (v: Variable) (ty: Huge.Col.Expression) (body: Truth.Expression) : Truth.Expression =
    EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body)))))

  fun mkExis (v: Variable) (ty: Huge.Col.Expression) (body: Truth.Expression) : Truth.Expression =
    EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body)))))

  fun mkExisUniq (v: Variable) (ty: Huge.Col.Expression) (body: Truth.Expression) : Truth.Expression =
    EInject (HP (TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body)))))

  fun mkUniq (v: Variable) (ty: Huge.Col.Expression) (body: Truth.Expression) : Truth.Expression =
    EInject (HP (TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body)))))

  (* Skip a stored-type annotation suffix: @ TypeName . Suffix ] *)
  fun skipTypeAnnotBracket (toks: token list) : token list =
    let
      fun loop [] = raise AnsiiParseError "Unclosed '[' in @ type annotation"
        | loop (TOK_RBRACK :: rest) = rest
        | loop (_ :: rest) = loop rest
    in
      loop toks
    end

  (* Parse a variable name, possibly wrapped in [v@Variable] or [v@Class.Expression] *)
  fun parseVarName (toks: token list) : (Variable * token list) =
    case toks of
      TOK_IDENT s :: rest => (mkVar s, rest)
    | TOK_LBRACK :: TOK_IDENT s :: TOK_AT :: rest =>
        (mkVar s, skipTypeAnnotBracket rest)
    | _ => raise AnsiiParseError "Expected variable identifier"

  (* Parse a type name, possibly wrapped in [Class@Type] *)
  fun parseTypeName (toks: token list) : (Huge.Col.Expression * token list) =
    case toks of
      TOK_IDENT s :: TOK_DOT :: TOK_IDENT s2 :: rest =>
        (mkTyFromName (s ^ "." ^ s2), rest)
    | TOK_IDENT s :: rest =>
        (mkTyFromName s, rest)
    | TOK_LBRACK :: TOK_IDENT s :: TOK_AT :: rest =>
        (mkTyFromName s, skipTypeAnnotBracket rest)
    | _ => (TClass, toks)

  (* Binder specification: either typed variable (v, ty) or bounded (v in Y) *)
  datatype binder_spec =
      BinderTyped of Variable * Huge.Col.Expression
    | BinderIn of Variable * Class.Expression

  (* Forward mutual recursion for Class and Truth parsers *)
  fun parseBinderSpec (toks: token list) : (binder_spec * token list) =
    case toks of
      TOK_LPAREN :: rest =>
        let
          val (v, rest1) = parseVarName rest
        in
          case rest1 of
            TOK_COLON :: rest2 =>
              let
                val (ty, rest3) = parseTypeName rest2
              in
                case rest3 of
                  TOK_RPAREN :: rest4 => (BinderTyped (v, ty), rest4)
                | _ => raise AnsiiParseError "Expected ')' after binder type annotation"
              end
          | TOK_IN :: rest2 =>
              let
                val (cls, rest3) = parseClassExpr rest2
              in
                case rest3 of
                  TOK_RPAREN :: rest4 => (BinderIn (v, cls), rest4)
                | _ => raise AnsiiParseError "Expected ')' after bounded quantifier (x in Y)"
              end
          | TOK_RPAREN :: rest2 =>
              (BinderTyped (v, TClass), rest2)
          | _ => raise AnsiiParseError "Expected ':' or 'in' or ')' in binder"
        end
    | _ =>
        let
          val (v, rest1) = parseVarName toks
        in
          case rest1 of
            TOK_COLON :: rest2 =>
              let
                val (ty, rest3) = parseTypeName rest2
              in
                (BinderTyped (v, ty), rest3)
              end
          | _ => (BinderTyped (v, TClass), rest1)
        end

  and consumeOptionalBinderSep (toks: token list) : token list =
    case toks of
      TOK_COMMA :: rest => rest
    | TOK_DOT :: rest => rest
    | _ => toks

  (* Parse one or more binder specs after forall / exists / exists! / ! *)
  and parseBinderSpecs (toks: token list) : (binder_spec list * token list) =
    let
      val (b1, rest1) = parseBinderSpec toks
      fun loop acc cur =
        case cur of
          TOK_COMMA :: tail => (List.rev acc, tail)
        | TOK_DOT :: tail => (List.rev acc, tail)
        | _ =>
            (* Check if another bare variable or (v:Type) binder immediately follows,
               Wait: in 03_printers.ML, forall(x:Class)(x=x) has (x=x) immediately after (x:Class)!
               So a following '(' is only a binder if it parses as a valid binder AND is NOT a formula!
               Wait: in 03_printers.ML, every quantifier binds a SINGLE variable per 'forall'!
               And in surface notation, multiple variables without 'forall' only occur before ','! *)
            (case cur of
               TOK_IDENT s :: _ =>
                 if s = "forall" orelse s = "exists" orelse s = "Top" orelse s = "Bot"
                    orelse s = "Tr" orelse s = "Hereditary" orelse s = "Powerful"
                    orelse s = "Pairful" orelse s = "Tight" orelse s = "Ind"
                    orelse s = "Ord" orelse s = "Card" orelse s = "Set" then
                   (List.rev acc, cur)
                 else
                   (let
                      val (bNext, afterNext) = parseBinderSpec cur
                    in
                      case afterNext of
                        TOK_COMMA :: tail2 => (List.rev (bNext :: acc), tail2)
                      | TOK_IDENT _ :: _ => loop (bNext :: acc) afterNext
                      | _ => (List.rev acc, cur)
                    end
                    handle AnsiiParseError _ => (List.rev acc, cur))
             | _ => (List.rev acc, cur))
    in
      loop [b1] rest1
    end

  and parsePrimaryClass (toks: token list) : (Class.Expression * token list) =
    case toks of
      TOK_LANTI :: TOK_IDENT "IF" :: rest =>
        let
          val (cond, rest1) = parseTruthExpr rest
          val rest2 =
            case rest1 of
              TOK_IDENT "THEN" :: r => r
            | _ => raise AnsiiParseError "Expected 'THEN' in IF-THEN-ELSE-FI"
          val (tThen, rest3) = parseClassExpr rest2
          val rest4 =
            case rest3 of
              TOK_IDENT "ELSE" :: r => r
            | _ => raise AnsiiParseError "Expected 'ELSE' in IF-THEN-ELSE-FI"
          val (tElse, rest5) = parseClassExpr rest4
        in
          case rest5 of
            TOK_IDENT "FI" :: TOK_RANTI :: rest6 =>
              (EIf (cond, tThen, tElse), rest6)
          | _ => raise AnsiiParseError "Expected 'FI|]' closing [|IF ... FI|]"
        end
    | TOK_IDENT "IF" :: rest =>
        let
          val (cond, rest1) = parseTruthExpr rest
          val rest2 =
            case rest1 of
              TOK_IDENT "THEN" :: r => r
            | _ => raise AnsiiParseError "Expected 'THEN' in IF-THEN-ELSE-FI"
          val (tThen, rest3) = parseClassExpr rest2
          val rest4 =
            case rest3 of
              TOK_IDENT "ELSE" :: r => r
            | _ => raise AnsiiParseError "Expected 'ELSE' in IF-THEN-ELSE-FI"
          val (tElse, rest5) = parseClassExpr rest4
        in
          case rest5 of
            TOK_IDENT "FI" :: rest6 =>
              (EIf (cond, tThen, tElse), rest6)
          | _ => raise AnsiiParseError "Expected 'FI' closing IF ... FI"
        end
    | TOK_LANTI :: TOK_IDENT s :: TOK_RANTI :: rest =>
        (mkClassVar s, rest)
    | TOK_LQUOTE :: rest =>
        let
          val (inner, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RQUOTE :: rest2 => (inner, rest2)
          | _ => raise AnsiiParseError "Expected '|>' closing '<|'"
        end
    | TOK_LBRACK :: rest =>
        let
          val (inner, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_AT :: rest2 => (inner, skipTypeAnnotBracket rest2)
          | _ => raise AnsiiParseError "Expected '@' inside '[...]' class annotation"
        end
    | TOK_PIPE :: rest =>
        let
          val (inner, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_PIPE :: rest2 => (EInject (HC (CpCard inner)), rest2)
          | _ => raise AnsiiParseError "Expected closing '|' for cardinality |A|"
        end
    | TOK_LBRACE :: TOK_RBRACE :: rest =>
        (CEmptySet, rest)
    | TOK_LBRACE :: rest =>
        (* Try comprehension { x | phi } first *)
        (let
           val (bspec, rest1) = parseBinderSpec rest
         in
           case (bspec, rest1) of
             (BinderTyped (v, _), TOK_PIPE :: rest2) =>
               let
                 val (phi, rest3) = parseTruthExpr rest2
               in
                 case rest3 of
                   TOK_RBRACE :: rest4 =>
                     (EInject (HC (CpKappa (Fm_LBound_id (LBound_id (LVariable_id v, phi))))), rest4)
                 | _ => raise AnsiiParseError "Expected '}' closing class comprehension {x | phi}"
               end
           | _ => raise AnsiiParseError "Not a comprehension"
         end
         handle AnsiiParseError _ =>
           let
             val (t1, rest1) = parseClassExpr rest
           in
             case rest1 of
               TOK_RBRACE :: rest2 =>
                 (EInject (HC (CpSingleton t1)), rest2)
             | TOK_COMMA :: rest2 =>
                 let
                   val (t2, rest3) = parseClassExpr rest2
                 in
                   case rest3 of
                     TOK_RBRACE :: rest4 =>
                       (EInject (HC (CpUPair (t1, t2))), rest4)
                   | _ => raise AnsiiParseError "Expected '}' closing unordered pair {a, b}"
                 end
             | _ => raise AnsiiParseError "Expected '}' or ',' inside '{...}'"
           end)
    | TOK_LPAREN :: TOK_IDENT "IF" :: rest =>
        let
          val (cond, rest1) = parseTruthExpr rest
          val rest2 =
            case rest1 of
              TOK_IDENT "THEN" :: r => r
            | _ => raise AnsiiParseError "Expected 'THEN' in (IF ... FI)"
          val (tThen, rest3) = parseClassExpr rest2
          val rest4 =
            case rest3 of
              TOK_IDENT "ELSE" :: r => r
            | _ => raise AnsiiParseError "Expected 'ELSE' in (IF ... FI)"
          val (tElse, rest5) = parseClassExpr rest4
        in
          case rest5 of
            TOK_IDENT "FI" :: TOK_RPAREN :: rest6 =>
              (EIf (cond, tThen, tElse), rest6)
          | _ => raise AnsiiParseError "Expected 'FI)' closing (IF ... FI)"
        end
    | TOK_LPAREN :: rest =>
        let
          val (t1, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_COMMA :: rest2 =>
              let
                val (t2, rest3) = parseClassExpr rest2
              in
                case rest3 of
                  TOK_RPAREN :: rest4 =>
                    (EInject (HC (CpOPair (t1, t2))), rest4)
                | _ => raise AnsiiParseError "Expected ')' closing ordered pair (a, b)"
              end
          | TOK_COLON :: rest2 =>
              let
                val (_, rest3) = parseTypeName rest2
              in
                case rest3 of
                  TOK_RPAREN :: rest4 => (t1, rest4)
                | _ => raise AnsiiParseError "Expected ')' closing typed class expression"
              end
          | TOK_RPAREN :: rest2 =>
              (t1, rest2)
          | _ => raise AnsiiParseError "Expected ')' or ',' in parenthesized class expression"
        end
    | TOK_IDENT "EmptySet" :: rest => (CEmptySet, rest)
    | TOK_IDENT "0" :: rest => (CEmptySet, rest)
    | TOK_IDENT "V" :: rest => (CSets, rest)
    | TOK_IDENT "Sets" :: rest => (CSets, rest)
    | TOK_IDENT "On" :: rest => (EInject (HC CpOn), rest)
    | TOK_IDENT "omega" :: rest => (EInject (HC CpOmega), rest)
    | TOK_IDENT "c" :: rest => (EInject (HC Cpc), rest)
    | TOK_IDENT "Dom" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (HC (CpDom t)), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Dom("
        end
    | TOK_IDENT "Power" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (HC (CpPower t)), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Power("
        end
    | TOK_IDENT "Pow" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (HC (CpPower t)), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Pow("
        end
    | TOK_IDENT "Union" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (HC (CpUnion t)), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Union("
        end
    | TOK_IDENT "Union" :: rest =>
        let
          val (t, rest1) = parsePostfixClass rest
        in
          (EInject (HC (CpUnion t)), rest1)
        end
    | TOK_IDENT "Inter" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (HC (CpInter t)), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Inter("
        end
    | TOK_IDENT "Inter" :: rest =>
        let
          val (t, rest1) = parsePostfixClass rest
        in
          (EInject (HC (CpInter t)), rest1)
        end
    | TOK_IDENT "eps" :: rest =>
        let
          val (bspec, rest1) = parseBinderSpec rest
          val v =
            case bspec of
              BinderTyped (v0, _) => v0
            | BinderIn (v0, _) => v0
          val rest2 = consumeOptionalBinderSep rest1
          val (phi, rest3) = parseTruthExpr rest2
        in
          (EInject (HC (CpEps (Fm_LBound_id (LBound_id (LVariable_id v, phi))))), rest3)
        end
    | TOK_IDENT "iota" :: rest =>
        let
          val (bspec, rest1) = parseBinderSpec rest
          val v =
            case bspec of
              BinderTyped (v0, _) => v0
            | BinderIn (v0, _) => v0
          val rest2 = consumeOptionalBinderSep rest1
          val (phi, rest3) = parseTruthExpr rest2
        in
          (EInject (HC (CpIota (Fm_LBound_id (LBound_id (LVariable_id v, phi))))), rest3)
        end
    | TOK_IDENT s :: rest =>
        if s = "THEN" orelse s = "ELSE" orelse s = "FI"
           orelse s = "set" orelse s = "proper" orelse s = "universe"
           orelse s = "singleton" orelse s = "family" orelse s = "function"
           orelse s = "class-function" orelse s = "injective" orelse s = "set-valued"
           orelse s = "concentrated" orelse s = "flat" orelse s = "transitive" then
          raise AnsiiParseError ("Reserved keyword '" ^ s ^ "' cannot be a class variable")
        else
          (mkClassVar s, rest)
    | _ => raise AnsiiParseError "Expected class expression"

  and parsePostfixClass (toks: token list) : (Class.Expression * token list) =
    let
      val (base, rest) = parsePrimaryClass toks
      fun loop acc cur =
        case cur of
          TOK_LBRACK :: tail =>
            (* Check if [arg] is image t1[t2] and not [x@Type] *)
            (let
               val (arg, tail1) = parseClassExpr tail
             in
               case tail1 of
                 TOK_RBRACK :: tail2 =>
                   loop (EInject (HC (CpImage (acc, arg)))) tail2
               | _ => (acc, cur)
             end
             handle AnsiiParseError _ => (acc, cur))
        | TOK_LPAREN :: tail =>
            (* Function application / value-of t1(t2) *)
            (let
               val (arg, tail1) = parseClassExpr tail
             in
               case tail1 of
                 TOK_RPAREN :: tail2 =>
                   loop (EInject (HC (CpValOf (acc, arg)))) tail2
               | _ => (acc, cur)
             end
             handle AnsiiParseError _ => (acc, cur))
        | _ => (acc, cur)
    in
      loop base rest
    end

  and parseClassExpr (toks: token list) : (Class.Expression * token list) =
    let
      val (lhs, rest) = parsePostfixClass toks
      fun loop acc cur =
        case cur of
          TOK_UNION_BIN :: tail =>
            let
              val (rhs, tail1) = parsePostfixClass tail
            in
              loop (EInject (HC (CpBinUnion (acc, rhs)))) tail1
            end
        | TOK_INTER_BIN :: tail =>
            let
              val (rhs, tail1) = parsePostfixClass tail
            in
              loop (EInject (HC (CpBinInter (acc, rhs)))) tail1
            end
        | _ => (acc, cur)
    in
      loop lhs rest
    end

  (* Try parsing a class relation (t1 = t2, t1 in t2, t1 notin t2, t1 c= t2, t1 C t2, t1 < t2, t1 <= t2, t1 =<= t2)
     or postfix predicate (t set, t proper, t universe, t singleton, t family, t function, etc.) *)
  and parseClassRelOrPostfix (toks: token list) : (Truth.Expression * token list) =
    let
      val (t1, rest1) = parseClassExpr toks
    in
      case rest1 of
        TOK_EQ :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpEq (t1, t2))), rest3) end
      | TOK_NEQ :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpNeg (EInject (HP (TpEq (t1, t2)))))), rest3) end
      | TOK_IN :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpIn (t1, t2))), rest3) end
      | TOK_NOTIN :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpNeg (EInject (HP (TpIn (t1, t2)))))), rest3) end
      | TOK_SUB :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpSub (t1, t2))), rest3) end
      | TOK_IDENT "C" :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpSub (t1, t2))), rest3) end
      | TOK_LT :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpLess (t1, t2))), rest3) end
      | TOK_LE :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpLessEq (t1, t2))), rest3) end
      | TOK_LEQ_ALT :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpLessEq (t1, t2))), rest3) end
      | TOK_IDENT "set" :: rest2 =>
          (EInject (HP (TpSet t1)), rest2)
      | TOK_IDENT "proper" :: rest2 =>
          (EInject (HP (TpProper t1)), rest2)
      | TOK_IDENT "universe" :: rest2 =>
          (EInject (HP (TpUniverse t1)), rest2)
      | TOK_IDENT "singleton" :: rest2 =>
          (EInject (HP (TpSingleton t1)), rest2)
      | TOK_IDENT "family" :: rest2 =>
          (EInject (HP (TpFamily t1)), rest2)
      | TOK_IDENT "function" :: rest2 =>
          (EInject (HP (TpFunc t1)), rest2)
      | TOK_IDENT "class-function" :: rest2 =>
          (EInject (HP (TpClassFunc t1)), rest2)
      | TOK_IDENT "injective" :: rest2 =>
          (EInject (HP (TpInjective t1)), rest2)
      | TOK_IDENT "set-valued" :: rest2 =>
          (EInject (HP (TpSetValued t1)), rest2)
      | TOK_IDENT "transitive" :: rest2 =>
          (EInject (HP (TpTrans t1)), rest2)
      | TOK_IDENT "Hereditary" :: rest2 =>
          (EInject (HP (TpHereditary t1)), rest2)
      | TOK_IDENT "Powerful" :: rest2 =>
          (EInject (HP (TpPowerful t1)), rest2)
      | TOK_IDENT "Pairful" :: rest2 =>
          (EInject (HP (TpPairful t1)), rest2)
      | TOK_IDENT "Tight" :: rest2 =>
          (EInject (HP (TpTight t1)), rest2)
      | TOK_IDENT "Ind" :: rest2 =>
          (EInject (HP (TpInd t1)), rest2)
      | TOK_IDENT "concentrated" :: TOK_IDENT "set" :: TOK_IDENT "values" :: rest2 =>
          (EInject (HP (TpConcentrated t1)), rest2)
      | TOK_IDENT "flat" :: TOK_IDENT "proper" :: TOK_IDENT "values" :: rest2 =>
          (EInject (HP (TpFlat t1)), rest2)
      | _ => raise AnsiiParseError "Not a class relation or postfix predicate"
    end

  and applyBinderSpecs (maker: Variable -> Huge.Col.Expression -> Truth.Expression -> Truth.Expression)
                       (isExistential: bool)
                       (specs: binder_spec list)
                       (body: Truth.Expression) : Truth.Expression =
    List.foldr
      (fn (spec, acc) =>
         case spec of
           BinderTyped (v, ty) => maker v ty acc
         | BinderIn (v, cls) =>
             if isExistential then
               mkExis v TClass (EInject (HP (TpAnd (EInject (HP (TpIn (EVar v, cls))), acc))))
             else
               mkFora v TClass (EInject (HP (TpImpl (EInject (HP (TpIn (EVar v, cls))), acc)))))
      body
      specs

  and parsePrefixOrAtomTruth (toks: token list) : (Truth.Expression * token list) =
    case toks of
      TOK_NEG :: rest =>
        let
          val (sub, rest1) = parsePrefixOrAtomTruth rest
        in
          (EInject (HP (TpNeg sub)), rest1)
        end
    | TOK_IDENT "forall" :: rest =>
        let
          val (specs, rest1) = parseBinderSpecs rest
          val (body, rest2) = parseTruthExpr rest1
        in
          (applyBinderSpecs mkFora false specs body, rest2)
        end
    | TOK_IDENT "exists" :: rest =>
        let
          val (specs, rest1) = parseBinderSpecs rest
          val (body, rest2) = parseTruthExpr rest1
        in
          (applyBinderSpecs mkExis true specs body, rest2)
        end
    | TOK_EXISTS_UNIQ :: rest =>
        let
          val (specs, rest1) = parseBinderSpecs rest
          val (body, rest2) = parseTruthExpr rest1
        in
          (applyBinderSpecs mkExisUniq false specs body, rest2)
        end
    | TOK_BANG :: rest =>
        let
          val (specs, rest1) = parseBinderSpecs rest
          val (body, rest2) = parseTruthExpr rest1
        in
          (applyBinderSpecs mkUniq false specs body, rest2)
        end
    | TOK_IDENT "Tr" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpTrans t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Tr("
        end
    | TOK_IDENT "Hereditary" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpHereditary t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Hereditary("
        end
    | TOK_IDENT "Powerful" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpPowerful t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Powerful("
        end
    | TOK_IDENT "Pairful" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpPairful t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Pairful("
        end
    | TOK_IDENT "Tight" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpTight t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Tight("
        end
    | TOK_IDENT "Ind" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpInd t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Ind("
        end
    | TOK_IDENT "Ord" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpOrd t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Ord("
        end
    | TOK_IDENT "Card" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpCard t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Card("
        end
    | TOK_IDENT "Set" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpSet t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Set("
        end
    | TOK_IDENT "isSet" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpSet t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after isSet("
        end
    | TOK_IDENT "ProperClass" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpProper t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after ProperClass("
        end
    | TOK_IDENT "universe" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpUniverse t)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after universe("
        end
    | TOK_IDENT "Closure" :: TOK_LPAREN :: rest =>
        let val (f, r1) = parseTruthExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HP (TpClosure f)), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Closure("
        end
    | TOK_LPAREN :: rest =>
        (* Try parenthesized class relation/postfix predicate (e.g. (x in Y), (A = B), (X set)) first *)
        (let
           val (relFm, rest1) = parseClassRelOrPostfix rest
         in
           case rest1 of
             TOK_RPAREN :: rest2 => (relFm, rest2)
           | _ => raise AnsiiParseError "Not a simple parenthesized relation"
         end
         handle AnsiiParseError _ =>
           let
             val (innerFm, rest1) = parseTruthExpr rest
           in
             case rest1 of
               TOK_COLON :: rest2 =>
                 let val (_, rest3) = parseTypeName rest2 in
                   case rest3 of
                     TOK_RPAREN :: rest4 => (innerFm, rest4)
                   | _ => raise AnsiiParseError "Expected ')' after formula type annotation"
                 end
             | TOK_RPAREN :: rest2 => (innerFm, rest2)
             | _ => raise AnsiiParseError "Expected ')' closing parenthesized formula"
           end)
    | TOK_LQUOTE :: rest =>
        let val (innerFm, rest1) = parseTruthExpr rest in
          case rest1 of
            TOK_RQUOTE :: rest2 => (innerFm, rest2)
          | _ => raise AnsiiParseError "Expected '|>' closing '<|'"
        end
    | TOK_LBRACK :: rest =>
        (parseClassRelOrPostfix toks
         handle AnsiiParseError _ =>
           let val (innerFm, rest1) = parseTruthExpr rest in
             case rest1 of
               TOK_AT :: rest2 => (innerFm, skipTypeAnnotBracket rest2)
             | _ => raise AnsiiParseError "Expected '@' in '[...]' formula annotation"
           end)
    | TOK_LANTI :: TOK_IDENT s :: TOK_RANTI :: rest =>
        (parseClassRelOrPostfix toks
         handle AnsiiParseError _ => (mkTruthVar s, rest))
    | _ =>
        (* Try unparenthesized class relation or postfix predicate first, then constants/variables *)
        (parseClassRelOrPostfix toks
         handle AnsiiParseError _ =>
           case toks of
             TOK_IDENT "Top" :: rest => (FTop, rest)
           | TOK_IDENT "T" :: rest => (FTop, rest)
           | TOK_IDENT "Bot" :: rest => (FBot, rest)
           | TOK_IDENT "F" :: rest => (FBot, rest)
           | TOK_IDENT s :: rest => (mkTruthVar s, rest)
           | _ => raise AnsiiParseError "Expected atomic formula")

  and parseAndTruth (toks: token list) : (Truth.Expression * token list) =
    let
      val (lhs, rest) = parsePrefixOrAtomTruth toks
    in
      case rest of
        TOK_AND :: tail =>
          let val (rhs, tail1) = parseAndTruth tail
          in (EInject (HP (TpAnd (lhs, rhs))), tail1) end
      | _ => (lhs, rest)
    end

  and parseOrTruth (toks: token list) : (Truth.Expression * token list) =
    let
      val (lhs, rest) = parseAndTruth toks
    in
      case rest of
        TOK_OR :: tail =>
          let val (rhs, tail1) = parseOrTruth tail
          in (EInject (HP (TpOr (lhs, rhs))), tail1) end
      | _ => (lhs, rest)
    end

  and parseImplTruth (toks: token list) : (Truth.Expression * token list) =
    let
      val (lhs, rest) = parseOrTruth toks
    in
      case rest of
        TOK_IMPL :: tail =>
          let val (rhs, tail1) = parseImplTruth tail
          in (EInject (HP (TpImpl (lhs, rhs))), tail1) end
      | _ => (lhs, rest)
    end

  and parseIffTruth (toks: token list) : (Truth.Expression * token list) =
    let
      val (lhs, rest) = parseImplTruth toks
    in
      case rest of
        TOK_IFF :: tail =>
          let val (rhs, tail1) = parseIffTruth tail
          in (EInject (HP (TpIff (lhs, rhs))), tail1) end
      | _ => (lhs, rest)
    end

  and parseTruthExpr (toks: token list) : (Truth.Expression * token list) =
    parseIffTruth toks

  fun parseClassExpression (s: string) : Class.Expression =
    let
      val toks = tokenize s
      val (cls, rest) = parseClassExpr toks
    in
      case rest of
        [] => cls
      | tok :: _ =>
          raise AnsiiParseError ("Unconsumed token after Class.Expression: " ^ tokenToString tok)
    end

  fun parseClassExpre (s: string) : Class.Expre =
    case parseClassExpression s of
      EInject hc => hc
    | _ => raise AnsiiParseError "Parsed Class.Expression is a variable/meta-expression, not EInject(Class.Expre)"

  fun parseTruthExpression (s: string) : Truth.Expression =
    let
      val toks = tokenize s
      val (fm, rest) = parseTruthExpr toks
    in
      case rest of
        [] => fm
      | tok :: _ =>
          raise AnsiiParseError ("Unconsumed token after Truth.Expression: " ^ tokenToString tok)
    end

  fun parseTruthExpre (s: string) : Truth.Expre =
    case parseTruthExpression s of
      EInject hp => hp
    | _ => raise AnsiiParseError "Parsed Truth.Expression is a variable/meta-expression, not EInject(Truth.Expre)"

  fun parseFmExpre (s: string) : Fm_Expre =
    HQuote (parseTruthExpression s)

  fun strReplace (pat: string) (rep: string) (s: string) : string =
    let
      val plen = String.size pat
      val slen = String.size s
      fun loop i acc =
        if i > slen - plen then
          String.concat (List.rev (String.substring (s, i, slen - i) :: acc))
        else if String.substring (s, i, plen) = pat then
          loop (i + plen) (rep :: acc)
        else
          loop (i + 1) (String.str (String.sub (s, i)) :: acc)
    in
      if plen = 0 then s else loop 0 []
    end

  fun collapseDoubleSpaces (s: string) : string =
    if String.isSubstring "  " s then
      collapseDoubleSpaces (strReplace "  " " " s)
    else s

  val ansiiReplacements : (string * string) list = [
    (sIfDep, "if_dep"),
    (sTe, "T_e"),
    (st1, "t_1"),
    (st2, "t_2"),
    (sCode, "^code"),
    (sISigma1, "ISigma_1"),
    (sSigma1, "Sigma_1"),
    ((gGreekSmallMu ^ "_Variable"), "mu_Variable"),
    ((gGreekSmallMu ^ "_Nat"), "mu_Nat"),
    ((gGreekSmallMu ^ "_A"), "mu_A"),
    ((gGreekSmallMu ^ "_" ^ gGreekSmallRho), "mu_rho"),
    ((gGreekSmallMu ^ "^val_" ^ gGreekSmallRho), "mu_val_rho"),
    (("Val_" ^ gGreekSmallRho), "Val_rho"),
    ((gThereExists ^ "! "), "exists! "),
    ((gThereExists ^ "!"), "exists! "),
    ((gEmDash ^ gRightwardsArrow), " --> "),
    (("-" ^ gRightwardsArrow), " --> "),
    (gLongRightwardsArrow, " --> "),
    (gRightwardsDoubleArrow, " --> "),
    (gLeftwardsDoubleArrow, " <-- "),
    (gLongLeftwardsDoubleArrow, " <-- "),
    ((gEmDash ^ gLeftwardsArrowFromBar), " <-- "),
    ((gLeftwardsArrowFromBar ^ "-"), " <-- "),
    ((gLeftwardsArrow ^ gRightwardsArrow), " <--> "),
    (gLongLeftRightArrow, " <--> "),
    (gLeftRightDoubleArrow, " <--> "),
    (gLeftRightArrow, " <-> "),
    (gRightwardsArrow, " -> "),
    (gLeftwardsArrowFromBar, " <- "),
    (gRightwardsArrowWithHook, "Emb"),
    (gMathDoubleStruckDigitOne, "Unit"),
    (gMathDoubleStruckDigitZero, "Void"),
    (gMathSansSerifItalicCapT, "Tau"),
    (gMathSansSerifItalicSmallJ, "Tau"),
    (gMathScriptCapT, "Tau"),
    (gMathSansSerifItalicCapF, "Fau"),
    (gScriptCapF, "Fau"),
    (gMathSansSerifItalicCapE, "Eau"),
    (gScriptCapE, "Eau"),
    (gMathSansSerifItalicCapW, "W"),
    (gMathScriptCapW, "W"),
    (gMathScriptCapV, "V"),
    (gMathScriptCapP, "Power"),
    (gMathBoldSmallAlpha, "alpha"),
    (gMathBoldSmallBeta, "beta"),
    (gMathBoldSmallGamma, "gamma"),
    (gMathBoldSmallDelta, "delta"),
    (gMathBoldSmallPhi, "phi"),
    (gMathBoldSmallPsi, "psi"),
    (gMathBoldSmallChi, "chi"),
    (gMathLeftWhiteSquareBracket, "[| "),
    (gMathRightWhiteSquareBracket, " |]"),
    (gLeftWhiteCurlyBracket, "{| "),
    (gRightWhiteCurlyBracket, " |}"),
    (gZNotationLeftImageBracket, "(|| "),
    (gZNotationRightImageBracket, " ||)"),
    (gMathLeftDoubleAngleBracket, "<< "),
    (gMathRightDoubleAngleBracket, " >>"),
    (gSingleLeftPointingAngleQuotationMark, "<| "),
    (gSingleRightPointingAngleQuotationMark, " |>"),
    (gMathLeftAngleBracket, "<"),
    (gMathRightAngleBracket, ">"),
    (gMultiplicationSign, " * "),
    (gLogicalAnd, " /\\ "),
    (gLogicalOr, " \\/ "),
    (gUpTack, "F"),
    (gDownTack, "T"),
    ((gForAll ^ " "), "forall "),
    (gForAll, "forall "),
    ((gThereExists ^ " "), "exists "),
    (gThereExists, "exists "),
    ((" " ^ gElementOf ^ " "), " in "),
    ((" " ^ gElementOf), " in "),
    ((gElementOf ^ " "), " in "),
    (gElementOf, " in "),
    ((" " ^ gNotAnElementOf ^ " "), " notin "),
    ((" " ^ gNotAnElementOf), " notin "),
    ((gNotAnElementOf ^ " "), " notin "),
    (gNotAnElementOf, " notin "),
    (gSubsetOfOrEqualTo, " c= "),
    (gEmptySet, "EmptySet"),
    (gNAryUnion, "Union"),
    (gNAryIntersection, "Inter"),
    (gUnion, " u+ "),
    (gIntersection, " n+ "),
    (gRightTack, "|-"),
    (gAssertion, "|-"),
    (gPrecedesAboveSingleLineEqualsSign, " =<= "),
    (gPrecedesOrEqualTo, " <= "),
    (gPrecedes, " < "),
    (gIdenticalTo, " === "),
    (gNotEqualTo, " != "),
    (gGreekCapGamma, "Gamma"),
    ((gGreekCapSigma ^ " "), "Sigma"),
    (gGreekCapSigma, "Sigma"),
    ((gGreekCapPi ^ " "), "Pi"),
    (gGreekCapPi, "Pi"),
    ((gGreekSmallLamda ^ " "), "fn"),
    (gGreekSmallLamda, "fn"),
    ((gGreekSmallIota ^ " "), "iota "),
    (gGreekSmallIota, "iota "),
    ((gGreekSmallTau ^ " "), "tau "),
    (gGreekSmallTau, "tau "),
    ((gGreekSmallEpsilon ^ " "), "eps "),
    (gGreekSmallEpsilon, "eps "),
    ((gLatinSmallOpenE ^ " "), "eps "),
    (gLatinSmallOpenE, "eps "),
    ((gGreekSmallEpsilon ^ " "), "eps "),
    (gGreekSmallEpsilon, "eps "),
    ((gGreekSmallKappa ^ " "), "kappa "),
    (gGreekSmallKappa, "kappa "),
    (gGreekSmallOmega, "omega"),
    (gGreekSmallRho, "rho"),
    (gNotSign, "~")
  ]

  fun unicodeToAnsii (s: string) : string =
    let
      val noAnsi = stripAnsi s
      val replaced = List.foldl (fn ((pat, rep), acc) => strReplace pat rep acc) noAnsi ansiiReplacements
    in
      collapseDoubleSpaces replaced
    end

  (* Colorless ANSII Printers (saving and restoring show_types & color state) *)
  fun printAnsiiClass (c: Class.Expression) : string =
    let
      val savedShowTypes = !show_types
      val _ = show_types := false
      val raw = Class.Expression.dStr dStr_init c
      val _ = show_types := savedShowTypes
    in
      unicodeToAnsii raw
    end

  fun printAnsiiTruth (f: Truth.Expression) : string =
    let
      val savedShowTypes = !show_types
      val _ = show_types := false
      val raw = Truth.Expression.dStr dStr_init f
      val _ = show_types := savedShowTypes
    in
      unicodeToAnsii raw
    end

  (* Alpha-equivalence checker on Class.Expression and Truth.Expression *)
  fun lookupVarPair ([] : (Variable * Variable) list) (v1: Variable) (v2: Variable) : bool =
        Variable_eq v1 v2
    | lookupVarPair ((b1, b2) :: rest) v1 v2 =
        if Variable_eq v1 b1 andalso Variable_eq v2 b2 then true
        else if Variable_eq v1 b1 orelse Variable_eq v2 b2 then false
        else lookupVarPair rest v1 v2

  fun alphaEqClassEnv (env: (Variable * Variable) list)
                      (c1: Class.Expression, c2: Class.Expression) : bool =
    case (c1, c2) of
      (EVar v1, EVar v2) => lookupVarPair env v1 v2
    | (EInject (HC hc1), EInject (HC hc2)) =>
        (case (hc1, hc2) of
           (Cpc, Cpc) => true
         | (CpEmptySet, CpEmptySet) => true
         | (CpSets, CpSets) => true
         | (CpOn, CpOn) => true
         | (CpOmega, CpOmega) => true
         | (CpSingleton a1, CpSingleton a2) => alphaEqClassEnv env (a1, a2)
         | (CpDom a1, CpDom a2) => alphaEqClassEnv env (a1, a2)
         | (CpPower a1, CpPower a2) => alphaEqClassEnv env (a1, a2)
         | (CpUnion a1, CpUnion a2) => alphaEqClassEnv env (a1, a2)
         | (CpInter a1, CpInter a2) => alphaEqClassEnv env (a1, a2)
         | (CpCard a1, CpCard a2) => alphaEqClassEnv env (a1, a2)
         | (CpBinUnion (a1, b1), CpBinUnion (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (CpBinInter (a1, b1), CpBinInter (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (CpImage (a1, b1), CpImage (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (CpUPair (a1, b1), CpUPair (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (CpOPair (a1, b1), CpOPair (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (CpValOf (a1, b1), CpValOf (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (CpKappa (Fm_LBound_id (LBound_id (LVariable_id v1, f1))),
            CpKappa (Fm_LBound_id (LBound_id (LVariable_id v2, f2)))) =>
             alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         | (CpEps (Fm_LBound_id (LBound_id (LVariable_id v1, f1))),
            CpEps (Fm_LBound_id (LBound_id (LVariable_id v2, f2)))) =>
             alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         | (CpIota (Fm_LBound_id (LBound_id (LVariable_id v1, f1))),
            CpIota (Fm_LBound_id (LBound_id (LVariable_id v2, f2)))) =>
             alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         | _ => c1 = c2)
    | (EIf (p1, a1, b1), EIf (p2, a2, b2)) =>
        alphaEqTruthEnv env (p1, p2) andalso
        alphaEqClassEnv env (a1, a2) andalso
        alphaEqClassEnv env (b1, b2)
    | _ => c1 = c2

  and alphaEqTruthEnv (env: (Variable * Variable) list)
                      (f1: Truth.Expression, f2: Truth.Expression) : bool =
    case (f1, f2) of
      (EVar v1, EVar v2) => lookupVarPair env v1 v2
    | (EInject (HP hp1), EInject (HP hp2)) =>
        (case (hp1, hp2) of
           (TpBot, TpBot) => true
         | (TpTop, TpTop) => true
         | (TpNeg a1, TpNeg a2) => alphaEqTruthEnv env (a1, a2)
         | (TpImpl (a1, b1), TpImpl (a2, b2)) =>
             alphaEqTruthEnv env (a1, a2) andalso alphaEqTruthEnv env (b1, b2)
         | (TpIff (a1, b1), TpIff (a2, b2)) =>
             alphaEqTruthEnv env (a1, a2) andalso alphaEqTruthEnv env (b1, b2)
         | (TpAnd (a1, b1), TpAnd (a2, b2)) =>
             alphaEqTruthEnv env (a1, a2) andalso alphaEqTruthEnv env (b1, b2)
         | (TpOr (a1, b1), TpOr (a2, b2)) =>
             alphaEqTruthEnv env (a1, a2) andalso alphaEqTruthEnv env (b1, b2)
         | (TpEq (a1, b1), TpEq (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (TpIn (a1, b1), TpIn (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (TpSub (a1, b1), TpSub (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (TpLess (a1, b1), TpLess (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (TpLessEq (a1, b1), TpLessEq (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         | (TpSet a1, TpSet a2) => alphaEqClassEnv env (a1, a2)
         | (TpProper a1, TpProper a2) => alphaEqClassEnv env (a1, a2)
         | (TpUniverse a1, TpUniverse a2) => alphaEqClassEnv env (a1, a2)
         | (TpTrans a1, TpTrans a2) => alphaEqClassEnv env (a1, a2)
         | (TpHereditary a1, TpHereditary a2) => alphaEqClassEnv env (a1, a2)
         | (TpPowerful a1, TpPowerful a2) => alphaEqClassEnv env (a1, a2)
         | (TpPairful a1, TpPairful a2) => alphaEqClassEnv env (a1, a2)
         | (TpTight a1, TpTight a2) => alphaEqClassEnv env (a1, a2)
         | (TpInd a1, TpInd a2) => alphaEqClassEnv env (a1, a2)
         | (TpOrd a1, TpOrd a2) => alphaEqClassEnv env (a1, a2)
         | (TpCard a1, TpCard a2) => alphaEqClassEnv env (a1, a2)
         | (TpSingleton a1, TpSingleton a2) => alphaEqClassEnv env (a1, a2)
         | (TpConcentrated a1, TpConcentrated a2) => alphaEqClassEnv env (a1, a2)
         | (TpFlat a1, TpFlat a2) => alphaEqClassEnv env (a1, a2)
         | (TpFamily a1, TpFamily a2) => alphaEqClassEnv env (a1, a2)
         | (TpSetValued a1, TpSetValued a2) => alphaEqClassEnv env (a1, a2)
         | (TpInjective a1, TpInjective a2) => alphaEqClassEnv env (a1, a2)
         | (TpClassFunc a1, TpClassFunc a2) => alphaEqClassEnv env (a1, a2)
         | (TpFunc a1, TpFunc a2) => alphaEqClassEnv env (a1, a2)
         | (TpClosure a1, TpClosure a2) => alphaEqTruthEnv env (a1, a2)
         | (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             (ty1 = ty2) andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             (ty1 = ty2) andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | (TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             (ty1 = ty2) andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | (TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             (ty1 = ty2) andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | _ => f1 = f2)
    | _ => f1 = f2

  fun alphaEqClass (c1: Class.Expression, c2: Class.Expression) : bool =
    alphaEqClassEnv [] (c1, c2)

  fun alphaEqTruth (f1: Truth.Expression, f2: Truth.Expression) : bool =
    alphaEqTruthEnv [] (f1, f2)

end;
