(**
  set_theory_prover/program/mktd1/ansii_parser.ML
  Colorless ANSII Formula & Class Expression Lexer, Recursive-Descent Parser,
  Formatter, and Alpha-Equivalence Engine for MKTD1-system (MKTD1-framework, MKTD1-theory).

  (by AGENTS.md principle 7: SML portable between Poly/ML and CakeML)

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

  val declareOperator : string * bool * int -> unit
  val declarePredicate : string * bool * int -> unit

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
            if c = c_esc then skipCSI rest else c :: strip (#"[" :: rest)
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

  (* [WHY] Defined class operators (CpSymbol) and predicates (TpSymbol) registered by
     06_definitions.ML, universe_definitions.ML or a .mktd1 definition declaration (#8480). *)
  val declaredOperators : (string * bool * int) list ref = ref []
  val declaredPredicates : (string * bool * int) list ref = ref []
  fun declareOperator entry =
    if List.exists (fn e => e = entry) (!declaredOperators) then ()
    else declaredOperators := entry :: !declaredOperators
  fun declarePredicate entry =
    if List.exists (fn e => e = entry) (!declaredPredicates) then ()
    else declaredPredicates := entry :: !declaredPredicates
  fun findOp (s, inf) = List.find (fn (n, i, _) => n = s andalso i = inf) (!declaredOperators)
  fun findPred (s, inf) = List.find (fn (n, i, _) => n = s andalso i = inf) (!declaredPredicates)
  fun isDeclaredAffix s =
    Option.isSome (findOp (s, true)) orelse Option.isSome (findPred (s, true))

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
    EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body)))))

  fun mkUniq (v: Variable) (ty: Huge.Col.Expression) (body: Truth.Expression) : Truth.Expression =
    EInject (HP (TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body)))))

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

  and parseClassArgument (TOK_LPAREN :: rest) =
        (case parseClassExpr rest of
             (arg, TOK_RPAREN :: tail) => (arg, tail)
           | _ => raise AnsiiParseError "Expected ')' after class argument")
    | parseClassArgument _ = raise AnsiiParseError "Expected a parenthesized class argument"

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
            TOK_PIPE :: rest2 => (EInject (CHCard inner), rest2)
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
                     (EInject (HC (CpKappa (ClassBound v phi))), rest4)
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
                 (EInject (CHSingleton t1), rest2)
             | TOK_COMMA :: rest2 =>
                 let
                   val (t2, rest3) = parseClassExpr rest2
                 in
                   case rest3 of
                     TOK_RBRACE :: rest4 =>
                       (EInject (CHUPair (t1, t2)), rest4)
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
                    (EInject (CHOPair (t1, t2)), rest4)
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
    | TOK_IDENT "On" :: rest => (EInject (CHOn), rest)
    | TOK_IDENT "omega" :: rest => (EInject (CHOmega), rest)
    | TOK_IDENT "Dom" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (CHDom t), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Dom("
        end
    | TOK_IDENT "pr" :: rest =>
        let val (tag, more) = parseClassArgument rest
            val (graph, tail) = parseClassArgument more
        in (EInject (CHSymClass "pr" [tag, graph]), tail) end
    | TOK_IDENT "pr1" :: rest =>
        let val (graph, tail) = parseClassArgument rest in (CPr1 graph, tail) end
    | TOK_IDENT "pr2" :: rest =>
        let val (graph, tail) = parseClassArgument rest in (CPr2 graph, tail) end
    | TOK_IDENT "TaggedElement" :: TOK_LPAREN :: rest =>
        (case parseClassExpr rest of
             (x, TOK_COMMA :: more) =>
               (case parseClassExpr more of
                    (tag, TOK_RPAREN :: tail) => (EInject (CHSymClass "TaggedElement" [x, tag]), tail)
                  | _ => raise AnsiiParseError "Expected ')' after TaggedElement arguments")
           | _ => raise AnsiiParseError "Expected two TaggedElement arguments")
    (* the Kuratowski pair, as printAnsiiClass writes it (def_kuratowski_pair) *)
    | TOK_IDENT "opairK" :: TOK_LPAREN :: rest =>
        (case parseClassExpr rest of
             (a, TOK_COMMA :: more) =>
               (case parseClassExpr more of
                    (b, TOK_RPAREN :: tail) => (COPairKuratowski (a, b), tail)
                  | _ => raise AnsiiParseError "Expected ')' after opairK arguments")
           | _ => raise AnsiiParseError "Expected two opairK arguments")
    | TOK_IDENT "Power" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (CHPower t), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Power("
        end
    | TOK_IDENT "Pow" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (CHPower t), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Pow("
        end
    | TOK_IDENT "Union" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (CHUnion t), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Union("
        end
    | TOK_IDENT "Union" :: rest =>
        let
          val (t, rest1) = parsePostfixClass rest
        in
          (EInject (CHUnion t), rest1)
        end
    | TOK_IDENT "Inter" :: TOK_LPAREN :: rest =>
        let
          val (t, rest1) = parseClassExpr rest
        in
          case rest1 of
            TOK_RPAREN :: rest2 => (EInject (CHInter t), rest2)
          | _ => raise AnsiiParseError "Expected ')' after Inter("
        end
    | TOK_IDENT "Inter" :: rest =>
        let
          val (t, rest1) = parsePostfixClass rest
        in
          (EInject (CHInter t), rest1)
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
          (EInject (HC (CpEps (ClassBound v phi))), rest3)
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
          (EInject (HC (CpBinder ("Description", (ClassBound v phi)))), rest3)
        end
    | TOK_IDENT s :: TOK_LPAREN :: rest =>
        (case findOp (s, false) of
           SOME (_, _, k) =>
             let val (args, tail) = parseCommaClassArgs rest in
               if length args = k then
                 (EInject (HC (CpSymbol (s, false, List.map (fn t => EInject (HLO (VClass t))) args))), tail)
               else raise AnsiiParseError (s ^ " takes " ^ Int.toString k ^ " arguments")
             end
         | NONE =>
             if s = "THEN" orelse s = "ELSE" orelse s = "FI" orelse isDeclaredAffix s then
               raise AnsiiParseError ("Reserved keyword '" ^ s ^ "' cannot be a class variable")
             else (mkClassVar s, TOK_LPAREN :: rest))
    | TOK_IDENT s :: rest =>
        if s = "set0" orelse s = "set1" orelse s = "set2" then
          (EInject (CHSymClass s []), rest)
        else if findOp (s, false) = SOME (s, false, 0) then
          (EInject (HC (CpSymbol (s, false, []))), rest)
        else if s = "THEN" orelse s = "ELSE" orelse s = "FI"
           orelse s = "set" orelse s = "proper" orelse s = "universe" orelse s = "class-preuniverse" orelse s = "class-universe"
           orelse s = "singleton" orelse s = "family" orelse s = "function"
           orelse s = "class-function" orelse s = "class-injection" orelse s = "injective" orelse s = "set-valued"
           orelse s = "concentrated" orelse s = "flat" orelse s = "transitive"
           orelse isDeclaredAffix s then
          raise AnsiiParseError ("Reserved keyword '" ^ s ^ "' cannot be a class variable")
        else
          (mkClassVar s, rest)
    | _ => raise AnsiiParseError "Expected class expression"

  and parseCommaClassArgs (toks: token list) : (Class.Expression list * token list) =
    case toks of
      TOK_RPAREN :: rest => ([], rest)
    | _ =>
        let
          fun more acc cur =
            let val (t, r1) = parseClassExpr cur in
              case r1 of
                TOK_COMMA :: r2 => more (t :: acc) r2
              | TOK_RPAREN :: r2 => (List.rev (t :: acc), r2)
              | _ => raise AnsiiParseError "Expected ',' or ')' in argument list"
            end
        in more [] toks end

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
                   loop (EInject (CHImage (acc, arg))) tail2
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
                   loop (EInject (CHValOf (acc, arg))) tail2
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
              loop (EInject (CHBinUnion (acc, rhs))) tail1
            end
        | TOK_INTER_BIN :: tail =>
            let
              val (rhs, tail1) = parsePostfixClass tail
            in
              loop (EInject (CHBinInter (acc, rhs))) tail1
            end
        | TOK_IDENT s :: tail =>
            (case findOp (s, true) of
               SOME (_, _, 1) =>
                 loop (EInject (HC (CpSymbol (s, true, [EInject (HLO (VClass acc))] )))) tail
             | SOME (_, _, 2) =>
                 let val (rhs, tail1) = parsePostfixClass tail in
                   loop (EInject (HC (CpSymbol (s, true,
                     [EInject (HLO (VClass acc)), EInject (HLO (VClass rhs))] )))) tail1
                 end
             | _ => (acc, cur))
        | _ => (acc, cur)
    in
      loop lhs rest
    end

  and parseClassRelOrPostfix (toks: token list) : (Truth.Expression * token list) =
    let
      val (t1, rest1) = parseClassExpr toks
    in
      case rest1 of
        TOK_EQ :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HPEq (t1, t2)), rest3) end
      | TOK_NEQ :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpNeg (EInject (HPEq (t1, t2))))), rest3) end
      | TOK_IN :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpIn (t1, t2))), rest3) end
      | TOK_NOTIN :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HP (TpNeg (EInject (HP (TpIn (t1, t2)))))), rest3) end
      | TOK_SUB :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HPSub (t1, t2)), rest3) end
      | TOK_IDENT "C" :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HPSub (t1, t2)), rest3) end
      | TOK_LT :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HPLess (t1, t2)), rest3) end
      | TOK_LE :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HPLessEq (t1, t2)), rest3) end
      | TOK_LEQ_ALT :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2
          in (EInject (HPLessEq (t1, t2)), rest3) end
      | TOK_COLON :: rest2 =>
          let val (t2, rest3) = parseClassExpr rest2 in
            case rest3 of
              TOK_IMPL :: rest4 =>
                let val (t3, rest5) = parseClassExpr rest4 in
                  (EInject (HP (TpSymbol ("ClassMap", false,
                     List.map (fn t => EInject (HLO (VClass t))) [t1, t2, t3]))), rest5)
                end
            | _ => raise AnsiiParseError "Expected '->' in class map g : A -> B"
          end
      | TOK_IDENT "set" :: rest2 =>
          (EInject (HPSet t1), rest2)
      | TOK_IDENT "proper" :: rest2 =>
          (EInject (HPProper t1), rest2)
      | TOK_IDENT "class-preuniverse" :: rest2 =>
          (EInject (HPClassPreuniverse t1), rest2)
      | TOK_IDENT "class-universe" :: rest2 =>
          (EInject (HPClassUniverse t1), rest2)
      | TOK_IDENT "universe" :: rest2 =>
          (EInject (HPUniverse t1), rest2)
      | TOK_IDENT "singleton" :: rest2 =>
          (EInject (HPSingleton t1), rest2)
      | TOK_IDENT "family" :: rest2 =>
          (EInject (HPFamily t1), rest2)
      | TOK_IDENT "function" :: rest2 =>
          (EInject (HPFunc t1), rest2)
      | TOK_IDENT "class-function" :: rest2 =>
          (EInject (HPClassFunc t1), rest2)
      | TOK_IDENT "injective" :: rest2 =>
          (EInject (HPInjective t1), rest2)
      | TOK_IDENT "class-injection" :: rest2 =>
          (EInject (HPClassInjection t1), rest2)
      | TOK_IDENT "set-valued" :: rest2 =>
          (EInject (HPSetValued t1), rest2)
      | TOK_IDENT "transitive" :: rest2 =>
          (EInject (HPTrans t1), rest2)
      | TOK_IDENT "Hereditary" :: rest2 =>
          (EInject (HPHereditary t1), rest2)
      | TOK_IDENT "Powerful" :: rest2 =>
          (EInject (HPPowerful t1), rest2)
      | TOK_IDENT "Pairful" :: rest2 =>
          (EInject (HPPairful t1), rest2)
      | TOK_IDENT "Tight" :: rest2 =>
          (EInject (HPTight t1), rest2)
      | TOK_IDENT "Ind" :: rest2 =>
          (EInject (HPInd t1), rest2)
      | TOK_IDENT "concentrated" :: TOK_IDENT "set" :: TOK_IDENT "values" :: rest2 =>
          (EInject (HPConcentrated t1), rest2)
      | TOK_IDENT "flat" :: TOK_IDENT "proper" :: TOK_IDENT "values" :: rest2 =>
          (EInject (HPFlat t1), rest2)
      | TOK_IDENT s :: rest2 =>
          (case findPred (s, true) of
             SOME (_, _, 1) =>
               (EInject (HP (TpSymbol (s, true, [EInject (HLO (VClass t1))] ))), rest2)
           | SOME (_, _, 2) =>
               let val (t2, rest3) = parseClassExpr rest2 in
                 (EInject (HP (TpSymbol (s, true,
                   [EInject (HLO (VClass t1)), EInject (HLO (VClass t2))] ))), rest3)
               end
           | _ => raise AnsiiParseError "Not a class relation or postfix predicate")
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
          case r1 of TOK_RPAREN :: r2 => (EInject (HPTrans t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Tr("
        end
    | TOK_IDENT "Hereditary" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPHereditary t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Hereditary("
        end
    | TOK_IDENT "Powerful" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPPowerful t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Powerful("
        end
    | TOK_IDENT "Pairful" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPPairful t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Pairful("
        end
    | TOK_IDENT "Tight" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPTight t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Tight("
        end
    | TOK_IDENT "Ind" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPInd t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Ind("
        end
    | TOK_IDENT "Ord" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPOrd t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Ord("
        end
    | TOK_IDENT "Card" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPCard t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Card("
        end
    | TOK_IDENT "Set" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPSet t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after Set("
        end
    | TOK_IDENT "isSet" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPSet t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after isSet("
        end
    | TOK_IDENT "ProperClass" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPProper t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after ProperClass("
        end
    | TOK_IDENT "class-preuniverse" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPClassPreuniverse t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after class-preuniverse("
        end
    | TOK_IDENT "class-universe" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPClassUniverse t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after class-universe("
        end
    | TOK_IDENT "universe" :: TOK_LPAREN :: rest =>
        let val (t, r1) = parseClassExpr rest in
          case r1 of TOK_RPAREN :: r2 => (EInject (HPUniverse t), r2)
                   | _ => raise AnsiiParseError "Expected ')' after universe("
        end
    | TOK_LPAREN :: rest =>
        (* Try parenthesized class relation/postfix predicate (e.g. (x in Y), (A = B), (X set)) first,
           then a class relation whose left operand starts with '(' (e.g. (a, b) in R, ({y | phi}) in V),
           then a parenthesized formula (e.g. (P /\ Q)). *)
        (let
           val (relFm, rest1) = parseClassRelOrPostfix rest
         in
           case rest1 of
             TOK_RPAREN :: rest2 => (relFm, rest2)
           | _ => raise AnsiiParseError "Not a simple parenthesized relation"
         end
         handle AnsiiParseError _ =>
           parseClassRelOrPostfix toks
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
           | TOK_IDENT s :: TOK_LPAREN :: rest =>
               let
                 val (args, tail) = parseCommaClassArgs rest
                 val _ =
                   case findPred (s, false) of
                     SOME (_, _, k) =>
                       if length args = k then ()
                       else raise AnsiiParseError (s ^ " takes " ^ Int.toString k ^ " arguments")
                   | NONE => ()
               in
                 (EInject (HP (TpSymbol (s, false,
                   List.map (fn t => EInject (HLO (VClass t))) args))), tail)
               end
           | TOK_IDENT s :: rest =>
               if findPred (s, false) = SOME (s, false, 0) then
                 (EInject (HP (TpSymbol (s, false, []))), rest)
               else (mkTruthVar s, rest)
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
    (s_if_dep, "if_dep"),
    (s_te, "T_e"),
    (st1, "t_1"),
    (st2, "t_2"),
    (s_code, "^code"),
    (s_i_sigma_1, "ISigma_1"),
    (s_sigma_1, "Sigma_1"),
    ((g_greek_small_mu ^ "_Variable"), "mu_Variable"),
    ((g_greek_small_mu ^ "_Nat"), "mu_Nat"),
    ((g_greek_small_mu ^ "_A"), "mu_A"),
    ((g_greek_small_mu ^ "_" ^ g_greek_small_rho), "mu_rho"),
    ((g_greek_small_mu ^ "^val_" ^ g_greek_small_rho), "mu_val_rho"),
    (("Val_" ^ g_greek_small_rho), "Val_rho"),
    (* [WHY] The alternative display of AtMostOne (s_at_most_one_counting, shared/libs/notation.ML)
       is still read; its ASCII form is the "!" binder. *)
    (s_at_most_one_counting, "!"),
    ((g_there_exists ^ "! "), "exists! "),
    ((g_there_exists ^ "!"), "exists! "),
    ((g_em_dash ^ g_rightwards_arrow), " --> "),
    (("-" ^ g_rightwards_arrow), " --> "),
    (g_long_rightwards_arrow, " --> "),
    (g_rightwards_double_arrow, " --> "),
    (g_leftwards_double_arrow, " <-- "),
    (g_long_leftwards_double_arrow, " <-- "),
    ((g_em_dash ^ g_leftwards_arrow_from_bar), " <-- "),
    ((g_leftwards_arrow_from_bar ^ "-"), " <-- "),
    ((g_leftwards_arrow ^ g_rightwards_arrow), " <--> "),
    (g_long_left_right_arrow, " <--> "),
    (g_left_right_double_arrow, " <--> "),
    (g_left_right_arrow, " <-> "),
    (g_rightwards_arrow, " -> "),
    (g_leftwards_arrow_from_bar, " <- "),
    (g_rightwards_arrow_with_hook, "Emb"),
    (g_math_double_struck_digit_one, "Unit"),
    (g_math_double_struck_digit_zero, "Void"),
    (g_math_sans_serif_italic_cap_t, "Tau"),
    (g_math_sans_serif_italic_small_j, "Tau"),
    (g_math_script_cap_t, "Tau"),
    (g_math_sans_serif_italic_cap_f, "Fau"),
    (g_script_cap_f, "Fau"),
    (g_math_sans_serif_italic_cap_w, "W"),
    (g_math_script_cap_w, "W"),
    (g_math_script_cap_v, "V"),
    (g_math_script_cap_p, "Power"),
    (g_math_bold_small_alpha, "alpha"),
    (g_math_bold_small_beta, "beta"),
    (g_math_bold_small_gamma, "gamma"),
    (g_math_bold_small_delta, "delta"),
    (g_math_bold_small_phi, "phi"),
    (g_math_bold_small_psi, "psi"),
    (g_math_bold_small_chi, "chi"),
    (g_math_left_white_square_bracket, "[| "),
    (g_math_right_white_square_bracket, " |]"),
    (g_left_white_curly_bracket, "{| "),
    (g_right_white_curly_bracket, " |}"),
    (g_z_notation_left_image_bracket, "(|| "),
    (g_z_notation_right_image_bracket, " ||)"),
    (g_math_left_double_angle_bracket, "<< "),
    (g_math_right_double_angle_bracket, " >>"),
    (g_single_left_pointing_angle_quotation_mark, "<| "),
    (g_single_right_pointing_angle_quotation_mark, " |>"),
    (g_math_left_angle_bracket, "<"),
    (g_math_right_angle_bracket, ">"),
    (g_multiplication_sign, " * "),
    (g_logical_and, " /\\ "),
    (g_logical_or, " \\/ "),
    (g_up_tack, "F"),
    (g_down_tack, "T"),
    ((g_for_all ^ " "), "forall "),
    (g_for_all, "forall "),
    ((g_there_exists ^ " "), "exists "),
    (g_there_exists, "exists "),
    ((" " ^ g_element_of ^ " "), " in "),
    ((" " ^ g_element_of), " in "),
    ((g_element_of ^ " "), " in "),
    (g_element_of, " in "),
    ((" " ^ g_not_an_element_of ^ " "), " notin "),
    ((" " ^ g_not_an_element_of), " notin "),
    ((g_not_an_element_of ^ " "), " notin "),
    (g_not_an_element_of, " notin "),
    (g_subset_of_or_equal_to, " c= "),
    (g_empty_set, "EmptySet"),
    (g_n_ary_union, "Union"),
    (g_n_ary_intersection, "Inter"),
    (g_union, " u+ "),
    (g_intersection, " n+ "),
    (g_right_tack, "|-"),
    (g_assertion, "|-"),
    (g_precedes_above_single_line_equals_sign, " =<= "),
    (g_precedes_or_equal_to, " <= "),
    (g_precedes, " < "),
    (g_identical_to, " === "),
    (g_not_equal_to, " != "),
    (g_greek_cap_gamma, "Gamma"),
    ((g_greek_cap_sigma ^ " "), "Sigma"),
    (g_greek_cap_sigma, "Sigma"),
    ((g_greek_cap_pi ^ " "), "Pi"),
    (g_greek_cap_pi, "Pi"),
    ((g_greek_small_lamda ^ " "), "fn"),
    (g_greek_small_lamda, "fn"),
    ((g_greek_small_iota ^ " "), "iota "),
    (g_greek_small_iota, "iota "),
    ((g_greek_small_tau ^ " "), "tau "),
    (g_greek_small_tau, "tau "),
    ((g_greek_small_epsilon ^ " "), "eps "),
    (g_greek_small_epsilon, "eps "),
    ((g_latin_small_open_e ^ " "), "eps "),
    (g_latin_small_open_e, "eps "),
    ((g_greek_small_epsilon ^ " "), "eps "),
    (g_greek_small_epsilon, "eps "),
    ((g_greek_small_kappa ^ " "), "kappa "),
    (g_greek_small_kappa, "kappa "),
    (g_greek_small_omega, "omega"),
    (g_greek_small_rho, "rho"),
    (g_not_sign, "~")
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
           (CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, t1), f1))),
            CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, t2), f2)))) =>
             t1 = t2 andalso alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         | (CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, t1), f1))),
            CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, t2), f2)))) =>
             t1 = t2 andalso alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         | (CpEpsClass (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, t1), f1))),
            CpEpsClass (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, t2), f2)))) =>
             t1 = t2 andalso alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         | (CpBinder (n1, Fm_TyBound_id (TyBound_id (TyVariable_id (v1, t1), f1))),
            CpBinder (n2, Fm_TyBound_id (TyBound_id (TyVariable_id (v2, t2), f2)))) =>
             n1 = n2 andalso t1 = t2 andalso alphaEqTruthEnv ((v1, v2) :: env) (f1, f2)
         (* [WHY] D3: defined class operators are CpSymbol heads; compare their class arguments
            under the binder renaming, as for TpSymbol in alphaEqTruthEnv. *)
         | (CpSymbol (n1, i1, vs1), CpSymbol (n2, i2, vs2)) =>
             n1 = n2 andalso i1 = i2 andalso length vs1 = length vs2 andalso
             ListPair.all
               (fn (EInject (HLO (VClass a1)), EInject (HLO (VClass a2))) => alphaEqClassEnv env (a1, a2)
                 | (v1, v2) => v1 = v2)
               (vs1, vs2)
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
         | (TpIn (a1, b1), TpIn (a2, b2)) =>
             alphaEqClassEnv env (a1, a2) andalso alphaEqClassEnv env (b1, b2)
         (* [WHY] D3: defined predicates are TpSymbol heads; class arguments are compared under
            the binder renaming like the built-in heads were, other arguments structurally. *)
         | (TpSymbol (n1, i1, vs1), TpSymbol (n2, i2, vs2)) =>
             n1 = n2 andalso i1 = i2 andalso length vs1 = length vs2 andalso
             ListPair.all
               (fn (EInject (HLO (VClass a1)), EInject (HLO (VClass a2))) => alphaEqClassEnv env (a1, a2)
                 | (v1, v2) => v1 = v2)
               (vs1, vs2)
         | (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             (ty1 = ty2) andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             (ty1 = ty2) andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | (TpBinder (n1, Fm_TyBound_id (TyBound_id (TyVariable_id (v1, ty1), b1))),
            TpBinder (n2, Fm_TyBound_id (TyBound_id (TyVariable_id (v2, ty2), b2)))) =>
             n1 = n2 andalso ty1 = ty2 andalso alphaEqTruthEnv ((v1, v2) :: env) (b1, b2)
         | _ => f1 = f2)
    | _ => f1 = f2

  fun alphaEqClass (c1: Class.Expression, c2: Class.Expression) : bool =
    alphaEqClassEnv [] (c1, c2)

  fun alphaEqTruth (f1: Truth.Expression, f2: Truth.Expression) : bool =
    alphaEqTruthEnv [] (f1, f2)

end;
