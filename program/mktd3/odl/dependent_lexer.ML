(**
  set_theory_prover/program/mktd3/odl/dependent_lexer.ML
  Lexer for the Obelisk Dependent Language (Standard ML concrete syntax).
**)

structure DependentLexer =
struct

  datatype Token =
      KW_val | KW_fun | KW_type | KW_let | KW_in | KW_end | KW_fn | KW_case | KW_of
    | KW_Pi | KW_Sigma | KW_forall | KW_exists | KW_Id | KW_refl
    | KW_Sum | KW_inl | KW_inr | KW_sum_rec | KW_Tree | KW_leaf | KW_branch | KW_tree_rec
    | KW_List | KW_nil | KW_cons | KW_list_rec
    | KW_transport | KW_nat_rec
    | KW_Type | KW_SmallType | KW_SetSort | KW_Class | KW_Prop | KW_Nat | KW_succ | KW_fst | KW_snd | KW_pair
    | COLON | EQUALS | DARROW | ARROW | STAR | LPAREN | RPAREN | LBRACE | RBRACE | BAR | COMMA | SEMICOLON
    | IDENT of string
    | INT_LIT of int
    | EOF

  exception LexError of string

  fun isAlpha c = Char.isAlpha c orelse c = #"_" orelse c = #"'"
  fun isAlphaNum c = isAlpha c orelse Char.isDigit c

  fun lexIdent (chars: char list) : string * char list =
    let
      fun take (acc: char list) (rest: char list) =
        case rest of
          c :: cs => if isAlphaNum c then take (c :: acc) cs else (implode (rev acc), rest)
        | [] => (implode (rev acc), [])
    in
      take [] chars
    end

  fun lexNumber (chars: char list) : int * char list =
    let
      fun number acc =
        case (Int.fromString (implode (rev acc)) handle Overflow => NONE) of
          SOME n => n
        | NONE => raise LexError "Natural-number literal exceeds the host integer range"
      fun take (acc: char list) (rest: char list) =
        case rest of
          c :: cs => if Char.isDigit c then take (c :: acc) cs else (number acc, rest)
        | [] => (number acc, [])
    in
      take [] chars
    end

  fun skipWhitespaceAndComments (chars: char list) : char list =
    case chars of
      #" " :: cs => skipWhitespaceAndComments cs
    | #"\t" :: cs => skipWhitespaceAndComments cs
    | #"\n" :: cs => skipWhitespaceAndComments cs
    | #"\r" :: cs => skipWhitespaceAndComments cs
    | #"(" :: #"*" :: cs => skipComment cs
    | _ => chars
  and skipComment (chars: char list) : char list =
    let
      (* Standard ML comments nest. Never accept a truncated source file. *)
      fun skip depth rest =
        case rest of
          #"(" :: #"*" :: cs => skip (depth + 1) cs
        | #"*" :: #")" :: cs =>
            if depth = 1 then skipWhitespaceAndComments cs else skip (depth - 1) cs
        | _ :: cs => skip depth cs
        | [] => raise LexError "Unterminated comment"
    in skip 1 chars end

  fun tokenize (input: string) : Token list =
    let
      fun loop (chars: char list) (acc: Token list) : Token list =
        let val remaining = skipWhitespaceAndComments chars in
          case remaining of
            [] => rev (EOF :: acc)
          | #":" :: cs => loop cs (COLON :: acc)
          | #"=" :: #">" :: cs => loop cs (DARROW :: acc)
          | #"=" :: cs => loop cs (EQUALS :: acc)
          | #"-" :: #">" :: cs => loop cs (ARROW :: acc)
          | #"*" :: cs => loop cs (STAR :: acc)
          | #"(" :: cs => loop cs (LPAREN :: acc)
          | #")" :: cs => loop cs (RPAREN :: acc)
          | #"{" :: cs => loop cs (LBRACE :: acc)
          | #"}" :: cs => loop cs (RBRACE :: acc)
          | #"|" :: cs => loop cs (BAR :: acc)
          | #"," :: cs => loop cs (COMMA :: acc)
          | #";" :: cs => loop cs (SEMICOLON :: acc)
          | c :: cs =>
              if Char.isDigit c then
                let val (n, rest) = lexNumber (c :: cs) in
                  loop rest (INT_LIT n :: acc)
                end
              else if isAlpha c then
                let val (id, rest) = lexIdent (c :: cs) in
                  if id = DependentSyntax.largeTypeWord then loop rest (KW_Type :: acc) else
                  if id = DependentSyntax.smallTypeWord then loop rest (KW_SmallType :: acc) else
                  if id = DependentSyntax.setSortWord then loop rest (KW_SetSort :: acc) else
                  case id of
                    "val" => loop rest (KW_val :: acc)
                  | "fun" => loop rest (KW_fun :: acc)
                  | "type" => loop rest (KW_type :: acc)
                  | "let" => loop rest (KW_let :: acc)
                  | "in" => loop rest (KW_in :: acc)
                  | "end" => loop rest (KW_end :: acc)
                  | "fn" => loop rest (KW_fn :: acc)
                  | "case" => loop rest (KW_case :: acc)
                  | "of" => loop rest (KW_of :: acc)
                  | "Pi" => loop rest (KW_Pi :: acc)
                  | "Sigma" => loop rest (KW_Sigma :: acc)
                  | "forall" => loop rest (KW_forall :: acc)
                  | "exists" => loop rest (KW_exists :: acc)
                  | "Id" => loop rest (KW_Id :: acc)
                  | "refl" => loop rest (KW_refl :: acc)
                  | "Class" => loop rest (KW_Class :: acc)
                  | "Prop" => loop rest (KW_Prop :: acc)
                  | "Nat" => loop rest (KW_Nat :: acc)
                  | "Sum" => loop rest (KW_Sum :: acc)
                  | "inl" => loop rest (KW_inl :: acc)
                  | "inr" => loop rest (KW_inr :: acc)
                  | "sum_rec" => loop rest (KW_sum_rec :: acc)
                  | "Tree" => loop rest (KW_Tree :: acc)
                  | "leaf" => loop rest (KW_leaf :: acc)
                  | "branch" => loop rest (KW_branch :: acc)
                  | "tree_rec" => loop rest (KW_tree_rec :: acc)
                  | "List" => loop rest (KW_List :: acc)
                  | "nil" => loop rest (KW_nil :: acc)
                  | "cons" => loop rest (KW_cons :: acc)
                  | "list_rec" => loop rest (KW_list_rec :: acc)
                  | "transport" => loop rest (KW_transport :: acc)
                  | "nat_rec" => loop rest (KW_nat_rec :: acc)
                  | "succ" => loop rest (KW_succ :: acc)
                  | "fst" => loop rest (KW_fst :: acc)
                  | "snd" => loop rest (KW_snd :: acc)
                  | "pair" => loop rest (KW_pair :: acc)
                  | _ => loop rest (IDENT id :: acc)
                end
              else
                raise LexError ("Unexpected character: " ^ String.str c)
        end
    in
      loop (explode input) []
    end

end;
