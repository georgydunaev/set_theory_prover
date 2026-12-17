(**
  set_theory_prover/program/mktd3/odl/dependent_parser.ML
  Recursive Descent Parser for Obelisk Dependent Functional Language.
**)

structure DependentParser =
struct

  open DependentSyntax
  open DependentLexer

  exception ParseError of string

  fun peek (tokens: Token list) : Token =
    case tokens of
      t :: _ => t
    | [] => EOF

  fun advance (tokens: Token list) : Token * Token list =
    case tokens of
      t :: ts => (t, ts)
    | [] => (EOF, [])

  fun expect (tok: Token) (tokens: Token list) : Token list =
    case tokens of
      t :: ts =>
        if t = tok then ts
        else raise ParseError ("Unexpected token, expected token matching specification")
    | [] => raise ParseError "Unexpected EOF"

  fun parseIdent (tokens: Token list) : string * Token list =
    case tokens of
      IDENT s :: ts => (s, ts)
    | _ => raise ParseError "Expected identifier"

  (* Forward declaration of parseTerm *)
  fun parseTerm tokens = parseArrow tokens

  (* Pi / Arrow: A -> B or Pi (x : A) -> B *)
  and parseArrow tokens =
    let
      val (lhs, rest1) = parseApp tokens
    in
      case peek rest1 of
        ARROW =>
          let
            val (_, rest2) = advance rest1
            val (rhs, rest3) = parseArrow rest2
          in
            (Pi ("_", lhs, rhs), rest3)
          end
      | STAR =>
          let
            val (_, rest2) = advance rest1
            val (rhs, rest3) = parseArrow rest2
          in
            (Sigma ("_", lhs, rhs), rest3)
          end
      | _ => (lhs, rest1)
    end

  (* Application: e1 e2 e3 ... *)
  and parseApp tokens =
    let
      val (head, rest1) = parseAtom tokens
      fun collectArgs curr rest =
        case peek rest of
          LPAREN =>
            let val (arg, rest2) = parseAtom rest in
              collectArgs (App (curr, arg)) rest2
            end
        | IDENT _ =>
            let val (arg, rest2) = parseAtom rest in
              collectArgs (App (curr, arg)) rest2
            end
        | INT_LIT _ =>
            let val (arg, rest2) = parseAtom rest in
              collectArgs (App (curr, arg)) rest2
            end
        | KW_succ =>
            let val (arg, rest2) = parseAtom rest in
              collectArgs (App (curr, arg)) rest2
            end
        | KW_Nat =>
            let val (arg, rest2) = parseAtom rest in
              collectArgs (App (curr, arg)) rest2
            end
        | _ => (curr, rest)
    in
      collectArgs head rest1
    end

  (* Atoms, Parenthesized expressions, and Language constructs *)
  and parseAtom tokens =
    case tokens of
      INT_LIT n :: ts => (NatLit n, ts)
    | IDENT s :: ts => (Var s, ts)
    | KW_Type :: ts =>
        (case peek ts of
          INT_LIT i =>
            let val (_, rest) = advance ts in (Universe i, rest) end
        | _ => (Universe 0, ts))
    | KW_SmallType :: ts =>
        (case peek ts of
          INT_LIT i =>
            let val (_, rest) = advance ts in (SmallUniverse i, rest) end
        | _ => (SmallUniverse 0, ts))
    | KW_SetSort :: ts => (TSet, ts)
    | KW_Class :: ts => (TClass, ts)
    | KW_Prop :: ts => (TProp, ts)
    | KW_Nat :: ts => (TNat, ts)

    | KW_succ :: ts =>
        let val (arg, rest) = parseAtom ts in
          (Succ arg, rest)
        end

    | KW_fst :: ts =>
        let val (arg, rest) = parseAtom ts in
          (Fst arg, rest)
        end

    | KW_snd :: ts =>
        let val (arg, rest) = parseAtom ts in
          (Snd arg, rest)
        end

    | KW_refl :: ts =>
        let val (arg, rest) = parseAtom ts in
          (Refl arg, rest)
        end

    | KW_pair :: ts =>
        let
          val (a, rest1) = parseAtom ts
          val (b, rest2) = parseAtom rest1
        in
          (Pair (a, b), rest2)
        end

    | KW_Sum :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (b, r2) = parseAtom r1
        in (TSum (a, b), r2) end

    | KW_inl :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (b, r2) = parseAtom r1
          val (x, r3) = parseAtom r2
        in (InL (a, b, x), r3) end

    | KW_inr :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (b, r2) = parseAtom r1
          val (x, r3) = parseAtom r2
        in (InR (a, b, x), r3) end

    | KW_sum_rec :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (b, r2) = parseAtom r1
          val (p, r3) = parseAtom r2
          val (l, r4) = parseAtom r3
          val (r, r5) = parseAtom r4
          val (v, r6) = parseAtom r5
        in (SumRec (a, b, p, l, r, v), r6) end

    | KW_Tree :: ts =>
        let
          val (a, r1) = parseAtom ts
        in (TTree a, r1) end

    | KW_leaf :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (x, r2) = parseAtom r1
        in (Leaf (a, x), r2) end

    | KW_branch :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (l, r2) = parseAtom r1
          val (r, r3) = parseAtom r2
        in (Branch (a, l, r), r3) end

    | KW_tree_rec :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (p, r2) = parseAtom r1
          val (l, r3) = parseAtom r2
          val (b, r4) = parseAtom r3
          val (t, r5) = parseAtom r4
        in (TreeRec (a, p, l, b, t), r5) end

    | KW_List :: ts => let val (a, rest) = parseAtom ts in (TList a, rest) end
    | KW_nil :: ts => let val (a, rest) = parseAtom ts in (Nil a, rest) end
    | KW_cons :: ts =>
        let val (a, r1) = parseAtom ts
            val (h, r2) = parseAtom r1
            val (t, r3) = parseAtom r2
        in (Cons (a, h, t), r3) end
    | KW_list_rec :: ts =>
        let val (a, r1) = parseAtom ts
            val (p, r2) = parseAtom r1
            val (b, r3) = parseAtom r2
            val (s, r4) = parseAtom r3
            val (t, r5) = parseAtom r4
        in (ListRec (a, p, b, s, t), r5) end

    | KW_transport :: ts =>
        let
          val (a, r1) = parseAtom ts
          val (p, r2) = parseAtom r1
          val (x, r3) = parseAtom r2
          val (y, r4) = parseAtom r3
          val (e, r5) = parseAtom r4
          val (px, r6) = parseAtom r5
        in (Transport (a, p, x, y, e, px), r6) end

    (* Four atomic arguments, like Id and pair; parentheses admit compound terms. *)
    | KW_nat_rec :: ts =>
        let
          val (p, rest1) = parseAtom ts
          val (base, rest2) = parseAtom rest1
          val (step, rest3) = parseAtom rest2
          val (target, rest4) = parseAtom rest3
        in
          (NatRec (p, base, step, target), rest4)
        end

    (* Pi (x : A) -> B *)
    | KW_Pi :: LPAREN :: ts =>
        let
          val (x, rest1) = parseIdent ts
          val rest2 = expect COLON rest1
          val (a, rest3) = parseTerm rest2
          val rest4 = expect RPAREN rest3
          val rest5 = expect ARROW rest4
          val (b, rest6) = parseTerm rest5
        in
          (Pi (x, a, b), rest6)
        end

    (* Sigma (x : A) * B *)
    | KW_Sigma :: LPAREN :: ts =>
        let
          val (x, rest1) = parseIdent ts
          val rest2 = expect COLON rest1
          val (a, rest3) = parseTerm rest2
          val rest4 = expect RPAREN rest3
          val rest5 = expect STAR rest4
          val (b, rest6) = parseTerm rest5
        in
          (Sigma (x, a, b), rest6)
        end

    (* Id A x y *)
    | KW_Id :: ts =>
        let
          val (a, rest1) = parseAtom ts
          val (u, rest2) = parseAtom rest1
          val (v, rest3) = parseAtom rest2
        in
          (Id (a, u, v), rest3)
        end

    (* fn (x : A) => body *)
    | KW_fn :: LPAREN :: ts =>
        let
          val (x, rest1) = parseIdent ts
          val rest2 = expect COLON rest1
          val (a, rest3) = parseTerm rest2
          val rest4 = expect RPAREN rest3
          val rest5 = expect DARROW rest4
          val (body, rest6) = parseTerm rest5
        in
          (Lam (x, a, body), rest6)
        end

    (* let val x : ty = e1 in e2 end *)
    | KW_let :: KW_val :: ts =>
        let
          val (x, rest1) = parseIdent ts
          val rest2 = expect COLON rest1
          val (ty, rest3) = parseTerm rest2
          val rest4 = expect EQUALS rest3
          val (e1, rest5) = parseTerm rest4
          val rest6 = expect KW_in rest5
          val (e2, rest7) = parseTerm rest6
          val rest8 = expect KW_end rest7
        in
          (Let (x, ty, e1, e2), rest8)
        end

    (* { x : A | P } was the refinement type, retired in M3 (2026-12-03); it no longer parses. *)

    (* (e) or (e1, e2) *)
    | LPAREN :: ts =>
        let
          val (first, rest1) = parseTerm ts
        in
          case peek rest1 of
            COMMA =>
              let
                val (_, rest2) = advance rest1
                val (second, rest3) = parseTerm rest2
                val rest4 = expect RPAREN rest3
              in
                (Pair (first, second), rest4)
              end
          | RPAREN =>
              let val (_, rest2) = advance rest1 in
                (first, rest2)
              end
          | _ => raise ParseError "Expected ')' or ',' in expression"
        end

    | _ => raise ParseError "Syntax error in expression"

  (* Parse parameter list: (x:A) (y:B) ... *)
  fun parseParams tokens =
    case tokens of
      LPAREN :: ts =>
        let
          val (p, rest1) = parseIdent ts
          val rest2 = expect COLON rest1
          val (pty, rest3) = parseTerm rest2
          val rest4 = expect RPAREN rest3
          val (moreParams, finalRest) = parseParams rest4
        in
          ((p, pty) :: moreParams, finalRest)
        end
    | _ => ([], tokens)

  (* Parse single declaration:
     val x : ty = expr;
     fun f (x1:t1) ... : ret = body;
     type T (x1:t1) ... = body;
  *)
  fun parseDecl tokens =
    case tokens of
      KW_val :: ts =>
        let
          val (name, rest1) = parseIdent ts
          val rest2 = expect COLON rest1
          val (ty, rest3) = parseTerm rest2
          val rest4 = expect EQUALS rest3
          val (body, rest5) = parseTerm rest4
          val rest6 = expect SEMICOLON rest5
        in
          (ValDecl (name, ty, body), rest6)
        end

    | KW_fun :: ts =>
        let
          val (name, rest1) = parseIdent ts
          val (params, rest2) = parseParams rest1
          val rest3 = expect COLON rest2
          val (retTy, rest4) = parseTerm rest3
          val rest5 = expect EQUALS rest4
          val (body, rest6) = parseTerm rest5
          val rest7 = expect SEMICOLON rest6
        in
          (FunDecl (name, params, retTy, body), rest7)
        end

    | KW_type :: ts =>
        let
          val (name, rest1) = parseIdent ts
          val (params, rest2) = parseParams rest1
          val rest3 = expect EQUALS rest2
          val (body, rest4) = parseTerm rest3
          val rest5 = expect SEMICOLON rest4
        in
          (TypeDecl (name, params, body), rest5)
        end

    | _ => raise ParseError "Expected declaration (val, fun, or type)"

  fun parseProgram tokens =
    let
      fun loop currTokens acc =
        case peek currTokens of
          EOF => rev acc
        | _ =>
            let val (decl, rest) = parseDecl currTokens in
              loop rest (decl :: acc)
            end
    in
      loop tokens []
    end

end;
