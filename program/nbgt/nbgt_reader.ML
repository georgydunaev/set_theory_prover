(* program/nbgt/nbgt_reader.ML: the reader of the theorems of NBGT that are written as text (theorems.nbgt).
   Load after nbgt_deduction.ML and nbgt_print.ML. Untrusted: every step is a rule of NBGTDeduction, so each theorem comes from NBGTPedestal.
   Language: nbgt_reader.ML.dev.md; grammar: docs/reference/syntaxes/grammars/nbgt.peg. *)

structure NBGTReader =
struct
  local
    open NBGTLanguage NBGTDeduction
    structure T = NBGTRules
  in
    exception Syntax of string     (* what was expected; only the parser sees it, to try another reading *)

    (* tokens with their lines *)
    type token = string * int
    fun fail line message = raise NBGT ("line " ^ Int.toString line ^ ": " ^ message)
    fun is_word c = Char.isAlphaNum c orelse c = #"_"
    val marks = List.map String.explode ["<-->", "-->", "/\\", "\\/", "n+"]
    fun tokens text =
      let
        fun prefix [] cs = SOME cs
          | prefix (m :: ms) (c :: cs) = if m = c then prefix ms cs else NONE
          | prefix _ [] = NONE
        fun mark [] _ = NONE
          | mark (m :: ms) cs = (case prefix m cs of SOME rest => SOME (String.implode m, rest) | NONE => mark ms cs)
        fun word acc (c :: cs) = if is_word c then word (c :: acc) cs else (String.implode (List.rev acc), c :: cs)
          | word acc [] = (String.implode (List.rev acc), [])
        fun comment (#"\n" :: cs) = #"\n" :: cs | comment (_ :: cs) = comment cs | comment [] = []
        fun go _ [] acc = List.rev acc
          | go n (#"\n" :: cs) acc = go (n + 1) cs acc
          | go n (#"#" :: cs) acc = go n (comment cs) acc
          | go n (c :: cs) acc =
              if Char.isSpace c then go n cs acc else
              case mark marks (c :: cs) of
                SOME (m, rest) => go n rest ((m, n) :: acc)
              | NONE =>
                  if is_word c then let val (w, rest) = word [] (c :: cs) in go n rest ((w, n) :: acc) end
                  else if Char.contains "(){}[],:;.=~*" c then go n cs ((String.str c, n) :: acc)
                  else fail n ("the sign " ^ String.str c ^ " is not in the language")
      in go 1 (String.explode text) [] end

    fun line_of ((_, n) :: _ : token list) = n | line_of [] = 0
    fun expect w ((t, _) :: rest : token list) = if t = w then rest else raise Syntax (w ^ " instead of " ^ t)
      | expect w [] = raise Syntax (w ^ " instead of the end")
    val reserved = ["forall", "exists", "in", "Bot"]
    fun name ((t, _) :: rest : token list) =
          if Char.isAlpha (String.sub (t, 0)) andalso not (List.exists (fn r => r = t) reserved) then (t, rest)
          else raise Syntax ("a name instead of " ^ t)
      | name [] = raise Syntax "a name instead of the end"
    fun list item toks =          (* item (, item)* *)
      let val (x, rest) = item toks in
        case rest of (",", _) :: more => let val (xs, rest) = list item more in (x :: xs, rest) end | _ => ([x], rest)
      end
    (* the first reading that fits *)
    fun first [] _ = raise Syntax "a formula"
      | first [reading] toks = reading toks
      | first (reading :: others) toks = reading toks handle Syntax _ => first others toks

    (* terms, in the signs of NBGTPrint.ascii_signs *)
    fun application f args =
      case (f, args) of
        ("E", []) => mem_rel | ("V", []) => universal | ("EmptySet", []) => empty
      | ("Union", [a]) => union a | ("Power", [a]) => power a | ("U", [a]) => universe a | ("opairK", [a, b]) => pair a b
      | _ =>
          case List.find (fn d => #name d = f) term_abbreviations of
            SOME d => use_term d args
          | NONE =>
              if List.exists (fn g => g = (f, List.length args)) functions then App (f, args)
              else if List.null args then v f else raise Syntax ("a symbol with these arguments instead of " ^ f)
    fun term toks =
      let
        fun images (f, ("[", _) :: rest) = let val (a, rest) = term rest in images (image f a, expect "]" rest) end
          | images found = found
      in images (basic toks) end
    and basic toks =
      case toks of
        ("{", _) :: rest =>
          (case list term rest of
             ([a], rest) => (singleton a, expect "}" rest)
           | ([a, b], rest) => (upair a b, expect "}" rest)
           | _ => raise Syntax "one or two terms in { }")
      | ("(", _) :: rest =>
          let val (a, rest) = term rest in
            case rest of
              ("n+", _) :: rest => let val (b, rest) = term rest in (inter a b, expect ")" rest) end
            | ("*", _) :: ("V", _) :: rest => (cross_v a, expect ")" rest)
            | _ => raise Syntax "n+ or * V"
          end
      | _ =>
          let val (f, rest) = name toks in
            case rest of
              ("(", _) :: rest => let val (args, rest) = list term rest in (application f args, expect ")" rest) end
            | _ => (application f [], rest)
          end

    fun formula toks =
      let
        fun quantified make rest =
          let val (x, rest) = name rest val (p, rest) = formula (expect "." rest) in (make x p, rest) end
      in
        case toks of
          ("forall", _) :: rest => quantified all rest
        | ("exists", _) :: rest => quantified ex rest
        | _ => closed toks
      end
    and relation toks =
      let val (a, rest) = term toks in
        case rest of
          ("in", _) :: rest => let val (b, rest) = term rest in (mem a b, rest) end
        | ("=", _) :: rest => let val (b, rest) = term rest in (eq a b, rest) end
        | _ => raise Syntax "in or ="
      end
    and closed toks = first [relation, no_relation] toks
    and no_relation toks =
      case toks of
        ("Bot", _) :: rest => (Bot, rest)
      | ("~", _) :: rest => let val (p, rest) = operand rest in (neg p, rest) end
      | ("(", _) :: rest =>
          let
            val (p, rest) = first [operand, formula] rest
            fun binary make rest = let val (q, rest) = operand rest in (make p q, expect ")" rest) end
          in
            case rest of
              ("-->", _) :: rest => binary (fn p => fn q => Imp (p, q)) rest
            | ("<-->", _) :: rest => binary iff rest
            | ("/\\", _) :: rest => binary conj rest
            | ("\\/", _) :: rest => binary disj rest
            | _ => (p, expect ")" rest)
          end
      | _ =>
          let val (P, rest) = name toks in
            case List.find (fn d => #name d = P) abbreviations of
              SOME d => let val (args, rest) = list term (expect "(" rest)
                        in (use_abbr d args, expect ")" rest) handle NBGT m => raise Syntax m end
            | NONE => raise Syntax ("a formula instead of " ^ P)
          end
    and operand (("(", n) :: rest) =
          first [fn toks => let val (p, toks) = relation toks in (p, expect ")" toks) end, fn _ => no_relation (("(", n) :: rest)] rest
      | operand toks = no_relation toks

    (* reasons *)
    datatype reason =
        Name of string
      | At of reason * term list                 (* h[t, ...]          a universal theorem at terms *)
      | Apply of reason * reason                 (* h k                modus ponens *)
      | Fst of reason | Snd of reason            (* fst(h), snd(h)     the parts of a conjunction *)
      | Both of reason * reason                  (* (h, k)             a conjunction *)
      | Left of reason | Right of reason         (* left(h), right(h)  a disjunction *)
      | Cases of reason * (string * reason) * (string * reason)    (* cases(h, l. a, r. b) *)
      | Fn of string * reason                    (* fn(h. a)           an implication *)
      | Witness of term * reason                 (* witness(t, h)      an existence *)
      | Absurd of reason                         (* absurd(h)          anything from Bot *)
      | Refl of term                             (* refl(t)            t = t *)
      | Subst of string * form * reason * reason (* subst(x. p, e, h)  p at b, from e : a = b and h : p at a *)

    fun reason toks =
      let
        fun starts ((t, _) :: _ : token list) = t = "(" orelse is_word (String.sub (t, 0)) | starts [] = false
        fun more (f, rest) = if starts rest then let val (x, rest) = item rest in more (Apply (f, x), rest) end else (f, rest)
      in more (item toks) end
    and item toks =
      let
        fun places (f, ("[", _) :: rest) = let val (ts, rest) = list term rest in places (At (f, ts), expect "]" rest) end
          | places found = found
      in places (head toks) end
    and head toks =
      let
        fun one make rest = let val (h, rest) = reason (expect "(" rest) in (make h, expect ")" rest) end
        fun bound rest = let val (h, rest) = name rest val (a, rest) = reason (expect "." rest) in ((h, a), rest) end
      in
        case toks of
          ("(", _) :: rest =>
            let val (a, rest) = reason rest in
              case rest of
                (",", _) :: rest => let val (b, rest) = reason rest in (Both (a, b), expect ")" rest) end
              | _ => (a, expect ")" rest)
            end
        | ("fst", _) :: rest => one Fst rest
        | ("snd", _) :: rest => one Snd rest
        | ("left", _) :: rest => one Left rest
        | ("right", _) :: rest => one Right rest
        | ("absurd", _) :: rest => one Absurd rest
        | ("refl", _) :: rest => let val (t, rest) = term (expect "(" rest) in (Refl t, expect ")" rest) end
        | ("fn", _) :: rest => let val (h, rest) = bound (expect "(" rest) in (Fn h, expect ")" rest) end
        | ("witness", _) :: rest =>
            let val (t, rest) = term (expect "(" rest) val (h, rest) = reason (expect "," rest) in (Witness (t, h), expect ")" rest) end
        | ("cases", _) :: rest =>
            let
              val (h, rest) = reason (expect "(" rest)
              val (l, rest) = bound (expect "," rest)
              val (r, rest) = bound (expect "," rest)
            in (Cases (h, l, r), expect ")" rest) end
        | ("subst", _) :: rest =>
            let
              val (x, rest) = name (expect "(" rest)
              val (p, rest) = formula (expect "." rest)
              val (e, rest) = reason (expect "," rest)
              val (h, rest) = reason (expect "," rest)
            in (Subst (x, p, e, h), expect ")" rest) end
        | _ => let val (h, rest) = name toks in (Name h, rest) end
      end

    (* Proofs. env: the sequents that names stand for, the latest first *)
    type env = (string * sequent) list
    fun look (env : env) h =
      case List.find (fn (k, _) => k = h) env of
        SOME (_, s) => s
      | NONE => if List.exists (fn (k, _) => k = h) axioms then axiom h else raise NBGT ("no hypothesis, theorem or axiom " ^ h)
    fun is_conj (Imp (Imp (_, Imp (_, Bot)), Bot)) = true | is_conj _ = false
    fun shown p = NBGTPrint.ascii_formula p
    fun fresh_for p x = if occurs x p then fresh_for p (x ^ "'") else x

    fun infer env r =
      case r of
        Name h => look env h
      | At (h, ts) => List.foldl (fn (t, s) => allE t s) (infer env h) ts
      | Apply (f, x) =>
          let val s = infer env f in
            case concl s of
              Imp (p, _) => impE s (check env x p)
            | p => raise NBGT ("no implication: " ^ shown p)
          end
      | Fst h => T.conjE1 (infer env h)
      | Snd h => T.conjE2 (infer env h)
      | Refl t => refl t
      | Subst (x, p, e, h) =>
          let val s = infer env e in
            case concl s of
              Eq (a, _) => NBGTDeduction.subst x p s (check env h (NBGTLanguage.subst [(x, a)] p))
            | q => raise NBGT ("no equation: " ^ shown q)
          end
      | _ => raise NBGT "this reason needs its statement: give it a name with have"
    (* a sequent with the conclusion goal *)
    and check env r goal =
      case (r, goal) of
        (Both (a, b), Imp (Imp (p, Imp (q, Bot)), Bot)) => T.conjI (check env a p) (check env b q)
      | (Left h, Imp (Imp (p, Bot), q)) => T.disjI1 (check env h p) q
      | (Right h, Imp (Imp (p, Bot), q)) => T.disjI2 p (check env h q)
      | (Fn (h, a), Imp (p, q)) => impI p (check ((h, assume p) :: env) a q)
      | (Witness (t, h), Imp (All (Imp (b, Bot)), Bot)) =>
          let val x = fresh_for b "x" in T.exI x (instantiate (v x) b) t (check env h (instantiate t b)) end
      | (Absurd h, _) => T.contradiction goal (check env h Bot)
      | (Cases (h, (l, a), (k, b)), _) =>
          let val s = infer env h in
            case concl s of
              Imp (Imp (p, Bot), q) =>
                T.disjE p q s (check ((l, assume p) :: env) a goal) (check ((k, assume q) :: env) b goal)
            | p => raise NBGT ("no disjunction: " ^ shown p)
          end
      | _ =>
          let val s = infer env r
          in if concl s = goal then s else raise NBGT ("the reason proves " ^ shown (concl s) ^ ", not " ^ shown goal) end

    (* the lines of a proof up to its qed *)
    fun lines env goal (toks : token list) : sequent * token list =
      let
        val n = line_of toks
        fun at_line f = f () handle Syntax m => fail n ("expected " ^ m) | NBGT m => if String.isPrefix "line " m then raise NBGT m else fail n m
        fun new h = if List.exists (fn (k, _) => k = h) env then raise NBGT ("the name " ^ h ^ " is taken") else h
        fun stated rest =
          let val (h, rest) = name rest val (p, rest) = formula (expect ":" rest) in (new h, p, rest) end
      in at_line (fn () =>
        case toks of
          ("fix", _) :: rest =>
            let val (x, rest) = name rest in
              case goal of
                All b => if occurs x b then raise NBGT (x ^ " is in the statement already") else
                         let val (s, rest) = lines env (instantiate (v x) b) (expect ";" rest) in (allI x s, rest) end
              | _ => raise NBGT ("fix: not a universal formula: " ^ shown goal)
            end
        | ("assume", _) :: rest =>
            let val (h, p, rest) = stated rest in
              case goal of
                Imp (q, r) => if p <> q then raise NBGT ("the premise is " ^ shown q) else
                              let val (s, rest) = lines ((h, assume p) :: env) r (expect ";" rest) in (impI p s, rest) end
              | _ => raise NBGT ("assume: not an implication: " ^ shown goal)
            end
        | ("have", _) :: rest =>
            let
              val (h, p, rest) = stated rest
              val (s, rest) = proof_of env p rest
            in lines ((h, s) :: env) goal (expect ";" rest) end
        | ("obtain", _) :: rest =>
            let
              val (x, rest) = name rest
              val (h, p, rest) = stated (expect "with" rest)
              val (r, rest) = reason (expect "from" rest)
              val s = check env r (ex x p)
              val (body, rest) = lines ((h, assume p) :: env) goal (expect ";" rest)
            in (T.exE x p s body, rest) end
        | ("show", _) :: rest =>
            let val (r, rest) = reason rest val s = check env r goal in (s, expect "qed" (expect ";" rest)) end
        | (t, _) :: _ => raise NBGT ("expected fix, assume, have, obtain or show instead of " ^ t)
        | [] => raise NBGT "the proof has no end") end
    and proof_of env p (("by", _) :: rest) = let val (r, rest) = reason rest in (check env r p, rest) end
      | proof_of env p toks = lines env p (expect "proof" toks)

    fun theorems_of_text text : (string * NBGTProof.proof) list =
      let
        fun theorem env [] = env
          | theorem env toks =
              let
                val n = line_of toks
                fun step () =
                  let
                    val (c, rest) = name (expect "theorem" toks)
                    val _ = if List.exists (fn (k, _) => k = c) env orelse List.exists (fn (k, _) => k = c) axioms
                            then raise NBGT ("the name " ^ c ^ " is taken") else ()
                    val (p, rest) = formula (expect ":" rest)
                    val _ = if only_names [] p then () else raise NBGT ("free names in the statement of " ^ c)
                    val (s, rest) = proof_of env p rest
                  in ((c, s) :: env, expect ";" rest) end
                val (env, rest) = step () handle Syntax m => fail n ("expected " ^ m)
                                              | NBGT m => if String.isPrefix "line " m then raise NBGT m else fail n m
              in theorem env rest end
        val toks = tokens text
        val body = expect ";" (expect "NBGT" (expect "theory" toks)) handle Syntax _ => fail 1 "expected theory NBGT;"
      in List.map (fn (c, s) => (c, proof s)) (List.rev (theorem [] body)) end

    fun read path =
      let val file = TextIO.openIn path val text = TextIO.inputAll file
      in TextIO.closeIn file; theorems_of_text text end
  end
end;
