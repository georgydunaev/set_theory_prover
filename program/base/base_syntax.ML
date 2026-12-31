(* program/base/base_syntax.ML: the parser of the libraries of BASE that are written as text (theories/*.base): from a text to its
   declarations, with their proofs as they are written. It proves nothing and looks up no name; base_reader.ML does.
   Load after base_library.ML. Untrusted. Language: base_reader.ML.dev.md; grammar: docs/reference/syntaxes/grammars/base.peg.
   [WHY] A file of its own, because tools/sml_to_obt.py translates it to a theory file; the proof searches stay in Standard ML
   (docs/want/SELF_HOSTING_PLAN.md, item 8). *)

structure BaseSyntax =
struct
  open ClassSurface
  structure S = ClassSurface
  exception Syntax of string     (* what was expected; only the parser sees it, to try another reading *)
  exception BASE = BaseLanguage.BASE

  (* tokens with their lines *)
  type token = string * int
  fun line_of ((_, n) :: _ : token list) = Int.toString n
    | line_of [] = "end"
  fun is_word c = Char.isAlphaNum c orelse c = #"_"
  val marks = List.map String.explode ["<-->", "-->", "/\\", "\\/", ":=", "c="]
  fun tokens text =
    let
      fun prefix [] cs = SOME cs
        | prefix (m :: ms) (c :: cs) = if m = c then prefix ms cs else NONE
        | prefix _ [] = NONE
      fun mark [] _ = NONE
        | mark (m :: ms) cs = (case prefix m cs of SOME rest => SOME (String.implode m, rest) | NONE => mark ms cs)
      fun upto stop acc (c :: cs) = if stop c then (String.implode (List.rev acc), c :: cs) else upto stop (c :: acc) cs
        | upto _ acc [] = (String.implode (List.rev acc), [])
      fun go _ [] acc = List.rev acc
        | go n (#"\n" :: cs) acc = go (n + 1) cs acc
        | go n (#"#" :: cs) acc = go n (#2 (upto (fn c => c = #"\n") [] cs)) acc
        | go n (#"\"" :: cs) acc =
            (case upto (fn c => c = #"\"" orelse c = #"\n") [] cs of
               (w, #"\"" :: rest) => go n rest (("\"" ^ w, n) :: acc)
             | _ => raise BASE ("line " ^ Int.toString n ^ ": the name of a file has no end"))
        | go n (c :: cs) acc =
            if Char.isSpace c then go n cs acc else
            case mark marks (c :: cs) of
              SOME (m, rest) => go n rest ((m, n) :: acc)
            | NONE =>
                if is_word c then let val (w, rest) = upto (not o is_word) [] (c :: cs) in go n rest ((w, n) :: acc) end
                else if Char.contains "(){}[]<>|,:;.=~" c then go n cs ((String.str c, n) :: acc)
                else raise BASE ("line " ^ Int.toString n ^ ": the sign " ^ String.str c ^ " is not in the language")
    in go 1 (String.explode text) [] end

  (* message, with the line if it names none yet *)
  fun at_line line message = if String.isPrefix "line " message then message else "line " ^ line ^ ": " ^ message
  (* f toks; a refusal gets the line on which its declaration or line of a proof begins *)
  fun located f (toks : token list) =
    f toks handle Syntax m => raise BASE (at_line (line_of toks) ("expected " ^ m)) | BASE m => raise BASE (at_line (line_of toks) m)

  fun expect w ((t, _) :: rest : token list) = if t = w then rest else raise Syntax (w ^ " instead of " ^ t)
    | expect w [] = raise Syntax (w ^ " instead of the end")
  fun starts_word t = is_word (String.sub (t, 0))
  val reserved = ["forall", "exists", "in", "Bot", "set", "by", "from", "and", "0"]
  fun name ((t, _) :: rest : token list) =
        if Char.isAlpha (String.sub (t, 0)) andalso not (List.exists (fn r => r = t) reserved) then (t, rest) else raise Syntax ("a name instead of " ^ t)
    | name [] = raise Syntax "a name instead of the end"
  fun list_by sep item toks =     (* item (sep item)* *)
    let val (x, rest) = item toks in
      case rest of
        (t, n) :: more => if t = sep then let val (xs, rest) = list_by sep item more in (x :: xs, rest) end else ([x], (t, n) :: more)
      | [] => ([x], [])
    end
  fun list item = list_by "," item
  fun names toks = let val (x, rest) = name toks in
                     let val (xs, rest) = names rest in (x :: xs, rest) end handle Syntax _ => ([x], rest) end
  fun first a b toks = a toks handle Syntax _ => b toks      (* the first reading that fits *)

  fun ex x p = S.non (Al (S.non (S.abstracted x p)))
  fun all x p = Al (S.abstracted x p)

  (* terms and formulas, in the surface syntax, where defined notions stay folded *)
  fun term toks =
    let
      fun images (f, ("[", _) :: rest) = let val (a, rest) = term rest in images (Def ("image", [f, a]), expect "]" rest) end
        | images found = found
    in images (basic toks) end
  and basic toks =
    case toks of
      ("{", _) :: rest => first class braces rest
    | ("<", _) :: rest =>
        let val (a, rest) = term rest val (b, rest) = term (expect "," rest) in (Def ("pair", [a, b]), expect ">" rest) end
    | ("(", _) :: rest => let val (a, rest) = term rest in (a, expect ")" rest) end
    | ("0", _) :: rest => (Def ("empty_class", []), rest)
    | ("V", _) :: rest => (Def ("universal_class", []), rest)
    | ("omega", _) :: rest => (Def ("omega", []), rest)
    | _ =>
        let val (f, rest) = name toks in
          case rest of
            ("(", _) :: rest => let val (ts, rest) = list term rest in (Def (f, ts), expect ")" rest) end
          | _ => (N (f, 0), rest)
        end
  and class toks =
    let val (x, rest) = name toks val (p, rest) = formula (expect "|" rest) in (Cls (S.abstracted x p), expect "}" rest) end
  and braces toks =
    case list term toks of
      ([a], rest) => (Def ("upair", [a, a]), expect "}" rest)
    | ([a, b], rest) => (Def ("upair", [a, b]), expect "}" rest)
    | _ => raise Syntax "one or two terms in { }"

  (* weakest first: <-->, --> (to the right), \/ (to the right), /\ (to the right), ~ *)
  and formula toks =
    let val (p, rest) = implication toks in
      case rest of ("<-->", _) :: rest => let val (q, rest) = implication rest in (S.equiv p q, rest) end | _ => (p, rest)
    end
  and infix_right sign make weaker stronger toks =
    let val (p, rest) = stronger toks in
      case rest of
        (t, _) :: more => if t = sign then let val (q, rest) = weaker more in (make p q, rest) end else (p, rest)
      | [] => (p, rest)
    end
  and implication toks = infix_right "-->" (fn p => fn q => To (p, q)) implication disjunction toks
  and disjunction toks = infix_right "\\/" S.either disjunction conjunction toks
  and conjunction toks = infix_right "/\\" S.both conjunction part toks
  and part toks =
    case toks of
      ("forall", _) :: rest => quantified all (fn p => fn q => To (p, q)) rest
    | ("exists", _) :: rest => quantified ex S.both rest
    | ("~", _) :: rest => let val (p, rest) = part rest in (S.non p, rest) end
    | ("Bot", _) :: rest => (Fals, rest)
    | ("(", _) :: rest => first relation (fn _ => let val (p, rest) = formula rest in (p, expect ")" rest) end) toks
    | _ => first relation predicate toks
  (* forall x y. p;  forall x y : set. p  and  forall x y in a. p  speak of the sets, and of the members of a *)
  and quantified make guard toks =
    let
      val (xs, rest) = names toks
      val (within, rest) =
        case rest of
          (":", _) :: ("set", _) :: rest => (SOME S.is_set, rest)
        | ("in", _) :: rest => let val (a, rest) = term rest in (SOME (fn x => Mem (x, a)), rest) end
        | _ => (NONE, rest)
      val (p, rest) = formula (expect "." rest)
      fun one (x, q) = make x (case within of SOME g => guard (g (N (x, 0))) q | NONE => q)
    in (List.foldr one p xs, rest) end
  and relation toks =
    let
      val (a, rest) = term toks
      fun with_right make rest = let val (b, rest) = term rest in (make b, rest) end
    in
      case rest of
        ("in", _) :: rest => with_right (fn b => Mem (a, b)) rest
      | ("=", _) :: rest => with_right (fn b => Equ (a, b)) rest
      | ("c=", _) :: rest => with_right (fn b => Pred ("Subclass", [a, b])) rest
      | _ => raise Syntax "in, = or c="
    end
  and predicate toks =
    let val (P, rest) = name toks in
      case rest of
        ("(", _) :: rest => let val (ts, rest) = list term rest in (Pred (P, ts), expect ")" rest) end
      | _ => (Pred (P, []), rest)
    end

  (* reasons *)
  datatype reason =
      Name of string
    | At of reason * tm list                   (* h[t, ...]           a universal theorem at terms *)
    | Apply of reason * reason                 (* h k                 modus ponens *)
    | Fst of reason | Snd of reason            (* fst(h), snd(h)      the parts of a conjunction *)
    | Both of reason list                      (* (h, k, ...)         a conjunction, bracketed to the right *)
    | Fn of string * reason                    (* fn(h. a)            an implication *)
    | Witness of tm * reason                   (* witness(t, h)       an existence *)
    | Refl of tm                               (* refl(t)             t = t *)
    | Subst of string * fm * reason * reason   (* subst(x. p, e, h)   p at b, from e : a = b and h : p at a *)
    | Members of tm * tm                       (* comprehension(t, {x | p})   t in {x | p} <--> isSet(t) /\ p[t] *)
    | Tableau of reason list * string list     (* tableau(h, k; keeping f)    found by BaseTableau.by *)

  (* the arguments of a search:  h, k; WORD f, g )   where each half may be missing *)
  fun given item word toks =
    let
      val (hs, rest) = case toks of (t, _) :: _ => if t = ")" orelse t = ";" then ([], toks) else list item toks | [] => ([], toks)
      val (fs, rest) = case rest of (";", _) :: rest => list name (expect word rest) | _ => ([], rest)
    in (hs, fs, expect ")" rest) end

  fun reason toks =
    let
      fun begins ((t, _) :: _ : token list) = t = "(" orelse (starts_word t andalso not (List.exists (fn r => r = t) reserved))
        | begins [] = false
      fun more (f, rest) = if begins rest then let val (x, rest) = item rest in more (Apply (f, x), rest) end else (f, rest)
    in more (item toks) end
  and item toks =
    let
      fun places (f, ("[", _) :: rest) = let val (ts, rest) = list term rest in places (At (f, ts), expect "]" rest) end
        | places found = found
    in places (head toks) end
  and head toks =
    case toks of
      ("(", _) :: rest =>
        (case list reason rest of ([a], rest) => (a, expect ")" rest) | (hs, rest) => (Both hs, expect ")" rest))
    | ("fst", _) :: rest => let val (h, rest) = reason (expect "(" rest) in (Fst h, expect ")" rest) end
    | ("snd", _) :: rest => let val (h, rest) = reason (expect "(" rest) in (Snd h, expect ")" rest) end
    | ("refl", _) :: rest => let val (t, rest) = term (expect "(" rest) in (Refl t, expect ")" rest) end
    | ("fn", _) :: rest =>
        let val (h, rest) = name (expect "(" rest) val (a, rest) = reason (expect "." rest) in (Fn (h, a), expect ")" rest) end
    | ("witness", _) :: rest =>
        let val (t, rest) = term (expect "(" rest) val (h, rest) = reason (expect "," rest) in (Witness (t, h), expect ")" rest) end
    | ("comprehension", _) :: rest =>
        let val (t, rest) = term (expect "(" rest) val (a, rest) = term (expect "," rest) in (Members (t, a), expect ")" rest) end
    | ("subst", _) :: rest =>
        let
          val (x, rest) = name (expect "(" rest)
          val (p, rest) = formula (expect "." rest)
          val (e, rest) = reason (expect "," rest)
          val (h, rest) = reason (expect "," rest)
        in (Subst (x, p, e, h), expect ")" rest) end
    | ("tableau", _) :: rest =>
        let val (hs, keep, rest) = given reason "keeping" (expect "(" rest) in (Tableau (hs, keep), rest) end
    | _ => let val (h, rest) = name toks in (Name h, rest) end

  (* h : p and k : q and ...   the names of the parts of the conjunction p /\ q /\ ... *)
  type parts = (string * fm) list
  datatype proof = By of reason | Lines of (int * line) list     (* each line with its number in the text *)
  and line =
      Fix of string list
    | Assume of parts
    | Let of string * tm
    | Have of parts * proof
    | Obtain of string * parts * reason
    | Show of reason                          (* the last line, before qed *)
  datatype how = Search of string list * string list     (* by search(h, k; unfolding F)    found by ClassProver *)
               | Proof of proof
  datatype declaration =
      Use of string
    | Axiom of string * fm
    | Define of string * string * tm          (* the parameters are words of one string, as in BaseLibrary *)
    | Predicate of string * string * fm
    | Theorem of string * fm * how
    | Lemma of string * fm * how

  fun stated toks =
    list_by "and" (fn toks => let val (h, rest) = name toks val (p, rest) = formula (expect ":" rest) in ((h, p), rest) end) toks

  (* the lines of a proof up to its qed, the last one read first in done *)
  fun lines done (toks : token list) : (int * line) list * token list =
    let
      fun line toks =
        case toks of
          ("fix", _) :: rest => let val (xs, rest) = names rest in (Fix xs, expect ";" rest) end
        | ("assume", _) :: rest => let val (parts, rest) = stated rest in (Assume parts, expect ";" rest) end
        | ("let", _) :: rest =>
            let val (x, rest) = name rest val (t, rest) = term (expect ":=" rest) in (Let (x, t), expect ";" rest) end
        | ("have", _) :: rest =>
            let val (parts, rest) = stated rest val (how, rest) = proof rest in (Have (parts, how), expect ";" rest) end
        | ("obtain", _) :: rest =>
            let
              val (x, rest) = name rest
              val (parts, rest) = stated (expect "with" rest)
              val (r, rest) = reason (expect "from" rest)
            in (Obtain (x, parts, r), expect ";" rest) end
        | ("show", _) :: rest => let val (r, rest) = reason rest in (Show r, expect "qed" (expect ";" rest)) end
        | (t, _) :: _ => raise BASE ("expected fix, assume, let, have, obtain or show instead of " ^ t)
        | [] => raise BASE "the proof has no end"
      val (l, rest) = located line toks
      val done = ((case toks of (_, n) :: _ => n | [] => 0), l) :: done
    in case l of Show _ => (List.rev done, rest) | _ => lines done rest end
  and proof (("by", _) :: rest) = let val (r, rest) = reason rest in (By r, rest) end
    | proof toks = let val (ls, rest) = lines [] (expect "proof" toks) in (Lines ls, rest) end

  fun theorem toks =
    let
      val (c, rest) = name toks
      val (p, rest) = formula (expect ":" rest)
    in
      case rest of
        ("by", _) :: ("search", _) :: rest =>
          let val (cited, unfolded, rest) = case rest of ("(", _) :: rest => given name "unfolding" rest | _ => ([], [], rest)
          in ((c, p, Search (cited, unfolded)), rest) end
      | _ => let val (how, rest) = proof rest in ((c, p, Proof how), rest) end
    end
  fun params toks =
    case toks of ("(", _) :: rest => let val (xs, rest) = list name rest in (String.concatWith " " xs, expect ")" rest) end | _ => ("", toks)
  fun declaration toks =
    case toks of
      ("use", _) :: (f, _) :: rest =>
        if String.isPrefix "\"" f then (Use (String.extract (f, 1, NONE)), rest) else raise Syntax "the name of a file in quotation marks"
    | ("axiom", _) :: rest => let val (c, rest) = name rest val (p, rest) = formula (expect ":" rest) in (Axiom (c, p), rest) end
    | ("define", _) :: rest =>
        let val (f, rest) = name rest val (ps, rest) = params rest val (t, rest) = term (expect ":=" rest) in (Define (f, ps, t), rest) end
    | ("predicate", _) :: rest =>
        let val (P, rest) = name rest val (ps, rest) = params rest val (p, rest) = formula (expect ":=" rest) in (Predicate (P, ps, p), rest) end
    | ("theorem", _) :: rest => let val (t, rest) = theorem rest in (Theorem t, rest) end
    | ("lemma", _) :: rest => let val (t, rest) = theorem rest in (Lemma t, rest) end
    | (t, _) :: _ => raise Syntax ("use, axiom, define, predicate, lemma or theorem instead of " ^ t)
    | [] => raise Syntax "a declaration instead of the end"
  fun declarations [] done = List.rev done
    | declarations (toks : token list) done =
        let val (d, rest) = located (fn toks => let val (d, rest) = declaration toks in (d, expect ";" rest) end) toks
        in declarations rest ((line_of toks, d) :: done) end

  (* the declarations of a text, each with the line on which it begins *)
  fun read text = declarations (located (fn toks => expect ";" (expect "BASE" (expect "theory" toks))) (tokens text)) []

  (* The statement of the theorem or axiom c as a formula of the pedestal *)
  fun statement (c, p) =
    let val q = BaseHilbert.form_of p
    in if BaseLanguage.only_names [] q then q else raise BASE ("free names in the statement of " ^ c) end
end;
