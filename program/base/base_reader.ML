(* program/base/base_reader.ML: the reader of the libraries of BASE that are written as text (theories/*.base).
   Load after base_library.ML. Untrusted: a proof is built by BaseTrees, BaseTableau and ClassProver, so each theorem comes
   from BasePedestal. Definitions and theorems go into the tables of BaseLibrary.
   Language: base_reader.ML.dev.md; grammar: docs/reference/syntaxes/grammars/base.peg. *)

structure BaseReader =
struct
  local
    open ClassSurface
    structure L = BaseLanguage
    structure D = BaseTrees
    structure H = BaseHilbert
    structure S = ClassSurface
    exception Syntax of string     (* what was expected; only the parser sees it, to try another reading *)
    val BASE = L.BASE

    (* tokens with their lines *)
    type token = string * int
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

    (* run f; a refusal gets the line on which its declaration or line of a proof begins *)
    fun located toks f =
      let
        fun fail message =
          raise BASE (if String.isPrefix "line " message then message
                      else "line " ^ (case toks of (_, n) :: _ => Int.toString n | [] => "end") ^ ": " ^ message)
      in f () handle Syntax m => fail ("expected " ^ m) | L.BASE m => fail m | H.HILBERT m => fail m end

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

    (* Proofs. facts: the sequents that names stand for, the latest first; lets: the local names of terms *)
    type env = {facts : (string * D.sequent) list, lets : (string * tm) list}
    fun form ({lets, ...} : env) p = H.form_of (S.put_names lets p)
    fun term_in ({lets, ...} : env) t =
      case S.put_names lets (Mem (t, t)) of Mem (u, _) => H.term_of u | _ => raise BASE "term_in"
    fun known h = List.exists (fn (k, _) => k = h) (!BaseLibrary.table)
    (* [WHY] The proof tree of each theorem that the reader has proved. A theorem of the pedestal is one step after the other, much
       longer than its tree, and MKTDS translates the trees (../mktds/mktds_from_base.ML). *)
    val trees : (string * D.sequent) list ref = ref []
    fun sequent h =
      case List.find (fn (k, _) => k = h) (!trees) of
        SOME (_, s) => s
      | NONE => (case BaseLibrary.get h of (_, SOME th) => D.of_thm th | _ => raise BASE ("the theorem " ^ h ^ " has no proof"))
    fun look ({facts, ...} : env) h =
      case List.find (fn (k, _) => k = h) facts of
        SOME (_, s) => s
      | NONE =>
          if known h then
            sequent h
          else raise BASE ("no hypothesis, theorem or axiom " ^ h)
    fun with_fact (h, s) ({facts, lets} : env) : env =
      if List.exists (fn (k, _) => k = h) facts orelse known h then raise BASE ("the name " ^ h ^ " is taken")
      else {facts = (h, s) :: facts, lets = lets}
    val shown = BasePrint.formula
    fun fresh_for p x = if L.occurs x p then fresh_for p (x ^ "'") else x

    fun infer env r =
      case r of
        Name h => look env h
      | At (h, ts) => List.foldl (fn (t, s) => D.allE (term_in env t) s) (infer env h) ts
      | Apply (f, x) =>
          let val s = infer env f in
            case D.concl s of L.Imp (p, _) => D.impE s (check env x p) | p => raise BASE ("no implication: " ^ shown p)
          end
      | Fst h => D.conjE1 (infer env h)
      | Snd h => D.conjE2 (infer env h)
      | Refl t => D.refl (term_in env t)
      | Subst (x, p, e, h) =>
          let val (s, q) = (infer env e, form env p) in
            case D.concl s of
              L.Eq (a, _) => D.subst x q s (check env h (L.subst [(x, a)] q))
            | p => raise BASE ("no equation: " ^ shown p)
          end
      | Members (t, a) =>
          (case term_in env a of
             L.Abs b =>
               let val z = fresh_for b "z"
               in D.allE (term_in env t) (D.of_thm (BasePedestal.inst_meta "F" [z] (L.instantiate (L.Free z) b) BaseTheorems.comprehension)) end
           | _ => raise BASE "comprehension: not a class term")
      | _ => raise BASE "this reason needs its statement: give it a name with have"
    (* a sequent with the conclusion goal *)
    and check env r goal =
      case (r, goal) of
        (Both (a :: rest), L.Imp (L.Imp (p, L.Imp (q, L.Bot)), L.Bot)) =>
          D.conjI (check env a p) (check env (case rest of [b] => b | _ => Both rest) q)
      | (Fn (h, a), L.Imp (p, q)) => D.impI p (check (with_fact (h, D.assume p) env) a q)
      | (Witness (t, h), L.Imp (L.All (L.Imp (b, L.Bot)), L.Bot)) =>
          let val (x, u) = (fresh_for b "x", term_in env t)
          in D.exI x (L.instantiate (L.Free x) b) u (check env h (L.instantiate u b)) end
      | (Tableau (hs, keep), _) =>
          let fun kept f = case List.find (fn a => #name a = f) L.term_abbreviations of SOME a => a | NONE => raise BASE ("no term abbreviation " ^ f)
          in BaseTableau.by (List.map kept keep) (List.map (infer env) hs) goal end
      | _ =>
          let val s = infer env r
          in if D.concl s = goal then s else raise BASE ("the reason proves " ^ shown (D.concl s) ^ ", not " ^ shown goal) end

    (* h : p and k : q and ...   the names of the parts of the conjunction p /\ q /\ ... *)
    fun stated toks =
      list_by "and" (fn toks => let val (h, rest) = name toks val (p, rest) = formula (expect ":" rest) in ((h, p), rest) end) toks
    fun together ps = case List.rev ps of q :: qs => List.foldl (fn (p, q) => L.conj p q) q qs | [] => raise BASE "together"
    fun forms env parts = List.map (form env o #2) parts
    fun with_parts parts s env =
      case parts of
        [] => env
      | [(h, _)] => with_fact (h, s) env
      | (h, _) :: rest => with_parts rest (D.conjE2 s) (with_fact (h, D.conjE1 s) env)

    (* the lines of a proof up to its qed *)
    fun lines env goal (toks : token list) : D.sequent * token list =
      located toks (fn () =>
        case toks of
          ("fix", _) :: rest =>
            let
              val (xs, rest) = names rest
              val rest = expect ";" rest
              fun fix [] p = lines env p rest
                | fix (x :: xs) (L.All b) =
                    if L.occurs x b orelse List.exists (fn (y, _) => y = x) (#lets env) then raise BASE (x ^ " is in the statement already")
                    else let val (s, rest) = fix xs (L.instantiate (L.Free x) b) in (D.allI x s, rest) end
                | fix _ p = raise BASE ("fix: not a universal formula: " ^ shown p)
            in fix xs goal end
        | ("assume", _) :: rest =>
            let val (parts, rest) = stated rest
                val p = together (forms env parts) in
              case goal of
                L.Imp (q, r) =>
                  if p <> q then raise BASE ("the premise is " ^ shown q)
                  else let val (s, rest) = lines (with_parts parts (D.assume p) env) r (expect ";" rest) in (D.impI p s, rest) end
              | _ => raise BASE ("assume: not an implication: " ^ shown goal)
            end
        | ("let", _) :: rest =>
            let
              val (x, rest) = name rest
              val (t, rest) = term (expect ":=" rest)
              val {facts, lets} = env
              val t = case S.put_names lets (Mem (t, t)) of Mem (u, _) => u | _ => t
              val _ = if L.occurs x goal orelse List.exists (fn (y, _) => y = x) lets
                         orelse List.exists (fn (_, s) => List.exists (L.occurs x) (D.concl s :: D.hyps s)) facts
                      then raise BASE (x ^ " is used already") else ()
            in lines {facts = facts, lets = (x, t) :: lets} goal (expect ";" rest) end
        | ("have", _) :: rest =>
            let
              val (parts, rest) = stated rest
              val (s, rest) = proof_of env (together (forms env parts)) rest
            in lines (with_parts parts s env) goal (expect ";" rest) end
        | ("obtain", _) :: rest =>
            let
              val (x, rest) = name rest
              val (parts, rest) = stated (expect "with" rest)
              val (r, rest) = reason (expect "from" rest)
              val p = together (forms env parts)
              val s = check env r (L.ex x p)
              val (body, rest) = lines (with_parts parts (D.assume p) env) goal (expect ";" rest)
            in (D.exE x p s body, rest) end
        | ("show", _) :: rest =>
            let val (r, rest) = reason rest val s = check env r goal in (s, expect "qed" (expect ";" rest)) end
        | (t, _) :: _ => raise BASE ("expected fix, assume, let, have, obtain or show instead of " ^ t)
        | [] => raise BASE "the proof has no end")
    and proof_of env p (("by", _) :: rest) = let val (r, rest) = reason rest in (check env r p, rest) end
      | proof_of env p toks = lines env p (expect "proof" toks)

    val lemmas : string list ref = ref []         (* the theorems declared with the word lemma *)
    val files : string list ref = ref []          (* the files that have been read *)

    fun theorem toks =
      let
        val (c, rest) = name toks
        val _ = if known c then raise BASE ("the name " ^ c ^ " is taken") else ()
        val (p, rest) = formula (expect ":" rest)
        val _ = if L.only_names [] (H.form_of p) then () else raise BASE ("free names in the statement of " ^ c)
      in
        case rest of
          ("by", _) :: ("search", _) :: rest =>     (* ClassProver adds the theorem itself *)
            let val (cited, unfolded, rest) = case rest of ("(", _) :: rest => given name "unfolding" rest | _ => ([], [], rest)
                val cited = String.concatWith " " cited
            in (if List.null unfolded then BaseLibrary.prove c cited p
                else BaseLibrary.unfold_all (String.concatWith " " ("Subclass" :: unfolded)) c cited p;
                (c, rest)) end
        | _ => let val (s, rest) = proof_of {facts = [], lets = []} (H.form_of p) rest
               in BaseLibrary.add c p (D.theorem s); trees := (c, s) :: !trees; (c, rest) end
      end
    fun params toks =
      case toks of ("(", _) :: rest => let val (xs, rest) = list name rest in (String.concatWith " " xs, expect ")" rest) end | _ => ("", toks)
    fun declaration folder toks =
      case toks of
        ("use", _) :: (f, _) :: rest =>
          if String.isPrefix "\"" f then (read_once (folder ^ String.extract (f, 1, NONE)); rest) else raise Syntax "the name of a file in quotation marks"
      | ("axiom", _) :: rest =>
          let val (c, rest) = name rest val (p, rest) = formula (expect ":" rest)
          in if known c then raise BASE ("the name " ^ c ^ " is taken") else BaseLibrary.axiom c p; rest end
      | ("define", _) :: rest =>
          let val (f, rest) = name rest val (ps, rest) = params rest val (t, rest) = term (expect ":=" rest)
          in BaseLibrary.define_term f ps t; rest end
      | ("predicate", _) :: rest =>
          let val (P, rest) = name rest val (ps, rest) = params rest val (p, rest) = formula (expect ":=" rest)
          in BaseLibrary.define_pred P ps p; rest end
      | ("theorem", _) :: rest => #2 (theorem rest)
      | ("lemma", _) :: rest => let val (c, rest) = theorem rest in lemmas := c :: !lemmas; rest end
      | (t, _) :: _ => raise Syntax ("use, axiom, define, predicate, lemma or theorem instead of " ^ t)
      | [] => []
    and declarations _ [] = ()
      | declarations folder toks =
          declarations folder (located toks (fn () => expect ";" (declaration folder toks)))
    and read_text folder text =
      let val toks = tokens text
      in declarations folder (located toks (fn () => expect ";" (expect "BASE" (expect "theory" toks)))) end
    and read_once path =
      if List.exists (fn f => f = path) (!files) then () else
      let
        val file = TextIO.openIn path
        val text = TextIO.inputAll file before TextIO.closeIn file
        val _ = files := path :: !files
        val name_of = List.last (String.fields (fn c => c = #"/") path)
      in read_text (String.substring (path, 0, String.size path - String.size name_of)) text
         handle L.BASE m => raise BASE (if String.isSubstring ".base, line " m then m else name_of ^ ", " ^ m) end
  in
    (* read a file with those it uses, each once; read a text whose files are in a folder *)
    val read = read_once
    val read_text = read_text
    (* a theorem that has been read, as a sequent without hypotheses *)
    val sequent = sequent
    (* the theorems without the lemmas and the axioms, in the order of the files *)
    fun theorems () =
      List.filter (fn (n, _) => not (List.exists (fn l => l = n) (!lemmas) orelse List.exists (fn (a, _) => a = n) L.axioms))
        (BaseLibrary.theorems ())
    (* read a file; the theorems that this has added *)
    fun added_by path = let val known = List.length (theorems ()) in read path; List.drop (theorems (), known) end
  end
end;
