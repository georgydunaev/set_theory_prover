(* program/mktds/mktds_reader.ML: reads .mktds files, the source format of MKTDS: the libraries that a file uses, definitions, theorem
   schemes and theorems with their proofs in steps, and labels "usage discouraged". The files as libraries: mktds_theory_files.ML.
   Untrusted: each step calls a rule of the pedestal, and a result is a value of MKTDSPedestal.thm.
   Grammar: docs/reference/syntaxes/grammars/mktds.peg; meaning: docs/reference/syntaxes/mktds_file_syntax.tex; choices:
   mktds_reader.ML.dev.md. *)
use "mktds/mktds_schemes.ML";
use "mktds/mktds_side_conditions.ML";
structure MKTDSReader =
struct
  local
    open MKTDSLanguage
    structure K = MKTDSPedestal
    structure U = MKTDSSchemes
  in
    (* the name of a used scheme and the side conditions of the instance *)
    type use = string * cond list
    (* cites: the names of the schemes and theorems that the steps cite; source: the declaration as it is written *)
    datatype entry =
        Scheme of {name : string, meaning : string, cites : string list, proof : U.proof, source : string}
      | Theorem of {name : string, meaning : string, cites : string list, uses : use list, theorem : K.thm, source : string}
      | Definition of {name : string, meaning : string, definition : definition, source : string}
      | Discouraged of string * DiscouragedUsage.Advice

    (* ---- tokens ---- *)
    datatype token = Name of string | Mark of string | Text of string | Bits of bool list | End
    (* the token, and the places of the file where it begins and ends *)
    type place = {token : token, from : int, to : int}
    fun line_of text i = 1 + List.length (List.filter (fn c => c = #"\n") (String.explode (String.substring (text, 0, i))))
    fun refuse text i m = raise MKTDS ("line " ^ Int.toString (line_of text i) ^ ": " ^ m)
    (* a longer mark stands before its beginnings *)
    val marks = ["<-->", "-->", ":=", "!=", "/\\", "\\/", "~", "=", ":", ";", ",", ".", "(", ")", "[", "]", "{", "}", "|", "/", "_"]
    fun is_name_char c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
    fun tokens text : place list =
      let
        val n = size text
        fun span ok i = if i < n andalso ok (String.sub (text, i)) then span ok (i + 1) else i
        (* a hyphen before a letter belongs to a name, as in the reason model-specific *)
        fun name_end i =
          let val j = span is_name_char i
          in if j + 1 < n andalso String.sub (text, j) = #"-" andalso Char.isAlpha (String.sub (text, j + 1)) then name_end (j + 1) else j end
        fun starts i m = i + size m <= n andalso String.substring (text, i, size m) = m
        fun go i acc =
          if i >= n then List.rev ({token = End, from = n, to = n} :: acc)
          else
            let
              val c = String.sub (text, i)
              fun upto j t = go j ({token = t, from = i, to = j} :: acc)
              val rest = Substring.string (Substring.extract (text, i, SOME (Int.min (n - i, 200))))
            in
              if Char.isSpace c then go (i + 1) acc
              else if c = #"#" then go (span (fn d => d <> #"\n") i) acc
              else if c = #"\"" then
                let val j = span (fn d => d <> #"\"" andalso d <> #"\n") (i + 1)
                in if j < n andalso String.sub (text, j) = #"\"" then upto (j + 1) (Text (String.substring (text, i + 1, j - i - 1)))
                   else refuse text i "a text in quotation marks ends in its line" end
              else if c = #"'" then
                let val j = span (fn d => d = #"0" orelse d = #"1") (i + 1)
                in if j > i + 1 andalso starts j "'b" then upto (j + 2) (Bits (List.map (fn d => d = #"1") (String.explode (String.substring (text, i + 1, j - i - 1)))))
                   else refuse text i "a list of bits is written as '0101'b" end
              else if starts i "exists!" then upto (i + 7) (Mark "exists!")
              else case (DisplayName.scan (String.explode rest) handle DisplayName.Malformed m => refuse text i m) of
                SOME (name, _) => upto (i + size name) (Name name)
              | NONE =>
                  if Char.isAlphaNum c then
                    let val j = name_end i in upto j (Name (String.substring (text, i, j - i))) end
                  else case List.find (starts i) marks of
                    SOME m => upto (i + size m) (Mark m)
                  | NONE => refuse text i ("the sign " ^ String.str c)
            end
      in go 0 [] end

    (* ---- names ----
       A name that begins with a capital letter is a metavariable for a term or a formula; the place where it stands tells which.
       Another name is a symbol of the language, or a variable: in a scheme a metavariable for a variable, in a theorem a name. *)
    fun is_capital s = Char.isUpper (String.sub (s, if String.sub (s, 0) = #"\\" then 1 else 0))
    val reserved = ["forall", "exists", "in", "notin", "Bot"]
    (* the words that begin a step of a proof in blocks; before "=" they are names of steps *)
    val block_words = ["fix", "assume", "suppose", "have", "obtain", "calc", "cases", "unfold", "let", "show"]
    fun symbol s = K.definition_of s
    fun is_symbol s = s = "choice" orelse isSome (symbol s)

    (* what a declaration may use *)
    type library = {scheme : string -> U.proof option, theorem : string -> K.thm option}
    (* use: loads a library; SOME: why not. home: the library that gives a name of a kind ("scheme", "theorem", "symbol"), if the file does
       not use that library *)
    type surroundings = {library : library, use : string -> string option, home : string -> string -> string option}

    (* the reasons that a library adds: the word before "by", and the search *)
    type search = {known : cond list, opening : string list} -> K.thm list -> expr -> K.thm
    val added_reasons : (string * search) list ref = ref []
    fun add_reason (word, search) = (Libraries.give "reason" word; added_reasons := (word, search) :: !added_reasons)

    exception Shown of U.proof                          (* the goal of a block is proved *)
    fun read_in ({library, use, home} : surroundings) text : entry list =
      let
        val left = ref (tokens text)
        val last = ref 0                                                    (* where the last token taken ends *)
        fun now () = #token (hd (!left))
        fun after () = case !left of _ :: p :: _ => #token p | _ => End
        fun here () = #from (hd (!left))
        fun fail m = refuse text (here ()) m
        fun shown t = case t of Name s => s | Mark s => s | Text s => "\"" ^ s ^ "\"" | Bits bs => MKTDSPrint.shown_bits bs | End => "the end of the file"
        fun must_see kind s = case home kind s of
            SOME file => fail (s ^ " is given by " ^ file ^ ", which this file does not use: add  use \"" ^ file ^ "\";") | NONE => ()
        (* [WHY] The pedestal knows the symbols of all libraries that happen to be loaded. So each name is compared with those that are not used. *)
        fun next () = let val p = hd (!left) in (case #token p of Name s => must_see "symbol" s | _ => (); if #token p = End then () else left := tl (!left); last := #to p; #token p) end
        fun at t = now () = t
        fun mark m = at (Mark m)
        fun word w = at (Name w)
        fun take t = if at t then ignore (next ()) else fail (shown t ^ " expected, but there is " ^ shown (now ()))
        fun take_mark m = take (Mark m)
        fun taken t = at t andalso (ignore (next ()); true)
        fun name () = case now () of
            Name s => if member s reserved then fail (s ^ " is no name") else (ignore (next ()); s)
          | t => fail ("a name expected, but there is " ^ shown t)
        fun list_of item stop = if taken (Mark stop) then [] else
          let fun more () = let val a = item () in if taken (Mark ",") then a :: more () else (take_mark stop; [a]) end in more () end

        (* ---- terms and formulas ---- *)
        val in_scheme = ref false
        val abbreviations : (string * expr) list ref = ref []               (* let x := t; *)
        fun as_variable s =
          if is_capital s then fail ("a variable begins with a small letter: " ^ s)
          else if is_symbol s then fail (s ^ " is a symbol, not a variable")
          else if !in_scheme then MV s else V s
        fun variable () = as_variable (name ())
        fun node s es = Node (s, [], es)
        fun negated p = node "Not" [p]
        fun relation () = List.exists at [Mark "=", Mark "!=", Name "in", Name "notin"]
        (* the substitutions behind a metavariable: P[t/x] *)
        fun substituted e =
          if taken (Mark "[") then
            let val t = term () val _ = take_mark "/" val x = variable () val _ = take_mark "]" in substituted (Sub (e, t, x)) end
          else e
        and metavariable sort s =
          if !in_scheme then substituted (Meta (s, sort)) else fail ("a theorem has no metavariable: " ^ s)
        and arguments () = if taken (Mark "(") then list_of term ")" else []
        and term () =
          if taken (Mark "{") then
            let val x = variable () val _ = take_mark "|" val p = formula () val _ = take_mark "}" in class x p end
          else case now () of
            Text s => (ignore (next ()); MKTDSPrint.name_code s)
          | Bits bs => (ignore (next ()); MKTDSPrint.bit_list bs)
          | _ =>
            let val s = name () in
              if isSome (lookup s (!abbreviations)) then substituted (valOf (lookup s (!abbreviations)))
              else if is_symbol s then
                let val e = node s (arguments ())
                in if K.sort_of e = Term then e else fail (s ^ " makes a formula, not a term") end
              else if is_capital s then metavariable Term s
              else Var (as_variable s)
            end
        and formula () =
          case now () of
            Name "forall" =>
              let val _ = next () val x = variable () in
                if taken (Name "set") then (take_mark "."; Node ("AllSet", [x], [formula ()]))
                else if taken (Name "in") then let val a = term () in take_mark "."; Node ("AllIn", [x], [a, formula ()]) end
                else (take_mark "."; all x (formula ()))
              end
          | Name "exists" =>
              let val _ = next () val x = variable () in
                if taken (Name "in") then let val a = term () in take_mark "."; Node ("ExIn", [x], [a, formula ()]) end
                else (take_mark "."; Node ("Ex", [x], [formula ()]))
              end
          | Mark "exists!" => let val _ = next () val x = variable () in take_mark "."; Node ("ExUnique", [x], [formula ()]) end
          | _ => let val p = implication () in if taken (Mark "<-->") then node "Iff" [p, implication ()] else p end
        and implication () = let val p = junction () in if taken (Mark "-->") then imp p (implication ()) else p end
        (* p /\ q /\ r is one list of three members *)
        and junction () =
          let
            val p = closed ()
            fun members m = if taken (Mark m) then let val q = closed () in q :: members m end else []
          in if mark "/\\" then node "And" (p :: members "/\\") else if mark "\\/" then node "Or" (p :: members "\\/") else p end
        and closed () =
          case now () of
            Mark "~" => (ignore (next ()); negated (closed ()))
          | Mark "/\\" => (ignore (next ()); take_mark "["; node "And" (list_of formula "]"))
          | Mark "\\/" => (ignore (next ()); take_mark "["; node "Or" (list_of formula "]"))
          | Mark "(" => let val _ = next () val p = formula () in take_mark ")"; p end
          | Name "Bot" => (ignore (next ()); bot ())
          | Name s =>
              (case symbol s of
                 SOME {result = Form, ...} => let val _ = next () val e = node s (arguments ()) in (ignore (K.sort_of e); e) end
               | _ =>
                 if is_capital s andalso not (isSome (lookup s (!abbreviations))) then
                   let
                     val _ = next ()
                     (* [WHY] Whether the name stands for a formula or a term is seen only behind its substitutions. *)
                     val p = metavariable Form s
                     fun as_term e = case e of Sub (e, t, x) => Sub (as_term e, t, x) | Meta (m, _) => Meta (m, Term) | _ => e
                   in if relation () then related (as_term p) else p end
                 else related (term ()))
          | _ => related (term ())
        and related s =
          case now () of
            Mark "=" => (ignore (next ()); eq s (term ()))
          | Mark "!=" => (ignore (next ()); negated (eq s (term ())))
          | Name "in" => (ignore (next ()); mem s (term ()))
          | Name "notin" => (ignore (next ()); negated (mem s (term ())))
          | t => fail ("=, !=, in or notin expected, but there is " ^ shown t)
        fun in_brackets item = let val _ = take_mark "(" val e = item () in take_mark ")"; e end

        (* ---- side conditions, after the statement: it tells the sorts of the metavariables ---- *)
        fun conditions sorts =
          let
            fun expression () =
              case now () of
                Mark "(" => in_brackets formula
              | Name s => (case if is_capital s then lookup s sorts else SOME Term of
                    SOME Form => (ignore (next ()); metavariable Form s)
                  | SOME Term => term ()
                  | NONE => fail (s ^ " does not occur in the statement"))
              | _ => term ()
            fun pairs (x :: xs) = List.map (fn y => Distinct (x, y)) xs @ pairs xs | pairs [] = []
            fun variables () = case now () of Name _ => let val x = variable () in x :: variables () end | _ => []
            fun one () =
              if taken (Name "different") then
                (case variables () of xs as _ :: _ :: _ => pairs xs | _ => fail "at least two variables are different")
              else if after () = Name "not" then
                let val x = variable () in List.app (take o Name) ["not", "free", "in"]; [NotFree (x, expression ())] end
              else
                let val t = term () val _ = List.app (take o Name) ["free", "for"] val x = variable ()
                in take (Name "in"); [FreeFor (t, x, expression ())] end
            fun more () = let val cs = one () in if taken (Mark ",") then cs @ more () else cs end
          in if taken (Name "if") then more () else [] end

        (* ---- steps ---- *)
        val done : entry list ref = ref []                                  (* the last one first *)
        val find_scheme = fn s =>
          case List.find (fn Scheme {name, ...} => name = s | _ => false) (!done) of
            SOME (Scheme {proof, ...}) => SOME proof | _ => (must_see "scheme" s; #scheme library s)
        val find_theorem = fn s =>
          case List.find (fn Theorem {name, ...} => name = s | _ => false) (!done) of
            SOME (Theorem {theorem, ...}) => SOME theorem | _ => (must_see "theorem" s; #theorem library s)

        (* known: the side conditions stated; they hold in every step. used, cited: what the steps use, the last one first *)
        fun steps known used cited goal =
          let
            val proved : (string * U.proof) list ref = ref []
            (* a step that begins a proof gets the side conditions *)
            fun start p = if null known then p else U.with_conditions known p
            fun a_formula () = evaluate known (in_brackets formula)
            fun a_term () = evaluate known (in_brackets term)
            fun step () =
              let val s = name () in case lookup s (!proved) of SOME p => p | NONE => fail ("no step " ^ s) end
            fun all_steps () = if mark ";" then [] else let val p = step () in p :: all_steps () end
            fun number () = case Option.mapPartial Int.fromString (SOME (name ())) of SOME n => n | NONE => fail "a number expected"
            (* [x := y, P := (formula)]: sorts are those of the metavariables of the axiom or scheme *)
            fun assignment sorts : assignment =
              let
                fun one () =
                  let val m = name () val _ = take_mark ":=" in
                    if is_capital m then
                      case lookup m sorts of
                        SOME Form => ([], [(m, a_formula ())])
                      | SOME Term => ([], [(m, a_term ())])
                      | NONE => fail ("no metavariable " ^ m)
                    else ([(m, variable ())], [])
                  end
                val given = if taken (Mark "[") then list_of one "]" else []
                val a as {vars, exprs} = {vars = List.concat (List.map #1 given), exprs = List.concat (List.map #2 given)}
              in if distinct (List.map #1 vars @ List.map #1 exprs) then a else fail "a metavariable twice" end
            fun sorts_of th = List.concat (List.map metas (K.concl th :: K.hyps th) @ List.map metas_cond (K.conds th))
            (* [WHY] The rules are given to functions, because the arguments are read from left to right. *)
            fun by1 f = f (step ())
            fun by2 f = let val p = step () in f p (step ()) end
            fun by3 f = let val p = step () in by2 (f p) end
            fun rule () =
              case name () of
                "assume" => start (U.assume (a_formula ()))
              | "impI" => let val p = a_formula () in U.impI p (step ()) end
              | "impE" => by2 U.impE
              | "allI" => let val x = variable () in U.allI x (step ()) end
              | "allE" => let val t = a_term () in U.allE t (step ()) end
              | "notI" => let val p = a_formula () in U.notI p (step ()) end
              | "notE" => by2 U.notE
              | "andI" => let val ps = all_steps () in if null ps then start (U.andI []) else U.andI ps end
              | "andE" => let val i = number () in U.andE i (step ()) end
              | "orI" =>
                  let val i = number ()
                      fun others () = if mark "(" then let val p = a_formula () in p :: others () end else []
                      val ps = others ()
                  in U.orI i ps (step ()) end
              | "orE" => let val r = a_formula () val p = step () in U.orE r p (all_steps ()) end
              | "iffI" => by2 U.iffI
              | "iffE1" => by1 U.iffE1
              | "iffE2" => by1 U.iffE2
              | "exI" => let val x = variable () val p = a_formula () val t = a_term () in U.exI x p t (step ()) end
              | "exE" => by2 U.exE
              | "exUniqueI" => let val x = variable () val p = a_formula () val t = a_term () in by2 (U.exUniqueI x p t) end
              | "exUniqueE1" => by1 U.exUniqueE1
              | "exUniqueE2" => let val s = a_term () val t = a_term () in by3 (U.exUniqueE2 s t) end
              | "allSetI" => let val x = variable () in U.allSetI x (step ()) end
              | "allSetE" => by2 U.allSetE
              | "allInI" => let val x = variable () val a = a_term () in U.allInI x a (step ()) end
              | "allInE" => by2 U.allInE
              | "exInI" => let val x = variable () val p = a_formula () in by2 (U.exInI x p) end
              | "exInE" => by2 U.exInE
              | "definition" =>
                  let val s = name () in start (U.definition s (if taken (Mark "[") then list_of variable "]" else [])) end
              | "axiom" =>
                  let
                    val s = name ()
                    val sorts = case List.find (fn (n, _, _) => n = s) K.axioms of
                        SOME (_, cs, p) => metas p @ List.concat (List.map metas_cond cs) | NONE => fail ("no axiom " ^ s)
                    val a = assignment sorts
                    (* MKTDSSchemes has functions of their own for these two axioms, so that a new run knows its conditions *)
                    fun comprehension f =
                      case (lookup "x" (#vars a), lookup "P" (#exprs a), lookup "T" (#exprs a)) of
                        (SOME x, SOME p, SOME t) => f x p t | _ => fail (s ^ " needs x, P and T")
                  in start (case s of
                       "comprehension_elim" => comprehension U.class_elim
                     | "comprehension_intro" => comprehension U.class_intro
                     | _ => U.axiom s a) end
              | "scheme" =>
                  let val s = name () in case find_scheme s of
                    NONE => fail ("no scheme " ^ s)
                  | SOME p =>
                      let val a = assignment (sorts_of (U.theorem p)) in
                        cited := s :: !cited;
                        if !in_scheme then U.instance known a p
                        else let val th = K.instantiate a (U.theorem p) in used := (s, K.conds th) :: !used; U.known_theorem th end
                      end
                  end
              | "theorem" =>
                  let val s = name () in case find_theorem s of
                    NONE => fail ("no theorem " ^ s)
                  | SOME th => (cited := s :: !cited; start (U.known_theorem th)) end
              | s => fail ("no rule " ^ s)
            (* ---- proofs in blocks ----
               goal: what is left to prove; close: from its proof one of the goal of the block. *)
            fun an_expression parse = evaluate known (parse ())
            val reason = U.reason known
            fun fact () =
              case (now (), after ()) of
                (Name s, Name _) =>
                  if member s ["definition", "axiom", "scheme", "theorem"] then rule () else named ()
              | _ => named ()
            and named () =
              let
                val s = name ()
                val p = case lookup s (!proved) of
                    SOME p => p
                  | NONE => (case find_theorem s of
                      SOME th => (cited := s :: !cited; start (U.known_theorem th))
                    | NONE => (case List.find (fn (n, _, p) => n = s andalso null (metas p)) K.axioms of
                        SOME _ => start (U.axiom s {vars = [], exprs = []}) | NONE => fail ("no step, theorem or axiom without metavariables " ^ s)))
                fun argument () = if taken (Mark "_") then NONE else SOME (an_expression term)
              in if taken (Mark "[") then U.specialize known (list_of argument "]") p else p end
            (* the reason, or the proof, of goal *)
            fun added_reason () = after () = Name "by" andalso (case now () of Name s => isSome (lookup s (!added_reasons)) | _ => false)
            fun because goal =
              if word "by" then by_facts reason goal
              else if word "proof" then block goal
              else case (now (), after ()) of
                  (Name s, Name "by") =>
                    (case lookup s (!added_reasons) of
                       SOME search => (must_see "reason" s; ignore (next ()); by_facts (U.searched search known) goal)
                     | NONE => fail ("no reason " ^ s ^ " by; a library may give it"))
                | _ => fail ("by or proof expected, but there is " ^ shown (now ()))
            and by_facts search goal =
                let
                  val _ = take (Name "by")
                  fun ends () = mark ";" orelse word "opening" orelse List.exists at [Mark "=", Mark "-->", Mark "<-->"]
                  fun facts () = let val p = fact () in if taken (Mark ",") then p :: facts () else [p] end
                  val ps = if ends () then [] else facts ()
                  fun names () = case now () of Name _ => let val s = name () in s :: names () end | _ => []
                in search (if taken (Name "opening") then names () else []) ps goal end
            and enter (s, p) =
              if isSome (lookup s (!proved)) then fail ("two steps " ^ s) else proved := (s, p) :: !proved
            and labelled () = let val s = name () val _ = take_mark ":" in (s, an_expression formula) end
            (* a variable of which nothing is known yet; the pedestal would refuse the end of the proof, here the message says why *)
            and new_variable others =
              let val x = variable ()
                  val taken_ = List.exists (not o absent known x) (List.filter ground (others @ List.concat (List.map (K.hyps o U.theorem o #2) (!proved))))
              in if taken_ then fail ("the name " ^ MKTDSPrint.variable x ^ " is used already") else x end
            and block goal =
              let
                val (outer, short) = (!proved, !abbreviations)
                val _ = take (Name "proof")
                val p = items (goal, fn p => p)
              in proved := outer; abbreviations := short; p end
            and items (goal, close) =
              if taken (Name "qed") then
                let val p = step () in
                  if K.concl (U.theorem p) = goal then close p
                  else fail ("the last step proves " ^ MKTDSPrint.theorem (U.theorem p) ^ ", and to prove is " ^ MKTDSPrint.scope goal)
                end
              else
                let
                  val from = here ()
                  val said = case now () of Name s => s | _ => ""
                  fun located f = f () handle MKTDS m =>
                    if String.isPrefix "line " m then raise MKTDS m else refuse text from ((if said = "" then "" else said ^ ": ") ^ m)
                in
                  if member said block_words andalso after () <> Mark "=" then
                    (case located (fn () => (ignore (next ()); item said (goal, close))) of
                       SOME goes_on => (take_mark ";"; items goes_on)
                     | NONE => raise MKTDS "items")
                    handle Shown p => (take_mark ";"; take (Name "qed"); close_at from close p)
                  else
                    let val s = name ()
                        val _ = if isSome (lookup s (!proved)) then fail ("two steps " ^ s) else take_mark "="
                        val p = rule () handle MKTDS m =>
                          if String.isPrefix "line " m then raise MKTDS m else refuse text from ("step " ^ s ^ ": " ^ m)
                    in take_mark ";"; proved := (s, p) :: !proved; items (goal, close) end
                end
            and close_at from close p = close p handle MKTDS m =>
              if String.isPrefix "line " m then raise MKTDS m else refuse text from ("the end of this proof: " ^ m)
            and item kind (goal, close) =
              let
                fun to_prove () = MKTDSPrint.scope goal
                fun on (new_goal, f) = SOME (new_goal, close o f)
              in
                case kind of
                  "fix" =>
                    let
                      fun one (goal, close) =
                        let
                          val x = new_variable []
                          val label = if taken (Name "with") then SOME (name ()) else NONE
                          (* p: the part behind the quantifier of y; back: from its proof the goal, with x for y *)
                          fun opened (y, p, assumed, back) =
                            let
                              val () = case (label, assumed) of
                                  (SOME s, SOME h) => enter (s, start (U.assume h))
                                | (SOME _, NONE) => fail "nothing is known of this variable, so with has nothing to name" | _ => ()
                            in (put known (Var x) y p, fn q => close (if x = y then back q else reason [] [back q] goal)) end
                        in
                          case goal of
                            Node ("All", [y], [p]) => opened (y, p, NONE, U.allI x)
                          | Node ("AllSet", [y], [p]) => opened (y, p, SOME (Node ("isSet", [], [Var x])), U.allSetI x)
                          | Node ("AllIn", [y], [a, p]) => opened (y, p, SOME (mem (Var x) a), U.allInI x a)
                          | _ => fail ("to prove is no statement for all: " ^ MKTDSPrint.scope goal)
                        end
                      fun more now_ = let val next_ = one now_ in if taken (Mark ",") then more next_ else next_ end
                    in SOME (more (goal, close)) end
                | "assume" =>
                    let
                      val (p, rest_, back) = case goal of
                          Node ("Imp", _, [p, q]) => (p, q, U.impI p) | Node ("Not", _, [p]) => (p, bot (), U.notI p)
                        | _ => fail ("to prove is no implication and no negation: " ^ to_prove ())
                      val s = name ()
                      val _ = if taken (Mark ":") then
                                if an_expression formula = p then () else fail ("the premise is " ^ MKTDSPrint.scope p) else ()
                    in enter (s, start (U.assume p)); on (rest_, back) end
                | "suppose" =>
                    let val (s, p) = labelled ()
                    in if p = negated goal orelse goal = negated p then () else fail ("to suppose is the negation of " ^ to_prove ());
                       enter (s, start (U.assume p)); on (bot (), fn q => reason [] [U.notI p q] goal) end
                | "have" =>
                    let val (s, p) = labelled () val q = because p in enter (s, q); SOME (goal, close) end
                | "obtain" =>
                    let
                      fun variables () = let val x = new_variable [goal] in if taken (Mark ",") then x :: variables () else [x] end
                      val xs = variables ()
                      val _ = take (Name "with")
                      fun parts () = let val l = labelled () in if taken (Mark ",") then l :: parts () else [l] end
                      val ls = parts ()
                      val both = case ls of [(_, p)] => p | _ => node "And" (List.map #2 ls)
                      fun some xs = List.foldr (fn (x, p) => Node ("Ex", [x], [p])) both xs
                      val p = because (some xs)
                      val h = start (U.assume both)
                      val () = case ls of
                          [(s, _)] => enter (s, h)
                        | _ => List.app (fn (i, (s, _)) => enter (s, U.andE i h)) (ListPair.zip (List.tabulate (length ls, fn i => i + 1), ls))
                      fun use_ [] _ q = q
                        | use_ (_ :: xs) p q = U.exE p (use_ xs (start (U.assume (some xs))) q)
                    in on (goal, use_ xs p) end
                | "calc" =>
                    let
                      val s = name ()
                      val _ = take_mark ":"
                      val first = an_expression formula
                      val (sign, left, right) = case first of
                          Node ("Eq", _, [a, b]) => ("Eq", a, b) | Node ("Iff", _, [a, b]) => ("Iff", a, b) | Node ("Imp", _, [a, b]) => ("Imp", a, b)
                        | _ => fail "calc begins with =, <--> or -->"
                      val link = because first
                      fun links (sign, right, ps) =
                        let fun step_ (new, parse) =
                              let val _ = next () val b = an_expression parse
                                  val p = because (node new [right, b])
                              in links (if sign = new then sign else "Imp", b, p :: ps) end
                        in
                          if mark "=" andalso sign = "Eq" then step_ ("Eq", term)
                          else if mark "<-->" andalso sign <> "Eq" then step_ ("Iff", implication)
                          else if mark "-->" andalso sign <> "Eq" then step_ ("Imp", junction)
                          else (sign, right, ps)
                        end
                      val (sign, right, ps) = links (sign, right, [link])
                    in enter (s, case ps of [p] => p | _ => reason [] (List.rev ps) (node sign [left, right])); SOME (goal, close) end
                | "unfold" =>
                    let
                      fun names () = case now () of Name _ => let val s = name () in s :: names () end | _ => []
                      val ss = names ()
                      val new = MKTDSReasons.opened_formula ss goal
                    in if new = goal then fail ("nothing to unfold in " ^ to_prove ()) else on (new, fn q => reason ss [q] goal) end
                | "let" =>
                    let val s = name () val _ = if is_symbol s then fail (s ^ " is a symbol") else take_mark ":=" val t = an_expression term
                    in abbreviations := (s, t) :: !abbreviations; SOME (goal, close) end
                | "show" =>
                    let val p = if word "by" orelse word "proof" orelse added_reason () then goal else an_expression formula
                    in if p = goal then raise Shown (because goal) else fail ("to prove is " ^ to_prove ()) end
                | "cases" =>
                    let
                      val p = if mark "(" then let val p = a_formula () in reason [] [] (node "Or" [p, negated p]) end else fact ()
                      val members = case K.concl (U.theorem p) of
                          Node ("Or", _, ps) => ps | q => fail ("no disjunction: " ^ MKTDSPrint.scope q)
                      fun case_ q =
                        let
                          val _ = take_mark ";"
                          val _ = take (Name "case")
                          val outer = !proved
                          val (s, r) = labelled ()
                          val _ = if r = q then () else fail ("this case is " ^ MKTDSPrint.scope q)
                          val _ = enter (s, start (U.assume q))
                          val proof_ = because goal
                        in proved := outer; proof_ end
                    in raise Shown (U.orE goal p (List.map case_ members)) end
                | s => fail ("no step " ^ s)
              end
          in let val p = block goal in take_mark ";"; p end end

        (* ---- declarations ---- *)
        fun new s =
          if List.exists (fn Scheme {name, ...} => name = s | Theorem {name, ...} => name = s | _ => false) (!done)
            orelse isSome (#scheme library s) orelse isSome (#theorem library s) then fail (s ^ " is declared before")
          else if is_symbol s then fail (s ^ " is a symbol already") else s
        (* The body of a definition: its arguments become metavariables for terms. The pedestal decides; the refusals here say more. *)
        fun with_arguments wrong args =
          let
            fun name_of (MV x) = x | name_of (V x) = x
            fun go scope e =
              case e of
                Var x => if member (name_of x) scope then e else if member (name_of x) args then Meta (name_of x, Term)
                         else wrong (name_of x ^ " is neither an argument nor bound")
              | Meta (m, s) => if not (member m args) then wrong (m ^ " is no argument")
                               else if s = Form then wrong ("the argument " ^ m ^ " stands for a term, not for a formula") else e
              | Sub _ => wrong "a definition has no substitution"
              | Node (s, xs, es) =>
                  let val ys = List.map name_of xs
                  in case List.find (fn y => member y args) ys of
                       SOME y => wrong ("the argument " ^ y ^ " is bound in the body")
                     | NONE => Node (s, xs, List.map (go (ys @ scope)) es) end
          in go [] end
        fun declaration () =
          let
            val from = here ()
            val kind = name ()
            fun meaning () = case now () of Text t => (ignore (next ()); t) | _ => fail "the meaning in quotation marks expected"
            fun statement () = let val s = new (name ()) val m = meaning () in take_mark ":"; (s, m, formula ()) end
            val (used, cited) = (ref [], ref [])
            fun source () = String.substring (text, from, !last - from)
            fun result known (s, p) proof =
              let val th = U.theorem proof
                  fun wrong m = refuse text from (s ^ ": " ^ m)
              in
                if not (null (K.hyps th)) then wrong "an assumption is left"
                else if K.concl th <> evaluate known p then wrong ("the last step proves " ^ MKTDSPrint.theorem th)
                else case List.filter (fn c => not (member c known)) (K.conds th) of
                  [] => th
                | cs => wrong ("not among the side conditions stated: " ^ String.concatWith "; " (List.map MKTDSPrint.condition cs))
              end
          in
            case kind of
              "definition" =>
                let
                  val _ = in_scheme := true
                  val s = new (name ())
                  fun wrong m = refuse text from (s ^ ": " ^ m)
                  fun argument () = let val a = name () in if is_symbol a then fail (a ^ " is a symbol, not an argument") else a end
                  val args = if taken (Mark "(") then list_of argument ")" else []
                  val m = meaning ()
                  val _ = take_mark ":"
                  val start = !left
                  val whole_term = (let val t = term () in if mark ";" then SOME t else NONE end) handle MKTDS _ => NONE
                  val body = with_arguments wrong args (case whole_term of SOME t => t | NONE => (left := start; formula ()))
                  val d = {name = s, args = args, body = body, result = K.sort_of body}
                in K.define d handle MKTDS m => wrong m; take_mark ";";
                   Definition {name = s, meaning = m, definition = d, source = source ()} end
            | "scheme" =>
                let
                  val _ = in_scheme := true
                  val (s, meaning, p) = statement ()
                  val known = conditions (metas p)
                  (* [WHY] The conditions of the theorem are then those stated, whatever the proof needs: a new proof changes nothing for the users. *)
                  val proof = (fn p => if null known then p else U.with_conditions known p) (steps known used cited (evaluate known p))
                in (ignore (result known (s, p) proof);
                    Scheme {name = s, meaning = meaning, cites = List.rev (!cited), proof = proof, source = source ()}) end
            | "theorem" =>
                let
                  val _ = in_scheme := false
                  val (s, meaning, p) = statement ()
                  val proof = steps [] used cited (evaluate [] p)
                  val th = MKTDSSideConditions.discharge_all (U.theorem proof)
                    handle MKTDS m => refuse text from (s ^ ": a side condition is not proved: " ^ m)
                in Theorem {name = s, meaning = meaning, cites = List.rev (!cited), uses = List.rev (!used),
                            theorem = result [] (s, p) (U.known_theorem th), source = source ()} end
            | "discouraged" =>
                (let
                  val s = name ()
                  val _ = take_mark ":"
                  val start = here ()
                  fun skip () = if mark ";" then () else if at End then fail "; expected" else (ignore (next ()); skip ())
                  val _ = skip ()
                  val advice = DiscouragedUsage.readAdvice (String.substring (text, start, here () - start))
                  val labels = List.mapPartial (fn Discouraged l => SOME l | _ => NONE) (!done)
                in take_mark ";"; DiscouragedUsage.checkLabel labels (s, advice); Discouraged (s, advice) end
                handle DiscouragedUsage.DiscouragedError m => fail ("discouraged: " ^ m))
            | s => refuse text from ("definition, scheme, theorem or discouraged expected, but there is " ^ s)
          end
        fun file () = if at End then List.rev (!done) else let val e = declaration () in done := e :: !done; file () end
        fun uses () =
          if word "use" then
            let val from = here ()
                val _ = next ()
                val file = case now () of Text t => t | _ => fail "the path of a library in quotation marks expected"
            in case use file of SOME why => refuse text from why | NONE => (ignore (next ()); take_mark ";"; uses ()) end
          else ()
      in List.app take [Name "theory", Name "MKTDS", Mark ";"]; uses (); file () end
    fun read library = read_in {library = library, use = fn _ => SOME "no library can be used here", home = fn _ => fn _ => NONE}

    (* path: relative to program/ *)
    fun read_file surroundings path =
      let val s = TextIO.openIn path val text = TextIO.inputAll s
      in TextIO.closeIn s; (read_in surroundings text, text) end
      handle MKTDS m => raise MKTDS (if String.isPrefix "line " m then path ^ ", " ^ m else m)    (* else from a file that it uses *)
  end
end;
