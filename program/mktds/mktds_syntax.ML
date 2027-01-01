(* program/mktds/mktds_syntax.ML: the words, terms, formulas, side conditions and definitions of .mktds files. mktds_reader.ML reads the proofs.
   Untrusted: the pedestal checks each formula (sort_of) and each definition (define). Meaning and choices: as in mktds_reader.ML.
   [WHY] A file of its own, because tools/sml_to_obt.py translates it to a theory file; the proofs use searches, which stay in Standard ML
   (docs/want/SELF_HOSTING_PLAN.md, item 8). *)
use "mktds/mktds_print.ML";
structure MKTDSSyntax =
struct
  local
    open MKTDSLanguage
    structure K = MKTDSPedestal
  in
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
        (* [WHY] A vector: in a program made from the translation of this file, String.sub looks through the string from its beginning. *)
        val chars = Vector.fromList (String.explode text)
        val n = Vector.length chars
        fun at i = Vector.sub (chars, i)
        fun between i j = String.implode (List.tabulate (j - i, fn k => at (i + k)))
        fun span ok i = if i < n andalso ok (at i) then span ok (i + 1) else i
        (* a hyphen before a letter belongs to a name, as in the reason model-specific *)
        fun name_end i =
          let val j = span is_name_char i
          in if j + 1 < n andalso at j = #"-" andalso Char.isAlpha (at (j + 1)) then name_end (j + 1) else j end
        fun starts i m = i + size m <= n andalso between i (i + size m) = m
        fun go i acc =
          if i >= n then List.rev ({token = End, from = n, to = n} :: acc)
          else
            let
              val c = at i
              fun upto j t = go j ({token = t, from = i, to = j} :: acc)
              fun rest () = List.tabulate (Int.min (n - i, 200), fn k => at (i + k))
            in
              if Char.isSpace c then go (i + 1) acc
              else if c = #"#" then go (span (fn d => d <> #"\n") i) acc
              else if c = #"\"" then
                let val j = span (fn d => d <> #"\"" andalso d <> #"\n") (i + 1)
                in if j < n andalso at j = #"\"" then upto (j + 1) (Text (between (i + 1) j))
                   else refuse text i "a text in quotation marks ends in its line" end
              else if c = #"'" then
                let val j = span (fn d => d = #"0" orelse d = #"1") (i + 1)
                in if j > i + 1 andalso starts j "'b" then upto (j + 2) (Bits (List.map (fn d => d = #"1") (String.explode (between (i + 1) j))))
                   else refuse text i "a list of bits is written as '0101'b" end
              else if starts i "exists!" then upto (i + 7) (Mark "exists!")
              else case (DisplayName.scan (rest ()) handle DisplayName.Malformed m => refuse text i m) of
                SOME (name, _) => upto (i + size name) (Name name)
              | NONE =>
                  if Char.isAlphaNum c then
                    let val j = name_end i in upto j (Name (between i j)) end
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

    (* ---- the state of the reader: one text is read at a time ----
       [WHY] References of the structure, because the proofs are read in another file (mktds_reader.ML). *)
    val source : string ref = ref ""
    val left : place list ref = ref []
    val last = ref 0                                                    (* where the last token taken ends *)
    val in_scheme = ref false
    val abbreviations : (string * expr) list ref = ref []               (* let x := t; *)
    val declared : string list ref = ref []                             (* the schemes and theorems of this text *)
    (* the symbols that are loaded, but not used by this text, with the library that gives them *)
    val hidden : (string * string) list ref = ref []
    fun state () = (!source, !left, !last, !in_scheme, !abbreviations, !declared, !hidden)
    fun set_state (s, l, n, i, a, d, h) =
      (source := s; left := l; last := n; in_scheme := i; abbreviations := a; declared := d; hidden := h)
    fun begin text = set_state (text, tokens text, 0, false, [], [], [])
    fun now () = #token (hd (!left))
    fun after () = case !left of _ :: p :: _ => #token p | _ => End
    fun here () = #from (hd (!left))
    fun fail m = refuse (!source) (here ()) m
    fun shown t = case t of Name s => s | Mark s => s | Text s => "\"" ^ s ^ "\"" | Bits bs => MKTDSPrint.shown_bits bs | End => "the end of the file"
    fun not_used (s, home) = case home of
        SOME file => fail (s ^ " is given by " ^ file ^ ", which this file does not use: add  use \"" ^ file ^ "\";") | NONE => ()
    (* [WHY] The pedestal knows the symbols of all libraries that happen to be loaded. So each name is compared with those that are not used. *)
    fun next () = let val p = hd (!left) in (case #token p of Name s => not_used (s, lookup s (!hidden)) | _ => (); if #token p = End then () else left := tl (!left); last := #to p; #token p) end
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
    (* ---- declarations, without their proofs ---- *)
    fun new () =
      let val s = name () in
        if member s (!declared) then fail (s ^ " is declared before") else if is_symbol s then fail (s ^ " is a symbol already") else s
      end
    fun meaning () = case now () of Text t => (ignore (next ()); t) | _ => fail "the meaning in quotation marks expected"
    (* NAME "meaning" : formula *)
    fun statement () = let val s = new () val m = meaning () in take_mark ":"; (s, m, formula ()) end
    (* behind the word definition; from: where the declaration begins. The symbol is then defined. *)
    fun a_definition from =
      let
        val _ = in_scheme := true
        val s = new ()
        fun wrong m = refuse (!source) from (s ^ ": " ^ m)
        fun argument () = let val a = name () in if is_symbol a then fail (a ^ " is a symbol, not an argument") else a end
        val args = if taken (Mark "(") then list_of argument ")" else []
        val m = meaning ()
        val _ = take_mark ":"
        val start = !left
        val whole_term = (let val t = term () in if mark ";" then SOME t else NONE end) handle MKTDS _ => NONE
        val body = with_arguments wrong args (case whole_term of SOME t => t | NONE => (left := start; formula ()))
        val d : definition = {name = s, args = args, body = body, result = K.sort_of body}
      in K.define d handle MKTDS m => wrong m; take_mark ";"; (m, d) end
    (* the word use and the paths behind it; use loads a library, SOME: why not *)
    fun uses use =
      if word "use" then
        let val from = here ()
            val _ = next ()
            val file = case now () of Text t => t | _ => fail "the path of a library in quotation marks expected"
        in case use file of SOME why => refuse (!source) from why | NONE => (ignore (next ()); take_mark ";"; uses use) end
      else ()
  end
end;
