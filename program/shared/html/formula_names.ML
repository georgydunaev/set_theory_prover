(* program/shared/html/formula_names.ML
   Names for the subformulas that occur again on a page (GitLab #8434, option C). On a long derivation page a
   formula between brackets that occurs again is written once, in a list at the end of the page; everywhere
   else stands a link to it. The names are abbreviations of text: a name replaces exactly the characters of its
   entry, and nothing is known about formulas here.
   Use: make a table for a page, give every line to add, then write the lines with html and the list with entries.
   Needs shared/html/htmltags.ML, html_common.ML (html_escape) and shared/libs/notation.ML. *)

structure FormulaNames =
struct
  (* A text is kept with the groups between brackets in it replaced by marks: a control character, the number
     of the group, a control character. A caller can put links of its own into a text in the same way. *)
  val groupStart = Char.chr 1 and linkStart = Char.chr 2 and markEnd = Char.chr 3
  fun mark start n = String.str start ^ Int.toString n ^ String.str markEnd
  val link = mark linkStart

  datatype piece = Plain of string | Group of int | Link of int

  fun pieces (s : string) : piece list =
    let
      val n = size s
      fun slice (i, j) = String.substring (s, i, j - i)
      fun plain (i, j, out) = if i = j then out else Plain (slice (i, j)) :: out
      fun go (i, from, out) =
        if i >= n then List.rev (plain (from, n, out))
        else
          let val c = String.sub (s, i)
          in
            if c = groupStart orelse c = linkStart then
              let
                fun close k = if String.sub (s, k) = markEnd then k else close (k + 1)
                val e = close i
                val number = valOf (Int.fromString (slice (i + 1, e)))
              in go (e + 1, e + 1, (if c = groupStart then Group else Link) number :: plain (from, i, out)) end
            else go (i + 1, from, out)
          end
    in go (0, 0, []) end

  type group = {text : string, length : int, uses : int ref}
  type table = {numbers : int HashArray.hash, groups : group array ref, count : int ref, written : int ref}

  fun table () : table =
    {numbers = HashArray.hash 1024, groups = ref (Array.array (64, {text = "", length = 0, uses = ref 0})),
     count = ref 0, written = ref 0}
  fun group (t : table) i = Array.sub (!(#groups t), i)

  (* characters, not bytes: the bytes that continue a character of UTF-8 are not counted *)
  fun characters s = CharVector.foldl (fn (c, k) => if Char.ord c >= 128 andalso Char.ord c < 192 then k else k + 1) 0 s
  fun lengthOf t s =
    List.foldl (fn (Plain p, k) => k + characters p | (Group i, k) => k + #length (group t i) | (Link _, k) => k + 1) 0 (pieces s)
  fun usedIn t s = List.app (fn Group i => #uses (group t i) := !(#uses (group t i)) + 1 | _ => ()) (pieces s)

  fun numberOf (t : table) (text : string) : int =
    case HashArray.sub (#numbers t, text) of
        SOME i => i
      | NONE =>
          let
            val i = !(#count t)
            val old = !(#groups t)
            val _ = if i < Array.length old then ()
                    else #groups t := Array.tabulate (2 * i, fn k => Array.sub (old, if k < i then k else 0))
            val _ = Array.update (!(#groups t), i, {text = text, length = lengthOf t text, uses = ref 0})
            val _ = usedIn t text
          in #count t := i + 1; HashArray.update (#numbers t, text, i); i end

  fun closing #"(" = SOME #")" | closing #"{" = SOME #"}" | closing #"[" = SOME #"]" | closing _ = NONE
  fun isClosing c = c = #")" orelse c = #"}" orelse c = #"]"
  fun inWord c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  (* the text with marks for its groups; NONE if its brackets do not match *)
  fun marked (t : table) (s : string) : string option =
    let
      val n = size s
      fun slice (i, j) = String.substring (s, i, j - i)
      (* [WHY] The word before a bracket belongs to the group: f(x) gets a name, not (x). *)
      fun wordStart (i, from) = if i > from andalso inWord (String.sub (s, i - 1)) then wordStart (i - 1, from) else i
      fun join (i, j, out) = String.concat (List.rev (slice (i, j) :: out))
      fun go (i, from, out, stack) =
        if i = n then (if null stack then SOME (join (from, n, out)) else NONE)
        else
          let val c = String.sub (s, i)
          in
            case closing c of
                SOME c' => let val w = wordStart (i, from) in go (i + 1, w, [], (c', slice (from, w) :: out) :: stack) end
              | NONE =>
                  if not (isClosing c) then go (i + 1, from, out, stack)
                  else
                    case stack of
                        (c', outer) :: rest =>
                          if c <> c' then NONE
                          (* a line that is one group, as a sequent is, is not replaced by a name *)
                          else if i + 1 = n andalso null rest andalso List.all (fn s => s = "") outer
                          then SOME (join (from, n, out))
                          else go (i + 1, i + 1, mark groupStart (numberOf t (join (from, i + 1, out))) :: outer, rest)
                      | [] => NONE
          end
    in go (0, 0, [], []) end

  (* A line of the page. The result is given to html after the last line was added. *)
  fun add (t : table) (s : string) : string =
    let
      val _ = #written t := !(#written t) + size s
      val line = getOpt (marked t s, s)
    in usedIn t line; line end

  (* [WHY] A short page is easier to read with its formulas written out, and has little to save. *)
  val longPage = 100000   (* bytes of formulas *)
  val longFormula = 60    (* characters *)
  fun isNamed (t : table) i =
    !(#written t) >= longPage andalso !(#uses (group t i)) > 1 andalso #length (group t i) >= longFormula

  (* the numbers shown: the named groups in the order in which they were closed, so an entry uses only earlier ones *)
  fun shownNumbers (t : table) : int -> int =
    let
      val shown = Array.array (!(#count t), 0)
      fun go (i, k) = if i = !(#count t) then () else
                      if isNamed t i then (Array.update (shown, i, k); go (i + 1, k + 1)) else go (i + 1, k)
    in go (0, 1); fn i => Array.sub (shown, i) end

  fun name k = s_formula_name ^ Int.toString k
  fun anchor k = "f" ^ Int.toString k

  (* linked: the HTML for a link of the caller; shown: shownNumbers of the table *)
  fun html (t : table) (shown : int -> int) (linked : int -> string) (line : string) : string =
    let
      fun out s = String.concat (List.map piece (pieces s))
      and piece (Plain s) = html_escape s
        | piece (Link n) = linked n
        | piece (Group i) =
            (case shown i of 0 => out (#text (group t i)) | k => htAA [htAttr "href" ("#" ^ anchor k)] (name k))
    in out line end

  (* the list of the names, or nothing; js/formula_display.js opens a name in place *)
  fun entries (t : table) (shown : int -> int) (linked : int -> string) : string =
    let
      fun entry i = case shown i of 0 => ""
                                  | k => htLiA [htAttr "id" (anchor k)] (name k ^ htPre (html t shown linked (#text (group t i))))
      val list = String.concat (List.tabulate (!(#count t), entry))
    in
      if list = "" then ""
      else htP (htStrong "Names" ^ " &mdash; a formula that occurs again on this page is written once, here. " ^
                name 1 ^ " stands for exactly the text of its entry. A click on a name opens it in place.") ^ htUl list
    end
end;
