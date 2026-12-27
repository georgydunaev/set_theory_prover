(* program/shared/html/formula_names.ML
   Names for the subformulas that occur again on a page (GitLab #8434, option C). On a long derivation page a
   formula between brackets that occurs again is written once, in a list at the end of the page; everywhere
   else stands its name. The names are abbreviations of text: a name replaces exactly the characters of its
   entry, and nothing is known about formulas here.
   Use: make a table for a page, give every text to add, then ask for the pieces of the texts and of the entries.
   [WHY] A name is a constructor of its own (Name), never characters in a text, so that no text can be taken for a
   name and no name for text, whatever characters a formula has. *)

structure FormulaNames =
struct
  (* what a reader sees: a text, or the name of the entry with this number *)
  datatype piece = Text of string | Name of int

  (* a text whose groups between brackets are given by their numbers in the table *)
  datatype part = Plain of string | Group of int
  type line = part list
  type group = {text : line, length : int, uses : int ref}
  type table = {numbers : int HashArray.hash, groups : group array ref, count : int ref, written : int ref}

  fun table () : table =
    {numbers = HashArray.hash 1024, groups = ref (Array.array (64, {text = [], length = 0, uses = ref 0})),
     count = ref 0, written = ref 0}
  fun group (t : table) i = Array.sub (!(#groups t), i)

  (* characters, not bytes: the bytes that continue a character of UTF-8 are not counted *)
  fun characters s = CharVector.foldl (fn (c, k) => if Char.ord c >= 128 andalso Char.ord c < 192 then k else k + 1) 0 s
  fun lengthOf t line =
    List.foldl (fn (Plain p, k) => k + characters p | (Group i, k) => k + #length (group t i)) 0 line
  fun usedIn t line = List.app (fn Group i => #uses (group t i) := !(#uses (group t i)) + 1 | Plain _ => ()) line

  (* different lines have different keys: the size of a text stands before it *)
  fun key line =
    String.concat (List.map (fn Plain p => "t" ^ Int.toString (size p) ^ ":" ^ p | Group i => "g" ^ Int.toString i ^ ":") line)

  fun numberOf (t : table) (text : line) : int =
    let val k = key text
    in
      case HashArray.sub (#numbers t, k) of
          SOME i => i
        | NONE =>
            let
              val i = !(#count t)
              val old = !(#groups t)
              val _ = if i < Array.length old then ()
                      else #groups t := Array.tabulate (2 * i, fn j => Array.sub (old, if j < i then j else 0))
              val _ = Array.update (!(#groups t), i, {text = text, length = lengthOf t text, uses = ref 0})
              val _ = usedIn t text
            in #count t := i + 1; HashArray.update (#numbers t, k, i); i end
    end

  fun closing #"(" = SOME #")" | closing #"{" = SOME #"}" | closing #"[" = SOME #"]" | closing _ = NONE
  fun isClosing c = c = #")" orelse c = #"}" orelse c = #"]"
  fun inWord c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  (* the text with its groups; NONE if its brackets do not match *)
  fun grouped (t : table) (s : string) : line option =
    let
      val n = size s
      fun plain (i, j, out) = if i = j then out else Plain (String.substring (s, i, j - i)) :: out
      (* [WHY] The word before a bracket belongs to the group: f(x) gets a name, not (x). *)
      fun wordStart (i, from) = if i > from andalso inWord (String.sub (s, i - 1)) then wordStart (i - 1, from) else i
      fun go (i, from, out, stack) =
        if i = n then (if null stack then SOME (List.rev (plain (from, n, out))) else NONE)
        else
          let val c = String.sub (s, i)
          in
            case closing c of
                SOME c' => let val w = wordStart (i, from) in go (i + 1, w, [], (c', plain (from, w, out)) :: stack) end
              | NONE =>
                  if not (isClosing c) then go (i + 1, from, out, stack)
                  else
                    case stack of
                        (c', outer) :: rest =>
                          if c <> c' then NONE
                          (* a text that is one group is not replaced by a name *)
                          else if i + 1 = n andalso null rest andalso null outer
                          then SOME (List.rev (plain (from, n, out)))
                          else go (i + 1, i + 1, Group (numberOf t (List.rev (plain (from, i + 1, out)))) :: outer, rest)
                      | [] => NONE
          end
    in go (0, 0, [], []) end

  (* A text of the page. Its pieces are known after the last text was added. *)
  fun add (t : table) (s : string) : line =
    let
      val _ = #written t := !(#written t) + size s
      val line = getOpt (grouped t s, [Plain s])
    in usedIn t line; line end

  (* [WHY] A short page is easier to read with its formulas written out, and has little to save. *)
  val longPage = 100000   (* bytes of formulas *)
  val longFormula = 60    (* characters *)
  fun isNamed (t : table) i =
    !(#written t) >= longPage andalso !(#uses (group t i)) > 1 andalso #length (group t i) >= longFormula

  (* the pieces of a line, and the entries: entry number k is the k-th of the list, counted from 1. The groups are
     numbered in the order in which they were closed, so an entry uses only earlier ones. *)
  fun written (t : table) : {pieces : line -> piece list, entries : piece list list} =
    let
      val shown = Array.array (!(#count t), 0)
      val named = List.filter (isNamed t) (List.tabulate (!(#count t), fn i => i))
      val _ = List.foldl (fn (i, k) => (Array.update (shown, i, k); k + 1)) 1 named
      fun out line = List.concat (List.map part line)
      and part (Plain s) = [Text s]
        | part (Group i) = (case Array.sub (shown, i) of 0 => out (#text (group t i)) | k => [Name k])
      fun join (Text a :: Text b :: rest) =
            let fun texts (Text s :: more, acc) = texts (more, s :: acc) | texts (more, acc) = (acc, more)
                val (acc, more) = texts (rest, [b, a])
            in Text (String.concat (List.rev acc)) :: join more end
        | join (x :: rest) = x :: join rest
        | join [] = []
    in {pieces = join o out, entries = List.map (fn i => join (out (#text (group t i)))) named} end
end;
