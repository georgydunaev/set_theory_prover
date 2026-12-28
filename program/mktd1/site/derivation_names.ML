(**
  program/mktd1/site/derivation_names.ML
  Names for the contexts, formulas and terms that occur again in a derivation (#8531). A name is a line of the
  derivation; it stands before the first line that uses it, and its text may use earlier names.
  Loaded by MKTD1A_html_generator.ML before derivations.ML; it uses nothing of the pedestal.

  A group is a subtree of a syntax tree with its text, in which the groups inside it are given by their numbers. Two
  subtrees are one group if they are equal as trees and have the same text. TreePrinter.grouped finds the groups; this
  file counts them, decides which have a name, and puts the names in order.

  [WHY] A name is a constructor of its own (Name), never characters in a text, so that no text can be taken for a
  name and no name for text, whatever characters a formula has.
**)

signature DERIVATION_NAMES =
sig
  datatype sort = Context | Formula | Term
  type 'tree table
  val table : unit -> ''tree table
  (* the text with its groups: a text that a printer has made from texts that add has given *)
  type line
  val line : string -> line
  (* a subtree and its text, for the text around it. A short text comes back as it is. *)
  val add : ''tree table -> sort * ''tree * string -> string

  (* Name (k, brackets): the text of the k-th name, in brackets if the second part is true; k counts from 1 *)
  datatype piece = Text of string | Name of int * bool
  type name = sort * piece list
  (* for each line the names that stand before it and its pieces, and the lines of the derivation are in this order *)
  val written : ''tree table -> line list -> (name list * piece list) list
end;

structure DerivationNames :> DERIVATION_NAMES =
struct
  datatype sort = Context | Formula | Term
  datatype part = Plain of string | Group of int * bool   (* true: the text around it has brackets for it *)
  type line = part list
  type 'tree group = {sort : sort, tree : 'tree, text : line, length : int}
  type 'tree table = {numbers : int list HashArray.hash, groups : 'tree group option array ref, count : int ref}

  fun table () = {numbers = HashArray.hash 1024, groups = ref (Array.array (64, NONE)), count = ref 0}
  fun group (t : 'tree table) i = valOf (Array.sub (!(#groups t), i))

  (* The rule: a group has a name if it is written more than once, has at least this number of characters with its names
     written out, and the derivation gets shorter by naming it.
     [WHY] A shorter formula is easier to read than its name. The figures are in the decision mktd1/derivation-names. *)
  val shortest = 40

  (* characters, not bytes: the bytes that continue a character of UTF-8 are not counted *)
  fun characters s = CharVector.foldl (fn (c, k) => if Char.ord c >= 128 andalso Char.ord c < 192 then k else k + 1) 0 s
  fun length_of t line =
    List.foldl (fn (Plain p, k) => k + characters p | (Group (i, b), k) => k + #length (group t i) + (if b then 2 else 0)) 0 line

  (* in a text a group is its number between two control characters; b: in brackets *)
  val (opening, closing) = (Char.chr 30, Char.chr 31)
  fun token (i, b) = String.str opening ^ (if b then "b" else "a") ^ Int.toString i ^ String.str closing
  fun line s =
    let
      val s = strip_ansi s
      fun plain "" rest = rest | plain p rest = Plain p :: rest
      fun part f =
        case String.fields (fn c => c = closing) f of
            [n, rest] => Group (valOf (Int.fromString (String.extract (n, 1, NONE))), String.sub (n, 0) = #"b") :: plain rest []
          | _ => raise Fail "DerivationNames.line: a control character in a text"
    in case String.fields (fn c => c = opening) s of
           first :: rest => plain first (List.concat (List.map part rest))
         | [] => [] end

  (* different lines have different keys: the size of a text stands before it *)
  fun key (sort, line) =
    (case sort of Context => "c" | Formula => "f" | Term => "t") ^
    String.concat (List.map (fn Plain p => "t" ^ Int.toString (size p) ^ ":" ^ p | Group g => token g) line)

  (* the text without the pair of brackets around all of it, and whether there was one *)
  fun without_brackets line =
    let
      (* the depth after a text; ~1 if the first bracket was closed before the end of the line *)
      fun depth is_last (p, d) =
        let val n = size p
            fun go (i, d) =
              if i = n then d
              else case String.sub (p, i) of
                       #"(" => go (i + 1, d + 1)
                     | #")" => if d = 1 andalso not (is_last andalso i = n - 1) then ~1 else go (i + 1, d - 1)
                     | _ => go (i + 1, d)
        in go (0, d) end
      fun closed ([], d) = d = 0
        | closed (Group _ :: rest, d) = closed (rest, d)
        | closed (Plain p :: rest, d) = let val d = depth (null rest) (p, d) in d >= 0 andalso closed (rest, d) end
      fun drop_last [Plain p] = [Plain (String.substring (p, 0, size p - 1))]
        | drop_last (x :: rest) = x :: drop_last rest
        | drop_last [] = []
    in
      case (line, List.last line) of
          (Plain p :: _, Plain q) =>
            if String.isPrefix "(" p andalso String.isSuffix ")" q andalso closed (line, 0) then
              (case drop_last line of
                   Plain p :: rest => (List.filter (fn Plain "" => false | _ => true) (Plain (String.extract (p, 1, NONE)) :: rest), true)
                 | _ => (line, false))
            else (line, false)
        | _ => (line, false)
    end

  fun number_of (t : ''tree table) (sort, tree, text, length) =
    let
      val k = key (sort, text)
      val same_text = getOpt (HashArray.sub (#numbers t, k), [])
    in
      case List.find (fn i => #tree (group t i) = tree) same_text of
          SOME i => i
        | NONE =>
            let
              val i = !(#count t)
              val old = !(#groups t)
              val _ = if i < Array.length old then ()
                      else #groups t := Array.tabulate (2 * i, fn j => if j < i then Array.sub (old, j) else NONE)
              val _ = Array.update (!(#groups t), i, SOME {sort = sort, tree = tree, text = text, length = length})
            in #count t := i + 1; HashArray.update (#numbers t, k, i :: same_text); i end
    end

  (* [WHY] The brackets around a formula inside a larger one are not a part of it: A and (A) get one name. A term keeps
     its brackets, because those of a pair (x,y) are its notation. *)
  fun add t (sort, tree, s) =
    if size s < shortest andalso not (Char.contains s opening) then s
    else
      case line s of
          [Group _] => s
        | text =>
            let val (text, brackets) = if sort = Formula then without_brackets text else (text, false)
                val length = length_of t text
            in if length < shortest then s else token (number_of t (sort, tree, text, length), brackets) end

  datatype piece = Text of string | Name of int * bool
  type name = sort * piece list

  (* The page shows a name as the sign of its sort and a number (js/derivation.js of the site): §12. In the data a name is a
     number and cannot be taken for text; the reader of the page must not take it for text either. *)
  fun check_text s =
    List.app (fn sign =>
        let val n = size sign
            fun at i = if i + n >= size s then () else
                         if String.substring (s, i, n) = sign andalso Char.isDigit (String.sub (s, i + n))
                         then raise Fail ("a text of a derivation looks like a name: " ^ s) else at (i + 1)
        in if String.isSubstring sign s then at 0 else () end)
      [g_greek_cap_gamma, g_section_sign, g_pilcrow_sign]

  (* the bytes of a name in a line, and of the line that gives a name, without its text, in the data of a derivation *)
  val name_size = 6
  val name_line_size = 18

  (* Which groups have a name. A group is numbered after the groups inside it, so the uses are counted from the last group
     to the first and the sizes from the first to the last. A group whose name would save nothing is refused; then the
     groups inside it are written more often, so all is counted again. *)
  fun chosen (t : 'tree table) (lines : line list) : bool array =
    let
      val n = !(#count t)
      val refused = Array.array (n, false)
      fun round () =
        let
          val uses = Array.array (n, 0)
          val named = Array.array (n, false)
          fun used k line = List.app (fn Group (i, _) => Array.update (uses, i, Array.sub (uses, i) + k) | Plain _ => ()) line
          val _ = List.app (used 1) lines
          fun count i =
            if i < 0 then () else
              let val k = Array.sub (uses, i)
                  val has_name = k > 1 andalso not (Array.sub (refused, i))
              in Array.update (named, i, has_name);
                 if k = 0 then () else used (if has_name then 1 else k) (#text (group t i));
                 count (i - 1) end
          val _ = count (n - 1)
          val sizes = Array.array (n, 0)
          fun size_of line =
            List.foldl (fn (Plain p, k) => k + size p
                         | (Group (i, b), k) => k + (if Array.sub (named, i) then name_size
                                                     else Array.sub (sizes, i) + (if b then 2 else 0))) 0 line
          fun refuse (i, changed) =
            if i = n then changed else
              let val s = size_of (#text (group t i))
                  val k = Array.sub (uses, i)
                  val useless = Array.sub (named, i) andalso k * s <= s + name_line_size + k * name_size
              in Array.update (sizes, i, s);
                 if useless then Array.update (refused, i, true) else ();
                 refuse (i + 1, changed orelse useless) end
        in if refuse (0, false) then round () else named end
    in round () end

  fun written t lines =
    let
      val named = chosen t lines
      val numbers = Array.array (!(#count t), 0)   (* 0: the name has not been written yet *)
      val count = ref 0
      fun join (Text a :: Text b :: rest) =
            let fun texts (Text s :: more, acc) = texts (more, s :: acc) | texts (more, acc) = (acc, more)
                val (acc, more) = texts (rest, [b, a])
            in Text (String.concat (List.rev acc)) :: join more end
        | join (x :: rest) = x :: join rest
        | join [] = []
      (* the pieces of a line; the names that it needs first are put before those in before_ *)
      fun pieces before_ line = join (List.concat (List.map (part before_) line))
      and part _ (Plain p) = (check_text p; [Text p])
        | part before_ (Group (i, b)) =
            if not (Array.sub (named, i)) then
              let val inner = List.concat (List.map (part before_) (#text (group t i)))
              in if b then Text "(" :: inner @ [Text ")"] else inner end
            else
              (if Array.sub (numbers, i) > 0 then () else
                 let val {sort, text, ...} = group t i
                     val text = pieces before_ text
                 in count := !count + 1; Array.update (numbers, i, !count); before_ := (sort, text) :: !before_ end;
               [Name (Array.sub (numbers, i), b)])
    in
      List.map (fn line => let val before_ = ref [] val shown = pieces before_ line in (List.rev (!before_), shown) end) lines
    end
end;
