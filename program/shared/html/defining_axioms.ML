(* program/shared/html/defining_axioms.ML: which axioms define a symbol, and the comment under the row of the symbol that
   leads to them. The rule and what corrects it are in docs/reference/defining_axioms.txt.

   The input is the tree of an outline whose links in formulas already lead to rows (outline_prepare in html_common.ML,
   MarkedSigns.html), so a system needs no list of its own of the symbols of an axiom.
   Loaded by MKTD1A_html_generator.ML and minimal_system_pages.ML, after html_common.ML. *)

structure DefiningAxioms =
struct
  val source = "docs/reference/defining_axioms.txt"

  datatype line = Background of string list | Belongs of string list * string option

  fun words s = String.tokens Char.isSpace s
  (* the lines of the part of a system; NONE: the file has no part for it *)
  fun part system : line list option =
    let
      val path = "../" ^ source
      val file = TextIO.openIn path
      val lines = String.fields (fn c => c = #"\n") (TextIO.inputAll file) before TextIO.closeIn file
      fun read line =
        if words line = [] orelse String.isPrefix "#" line then NONE
        else
          let
            val (before_, rest) = Substring.splitl (fn c => c <> #":") (Substring.full line)
            val _ = if Substring.isEmpty rest then raise Fail (source ^ ": not a line of the form ROWS: SYMBOL: " ^ line) else ()
            (* after a sign | the line says what the axiom states, for tools/non_defining_axioms.py *)
            val after = Substring.string (Substring.takel (fn c => c <> #"|") (Substring.triml 1 rest))
          in case (words (Substring.string before_), words after) of
                 (["background"], symbols) => SOME (Background symbols)
               | (rows, ["none"]) => SOME (Belongs (rows, NONE))
               | (rows, [s]) => SOME (Belongs (rows, SOME s))
               | _ => raise Fail (source ^ ": one symbol or none: " ^ line) end
      fun find [] = NONE
        | find (line :: rest) = if line = "@ " ^ system then SOME (body rest) else find rest
      and body [] = []
        | body (line :: rest) = if String.isPrefix "@ " line then [] else line :: body rest
    in Option.map (List.mapPartial read) (find lines) end

  fun member xs x = List.exists (fn y => y = x) xs
  fun distinct xs = List.rev (List.foldl (fn (x, seen) => if member seen x then seen else x :: seen) [] xs)
  fun first_word kind = case String.tokens Char.isSpace kind of w :: _ => w | [] => ""
  fun is_axiom (r : outline_row) = member ["Axm", "AxmSch", "Pst"] (first_word (#kind r))
  (* A row that is a statement declares no symbol. The formation rule of a Type block does: it is the first row of the block,
     and the sign of the type leads to it. *)
  fun is_symbol (r : outline_row) =
    String.isSuffix "_formation" (#name r) orelse not (is_axiom r) andalso not (member ["Thm", "Lem", "Rul", "Rule", "Stm", notationWord] (first_word (#kind r)))

  (* the rows with their anchors, in the order of the outline *)
  fun rows tree =
    let fun walk st (OlItem r, rest) = (outline_derived_name st (#name r), r) :: rest
          | walk st (OlSection {mark, children, ...}, rest) = List.foldr (walk (outline_scope st mark)) rest children
          | walk _ (OlNote _, rest) = rest
    in List.foldr (walk NONE) [] tree end

  (* the symbols with their axioms, both in the order of the outline *)
  fun of_tree system tree : (string * string list) list =
    case part system of
        NONE => []
      | SOME lines =>
          let
            val all = rows tree
            val names = List.map (#name o #2) all
            val symbols = List.filter (is_symbol o #2) all
            (* by hand a rule may be named too, such as wn_typing of Metamath, which gives the sign wn its type *)
            val declared = List.map (#name o #2) (List.filter (not o is_axiom o #2) all)
            fun known what xs x = if member xs x then () else raise Fail (source ^ ": " ^ system ^ " has no " ^ what ^ " " ^ x)
            fun fits name pattern =
              if String.isSuffix "*" pattern then String.isPrefix (String.substring (pattern, 0, size pattern - 1)) name
              else name = pattern
            val background = List.concat (List.mapPartial (fn Background xs => SOME xs | _ => NONE) lines)
            val corrections = List.concat (List.mapPartial
              (fn Belongs (ps, s) => SOME (List.map (fn p => (p, s)) ps) | _ => NONE) lines)
            val _ = List.app (known "symbol" declared) (background @ List.mapPartial #2 corrections)
            val _ = List.app (fn (p, _) => if List.exists (fn n => fits n p) names then () else known "row" names p) corrections
            fun last_declared (r : outline_row) =
              let
                val links = ref ([] : string list)
                val _ = outline_map_hrefs (fn h => (links := h :: !links; h)) (#html r)
                val used = List.mapPartial (fn (anchor, s : outline_row) =>
                  if member (!links) ("#" ^ anchor) then SOME (#name s) else NONE) symbols
              in case (List.filter (not o member background) used, used) of
                     ([], []) => raise Fail (source ^ ": " ^ system ^ ": the axiom " ^ #name r ^
                                             " has no symbol of the outline; write the symbol that it defines, or none")
                   | ([], _) => SOME (List.last used)
                   | (own, _) => SOME (List.last own)
              end
            fun symbol_of (r : outline_row) =
              case List.find (fn (p, _) => fits (#name r) p) corrections of
                  SOME (_, s) => s
                | NONE => if is_axiom r then last_declared r else NONE
            val pairs = List.mapPartial (fn (_, r) => Option.map (fn s => (s, #name r)) (symbol_of r)) all
          in List.mapPartial (fn s => case List.filter (fn (t, _) => t = s) pairs of
                                          [] => NONE | found => SOME (s, distinct (List.map #2 found))) (distinct declared) end
  (* [WHY] distinct: BASE has theorems with the names of its axioms, and MKTD2 shows its axioms of classes in two sections. *)

  (* More links than this in one comment are too many. The axioms then stand together in the outline, and the comment
     names the first one. *)
  val most = 6

  (* the tree with the comments *)
  fun with_comments system tree =
    let
      val table = of_tree system tree
      val all = rows tree
      val anchors = List.map (fn (a, r) => (#name r, a)) all
      val order = List.map #1 anchors
      fun link name =
        case List.find (fn (n, _) => n = name) anchors of
            SOME (_, a) => htAA [htAttr "href" ("#" ^ a)] (html_escape name) | NONE => raise Fail name
      fun together names =
        let fun from (x :: xs) = if x = hd names then x :: xs else from xs
              | from [] = []
        in List.take (from order, length names) = names end
      (* a rule with premises is no axiom, but an axiom is a rule (decision systems/rule-and-symbol-names) *)
      fun label names =
        "defining " ^ (if List.all (fn n => List.exists (fn (_, r) => #name r = n andalso is_axiom r) all) names then "axiom" else "rule") ^
        (if length names = 1 then ": " else "s: ")
      fun comment shown names =
        if length names <= most then
          label names ^ String.concatWith ", " (List.map shown names)
        else if together names then label names ^ shown (hd names) ^ " and the " ^ Int.toString (length names - 1) ^ " after it"
        else raise Fail (source ^ ": " ^ system ^ ": more than " ^ Int.toString most ^
                         " axioms for one symbol, and they do not stand together: " ^ String.concatWith ", " names)
      (* a name that two rows have, as forall in BASE, means the first one *)
      val waiting = ref table
      fun add (OlItem r) =
            (case List.find (fn (s, _) => s = #name r) (!waiting) of
                 NONE => OlItem r
               | SOME (_, names) =>
                   (waiting := List.filter (fn (s, _) => s <> #name r) (!waiting);
                   OlItem {name = #name r, kind = #kind r, number = #number r,
                           html = #html r ^ "  " ^ htSpanA [htAttr "class" "ol-comment"] (commentMark ^ " " ^ comment link names) ^ "\n",
                           text = #text r ^ "  " ^ outline_comment_text (comment (fn n => n) names) ^ "\n"}))
        | add (OlSection {title, expanded, mark, children}) =
            OlSection {title = title, expanded = expanded, mark = mark, children = List.map add children}
        | add note = note
    in if null table then tree else List.map add tree end
end;
