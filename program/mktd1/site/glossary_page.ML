(**
  program/mktd1/site/glossary_page.ML

  Generates the pages glossary/<part>.html and decisions/<part>.html of the site from
  docs/reference/glossary.txt and docs/decided/decisions.txt (format described at the top of glossary.txt).

  [WHY] One page for each part (mathematics, the proof assistants, and ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath), no page
  about all of them; only the decisions have a page for what holds for several systems. An entry says what a word means in one part; a word with a different meaning
  in two systems has two entries. The pages are plain and white, for readers who are not familiar
  with the project. The generator refuses dangling links: every [[id]] must be an entry and every
  <<Entry|text>> an index entry name, so a page cannot point at something that does not exist.

**)

structure GlossaryPage =
struct
  exception GlossaryError of string
  fun err s = raise GlossaryError ("glossary: " ^ s)

  type entry = {id : string, term : string, paras : string list}

  fun trim s =
    let
      fun isSp c = c = #" " orelse c = #"\t" orelse c = #"\n" orelse c = #"\r"
      val n = String.size s
      fun l i = if i < n andalso isSp (String.sub (s, i)) then l (i + 1) else i
      fun r j = if j > 0 andalso isSp (String.sub (s, j - 1)) then r (j - 1) else j
      val a = l 0
      val b = r n
    in
      if a >= b then "" else String.substring (s, a, b - a)
    end

  fun read_lines path =
    let
      val ins = TextIO.openIn path
      fun loop acc =
        case TextIO.inputLine ins of
            NONE => (TextIO.closeIn ins; List.rev acc)
          | SOME l => loop (trim l :: acc)
    in
      loop []
    end

  (* split "a | b" at the first '|' *)
  fun split_bar s =
    case CharVector.findi (fn (_, c) => c = #"|") s of
        NONE => (trim s, NONE)
      | SOME (i, _) => (trim (String.substring (s, 0, i)), SOME (trim (String.extract (s, i + 1, NONE))))

  fun parse lines : entry list =
    let
      fun finish (NONE, _, _, acc) = acc
        | finish (SOME (id, term), cur, ps, acc) =
            let val ps' = if cur = [] then ps else String.concatWith " " (List.rev cur) :: ps
            in {id = id, term = term, paras = List.rev ps'} :: acc end
      fun go ([], st, cur, ps, acc) = List.rev (finish (st, cur, ps, acc))
        | go (l :: rest, st, cur, ps, acc) =
            if String.isPrefix "#" l then go (rest, st, cur, ps, acc)
            else if String.isPrefix "@" l then
              (case split_bar (String.extract (l, 1, NONE)) of
                   ("", _) => err ("empty entry name: " ^ l)
                 | (id, label) => go (rest, SOME (id, Option.getOpt (label, id)), [], [], finish (st, cur, ps, acc)))
            else if l = "" then
              (if cur = [] then go (rest, st, cur, ps, acc)
               else go (rest, st, [], String.concatWith " " (List.rev cur) :: ps, acc))
            else
              (case st of
                   NONE => err ("text before the first entry: " ^ l)
                 | SOME _ => go (rest, st, l :: cur, ps, acc))
    in
      go (lines, NONE, [], [], [])
    end

  (* The rows (id, text) of a file in which every one of [names] has a text and nothing else has one.
     [WHY] A missing text is reported by nothing else: the page simply has one row less. *)
  fun complete_rows file names (es : entry list) : (string * string) list =
    let
      val rows = List.map (fn {id, paras, ...} => (id, String.concatWith " " paras)) es
      fun unknown (id, _) = not (List.exists (fn n => n = id) names)
      fun missing n = not (List.exists (fn (id, text) => id = n andalso text <> "") rows)
      fun report (_, []) = ()
        | report (what, ns) = raise GlossaryError (file ^ ": " ^ what ^ ": " ^ String.concatWith ", " ns)
    in
      report ("unknown entry", List.map #1 (List.filter unknown rows));
      report ("no text for", List.filter missing names);
      rows
    end

  fun esc s =
    String.translate
      (fn #"&" => "&amp;" | #"<" => "&lt;" | #">" => "&gt;" | #"\"" => "&quot;" | c => String.str c) s

  fun find_from (pat, s, i) =
    let
      val n = String.size s
      val m = String.size pat
      fun f j = if j + m > n then NONE
                else if String.substring (s, j, m) = pat then SOME j else f (j + 1)
    in
      f i
    end

  (* The parts, in display order. The same list is in tools/site_sections.py. *)
  val parts = [("math", "Mathematics"), ("zfct", nameZFCT), ("nbgt", nameNBGT),
               ("mktds", nameMKTDS), ("mktd1", nameMKTD1A), ("mktd2", nameMKTD2), ("mktd3", nameMKTD3),
               ("base", nameBASE), ("rocq", nameROCQ), ("lean3", nameLEAN3), ("lean4", nameLEAN4), ("hott", nameHOTT), ("dihott", nameDIHOTT), ("antt", nameANTT), ("hiobtt", nameHIOBTT), ("cuagda", nameCUAGDA), ("simplextt", nameSIMPLEXTT),
               ("isabelle", nameISABELLE),
               ("metamath", nameMETAMATH)]
  (* the decisions have one part more: what holds for several systems *)
  val decision_parts = hd parts :: ("systems", "All systems") :: tl parts

  fun member x l = List.exists (fn y => y = x) l

  fun after (pre, s) = String.extract (s, String.size pre, NONE)

  (* "part/id" -> (SOME part, id); "id" -> (NONE, id) *)
  fun split_part s =
    case CharVector.findi (fn (_, c) => c = #"/") s of
        NONE => (NONE, s)
      | SOME (i, _) => (SOME (String.substring (s, 0, i)), String.extract (s, i + 1, NONE))

  (* Where the links of a text lead: the page of an entry "part/id" of a source, an index entry (NONE: there is none), and
     the way from the page of the text to the root of the site. *)
  type addresses = {part_page : string * string -> string, index_entry : string -> string option, site_root : string}

  type source = {kind : string, entries : (string * entry) list}

  (* an entry file with its parts: the id without the part, next to the part *)
  fun load kind path : source =
    let
      fun tagged {id, term, paras} =
        case split_part id of
            (SOME p, i) =>
              if List.exists (fn (q, _) => q = p) decision_parts then (p, {id = i, term = term, paras = paras})
              else err (kind ^ ": unknown part in @ " ^ id)
          | (NONE, _) => err (kind ^ ": no part in @ " ^ id)
      val es = List.map tagged (parse (read_lines path))
      fun check [] = ()
        | check ((p, {id, ...} : entry) :: rest) =
            if List.exists (fn (q, {id = j, ...} : entry) => p = q andalso id = j) rest
            then err (kind ^ ": duplicate entry " ^ p ^ "/" ^ id) else check rest
    in
      check es; {kind = kind, entries = es}
    end

  (* [WHY] A bare id means the entry of the same part if there is one. An id that only other
     parts have must be in exactly one of them, so a new entry cannot silently change a link. *)
  fun resolve where_ ({kind, entries} : source) part body : string * string * string =
    let
      val (p, i) = split_part body
      fun has q = List.filter (fn (r, {id, ...} : entry) => id = i andalso q r) entries
      val found = case p of
                      SOME r => has (fn x => x = r)
                    | NONE => (case has (fn x => x = part) of [] => has (fn _ => true) | own => own)
    in
      case found of
          [(q, {id, term, ...})] => (q, id, term)
        | [] => err (where_ ^ ": unknown " ^ kind ^ " entry [[" ^ body ^ "]]")
        | _ => err (where_ ^ ": several parts have " ^ kind ^ " entry [[" ^ body ^ "]]; write part/" ^ i)
    end

  (* Text with markup, given to link (address, label) and text (the pieces between the links). A bare id is one of the
     source kind and, if it can be, of part. *)
  fun read_markup {sources : source list, kind, part, addresses = {part_page, index_entry, site_root} : addresses, link, text}
                  (where_ : string) (s : string) : string =
    let
      val n = String.size s
      fun link_gloss body =
        let
          val (target, t) = split_bar body
          val (k, rest) =
            case List.find (fn {kind = k, ...} => String.isPrefix (k ^ ":") target) sources of
                SOME {kind = k, ...} => (k, after (k ^ ":", target))
              | NONE => (kind, target)
          val source = valOf (List.find (fn {kind = j, ...} => j = k) sources)
          val (q, id, term) = resolve where_ source part rest
        in
          link (part_page (k, q) ^ "#" ^ id, Option.getOpt (t, term))
        end
      fun link_entry body =
        let val (nm, t) = split_bar body
        in
          case index_entry nm of
              SOME address => link (address, Option.getOpt (t, nm))
            | NONE => err (where_ ^ ": unknown index entry <<" ^ nm ^ ">>")
        end
      fun link_ext body0 =
        let val body = if String.isPrefix "site:" body0 then site_root ^ after ("site:", body0) else body0 in
        case split_bar body of
            (url, SOME t) => link (url, t)
          | (url, NONE) => link (url, url)
        end
      fun go (i, acc) =
        if i >= n then String.concat (List.rev acc)
        else if String.isPrefix "[[" (String.extract (s, i, NONE)) then
          (case find_from ("]]", s, i + 2) of
               SOME j => go (j + 2, link_gloss (String.substring (s, i + 2, j - i - 2)) :: acc)
             | NONE => err (where_ ^ ": unclosed [["))
        else if String.isPrefix "<<" (String.extract (s, i, NONE)) then
          (case find_from (">>", s, i + 2) of
               SOME j => go (j + 2, link_entry (String.substring (s, i + 2, j - i - 2)) :: acc)
             | NONE => err (where_ ^ ": unclosed <<"))
        else if List.exists (fn p => String.isPrefix p (String.extract (s, i, NONE))) ["[http", "[site:"] then
          (case find_from ("]", s, i + 1) of
               SOME j => go (j + 1, link_ext (String.substring (s, i + 1, j - i - 1)) :: acc)
             | NONE => err (where_ ^ ": unclosed link"))
        else go (i + 1, text (String.str (String.sub (s, i))) :: acc)
    in
      go (0, [])
    end

  fun html_link (address, label) = htAA [htAttr "href" (esc address)] (esc label)

  (* text with markup -> HTML on the page <kind>/<part>.html; names: index entry names. The pages are written as
     generated/<kind>/<part>.html and published one level up (tools/publish_pages.py). *)
  fun render_text {sources, kind, part, names} =
    read_markup {sources = sources, kind = kind, part = part, link = html_link, text = esc,
      addresses =
        {part_page = fn (k, q) => if k = kind andalso q = part then ""
                                  else if k = kind then q ^ ".html"
                                  else "../" ^ k ^ "/" ^ q ^ ".html",
         index_entry = fn nm => if member nm names then SOME ("../proofs/" ^ nm ^ ".html") else NONE,
         site_root = "../../"}}

  (* Html in which each word that has an address links to it.
     [WHY] The notes of entries.ML are printed as text and as data too, where markup would be noise. Only a whole word with
     an underscore, such as def_subclass, is looked up, so nothing is guessed. The words inside a tag or a link stay. *)
  fun link_names (address : string -> string option) (html : string) : string =
    let
      fun in_word c = Char.isAlphaNum c orelse c = #"_"
      fun word w =
        case (if Char.contains w #"_" then address w else NONE) of SOME a => html_link (a, w) | NONE => w
      fun go (rest, in_link, acc) =
        case Substring.getc rest of
            NONE => String.concat (List.rev acc)
          | SOME (#"<", _) =>
              let val (tag, rest) = Substring.splitl (fn c => c <> #">") rest
                  val name = Substring.string (Substring.triml 1 tag)
              in go (rest, String.isPrefix "a " name orelse (in_link andalso name <> "/a"), Substring.string tag :: acc) end
          | SOME (c, after_c) =>
              if in_word c then
                let val (w, rest) = Substring.splitl in_word rest
                    val w = Substring.string w
                in go (rest, in_link, (if in_link then w else word w) :: acc) end
              else go (after_c, in_link, String.str c :: acc)
    in go (Substring.full html, false, []) end

  fun load_sources docs =
    [load "glossary" (docs ^ "/reference/glossary.txt"), load "decisions" (docs ^ "/decided/decisions.txt")]

  val style =
    "body{background:#fff;color:#1a1a1a;margin:0;font-family:Georgia,'Times New Roman',serif;" ^
    "font-size:18px;line-height:1.6}" ^
    "main{max-width:40rem;margin:0 auto;padding:2rem 1rem 4rem}" ^
    "h1{font-size:1.6rem;font-weight:normal;margin:0 0 .3rem}" ^
    "h2{font-size:1.15rem;margin:2.2rem 0 .4rem}" ^
    "p{margin:.5rem 0}a{color:#0645ad}" ^
    ".lead{color:#555;font-size:.95rem}" ^
    ".index{font-size:.95rem;line-height:1.9}" ^
    "section{border-top:1px solid #e5e5e5}" ^
    ".page-provenance{color:#777;font-size:.85rem;margin:0 0 1rem}"

  (* [WHY] one parser and one page layout for the glossary and the decisions: only the heading,
     the lead sentence and the source file differ. *)
  fun render_page {sources, kind, parts, title, lead, source_note} (names : string list) (part, part_title) =
    let
      val {entries, ...} = valOf (List.find (fn {kind = k, ...} : source => k = kind) sources)
      val es = List.mapPartial (fn (p, e) => if p = part then SOME e else NONE) entries
      val _ = if List.null es then err (kind ^ ": no entry of part " ^ part) else ()
      fun dots l = String.concatWith " &middot; " l
      val nav = dots (List.map (fn (p, t) =>
        if p = part then htStrong (esc t) else htAA [htAttr "href" (p ^ ".html")] (esc t)) parts)
      val index = dots (List.map (fn {id, term, ...} : entry => htAA [htAttr "href" ("#" ^ esc id)] (esc term)) es)
      val text = render_text {sources = sources, kind = kind, part = part, names = names}
      fun sec ({id, term, paras} : entry) =
        htSectionA [htAttr "id" (esc id)]
          ("\n" ^ htH2 (esc term) ^ "\n" ^
           String.concat (List.map (fn p => htP (text (kind ^ ":" ^ part ^ "/" ^ id) p) ^ "\n") paras)) ^ "\n"
      val heading = esc (part_title ^ " " ^ title)
      val head = "\n" ^ htMetaA [htAttr "charset" "utf-8"] ^ "\n" ^
                 htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1"] ^ "\n" ^
                 htTitle heading ^ "\n" ^
                 htLinkA [htAttr "rel" "stylesheet", htAttr "href" "../../css/site.css"] ^ "\n" ^ htStyle style ^ "\n"
      val main = "\n" ^ htPA [htAttr "class" "page-provenance"]
                   ("Generated from " ^ esc source_note ^ " by program/mktd1/site/glossary_page.ML.") ^ "\n" ^
                 htPA [htAttr "class" "index"] nav ^ "\n" ^
                 htH1 heading ^ "\n" ^
                 htPA [htAttr "class" "lead"]
                   (lead part ^ " " ^ htAA [htAttr "href" "../../index.html"] "Back to the site" ^ ".") ^ "\n" ^
                 htPA [htAttr "class" "index"] index ^ "\n" ^ String.concat (List.map sec es)
    in
      (kind ^ "/" ^ part ^ ".html",
       htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"]
         ("\n" ^ htHead head ^ "\n" ^ htBody ("\n" ^ htMain main ^ "\n") ^ "\n") ^ "\n")
    end

  (* all pages as (path, html); docs is the folder with the two sources *)
  fun render (docs : string) (names : string list) : (string * string) list =
    let
      val sources = load_sources docs
      val glossary =
        {sources = sources, kind = "glossary", parts = parts, title = "glossary",
         lead = fn part => "What the words mean. See also the " ^
                           htAA [htAttr "href" ("../decisions/" ^ part ^ ".html")] "design decisions" ^ ".",
         source_note = "set_theory_prover/docs/reference/glossary.txt"}
      val decisions =
        {sources = sources, kind = "decisions", parts = decision_parts, title = "design decisions",
         lead = fn part => "Questions, each with the answer that is used." ^
                           (if List.exists (fn (p, _) => p = part) parts
                            then " Words are explained in the " ^
                                 htAA [htAttr "href" ("../glossary/" ^ part ^ ".html")] "glossary" ^ "."
                            else ""),
         source_note = "set_theory_prover/docs/decided/decisions.txt"}
    in
      List.map (render_page glossary names) parts @ List.map (render_page decisions names) decision_parts
    end
end;
