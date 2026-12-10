(**
  program/site/glossary_page.ML

  Generates obeliskproofassistant.github.io/generated/glossary.html from the single source
  docs/glossary.txt (format described at the top of that file).

  [WHY] The glossary is meant for readers who are not familiar with the project: a plain white
  page that only says what each word means.  It is generated, like every page in generated/,
  so the text lives in one place.  The generator refuses dangling links: every [[id]] must be a
  glossary entry and every <<Entry|text>> must be an index entry name, so the page cannot
  point at something that does not exist.

  Portable SML '97 (Poly/ML and CakeML): Basis TextIO, String, Char, List only.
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

  (* text with markup -> HTML; ids: glossary ids, names: index entry names *)
  (* glossary ids known to other pages, for links [[glossary:id|text]] *)
  val foreign_glossary_ids : string list ref = ref []

  fun render_text (ids, names) (where_ : string) (s : string) : string =
    let
      val n = String.size s
      fun member x l = List.exists (fn y => y = x) l
      fun link_gloss body =
        let val (id, t) = split_bar body
            val text = case t of SOME x => x | NONE =>
                         (case List.find (fn (i, _) => i = id) ids of SOME (_, term) => term | NONE => id)
        in
          if String.isPrefix "glossary:" id then
            let val g = String.extract (id, 9, NONE) in
              if member g (!foreign_glossary_ids) then htAA [htAttr "href" ("glossary.html#" ^ esc g)] (esc text)
              else err (where_ ^ ": unknown glossary id [[" ^ id ^ "]]")
            end
          else if List.exists (fn (i, _) => i = id) ids then htAA [htAttr "href" ("#" ^ esc id)] (esc text)
          else err (where_ ^ ": unknown glossary id [[" ^ id ^ "]]")
        end
      fun link_entry body =
        let val (nm, t) = split_bar body
            val text = case t of SOME x => x | NONE => nm
        in
          if member nm names then htAA [htAttr "href" ("proofs/" ^ esc nm ^ ".html")] (esc text)
          else err (where_ ^ ": unknown index entry <<" ^ nm ^ ">>")
        end
      fun link_ext body =
        case split_bar body of
            (url, SOME t) => htAA [htAttr "href" (esc url)] (esc t)
          | (url, NONE) => htAA [htAttr "href" (esc url)] (esc url)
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
        else if String.isPrefix "[http" (String.extract (s, i, NONE)) then
          (case find_from ("]", s, i + 1) of
               SOME j => go (j + 1, link_ext (String.substring (s, i + 1, j - i - 1)) :: acc)
             | NONE => err (where_ ^ ": unclosed [http"))
        else go (i + 1, esc (String.str (String.sub (s, i))) :: acc)
    in
      go (0, [])
    end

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

  (* [WHY] one parser and one page layout for every plain-text page (glossary, decisions):
     only the heading, the lead sentence and the source file differ. *)
  fun render_page {title : string, lead : string, source_note : string}
                  (names : string list) (source : string) : string =
    let
      val es = parse (read_lines source)
      val ids = List.map (fn {id, term, ...} => (id, term)) es
      val _ =
        List.app (fn (id, _) =>
          if List.length (List.filter (fn (j, _) => j = id) ids) > 1 then err ("duplicate id " ^ id) else ()) ids
      val index =
        String.concatWith " &middot; "
          (List.map (fn {id, term, ...} => htAA [htAttr "href" ("#" ^ esc id)] (esc term)) es)
      fun sec ({id, term, paras} : entry) =
        htSectionA [htAttr "id" (esc id)] ("\n" ^ htH2 (esc term) ^ "\n" ^ String.concat (List.map (fn p => htP (render_text (ids, names) id p) ^ "\n") paras)) ^ "\n"
    in
      htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"] ("\n" ^ htHead ("\n" ^ htMetaA [htAttr "charset" "utf-8"] ^ "\n" ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1"] ^ "\n" ^ htTitle (esc title) ^ "\n" ^ htStyle style ^ "\n") ^ "\n" ^ htBody ("\n" ^ htMain ("\n" ^ htPA [htAttr "class" "page-provenance"] ("Generated from " ^ esc source_note ^ " by program/site/glossary_page.ML.") ^ "\n" ^ htH1 (esc title) ^ "\n" ^ htPA [htAttr "class" "lead"] (lead ^ " " ^ htAA [htAttr "href" "../index.html"] ("Back to the site") ^ ".") ^ "\n" ^ htPA [htAttr "class" "index"] index ^ "\n" ^ String.concat (List.map sec es)) ^ "\n") ^ "\n") ^ "\n"
    end

  val render =
    render_page {title = "Obelisk glossary",
                 lead = ("What the words used on this site mean. See also the " ^ htAA [htAttr "href" "decisions.html"] ("design decisions") ^ "."),
                 source_note = "set_theory_prover/docs/glossary.txt"}

  fun render_decisions (names : string list) (source : string) : string =
    let
      val _ = foreign_glossary_ids :=
                List.map (fn {id, ...} => id) (parse (read_lines "../docs/glossary.txt"))
    in
      render_page {title = "Obelisk design decisions",
                   lead = ("Questions about how Obelisk is set up, each with the answer that is used. Words are explained in the " ^ htAA [htAttr "href" "glossary.html"] "glossary" ^ "."),
                   source_note = "set_theory_prover/docs/decisions.txt"} names source
    end
end;
