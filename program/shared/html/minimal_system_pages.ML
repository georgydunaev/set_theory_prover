(* program/shared/html/minimal_system_pages.ML: the pages and data files of ZFCT, NBGT, MKTDS, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath,
   in the layout of the MKTD systems: index, outline (.html and .obt), entries, one page per record,
   and <system>_library.json. The generator of the system supplies the records.
   Loaded by the generators of these systems, after shared/html/html_common.ML. The
   record pages are written at their published addresses <system>/<kind>/<name>.html
   (tools/publish_pages.py). *)

use "shared/libs/entry_names.ML";
use "shared/html/displayed_names.ML";
use "shared/html/marked_signs.ML";
use "shared/html/sign_links.ML";
use "shared/html/defining_axioms.ML";
use "shared/html/discouraged_fields.ML";

structure MinimalSystemPages =
struct
  fun pad n s = if String.size s >= n then s ^ " " else StringCvt.padRight #" " n s
  val shown = htCode o html_escape
  (* one record: kind label (outline column), folder, badge, number, name, fields (label, html),
     statement in plain text. A formula may have names marked by DisplayedNames.mark and signs marked by MarkedSigns.sign *)
  type record = {kind : string, folder : string, badge : string * string, num : string,
                 name : string, fields : (string * string) list, text : string}
  val formula_cell = MarkedSigns.formula
  (* the labels of the fields that say what an entry is *)
  val statement_labels = ["Meaning", "Parameters", "Statement", "Axiom", "Rule", "Schema", "Form", "Type", "Abbreviation", "Stands for"]
  (* [WHY] The repository of the prover is not public: a page names a file of it without a link. The theory file of a
     system is on the site, beside the index page; a record page, <system>/<folder>/<name>.html, is two folders down. *)
  fun theory_file_link up system source = htAA [htAttr "href" (up ^ outline_theory_file system)] (shown source)
  (* the axioms that a proof uses, directly or through the theorems that it cites; each links to its entry *)
  fun axioms_used names = ("Axioms used", case names of [] => "none" | _ =>
    MarkedSigns.names (String.concatWith ", " (List.map (fn n =>
      MarkedSigns.sign {unicode = n, ascii = n, meaning = MarkedSigns.Entry n, title = ""}) names)))
  val from_index = ""
  val from_record = "../../"

  fun numbered sec = ListPair.map (fn (i, f) => f (Int.toString sec ^ "." ^ Int.toString i))
  fun upto n = List.tabulate (n, fn i => i + 1)
  fun records_of sec xs = numbered sec (upto (List.length xs), xs)

  fun definition kind (name, (left, right)) num =
    {kind = "Def", folder = "definitions", badge = ("badge-def", "Abbreviation"), num = num, name = name,
     fields = [("Abbreviation", formula_cell left), ("Stands for", formula_cell right),
               ("Status", "An SML value that expands to a " ^ kind ^ "; it is not a symbol of the language.")],
     text = left ^ " := " ^ right}

  (* What a system may have beside its records, and most have not.
     labels: the entries whose use is discouraged (discouraged_fields.ML).
     levels: the depth of the section of each number, 1 or 2; a section of level 2 is inside the last one of level 1.
     theory_file: the theory file, if it is not the file source: its path from program/ or an absolute path, and how the outline names it.
     below: the lines that stand under the statement of an entry in the outline, such as the abbreviations that it uses.
     json: more fields of a record in the JSON file, as JSON.
     also_in: the other systems that have an entry under the same name; it is asked when shared_theorems.ML has no row for the entry.
     entry_of: the entry that a sign for a symbol leads to, where no entry has the name of the symbol: the rule that introduces it.
     entries: the name of the page that lists the entries.
     signs: marks the signs of a formula that the printer of the system has left as plain text (sign_links.ML).
     remarks: the lines of the comment that stands before the statement of an entry in the outline; they may have marked signs.
     parts: the lines with the rules that belong to a record, a type or a connective, each with a name and an address of its own. They
     stand under the statement; a TypeDeclaration has no statement, its text is the line of its name. *)
  datatype part = RulePart of string * string          (* name, rule *)
                | EmptyPart of string * string list    (* the name of a section without a rule, and the comment that says why *)
                | RemarkPart of string
  val type_declaration = "TypeDeclaration"
  fun is_declaration ({kind, ...} : record) = kind = type_declaration
  (* A line of a comment; it may have marked signs, and an empty one is no comment. *)
  fun comment_html address said = if said = "" then "" else outline_comment_span (MarkedSigns.html address said)
  val comment_text = outline_comment_text o MarkedSigns.plain
  (* The parts of a record as lines of an outline, html and text: each rule with its name in a column. href: the page of a rule. *)
  fun declaration_lines {href, address} parts =
    let
      val width = List.foldl Int.max 0 (List.map (fn RulePart (n, _) => size n | EmptyPart (n, _) => size n | RemarkPart _ => 0) parts) + 2
      fun column n = StringCvt.padRight #" " width n
      fun spaces n = String.extract (column n, size n, NONE)
      fun part (RulePart (n, rule)) =
            [("  " ^ htSpanA [htAttr "id" n] (htAA [htAttr "class" "ol-name", htAttr "href" (href n)] (html_escape n)) ^ spaces n ^
              MarkedSigns.html address rule, "  " ^ column n ^ MarkedSigns.plain rule)]
        | part (EmptyPart (_, [])) = []
        | part (EmptyPart (n, first :: more)) =
            let fun line start said = (start ^ outline_comment_html said, start ^ outline_comment_text said)
            in line ("  " ^ column n) first :: List.map (line ("  " ^ column "")) more end
        | part (RemarkPart said) = [("  " ^ comment_html address said, "  " ^ comment_text said)]
    in List.concat (List.map part parts) end
  (* The links of a proof that tools/view_obt.py coloured, or mktds/site/mktds_source_page.ML. There the address of an entry is "@" and its name, and that of a parameter of the
     theorem "@parameter " and its name. address: of an entry, if it has a page; above: the html of the page above the proof, whose
     formulas declare the parameters (MarkedSigns). What has no place here stays without a link. *)
  fun theory_file_proof (address : string -> string option) above html =
    let
      val declared = "id=\"term-binding-"
      fun until c s = let val (a, b) = Substring.splitl (fn d => d <> c) s in (Substring.string a, Substring.triml 1 b) end
      (* the first binder of this name; its address begins with # *)
      fun binder name =
        let
          fun look s =
            let val (_, rest) = Substring.position declared s
            in
              if Substring.isEmpty rest then NONE
              else
                let
                  val (id, rest) = until #"\"" (Substring.triml 4 rest)
                  val (_, rest) = until #">" rest
                in if Substring.isPrefix (name ^ htSpanClose) rest then SOME ("#" ^ id) else look rest end
            end
        in look (Substring.full above) end
      val parameter = "parameter "
      fun place name = if String.isPrefix parameter name then binder (DisplayedNames.html (DisplayedNames.mark (String.extract (name, size parameter, NONE)))) else address name
      val link = " href=\"@"
      fun go s =
        let val (before_, rest) = Substring.position link s
        in
          if Substring.isEmpty rest then [Substring.string before_]
          else
            let val (name, rest) = until #"\"" (Substring.triml (size link) rest)
            in Substring.string before_ :: (case place name of SOME href => htAttr "href" href | NONE => "") :: go rest end
        end
    in String.concat (go (Substring.full html)) end
  (* The comments of a theory file that stand directly above a declaration, by its name; a comment with an empty line below it is a heading.
     words: the words that begin a declaration. *)
  fun declared words line =
    case String.tokens (fn c => Char.isSpace c orelse c = #"(" orelse c = #":") line of
        word :: name :: _ => if List.exists (fn w => w = word) words then SOME name else NONE
      | _ => NONE
  fun comments_of words path =
    let
      val file = TextIO.openIn path
      fun go said found =
        case TextIO.inputLine file of
            NONE => List.rev found
          | SOME line =>
              if String.isPrefix "# " line then go (String.substring (line, 2, size line - 3) :: said) found
              else case (said, declared words line) of
                       (_ :: _, SOME name) => go [] ((name, List.rev said) :: found)
                     | _ => go [] found
    in go [] [] before TextIO.closeIn file end
  (* The sections of a theory file: the titles, in lines "# == Title", each with the names that are declared below it. *)
  fun titled_parts words path =
    let
      val file = TextIO.openIn path
      fun go found =
        case TextIO.inputLine file of
            NONE => List.rev (List.map (fn (title, names) => (title, List.rev names)) found)
          | SOME line =>
              if String.isPrefix "# == " line then go ((String.substring (line, 5, size line - 6), []) :: found)
              else case (declared words line, found) of
                       (NONE, _) => go found
                     | (SOME name, (title, names) :: rest) => go ((title, name :: names) :: rest)
                     | (SOME name, []) => raise Fail (path ^ ": " ^ name ^ " stands above the first title")
    in go [] before TextIO.closeIn file end
  (* a meaning that a page shows in a cell, as a comment. The name of a variable at its beginning stays as it is, and the article "a"
     is taken for one, so a meaning begins with another word. *)
  fun as_sentence "" = ""
    | as_sentence m =
        if size m > 1 andalso String.sub (m, 1) = #" " then m ^ "."
        else str (Char.toUpper (String.sub (m, 0))) ^ String.extract (m, 1, NONE) ^ "."
  (* the numbers of the records go on from one part of a section to the next: [(title, makers)] *)
  fun parts_of_section sec parts =
    let fun go _ [] = []
          | go n ((title, makers) :: rest) =
              (title, ListPair.map (fn (i, f) => f (Int.toString sec ^ "." ^ Int.toString (n + i))) (upto (List.length makers), makers)) ::
              go (n + List.length makers) rest
    in go 0 parts end
  type extras = {labels : DiscouragedFields.labels, levels : int -> int, theory_file : (string * string) option,
                 below : string -> string list, json : record -> (string * string) list,
                 also_in : string -> string list, entry_of : string -> string option, entries : string, signs : string -> string,
                 remarks : string -> string list, parts : string -> part list}
  val no_extras : extras = {labels = [], levels = fn _ => 1, theory_file = NONE, below = fn _ => [], json = fn _ => [],
                           also_in = fn _ => [], entry_of = fn _ => NONE, entries = "entries.html", signs = fn s => s,
                           remarks = fn _ => [], parts = fn _ => []}
  fun with_signs signs labels parts : extras =
    {labels = labels, levels = #levels no_extras, theory_file = #theory_file no_extras, below = #below no_extras, json = #json no_extras,
     also_in = #also_in no_extras, entry_of = #entry_of no_extras, entries = #entries no_extras, signs = signs,
     remarks = #remarks no_extras, parts = parts}

  (* the extras of a system whose sections from the number first + 1 on are parts of the section first *)
  fun with_sections signs labels first remarks : extras =
    {labels = labels, levels = fn i => if i > first then 2 else 1, theory_file = #theory_file no_extras, below = #below no_extras,
     json = #json no_extras, also_in = #also_in no_extras, entry_of = #entry_of no_extras, entries = #entries no_extras, signs = signs,
     remarks = remarks, parts = #parts no_extras}

  (* generator and source: paths in the repository; source_text: optional system source download
     (<SYSTEM>.<system>, decision mktd3/outline-downloads); about: html;
     articles: the articles that the system has, "rules" for rules/<system>_rules.pdf;
     sections: (title, records);
     citations: for each theorem the names its proof cites, or [] when the proofs are not kept (used_by.ML) *)
  fun publish_with ({labels, levels, theory_file = given_theory_file, below, json, also_in, entry_of, entries = entries_name, signs, remarks, parts} : extras)
              {system, generator, source, source_text : string option, subtitle, about, articles,
               citations : (string * string list) list, sections : (string * record list) list} =
    let
      fun marked ({kind, folder, badge, num, name, fields, text} : record) : record =
        {kind = kind, folder = folder, badge = badge, num = num, name = name, fields = fields,
         text = if MarkedSigns.is_marked text then text else signs text}
      val sections = List.map (fn (title, rs) => (title, List.map marked rs)) sections
      fun marked_part (RulePart (n, rule)) = RulePart (n, if MarkedSigns.is_marked rule then rule else signs rule)
        | marked_part other = other
      fun parts_of (rc : record) = List.map marked_part (parts (#name rc))
      val page_of = system_file system
      val (index_page, outline_stem, entries, library) =
        (system_index_page system, page_of "outline", page_of entries_name, page_of "library.json")
      val stem = String.map Char.toLower system     (* the name of its papers *)
      fun record_href (r : record) = system ^ "/" ^ #folder r ^ "/" ^ #name r ^ ".html"
      val all_records = List.concat (List.map #2 sections)
      val kinds = List.rev (List.foldl (fn (r : record, ks) =>
        if List.exists (fn k => k = #kind r) ks then ks else #kind r :: ks) [] all_records)

      (* a system with a theory file: the download is this file, which ./obelisk compile checks; its rule
         blocks stand first in the outline, and its proofs on the theorem pages, as they are written in the file *)
      val theory_file =
        case given_theory_file of
            SOME given => SOME given
          | NONE => if String.isSuffix ".obt" source
                    then let val path = String.extract (source, size "program/", NONE) in SOME (path, "program/" ^ path) end else NONE
      val fragments = Option.map (theory_file_fragments o #1) theory_file
      fun fragment name = Option.mapPartial (fn get => get name) fragments
      fun proof_of (rc : record) = fragment ("Thm_" ^ #name rc)
      val pages : string HashArray.hash = HashArray.hash 4096
      val () = List.app (fn rc => HashArray.update (pages, #name rc, record_href rc)) all_records
      (* the rules that belong to a record: an address on its page *)
      fun rules_of (rc : record) = List.mapPartial (fn RulePart (n, _) => SOME n | _ => NONE) (parts (#name rc))
      val () = List.app (fn rc => List.app (fn n => HashArray.update (pages, n, record_href rc ^ "#" ^ n)) (rules_of rc)) all_records
      (* decision systems/rule-and-symbol-names *)
      val () =
        let fun names p = List.map #name (List.filter p all_records)
            fun is_symbol (r : record) = #kind r = "Symb" orelse #kind r = "Def" orelse is_declaration r
            fun is_rule (r : record) = #kind r = "Rul"
            fun others p = names (fn r => not (p r))
            val inner_rules = List.concat (List.map rules_of all_records)
        in EntryNames.check system {statements = others is_symbol @ inner_rules, symbols = names is_symbol};
           EntryNames.check system {statements = names is_rule @ inner_rules, symbols = others is_rule};
           case List.filter (isSome o entry_of) (others is_symbol) of
               [] => () | shared => raise EntryNames.SharedName (system ^ ": also a symbol: " ^ String.concatWith ", " shared)
        end
      fun entry_for name =
        if isSome (HashArray.sub (pages, name)) then SOME name
        else Option.mapPartial (fn n => Option.map (fn _ => n) (HashArray.sub (pages, n))) (entry_of name)
      fun address root name =
        case MarkedSigns.site_page (root ^ "../") name of
            SOME page => SOME page | NONE => Option.map (fn n => root ^ valOf (HashArray.sub (pages, n))) (entry_for name)
      (* in the outline a sign leads to a row *)
      fun row_address name =
        case MarkedSigns.site_page "../" name of SOME page => SOME page | NONE => Option.map (fn n => "#" ^ n) (entry_for name)
      val with_signs = List.exists (fn rc => MarkedSigns.is_marked (#text rc)) all_records

      (* the page chrome of the MKTD pages (dependent_html_common.ML: make_page), without the formula
         display controls: these systems have one notation. [root] leads from the page to the stage root. *)
      fun page_frame root (title, header, body) =
          htComment (" AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND. Generator: " ^ generator ^ " ") ^ "\n" ^
          htDoctype ^ "\n" ^
          htHtmlA [htAttr "lang" "en"]
            (htHead (htMetaA [htAttr "charset" "UTF-8"] ^
                     htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^
                     htTitle (system ^ " " ^ title) ^ pages_css_link root ^
                     (if with_signs then formula_display_assets root else "")) ^ "\n" ^
             htBody
               (header ^ htMain body)) ^ "\n"
      fun page root (title, subtitle, body) =
        let
          val nav = (root ^ "../index.html", "Obelisk Portal") ::
                    List.map (fn (h, l) => (root ^ h, l))
                      ([(outline_stem ^ ".html", system ^ " Outline"), (entries, system ^ " entries"),
                        (index_page, system ^ " index"), (library, system ^ " JSON")] @ other_systems_nav system)
          fun link (href, label) =
            htAA [htAttr "class" (if label = "Obelisk Portal" then "nav-link obelisk-portal-link" else "nav-link"),
                  htAttr "href" href] label
        in
          page_frame root (title,
            htHeader (htDivA (htClass "header-inner")
                  (htDivA (htClass "page-provenance")
                     ("Generated by " ^ htCode generator ^ " from " ^ htCode source ^ ". " ^ htBr ^
                      build_stamp_html root ^ " &bull; " ^ htAA [htAttr "href" (root ^ "glossary.html")] "Glossary") ^ "\n" ^
                   htNavA (htClass "nav-bar") (String.concatWith "\n" (List.map link nav)) ^ "\n" ^
                   htH1 title ^ "\n" ^
                   htPA (htClass "subtitle") (system ^ " &middot; " ^ subtitle))) ^ "\n", body)
        end

      fun section_block id title desc body =
        htSectionA [htAttr "class" "entries-section", htAttr "id" id]
          (htDivA (htClass "section-header") (htH2 title ^ htPA (htClass "section-desc") desc) ^ "\n" ^ body) ^ "\n"
      fun is_statement (rc : record) = #kind rc = "Axm" orelse #kind rc = "Thm"
      (* an axiom, a theorem, or a scheme of one *)
      fun is_shareable (rc : record) = is_statement rc orelse #kind rc = "AxmSch" orelse #kind rc = "ThmSch"
      val () = check_shared_theorems system
                 (fn n => List.exists (fn rc => is_shareable rc andalso #name rc = n) all_records)
      fun in_systems root (rc : record) =
        if not (is_shareable rc) then []
        else case systems_cell root (case (same_statement system (#name rc), also_in (#name rc)) of
                                         ([], []) => []
                                       | ([], others) => List.map (fn s => (s, #name rc)) (system :: others)
                                       | (present, _) => present) of
                 SOME cell => [(in_systems_label, cell)] | NONE => []
      val uses = UsedBy.table citations
      val has_uses = not (null citations)
      fun record_link root name =
        case address root name of
            SOME href => htAA [htAttr "href" href] (shown name)
          | NONE => shown name
      (* [WHY] The proofs of a system may record the uses of one kind only (MKTDS: of theorem schemes); an entry of another
         kind does not say that no proof cites it. *)
      val recorded = List.filter (fn k => List.exists (fn rc : record => #kind rc = k andalso #count uses (#name rc) > 0) all_records) kinds
      fun used_by root (rc : record) =
        if #count uses (#name rc) > 0 orelse (is_statement rc andalso List.exists (fn k => k = #kind rc) recorded)
        then [(UsedBy.label, UsedBy.cell uses (record_link root) (#name rc))] else []
      val () = List.app (fn (name, _) =>
        if List.exists (fn rc : record => #name rc = name) all_records then ()
        else raise Fail (source ^ ": the label of " ^ name ^ " names no entry of the pages")) labels
      fun record_table root (rc : record) =
        let
          fun part_field (RulePart (n, rule)) = (htSpanA [htAttr "id" n, htAttr "class" "rule-name"] (html_escape n), formula_cell rule)
            | part_field (EmptyPart (n, said)) = (htSpanA [htAttr "class" "rule-name"] (html_escape n), html_escape (String.concatWith " " said))
            | part_field (RemarkPart said) = ("", html_escape (MarkedSigns.plain said))
          fun field (label, value) = htTr (htThA (htClass "field-name") label ^ htTdA (htClass "field-value") (theory_file_proof (address root) "" (MarkedSigns.field_html signs (address root) value)))
          (* [WHY] What the entry says stands before its number and class: a reader comes for it (Morty, 2026-12-30). *)
          val (statement, others) = List.partition (fn (label, _) => List.exists (fn l => l = label) statement_labels) (#fields rc)
          val above = List.map field
              ([("Identifier", shown (#name rc))] @ statement @ List.map part_field (parts_of rc) @
               [("Num", htAA [htAttr "href" (root ^ outline_stem ^ ".html#" ^ #name rc), htAttr "class" "num-anchor"] (#num rc)),
                ("Classification", htSpanA (htClass ("badge " ^ #1 (#badge rc))) (#2 (#badge rc)))] @ in_systems root rc @ others @
               DiscouragedFields.fields labels root (record_link root) (#name rc))
          val proof =
            case proof_of rc of
                SOME html => [("Proof", htPreA [htAttr "id" proof_id, htAttr "class" "obt"] (theory_file_proof (address root) (String.concat above) html))]
              | NONE => []
          val inner =
            htTableA (htClass "internal-entity-table") (htTbody (String.concatWith "\n"
              (above @ List.map field (proof @ used_by root rc @ [(EntryQuestion.label, EntryQuestion.cell system (#name rc))]))))
        in
          htDivA (htClass "table-container")
            (htTableA (htClass "section-external-table")
              (htThead (htTr (htThA (htClass "col-entity") "Record details")) ^
               htTbody (htTrA [htAttr "id" (#name rc), htAttr "class" "external-row"]
                          (htTdA (htClass "external-entity") inner))))
        end
      fun write_record stage (rc : record) =
        write_file (stage ^ "/" ^ record_href rc)
          (page_frame "../../" (#name rc, "",   (* the page of one entity has no header *)
             section_block "record" "Details" "" (record_table "../../" rc)))

      (* the width of the column of kinds; a kind of more than four letters is followed by a space *)
      val kind_width = List.foldl Int.max 4 (List.map (fn k => if size k > 4 then size k + 1 else 4) (List.filter (fn k => k <> type_declaration) kinds))
      fun kind_cell (rc : record) = if is_declaration rc then type_declaration ^ " " else pad kind_width (#kind rc)
      fun part_lines rc = declaration_lines {href = fn n => record_href rc ^ "#" ^ n, address = row_address} (parts_of rc)
      (* the proof stands on the page of the record: from the theory file, or a field that the generator has given the id of a proof *)
      fun shows_proof rc =
        isSome (proof_of rc) orelse
        List.exists (fn (label, value) => label = "Proof" andalso String.isSubstring ("id=\"" ^ proof_id ^ "\"") value) (#fields rc)
      (* a TypeDeclaration has no statement, and its parameters stand behind its name *)
      fun statement_lines rc = if is_declaration rc then "" else "  " ^ MarkedSigns.html row_address (#text rc) ^ "\n"
      fun plain_lines rc = if is_declaration rc then "" else "  " ^ MarkedSigns.plain (#text rc) ^ "\n"
      fun behind_name shown rc = if is_declaration rc andalso #text rc <> "" then " " ^ shown (#text rc) else ""
      (* the outline: one section per kind, the rows in the layout of the MKTD outlines *)
      fun row (rc : record) : outline_row =
        {name = #name rc, kind = #kind rc, number = {shown = #num rc, href = NONE},
         html = htSpanA (htClass ("ol-kind ol-" ^ #kind rc)) (kind_cell rc) ^
                htAA [htAttr "class" "ol-name", htAttr "href" (record_href rc)] (html_escape (#name rc)) ^ behind_name (MarkedSigns.html row_address) rc ^ "\n" ^
                String.concat (List.map (fn line => "  " ^ comment_html row_address line ^ "\n") (remarks (#name rc))) ^
                statement_lines rc ^ String.concat (List.map (fn (html, _) => html ^ "\n") (part_lines rc)) ^
                String.concat (List.map (fn line => "  " ^ MarkedSigns.html row_address line ^ "\n") (below (#name rc))) ^
                (case DiscouragedFields.outline_html labels (record_link "") (#name rc) of "" => "" | c => "  " ^ c ^ "\n") ^
                (if shows_proof rc then outline_proof_line (record_href rc) else ""),
         text = kind_cell rc ^ #name rc ^ behind_name MarkedSigns.plain rc ^ "\n" ^
                String.concat (List.map (fn line => "  " ^ comment_text line ^ "\n") (remarks (#name rc))) ^
                plain_lines rc ^ String.concat (List.map (fn (_, text) => text ^ "\n") (part_lines rc)) ^
                String.concat (List.map (fn line => "  " ^ MarkedSigns.plain line ^ "\n") (below (#name rc))) ^
                (case DiscouragedFields.outline_text labels (#name rc) of "" => "" | c => "  " ^ c ^ "\n")}
      fun section_tree (level, []) = ([], [])
        | section_tree (level, waiting as (i, (title, rs)) :: rest) =
            if levels i < level then ([], waiting)
            else
              let val (inner, rest) = section_tree (level + 1, rest)
                  val (others, rest) = section_tree (level, rest)
              in (OlSection {title = title, expanded = true, mark = Unmarked,
                             children = List.map (fn rc => OlItem (row rc)) rs @ inner} :: others, rest) end
      val tree = DefiningAxioms.with_comments system
        (#1 (section_tree (1, ListPair.zip (upto (List.length sections), sections))))

      val links =
        [(outline_stem ^ ".html", system ^ " outline"), (entries, system ^ " entries"),
         (library, system ^ " records (JSON)")] @
        (if has_uses then [(UsedBy.page system, UsedBy.page_title)] else []) @
        (case source_text of
             SOME _ => [(outline_source_file system, system ^ " source file (" ^ outline_source_file system ^ ")")]
           | NONE => []) @
        (case theory_file of
             SOME _ => [(outline_theory_file system, system ^ " theory file (" ^ outline_theory_file system ^ ")")]
           | NONE => [(outline_text_file system, system ^ " outline (" ^ outline_text_file system ^ ")")]) @
        List.map (fn a =>
          ("../" ^ (case a of "syntax" => "syntaxes" | "file_syntax" => "syntaxes" | "model" => "models" | _ => "rules") ^ "/" ^ stem ^ "_" ^ a ^ ".pdf",
           system ^ " " ^ a ^ " (PDF)")) articles
      val index_html =
        page "" ("Index", subtitle,
          section_block "about" "About" "" (about ^
            htUl (String.concat (List.map (fn (h, l) => htLi (htAA [htAttr "href" h] l)) links))))
      val entries_html =
        page "" ("Entries", Int.toString (List.length all_records) ^ " records: primitives, abbreviations, rules, axioms and theorems",
          htUlA [htAttr "class" "entry-index"] (String.concat (List.map (fn rc =>
            htLi (htCode (#num rc) ^ " " ^ htSpan (#kind rc) ^ " " ^
                  htAA [htAttr "href" (record_href rc)] (shown (#name rc)))) all_records)))
      (* a theory file is the download with its proofs; otherwise the outline as text, without proofs *)
      val (download, download_text) =
        case theory_file of
            SOME (path, _) => (outline_theory_file system, outline_intro_text system ^ "\n" ^ theory_file_text path)
          | NONE => (outline_text_file system,
                     outline_text {system = system, source = "set_theory_prover/" ^ source, generator = generator,
                                   sections = NONE, kinds = String.concatWith " " kinds, tree = tree})
      fun json_rule (RulePart (name, rule)) =
            SOME ("{\"name\": \"" ^ json_escape name ^ "\", \"statement\": \"" ^ json_escape (MarkedSigns.plain rule) ^ "\"}")
        | json_rule _ = NONE
      fun json_rules rc =
        case List.mapPartial json_rule (parts_of rc) of
            [] => [] | rules => [("rules", "[" ^ String.concatWith ", " rules ^ "]")]
      fun json_record (rc : record) =
        "    {\"num\": \"" ^ #num rc ^ "\", \"kind\": \"" ^ #kind rc ^ "\", \"name\": \"" ^ json_escape (#name rc) ^
        "\", \"statement\": \"" ^ json_escape (MarkedSigns.plain (#text rc)) ^ "\"" ^
        String.concat (List.map (fn (key, value) => ", \"" ^ key ^ "\": " ^ value) (json_rules rc @ json rc)) ^ "}"
      val library_json =
        "{\n" ^
        "  \"_provenance\": \"AUTO-GENERATED by " ^ generator ^ " from " ^ source ^ ". DO NOT EDIT BY AI OR HAND.\",\n" ^
        "  \"system\": \"" ^ system ^ "\",\n" ^
        "  \"total_count\": " ^ Int.toString (List.length all_records) ^ ",\n" ^
        "  \"records\": [\n" ^ String.concatWith ",\n" (List.map json_record all_records) ^ "\n  ]\n}\n"
      val stage = page_export_stage ()
      fun write rel text = write_file (stage ^ "/" ^ rel) text
      fun mkdir d = OS.FileSys.mkDir d handle OS.SysErr _ => ()
      val _ = mkdir (stage ^ "/" ^ system)
      val _ = List.app (fn rc => mkdir (stage ^ "/" ^ system ^ "/" ^ #folder rc)) all_records
      val _ = List.app (write_record stage) all_records
      val _ = write index_page index_html
      val _ = write entries entries_html
      fun named_group (title, chosen) = (title, List.map #name (List.filter chosen all_records))
      val _ = if not has_uses then () else
        write (UsedBy.page system) (page "" (UsedBy.page_title, "read off the proofs of " ^ Int.toString (List.length citations) ^ " theorems",
          UsedBy.ranking uses (record_link "") (List.map named_group
            [("Theorems", fn rc => #kind rc = "Thm" orelse #kind rc = "ThmSch"), ("Axioms", fn rc => #kind rc = "Axm" orelse #kind rc = "AxmSch"),
             ("Types", is_declaration), ("Definitions", fn rc => #kind rc = "Def"), ("Rules", fn rc => #kind rc = "Rul")])))
      val _ = write library library_json
      val _ = write download download_text
      val _ = (case source_text of SOME text => write (outline_source_file system) text | NONE => ())
      val _ = write (outline_stem ^ ".html")
                (outline_document (system, outline_number_width tree, outline_tree_html tree))
      val _ = print ("Successfully generated the " ^ system ^ " pages (" ^ Int.toString (List.length all_records) ^ " records)\n")
      val _ = publish_pages system stage
    in () end
  fun publish_labelled signs labels = publish_with (with_signs signs labels (#parts no_extras))
  fun publish what = publish_with no_extras what
end;
