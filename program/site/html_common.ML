(* ========================================================================= *)
(* set_theory_prover/program/site/html_common.ML                                  *)
(* Shared SML HTML, Plain-Text, JSON Escaping & File I/O Helpers             *)
(* Used by MKTD1_html_generator.ML, symbol_pages.ML,                        *)
(* dependent_html_common.ML (MKTD2_html_generator.ML, MKTD3_html_generator.ML) *)
(* and the export scripts export_MKTD{1,2,3}.ML.                             *)
(*                                                                           *)
(* [WHY] De-duplicates string replacement, ANSI/HTML stripping, whitespace   *)
(* normalization, HTML/JSON escaping, and output file writers across the     *)
(* Pure SML documentation and theory database generators (Ticket #8068).     *)
(* [SEE: docs/PRESENTATION_RULES.md]                                       *)
(* ========================================================================= *)

(* [WHY] Glyph names (g_esc, c_esc, ...) and HTML functions (htCode, ...) for the strings below. This file is loaded before the
   kernel libraries, so it loads them itself; libs/unicodedefs.ML is pure constants. *)
use "libs/unicodedefs.ML"; use "libs/system_names.ML";
use "site/symbol_systems.ML";
use "site/htmltags.ML";  (* the only place that spells HTML tags *)

(* [WHY] Operator 2026-12-09: a page or data file that belongs to one system carries the system
   name as a prefix (MKTD1_outline.html, MKTD3_library.json), never as a postfix, so that the
   internal names are unambiguous. tools/publish_pages.py publishes a page MKTDn_x.html under
   the file MKTDn/MKTDn_x.html with the short URL MKTDn/x.html (a symlink); data files keep the
   full name in generated/. Every such name is built here. *)
fun system_file system rest = system ^ "_" ^ rest;
fun system_index_page system = system_file system "index.html";

(* [WHY] Operator 2026-12-10: some pages named only MKTD1 and MKTD3. The systems are listed here
   once, in order; every page links the other systems' index pages from this list. *)
val all_systems = [nameNBGT, nameBASE, nameMKTD1, nameMKTD2, nameMKTD3];
fun other_systems_nav current =
  List.map (fn s => (system_index_page s, s)) (List.filter (fn s => s <> current) all_systems);

(* [WHY] The list of all MKTD1 entries is named here once; every link and file name uses these.
   The page is an index of names (#8217). The logical address entries_page ^ "#" ^ name stands for
   the entry itself: tools/publish_pages.py resolves it to the section page that shows its row. *)
val entries_stem = system_file nameMKTD1 "entries";
val entries_page = entries_stem ^ ".html";
val entries_header_page = entries_stem ^ "_header.html";

(* [WHY] One stylesheet for the generated index pages (MKTD1 and MKTD3), written once as
   generated/obelisk_pages.css and linked from every page instead of a copy in each page.
   The site-wide classic scrollbar (css/scrollbar.css, hand-maintained in the site repository)
   is linked with it, so every generated page shows an always-visible scrollbar. *)
val pages_css_file = "obelisk_pages.css";
fun pages_css_link rel_root =
  htLinkA [htAttr "rel" "stylesheet", htAttr "href" (rel_root ^ pages_css_file)] ^
  htLinkA [htAttr "rel" "stylesheet", htAttr "href" (rel_root ^ "../css/scrollbar.css")];
fun formula_display_assets rel_root =
  htLinkA [htAttr "rel" "stylesheet", htAttr "href" (rel_root ^ "../css/formula_display.css")] ^
  "\n  " ^ htScriptA [htAttr "src" (rel_root ^ "../js/formula_display.js"), htFlag "defer"] "";

(* The portal supplies the persistent toolbar. The same document remains
   navigable when a reader opens an outline directly. *)
fun outline_document (theory, text_file, rows) =
  let
    val title = theory ^ " outline"
    val standalone = htHeaderA [htAttr "class" "outline-heading"]
      (htH1 title ^ htNavA [htAttr "aria-label" "Outline navigation"]
        (htAA [htAttr "href" "../index.html"] "Obelisk home" ^ " &middot; " ^
         htAA [htAttr "href" text_file] "Plain text"))
    val head = htMetaA [htAttr "charset" "UTF-8"] ^
      htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1"] ^
      htTitle title ^ pages_css_link "" ^ formula_display_assets ""
  in htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"]
       (htHead head ^ htBodyA [htAttr "class" "outline-page"]
         (standalone ^ htMain (htDivA [htAttr "class" "outline"] rows))) end;


fun formula_toggle_button (fmt, label, active) =
  htButtonA [htAttr "id" ("btn-hide-" ^ fmt),
             htAttr "class" (if active then "toggle-btn active" else "toggle-btn"),
             htAttr "data-hide-format" fmt] label;

val pages_css = (("\n    :root {\n      --bg-primary: #0b0f19;\n      --bg-secondary: #111827;\n      --bg-card: #1e293b;\n      --bg-row-hover: #263349;\n      --text-primary: #f8fafc;\n      --text-secondary: #94a3b8;\n      --accent-blue: #38bdf8;\n      --accent-purple: #a855f7;\n      --border-color: #334155;\n    }\n    body[data-theory=" ^ nameNBGT ^ "] { --bg-primary: #120f0b; }\n    body[data-theory=" ^ nameMKTD1 ^ "] { --bg-primary: #0b1020; }\n    body[data-theory=" ^ nameMKTD3 ^ "] { --bg-primary: #0b1616; }\n    body[data-theory=" ^ nameMKTD2 ^ "] { --bg-primary: #0e1222; }\n    .entries-section a:not([class]), .subtitle a { color: var(--accent-blue); }\n    * { box-sizing: border-box; }\n    body {\n      background-color: var(--bg-primary);\n      color: var(--text-primary);\n      font-family: 'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;\n      margin: 0;\n      padding: 0;\n      line-height: 1.6;\n    }\n    header {\n      background: linear-gradient(180deg, #1e293b 0%, var(--bg-primary) 100%);\n      border-bottom: 1px solid var(--border-color);\n      padding: 1.75rem 2rem;\n    }\n    .header-inner {\n      max-width: 100%;\n      margin: 0 auto;\n    }\n    .nav-bar {\n      display: flex;\n      gap: 0.65rem;\n      flex-wrap: wrap;\n      margin-bottom: 1rem;\n    }\n    .nav-link {\n      color: var(--accent-blue);\n      text-decoration: underline;\n      text-underline-offset: 0.16em;\n      font-size: 0.88rem;\n    }\n    h1 {\n      margin: 0 0 0.5rem 0;\n      font-size: 1.85rem;\n      color: #f8fafc;\n    }\n    .subtitle {\n      color: var(--text-secondary);\n      margin: 0 0 1.25rem 0;\n      font-size: 0.98rem;\n    }\n    .controls-bar {\n      display: flex;\n      flex-wrap: wrap;\n      gap: 1.25rem;\n      align-items: center;\n      background: var(--bg-secondary);\n      border: 1px solid var(--border-color);\n      padding: 0.9rem 1.25rem;\n      border-radius: 0.75rem;\n    }\n    .control-group {\n      display: flex;\n      align-items: center;\n      gap: 0.5rem;\n      flex-wrap: wrap;\n    }\n    .control-label {\n      font-size: 0.82rem;\n      font-weight: 700;\n      text-transform: uppercase;\n      letter-spacing: 0.05em;\n      color: var(--text-secondary);\n      margin-right: 0.25rem;\n    }\n    .toggle-btn {\n      background: var(--bg-card);\n      color: var(--text-secondary);\n      border: 1px solid var(--border-color);\n      padding: 0.45rem 0.9rem;\n      border-radius: 0.5rem;\n      cursor: pointer;\n      font-size: 0.88rem;\n      font-weight: 600;\n      transition: all 0.15s ease;\n    }\n    .toggle-btn:hover {\n      color: var(--text-primary);\n      border-color: var(--accent-blue);\n    }\n    .toggle-btn.active {\n      background: rgba(56, 189, 248, 0.15);\n      color: var(--accent-blue);\n      border-color: var(--accent-blue);\n    }\n    .toc-nav {\n      display: flex;\n      flex-wrap: wrap;\n      gap: 0.5rem;\n      margin-top: 1rem;\n    }\n    .toc-link {\n      color: var(--text-secondary);\n      text-decoration: none;\n      font-size: 0.85rem;\n      padding: 0.35rem 0.75rem;\n      background: var(--bg-secondary);\n      border: 1px solid var(--border-color);\n      border-radius: 0.4rem;\n    }\n    .toc-link:hover {\n      color: var(--accent-blue);\n      border-color: var(--accent-blue);\n    }\n    main {\n      max-width: 100%;\n      margin: 1.5rem auto;\n      padding: 0 2rem;\n    }\n    .entries-section {\n      margin-bottom: 3rem;\n      scroll-margin-top: 64px;\n    }\n    .section-header h2 {\n      font-size: 1.45rem;\n      margin: 0 0 0.25rem 0;\n      color: var(--accent-blue);\n    }\n    .section-desc {\n      color: var(--text-secondary);\n      margin: 0 0 1rem 0;\n      font-size: 0.92rem;\n    }\n    .table-container {\n      background: var(--bg-secondary);\n      border: 1px solid var(--border-color);\n      border-radius: 0.75rem;\n      overflow-x: hidden;\n      max-width: 100%;\n      width: 100%;\n    }\n    /* External Section Table: 2 Columns (Num | Internal Vertical Table) */\n    .section-external-table {\n      width: 100%;\n      max-width: 100%;\n      table-layout: fixed;\n      border-collapse: collapse;\n      text-align: left;\n    }\n    .section-external-table > thead > tr > th {\n      background: var(--bg-card);\n      color: var(--text-secondary);\n      font-weight: 700;\n      font-size: 0.8rem;\n      text-transform: uppercase;\n      letter-spacing: 0.05em;\n      padding: 0.85rem 1rem;\n      border-bottom: 2px solid var(--border-color);\n    }\n    .col-num { width: 170px; text-align: center; }\n    .col-entity { width: 100%; }\n    .external-row {\n      border-bottom: 6px solid #475569;\n      transition: background 0.15s ease;\n      scroll-margin-top: 64px;\n    }\n    .external-row:target {\n      background: rgba(56, 189, 248, 0.14);\n      outline: 2px solid var(--accent-blue);\n    }\n    .entry-num-cell {\n      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n      font-size: 1rem;\n      font-weight: 700;\n    }\n    .external-num {\n      width: 170px;\n      vertical-align: top;\n      text-align: center;\n      padding: 0.85rem 0.75rem;\n      background: rgba(15, 23, 42, 0.6);\n      border-right: 1px solid var(--border-color);\n      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n      font-size: 0.88rem;\n      font-weight: 700;\n      word-break: normal;\n      overflow-wrap: break-word;\n    }\n    .num-anchor {\n      color: var(--accent-blue);\n      text-decoration: none;\n      padding: 0.25rem 0.5rem;\n      border-radius: 4px;\n      background: rgba(56, 189, 248, 0.1);\n      border: 1px solid rgba(56, 189, 248, 0.25);\n    }\n    .num-anchor:hover {\n      background: rgba(56, 189, 248, 0.25);\n    }\n    .external-entity {\n      padding: 0;\n      vertical-align: top;\n    }\n    /* Internal Entity Table: Vertically Organized (Field Name | Field Value) */\n    .internal-entity-table {\n      width: 100%;\n      max-width: 100%;\n      table-layout: fixed;\n      border-collapse: collapse;\n    }\n    .internal-entity-table tr {\n      border-bottom: 1px solid rgba(51, 65, 85, 0.6);\n    }\n    .internal-entity-table tr:last-child {\n      border-bottom: none;\n    }\n    .internal-entity-table th.field-name {\n      width: 150px;\n      min-width: 150px;\n      max-width: 150px;\n      word-break: normal;\n      padding: 0.6rem 1rem;\n      background: rgba(30, 41, 59, 0.45);\n      color: var(--text-secondary);\n      font-size: 0.78rem;\n      font-weight: 700;\n      text-transform: uppercase;\n      letter-spacing: 0.04em;\n      border-right: 1px solid rgba(51, 65, 85, 0.6);\n      vertical-align: middle;\n    }\n    .internal-entity-table td.field-value {\n      width: calc(100% - 150px);\n      max-width: calc(100% - 150px);\n      word-break: break-word;\n      overflow-wrap: anywhere;\n      white-space: normal;\n      padding: 0.65rem 1rem;\n      vertical-align: middle;\n    }\n    .entry-title-cell {\n      font-weight: 600;\n      color: #f8fafc;\n      font-size: 0.98rem;\n    }\n    .formula-cell {\n      font-family: 'JetBrains Mono', 'Fira Code', 'DejaVu Sans Mono', monospace;\n      font-size: 0.96rem;\n      overflow-wrap: anywhere !important;\n      word-break: break-word !important;\n      white-space: normal !important;\n      max-width: 100% !important;\n    }\n    .proof-cell {\n      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n      font-size: 0.85rem;\n    }\n    .badge {\n      display: inline-block;\n      padding: 0.2rem 0.6rem;\n      border-radius: 9999px;\n      font-size: 0.75rem;\n      font-weight: 700;\n      text-transform: uppercase;\n      letter-spacing: 0.04em;\n    }\n    .badge-axiom { background: rgba(239, 68, 68, 0.15); color: #f87171; border: 1px solid rgba(239, 68, 68, 0.3); }\n    .badge-rule { background: rgba(245, 158, 11, 0.15); color: #fbbf24; border: 1px solid rgba(245, 158, 11, 0.3); }\n    .badge-def { background: rgba(56, 189, 248, 0.15); color: #38bdf8; border: 1px solid rgba(56, 189, 248, 0.3); }\n    .badge-theorem { background: rgba(34, 197, 94, 0.15); color: #4ade80; border: 1px solid rgba(34, 197, 94, 0.3); }\n    .badge-stmt { background: rgba(168, 85, 247, 0.15); color: #c084fc; border: 1px solid rgba(168, 85, 247, 0.3); }\n    /* Algorithmic Clickable Symbol Links inside Unicode & LaTeX Formulas */\n    a.sym-link {\n      all: unset;\n      cursor: pointer;\n      color: inherit !important;\n      text-decoration: underline;\n      text-decoration-style: dotted;\n      text-decoration-color: rgba(56, 189, 248, 0.55);\n      text-underline-offset: 3px;\n      border-radius: 3px;\n      transition: background 0.12s ease, text-decoration-color 0.12s ease;\n    }\n    a.sym-link:hover {\n      background: rgba(56, 189, 248, 0.22);\n      text-decoration-style: solid;\n      text-decoration-color: #38bdf8;\n    }\n    .formula-latex a, mjx-container a {\n      all: unset;\n      cursor: pointer;\n      color: #60a5fa !important;\n      text-decoration: underline;\n      text-decoration-style: dotted;\n      text-decoration-color: rgba(56, 189, 248, 0.55);\n      text-underline-offset: 3px;\n      border-radius: 3px;\n      transition: background 0.12s ease, text-decoration-color 0.12s ease, color 0.12s ease;\n    }\n    .formula-latex a:hover, mjx-container a:hover {\n      background: rgba(56, 189, 248, 0.22);\n      text-decoration-style: solid;\n      text-decoration-color: #38bdf8;\n      color: #93c5fd !important;\n    }\n    /* ANSI Syntax Highlighting Classes */\n    .ansi-bold-red { color: #f87171; font-weight: 700; }\n    .ansi-bold-green { color: #4ade80; font-weight: 700; }\n    .ansi-bold-yellow { color: #fbbf24; font-weight: 700; }\n    .ansi-bold-blue { color: #60a5fa; font-weight: 700; }\n    .ansi-bold-magenta { color: #e879f9; font-weight: 700; }\n    .ansi-bold-cyan { color: #22d3ee; font-weight: 700; }\n    .ansi-yellow { color: #fde047; }\n    .ansi-cyan { color: #67e8f9; }\n    .ansi-gray { color: #94a3b8; }\n    .ansi-light-red { color: #fca5a5; }\n    .ansi-light-green { color: #86efac; }\n    .ansi-light-yellow { color: #fef08a; }\n    .ansi-light-blue { color: #93c5fd; }\n    .ansi-light-magenta { color: #f0abfc; }\n    .ansi-light-cyan { color: #a5f3fc; }\n    .ansi-white { color: #f8fafc; }\n    .ansi-bold-white { color: #ffffff; font-weight: 700; }\n    .ansi-bg-blue { background-color: rgba(37, 99, 235, 0.35); padding: 0 0.2rem; border-radius: 0.2rem; }\n    /* Formula layout */\n    .formula-unicode { display: block; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n    .formula-latex { display: block; font-size: 1.05rem; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n    .formula-ansii { display: block; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n    .formula-latex mjx-container, .formula-latex mjx-container > mjx-math { white-space: normal !important; overflow-wrap: anywhere !important; display: inline !important; }\n    .infer-frac {\n      display: inline-flex;\n      flex-direction: column;\n      align-items: stretch;\n      vertical-align: middle;\n      padding: 0.15rem 0.35rem;\n    }\n    .infer-num {\n      padding: 0 0.35rem 0.2rem 0.35rem;\n      text-align: center;\n    }\n    .infer-bar {\n      display: block;\n      align-self: stretch;\n      height: 0;\n      min-width: 2em;\n      border-top: 2px solid currentColor;\n      margin: 0.1rem 0;\n    }\n    .infer-den {\n      padding: 0.2rem 0.35rem 0 0.35rem;\n      text-align: center;\n    }\n    .metalevel-badge {\n      display: inline-block;\n      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n      font-size: 0.7rem;\n      font-weight: 700;\n      line-height: 1;\n      padding: 0.18rem 0.42rem;\n      margin-right: 0.45rem;\n      border-radius: 4px;\n      vertical-align: middle;\n      background: rgba(56, 189, 248, 0.15);\n      color: #38bdf8;\n      border: 1px solid rgba(56, 189, 248, 0.35);\n    }\n    .metalevel-badge.lvl-1 {\n      background: rgba(168, 85, 247, 0.16);\n      color: #c084fc;\n      border-color: rgba(168, 85, 247, 0.4);\n    }\n    .metalevel-badge.lvl-2 {\n      background: rgba(245, 158, 11, 0.16);\n      color: #fbbf24;\n      border-color: rgba(245, 158, 11, 0.4);\n    }\n    .meta-ctor-sig {\n      color: #e9d5ff;\n      background: rgba(168, 85, 247, 0.1);\n      border: 1px solid rgba(168, 85, 247, 0.3);\n      border-radius: 6px;\n      padding: 0.35rem 0.65rem;\n    }\n    .func-abbr-note {\n      color: #fde68a;\n      background: rgba(245, 158, 11, 0.1);\n      border-left: 3px solid #fbbf24;\n      padding: 0.45rem 0.75rem;\n      margin-top: 0.4rem;\n      font-size: 0.86rem;\n      border-radius: 0 4px 4px 0;\n    }\n    .page-provenance {\n      margin: 0 0 0.9rem 0;\n      font-size: 0.82rem;\n      color: var(--text-secondary);\n    }\n    .page-provenance a {\n      color: var(--accent-blue);\n      text-decoration: underline;\n      text-decoration-style: dotted;\n    }\n    .page-provenance a:hover {\n      color: #93c5fd;\n      text-decoration-style: solid;\n    }\n  "));

(* [WHY] MKTD1_outline.html and MKTD3_outline.html (MKTD1_html_generator.ML, MKTD3_html_generator.ML): the look of the old terminal demo, black background,
   monospace, formulas coloured by the .ansi-* classes above. *)
val pages_css = pages_css ^ "\n    .outline {\n      background: #000000;\n      color: #e5e5e5;\n      font-family: 'DejaVu Sans Mono', 'JetBrains Mono', monospace;\n      font-size: 0.92rem;\n      line-height: 1.35;\n      padding: 1rem 1.25rem;\n      border-radius: 0.5rem;\n      white-space: pre-wrap;\n      overflow-wrap: anywhere;\n    }\n    .outline a.ol-num { color: #9ca3af; text-decoration: none; }\n    .outline a.ol-num:hover { text-decoration: underline; }\n    .outline .ol-name { color: #ffffff; font-weight: 700; text-decoration: underline; text-underline-offset: .15em; }\n    .outline .ol-kind { font-weight: 700; }\n    .outline .ol-Typ, .ol-Sort { color: #f0abfc; }\n    .outline .ol-Symb { color: #a78bfa; }\n    .outline .ol-Notation, .ol-Judgement { color: #c4b5fd; }\n    .outline .ol-comment { color: #73c097; color: color-mix(in srgb, #4ade80 50%, #9ca3af 50%); }\n    .outline .ol-Axm { color: #f87171; }\n    .outline .ol-Pst { color: #fb923c; }\n    .outline .ol-Def { color: #38bdf8; }\n    .outline .ol-Thm { color: #4ade80; }\n    .outline .ol-Lem { color: #86efac; }\n    .outline .ol-Rul { color: #fbbf24; }\n    .outline .ol-Stm { color: #c084fc; }\n    .outline .ol-side { color: #fde68a; }\n    .outline .ol-head { color: #60a5fa; font-weight: 700; }\n    .outline summary.ol-head { cursor: pointer; margin: 0.35rem 0; }\n    .outline details.ol-sec details.ol-sec { margin-left: 2ch; padding-left: 1ch; border-left: 1px solid #374151; }\n    .outline details.ol-lemmas { margin-left: 7ch; }\n    .outline details.ol-lemmas > summary.ol-head { color: #86efac; font-weight: 400; margin: 0; }\n  ";

fun str_replace target replacement s =
  let
    val tlen = String.size target
    val slen = String.size s
    fun loop i acc =
      if i > slen - tlen then
        String.concat (List.rev (String.extract(s, i, NONE) :: acc))
      else if String.substring(s, i, tlen) = target then
        loop (i + tlen) (replacement :: acc)
      else
        loop (i + 1) (String.str (String.sub(s, i)) :: acc)
  in
    if tlen = 0 then s else loop 0 []
  end;

fun strip_ansi s =
  let
    val len = String.size s
    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)
    fun loop i acc =
      if i >= len then String.implode (List.rev acc)
      else
        let
          val c = String.sub(s, i)
        in
          if c = c_esc then loop (skip_esc (i + 1)) acc
          else if c = #"\r" then loop (i + 1) acc
          else loop (i + 1) (c :: acc)
        end
  in
    loop 0 []
  end;

(* [WHY] 2026-12-14: "<" begins a tag only before a letter, "/" or "!". Every "<" used to count, so the
   title "For a set X: X < Y exactly when ..." was published as "For a set X: X". *)
fun strip_html_tags s =
  let
    val len = String.size s
    fun tag_at i = i + 1 < len andalso String.sub (s, i) = #"<" andalso
      (case String.sub (s, i + 1) of #"/" => true | #"!" => true | c => Char.isAlpha c)
    fun skip_tag i =
      if i >= len then i
      else if String.sub(s, i) = #">" then i + 1
      else skip_tag (i + 1)
    fun loop i acc =
      if i >= len then String.implode (List.rev acc)
      else
        let
          val c = String.sub(s, i)
        in
          if tag_at i then loop (skip_tag (i + 1)) acc
          else loop (i + 1) (c :: acc)
        end
  in
    loop 0 []
  end;

fun trim_spaces s =
  let
    val cs = String.explode s
    fun drop_ws [] = []
      | drop_ws (c :: rest) =
          if c = #" " orelse c = #"\n" orelse c = #"\t" orelse c = #"\r"
          then drop_ws rest
          else c :: rest
    val cs1 = drop_ws cs
    val cs2 = List.rev (drop_ws (List.rev cs1))
  in
    String.implode cs2
  end;

fun clean_plain_text s =
  let
    val s2 = strip_html_tags (strip_ansi s)
  in
    trim_spaces s2
  end;

fun html_escape s =
  let
    fun esc #"&" = "&amp;"
      | esc #"<" = "&lt;"
      | esc #">" = "&gt;"
      | esc #"\"" = "&quot;"
      | esc c = String.str c
  in
    String.translate esc s
  end;

fun json_escape s =
  let
    fun esc #"\"" = "\\\""
      | esc #"\\" = "\\\\"
      | esc #"\n" = "\\n"
      | esc #"\r" = "\\r"
      | esc #"\t" = "\\t"
      | esc c =
          if Char.ord c < 32 then ""
          else String.str c
  in
    String.translate esc s
  end;

(* [WHY] Every HTML page passes through here, so repeated symbol tooltips are compacted in one
   place (htCompactSymTips in htmltags.ML, #8184). *)
fun write_file path content =
  let
    val content = if String.isSuffix ".html" path then htCompactSymTips content else content
    val out = TextIO.openOut path
    val _ = TextIO.output (out, content)
    val _ = TextIO.closeOut out
  in
    ()
  end;

val generated_out_dir_override : string option =
  case OS.Process.getEnv "OBELISK_GEN_DIR" of
      SOME s => if s = "" then NONE else SOME s
    | NONE => NONE;

fun resolve_generated_out_dir default_dir =
  case generated_out_dir_override of
      SOME s => s
    | NONE => default_dir;

(* The site's generated/ directory, written by every generator. *)
val generated_out_dir : string =
  resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated";

(* Render with the existing logical URLs in a private directory. Publication
   resolves those URLs against the final assistant and page role. *)
fun page_export_stage () =
  let val dir = OS.FileSys.tmpName ()
  in OS.FileSys.remove dir; OS.FileSys.mkDir dir; dir end;

fun publish_pages owner stage =
  let fun quote s = "'" ^ String.translate (fn #"'" => "'\"'\"'" | c => str c) s ^ "'"
      val command = String.concatWith " " ["python3 ../tools/publish_pages.py", owner,
                                             quote stage, quote generated_out_dir]
  in if OS.Process.isSuccess (OS.Process.system command) then ()
     else raise Fail ("Page publication failed for " ^ owner ^ "; staging directory: " ^ stage)
  end;

(* [WHY] #8086 (operator 2026-12-04): every page is written once; copies under a second name
   (output.html, output.txt, variant1.html, variant1.txt = the list of entries; data/theory_db_raw.json,
   data/theory_database.json = theory_db.json) are retired without redirect stubs. Nothing else
   prunes generated/, so the export itself removes a retired output; the testing pipeline's
   commit (git add -A generated) then records the deletion, and no generated file is changed by
   hand. Removing a file that is already gone does nothing. *)
fun remove_generated rel_path =
  OS.FileSys.remove (generated_out_dir ^ "/" ^ rel_path) handle OS.SysErr _ => ();

(* Outputs under former names, deleted by every export: copies (#8086) and the list of entries
   under its former name "manual" (renamed 2026-12-04; html_common.ML: entries_page).
   mktd1_entries_body.html was the list of entries again without its top frame (retired
   2026-12-04, #8086); nothing linked to it except the index of generated pages. *)
val retired_outputs = [
  "output.html", "output.txt", "variant1.html", "variant1.md", "variant1.txt",
  "data/theory_db_raw.json", "data/theory_database.json",
  "manual.html", "manual.md", "manual.txt", "manual_top.html", "manual_the_rest.html",
  "data/nbg_library.json", "variant2.html", "variant2.md", "variant2.txt",
  "mktd1_entries_body.html",
  "outline.html", "outline.txt",
  (* names with the system as a postfix or in lower case, replaced 2026-12-09 (system_file) *)
  "outline_mktd1.txt", "outline_mktd2.txt", "outline_mktd3.txt",
  "mktd1_entries.md", "mktd1_entries.txt",
  "nbg_library.json", "nbg_library.md", "nbg_library.txt", "mktd2_library.json",
  (* plain-text copies of Markdown mirrors, retired 2026-12-09 (#8218: one text format) *)
  "MKTD1_entries.txt", "MKTD3_library.txt", "proofs.txt", "dependent_types.txt",
  "metatheory.txt", "symbols.txt"];

(* [WHY] Operator 2026-12-05: the outlines are named after their language; since 2026-12-09 with
   the system as a prefix (system_file above). Every page, link and index entry uses these stems. *)
val outline_mktd1_stem = system_file nameMKTD1 "outline";
val outline_mktd3_stem = system_file nameMKTD3 "outline";
val outline_mktd2_stem = system_file nameMKTD2 "outline";
(* The records of the dependent-type library (MKTD3) and of its strict part (MKTD2). *)
val mktd3_library_stem = system_file nameMKTD3 "library";
val mktd2_library_stem = system_file nameMKTD2 "library";
val mktd2_entries_page = system_file nameMKTD2 "entries.html";
(* [WHY] Operator 2026-12-09: a row that stands for a family (type or symbol parameters, or a
   sort indexed by a sort) is labelled with its kind and this word: "Thm Schema", "Typ Schema". *)
val schemaWord = "Schema";
(* [WHY] Operator 2026-12-09: in the outlines a constant or other symbol is declared with the kind
   "Symb" (formerly "Con") and its type at the metalevel; its notation follows as a separate
   command "Notation"; explanations are comments, which start with "#". In the HTML outline a
   comment, "#" included, has the colour exactly halfway between the outline's green (.ol-Thm,
   #4ade80) and its gray (.ol-num, #9ca3af): .ol-comment, #73c097 = color-mix of the two. *)
val symbolWord = "Symb";
val notationWord = "Notation";
(* [WHY] Operator 2026-12-10: the typing colon is not a notation. It is the punctuation of a
   judgement (p : A) or of a binder declaration (x : A), so its outline row has its own kind. *)
val judgementWord = "Judgement";
val commentMark = "#";
fun outline_comment_text s = if s = "" then "" else commentMark ^ " " ^ s;
fun outline_comment_html s =
  if s = "" then "" else htSpanA [htAttr "class" "ol-comment"] (html_escape (outline_comment_text s));


(* Names used in the tables below; the same values as libs/unicodedefs.ML, repeated because
   this file is loaded before the kernel. *)
val s_if_dep = "if_dep";
val s_te = ("T" ^ g_latin_subscript_small_e);
val st1 = ("t" ^ g_subscript_one);
val st2 = ("t" ^ g_subscript_two);
val s_code = (g_modifier_small_c ^ g_modifier_small_o ^ g_modifier_small_d ^ g_modifier_small_e);

(* Symbol tables shared by MKTD1_html_generator.ML and dependent_html_common.ML (#8097): one entry per
   symbol: (text, link, hover title, LaTeX).  Lookups take the first match, so order matters for
   the prefix-matched operators (longer patterns first). *)
(* Protect constructor-owned tokens while legacy layout handles the surrounding
   formula. The vector is local to one print, including nested applications. *)
structure OccurrenceText =
struct
  fun capture print =
    let val items = ref []
        val count = ref 0
        fun emit item =
          let val i = !count in count := i + 1; items := item :: !items;
            String.str (Char.chr 30) ^ "q" ^ Int.toString i ^ String.str (Char.chr 31)
          end
        val body = print emit
    in (body, Vector.fromList (List.rev (!items))) end

  fun expand items render s =
    let fun scan start i =
          if i = size s then [String.extract (s,start,NONE)]
          else if Char.ord (String.sub (s,i)) <> 30 then scan start (i+1)
          else let fun finish j = if Char.ord (String.sub (s,j)) = 31 then j else finish (j+1)
                   val j = finish (i+1)
                   val index = valOf (Int.fromString (String.substring (s,i+2,j-i-2)))
               in String.substring (s,start,i-start) :: render (Vector.sub (items,index)) :: scan (j+1) (j+1) end
    in String.concat (scan 0 0) end
end;

val shared_word_symbols : (string * string * string * string) list = [
  ("valOf",          "symbols/valof-op.html", "Evaluation of a function/family", "\\mathsf{valOf}"),
  ("mu_A",           "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  ("Model",          "symbols/model-const.html", "Inner set model constant (Model)", "\\mathsf{Model}"),
  ("Class",          "symbols/class-type.html", "Class", "\\mathsf{Class}"),
  ("Set",            "symbols/set-pred.html", "Is a set unary predicate symbol", "\\mathsf{Set}"),
  (* [WHY] Postfix predicates follow their argument ("c set"); TeX math drops the
     plain space, so the leading thin space keeps "c set" from printing as "cset". *)
  ("set",            "symbols/set-pred.html", "Is a set unary predicate symbol", "\\,\\mathsf{set}"),
  ("proper",         "symbols/proper-pred.html", "Is a proper class unary predicate symbol", "\\,\\mathsf{proper}"),
  ("Tr",             "symbols/trans-pred.html", "Transitivity unary predicate symbol", "\\mathrm{Tr}"),
  ("Ord",            "symbols/ord-pred.html", "Ordinality unary predicate symbol", "\\mathrm{Ord}"),
  ("On",             "symbols/on-const.html", "Class of all ordinal sets On constant", "\\mathbf{On}"),
  ("Dom",            "symbols/dom-op.html", "Domain unary functional symbol", "\\mathrm{Dom}"),
  ("IF",             "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol", "\\mathbf{IF}"),
  ("THEN",           "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol", "\\mathbf{ELSE}"),
  ("FI",             "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol", "\\mathbf{FI}"),
  ("simple_if",      "symbols/simple-if.html", "Polymorphic non-dependent conditional functional symbol (simple_if)", "\\mathsf{simple\\_if}"),
  (s_if_dep,           "symbols/conditionals-if-dep.html", "Dependent conditional functional symbol (" ^ s_if_dep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("if_dep",         "symbols/conditionals-if-dep.html", "Dependent conditional functional symbol (" ^ s_if_dep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("singleton",      "symbols/singleton-pred.html", "Has exactly one element unary predicate symbol", "\\mathsf{singleton}"),
  ("set-valued",     "symbols/set-valued-pred.html", "Is set-valued unary predicate symbol", "\\mathsf{set\\text{-}valued}"),
  ("concentrated set values", "symbols/concentrated-pred.html", "Has concentrated set values unary multi-word predicate symbol", "\\mathsf{concentrated\\ set\\ values}"),
  ("flat proper values", "symbols/flat-pred.html", "Has flat proper values unary multi-word predicate symbol", "\\mathsf{flat\\ proper\\ values}"),
  ("family",         "symbols/family-pred.html", "Is a family unary predicate symbol", "\\mathsf{family}"),
  ("Family",         "symbols/family-pred.html", "Family predicate / sort", "\\mathsf{Family}"),
  ("class-function", "symbols/class-func-pred.html", "Is a class-function unary predicate symbol", "\\mathsf{class\\text{-}function}"),
  ("injective",      "symbols/injective-pred.html", "Is injective unary predicate symbol", "\\mathsf{injective}"),
  ("class-injection", "symbols/class-injection-pred.html", "Is a class-injection unary predicate symbol", "\\mathsf{class\\text{-}injection}"),
  ("function",       "symbols/func-pred.html", "Is a set-sized function unary predicate symbol", "\\mathsf{function}"),
  ("Func",           "symbols/func-pred.html", "Function predicate / sort", "\\mathsf{Func}"),
  ("semi-singleton", "symbols/semi-singleton-pred.html", "Has at most one element unary predicate symbol", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "symbols/sss-pred.html", "Semi-singleton subset binary predicate symbol", "\\mathsf{sss}"),
  ("Hereditary",     "symbols/hereditary-pred.html", "Is hereditary unary predicate symbol", "\\mathsf{Hereditary}"),
  ("Powerful",       "symbols/powerful-pred.html", "Is powerful unary predicate symbol", "\\mathsf{Powerful}"),
  ("Pairful",        "symbols/pairful-pred.html", "Is pairful unary predicate symbol", "\\mathsf{Pairful}"),
  ("Tight",          "symbols/tight-pred.html", "Is tight unary predicate symbol", "\\mathsf{Tight}"),
  ("mark",           "symbols/mark-op.html", "Dunaev class-list mark functional symbol (mark)", "\\mathrm{mark}"),
  ("opairK",         "symbols/ordered-pair.html", "Set-restricted Kuratowski ordered pair functional symbol opairK(a, b) = {{a,a},{a,b}} (def_kuratowski_pair, distinct from Dunaev's class pair (A, B) in def_dunaev_ordered_pair)", "\\mathrm{opair}_K"),
  ("pr",             "definitions/def_tagged_projection.html", "Projection at a tag", "\\mathrm{pr}"),
  ("pr1",            "symbols/pr1-op.html", "First projection functional symbol of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("pr2",            "symbols/pr2-op.html", "Second projection functional symbol of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Sigma",          "symbols/sigma-binder.html", "Dependent sum class Sigma(B)", "\\Sigma"),
  ("Pi",             "symbols/pi-binder.html", "Dependent product class Pi(B)", "\\Pi"),
  ("Arrow",          "symbols/arrow-op.html", "Function space Arrow(A, X) of set functions from A to X", "\\mathrm{Arrow}"),
  ("WClosed",        "symbols/w-closed-pred.html", "Tree-closure predicate WClosed(B, X)", "\\mathrm{WClosed}"),
  ("MType", "symbols/m-type-op.html", "M-type of coinductive polynomial trees", "\\mathrm{M}"),
  ("PureGraph",      "definitions/def_pure_graph.html", "Pure graph predicate PureGraph(G): every member is an ordered pair of sets", "\\mathrm{PureGraph}"),
  ("MPaths",         "definitions/def_m_paths.html", "Class MPaths of finite address codes of M-type trees", "\\mathrm{MPaths}"),
  ("MTail",          "definitions/def_m_tail.html", "Subtree MTail(t, c) of an M-type tree after the first letter c", "\\mathrm{MTail}"),
  ("MInvariant",     "definitions/def_m_invariant.html", "Observation invariant MInvariant(B, X) defining the M-type", "\\mathrm{MInvariant}"),
  ("WType",          "symbols/w-type-op.html", "W-type WType(B) of well-founded trees", "\\mathrm{W}"),
  ("NatModel",       "symbols/nat-model-pred.html", "Set-theoretic model of natural numbers unary predicate symbol (NatModel)", "\\mathsf{NatModel}"),
  ("Ind",            "symbols/ind-pred.html", "Is successor-inductive (Peano-inductive) unary predicate symbol", "\\mathrm{Ind}"),
  ("Card",           "symbols/card-pred.html", "Is a cardinal unary predicate symbol", "\\mathrm{Card}"),
  ("class-preuniverse",    "symbols/class-preuniverse-pred.html", "Class satisfying the five preuniverse closure conditions", "\\text{class-preuniverse}"),
  ("class-universe",       "symbols/class-universe-pred.html", "Class-preuniverse containing omega", "\\text{class-universe}"),
  ("universe",       "symbols/universe-pred.html", "Is a Grothendieck/Tarski universe unary predicate symbol", "\\mathsf{universe}"),
  ("LimitOrd",       "symbols/limit-ord-pred.html", "Successor-closed ordinal class", "\\mathrm{LimitOrd}"),
  ("NonemptyLimitOrd", "definitions/def_nonempty_limit_ordinal_class.html", "Nonempty successor-closed ordinal class", "\\mathrm{NonemptyLimitOrd}"),
  ("TaggedElement", "definitions/def_tagged_element.html", "Tagged element at a coordinate", "\\mathrm{TaggedElement}"),
  ("ClassList", "definitions/def_class_lists.html", "Finite marker list of classes", "\\mathrm{ClassList}"),
  ("IdentityClassFunction", "definitions/def_identity_class_function.html", "Identity class function on all sets", "\\mathrm{IdentityClassFunction}"),
  ("ClassSum", "definitions/def_class_sum.html", "The disjoint sum of two classes", "\\mathrm{ClassSum}"),
  ("ClassProduct", "definitions/def_class_product.html", "The product of two classes: the pairs (a, b) with a in A and b in B", "\\mathrm{ClassProduct}"),
  ("OrdIterationStep", "definitions/def_ordinal_iteration_step.html", "One step of an iteration along the ordinals", "\\mathrm{OrdIterationStep}"),
  ("OrdIterationSolution", "definitions/def_ordinal_iteration_solution.html", "F solves the iteration of S from a on all ordinals", "\\mathrm{OrdIterationSolution}"),
  ("OrdIteration", "definitions/def_ordinal_iteration.html", "The iteration of S from a along the ordinals", "\\mathrm{OrdIteration}"),
  ("OrdSuccessorMap", "definitions/def_ordinal_successor_map.html", "The successor map on the ordinals", "\\mathrm{OrdSuccessorMap}"),
  ("OrdSum", "definitions/def_ordinal_sum.html", "The sum of two ordinals", "\\mathrm{OrdSum}"),
  ("OrdProductMap", "definitions/def_ordinal_product_map.html", "The map that adds a to an ordinal", "\\mathrm{OrdProductMap}"),
  ("OrdProd", "definitions/def_ordinal_product.html", "The product of two ordinals", "\\mathrm{OrdProd}"),
  ("OrdPowerMap", "definitions/def_ordinal_power_map.html", "The map that multiplies an ordinal by a", "\\mathrm{OrdPowerMap}"),
  ("OrdPow", "definitions/def_ordinal_power.html", "The power of two ordinals", "\\mathrm{OrdPow}"),
  ("SuccCard", "definitions/def_successor_cardinal.html", "The successor cardinal of a class: the ordinals that inject into it", "\\mathrm{SuccCard}"),
  ("LimitCard", "definitions/def_limit_cardinal.html", "A limit cardinal: a nonempty cardinal that is not a successor cardinal", "\\mathrm{LimitCard}"),
  ("Functions", "definitions/def_functions_class.html", "The class of functions from a class X to a class A", "\\mathrm{Functions}"),
  ("IndexedUnionClosed", "symbols/indexed-union-closed-pred.html", "Indexed-union closure unary predicate symbol", "\\mathrm{IndexedUnionClosed}"),
  ("VStageLaws",     "symbols/v-stage-laws-pred.html", "Von Neumann cumulative hierarchy recursion laws predicate symbol", "\\mathrm{VStageLaws}"),
  ("VStageGraph",    "symbols/v-stage-graph-const.html", "Canonical von Neumann cumulative hierarchy graph constant", "\\mathrm{VStageGraph}"),
  ("SetRankLaws",    "symbols/set-rank-laws-pred.html", "Mirimanoff-von Neumann set rank recursion laws binary predicate symbol", "\\mathrm{SetRankLaws}"),
  ("SetRankGraph",   "symbols/set-rank-graph-const.html", "Canonical Mirimanoff-von Neumann set rank graph constant", "\\mathrm{SetRankGraph}"),
  ("Restrict",       "symbols/restrict-op.html", "Domain restriction binary functional symbol Restrict(F, A)", "\\mathrm{Restrict}"),
  ("set0", "definitions/def_set0.html", "The numeral set0", "\\mathrm{set}_0"),
  ("set1", "definitions/def_set1.html", "The numeral set1", "\\mathrm{set}_1"),
  ("set2", "definitions/def_set2.html", "The numeral set2", "\\mathrm{set}_2"),
  ("Succ", "definitions/def_successor.html", "Successor Succ(a) = a u {a}", "\\mathrm{Succ}"),
  ("TotalOn", "definitions/def_total_on.html", "TotalOn(f, A): f has a pair (x, y) for every x in A", "\\mathrm{TotalOn}"),
  ("SingleValued", "definitions/def_single_valued.html", "SingleValued(f): f has at most one pair (x, y) for each x", "\\mathrm{SingleValued}"),
  ("MapsInto", "definitions/def_maps_into.html", "MapsInto(F, A, U): F(x) is in U for every x in A", "\\mathrm{MapsInto}"),
  ("FamEqOver", "definitions/def_family_equality_over.html", "FamEqOver(F, G, A): F and G agree on A", "\\mathrm{FamEqOver}"),
  ("FamEq", "definitions/def_family_equality.html", "FamEq(F, G): F and G agree on Dom(G)", "\\mathrm{FamEq}"),
  ("FamInOver", "definitions/def_family_membership_over.html", "FamInOver(F, G, A): F(x) belongs to G(x) for every x in A", "\\mathrm{FamInOver}"),
  ("FamIn", "definitions/def_family_membership.html", "FamIn(F, G): F(x) belongs to G(x) for every x in Dom(G)", "\\mathrm{FamIn}"),
  ("GraphAgree", "definitions/def_graph_agreement.html", "GraphAgree(g, h): value agreement at pr1(z) implies membership agreement at z", "\\mathrm{GraphAgree}"),
  ("RecursionLaw", "definitions/def_recursion_law.html", "Recursion law RecursionLaw(F, G, A): F(B) = G(Restrict(F, B)) for every B in A", "\\mathrm{RecursionLaw}"),
  ("ApproxOn", "definitions/def_approximation_on.html", "ApproxOn(G, f, A): f is a G-approximation with domain A", "\\mathrm{ApproxOn}"),
  ("RecSolution", "definitions/def_recursion_solution.html", "RecSolution(G, F): F is a global G-recursion class-function on On", "\\mathrm{RecSolution}"),
  ("MCoalgHom", "definitions/def_m_coalgebra_hom.html", "MCoalgHom(B, X, a, s, h): h is a coalgebra homomorphism from (X, a, s) into MType(B)", "\\mathrm{MCoalgHom}"),
  ("TransfiniteApprox", "symbols/transfinite-approx-pred.html", "Transfinite recursion approximation binary predicate symbol TransfiniteApprox(G, g)", "\\mathrm{TransfiniteApprox}"),
  ("TransfiniteRec", "symbols/transfinite-rec-op.html", "Canonical transfinite recursion class-function graph operator TransfiniteRec(G)", "\\mathrm{TransfiniteRec}"),
  ("VonNeumannStepG", "symbols/von-neumann-step-g-op.html", "Von Neumann cumulative hierarchy transfinite step generator VonNeumannStepG(f)", "\\mathrm{VonNeumannStepG}"),
  ("SubstVar",       "symbols/subst-var-op.html", "Reduced variable-substitution operator on classes SubstVar(t, x, v) = IF v = x THEN t ELSE v FI", "\\mathrm{SubstVar}"),
  ("PiModel",        "symbols/pi-binder.html", "Set-theoretic dependent product section model PiModel(B)", "\\mathrm{PiModel}"),
  ("H",              "symbols/variables.html", "Class variable H (class-function / relation)", "H"),
  ("h",              "symbols/variables.html", "Class variable h (function / approximation)", "h"),
  ("I",              "symbols/variables.html", "Class variable I (index set)", "I"),
  ("R",              "symbols/variables.html", "Class variable R (rank operator graph or relation)", "R"),
  ("eval",           "symbols/eval.html", "Metatheoretic formula valuation / truth evaluation (eval)", "\\mathsf{eval}"),
  ("let",            "symbols/let-binder.html", "Explicit let-binder let x = t in e", "\\mathsf{let}"),
  ("in",             "symbols/let-binder.html", "Scope keyword of the explicit let-binder", "\\mathsf{in}"),
  ("Type",           "symbols/type-sort.html", (nameMKTD1 ^ " type sort and " ^ nameMKTD3 ^ " universe levels"), "\\mathsf{Type}"),
  ("Ctx",            "symbols/ctx-sort.html", "Typing & Hypothesis Context sort (Ctx)", "\\mathsf{Ctx}"),
  ("Fm",             "symbols/fm-sort.html", "Object Formula syntactic sort (Fm = Bool.Expression)", "\\mathsf{Fm}"),
  ("Variable",       "symbols/variable-sort.html", "Syntactic variable identifier sort (Variable)", "\\mathsf{Variable}"),
  ("Expression",     "symbols/expression-sort.html", "Parameterized syntactic AST expression sort constructor (A.Expression)", "\\mathsf{Expression}"),
  ("Stmt",           "symbols/stmt-sort.html", "Metatheoretic Sequent / Statement sort (Stmt)", "\\mathsf{Stmt}"),
  ("Theory",         "symbols/theory-sort.html", ("Object & Metatheory sort (Theory; " ^ nameMKTD1 ^ "-theory in " ^ nameMKTD1 ^ "-system, " ^ nameMKTD3 ^ "-theory in " ^ nameMKTD3 ^ "-system)"), "\\mathsf{Theory}"),
  ("Prf",            "symbols/prf-sort.html", "Formal Proof Certificate sort (Prf)", "\\mathsf{Prf}"),
  ("Term",           "symbols/lcewip-sort.html", "Polymorphic Term sort (Term / Term.Expression", "\\mathsf{Term}"),
  ("LOE",            "symbols/lcewip-sort.html", "Large Object Expression sort (LOE", "\\mathsf{LOE}"),
  ("LCEWIP",         "symbols/lcewip-sort.html", "Polymorphic Term Expression sort (Term.Expression, formerly LCEWIP)", "\\mathsf{Term.Expression}"),
  ("Enc",            "symbols/enc.html", "Syntax & Context Variable Encoding functional symbol", "\\mathsf{Enc}"),
  ("Dec",            "symbols/dec.html", "Syntax & Context Variable Decoding / Reification functional symbol (Dec)", "\\mathsf{Dec}"),
  ("Emb",            "symbols/emb.html", "Structure-Preserving Syntactic & Semantic Embedding functional symbol (Emb)", "\\mathsf{Emb}"),
  ("Fm.FV",          "symbols/fv-op.html", "Formula Free Variables functional symbol (Fm.FV : Fm -> Class.Expression", "\\mathrm{Fm.FV}"),
  ("Ctx.FV",         "symbols/fv-op.html", "Context Free Variables functional symbol (Ctx.FV : Ctx.Expression -> Class.Expression", "\\mathrm{Ctx.FV}"),
  ("ClassTerm.FV",   "symbols/fv-op.html", "Class-Term Free Variables functional symbol (ClassTerm.FV : Class.Expression -> Class.Expression", "\\mathrm{ClassTerm.FV}"),
  ("FV",             "symbols/fv-op.html", "Free Variables functional symbol (Fm.FV, Ctx.FV, ClassTerm.FV)", "\\mathrm{FV}"),
  ("Fm.IFV",         "symbols/ifv-pred.html", "Formula Is-Free-Variable binary predicate symbol (Fm.IFV : Variable.Expression * Fm -> Fm", "\\mathrm{Fm.IFV}"),
  ("Ctx.IFV",        "symbols/ifv-pred.html", "Context Is-Free-Variable binary predicate symbol (Ctx.IFV : Variable.Expression * Ctx.Expression -> Fm", "\\mathrm{Ctx.IFV}"),
  ("ClassTerm.IFV",  "symbols/ifv-pred.html", "Class-Term Is-Free-Variable binary predicate symbol (ClassTerm.IFV : Variable.Expression * Class.Expression -> Fm", "\\mathrm{ClassTerm.IFV}"),
  ("IFV",            "symbols/ifv-pred.html", "Is Free Variable binary predicate symbol (Fm.IFV, Ctx.IFV, ClassTerm.IFV)", "\\mathrm{IFV}"),
  ("Fm.FFI",         "symbols/ffi-pred.html", "Formula Free-For-Instantiation ternary predicate symbol (Fm.FFI : X.Expression * Variable.Expression * Fm -> Fm", "\\mathrm{Fm.FFI}"),
  ("ClassTerm.FFI",  "symbols/ffi-pred.html", "Class-Term Free-For-Instantiation ternary predicate symbol (ClassTerm.FFI : X.Expression * Variable.Expression * Class.Expression -> Fm", "\\mathrm{ClassTerm.FFI}"),
  ("FFI",            "symbols/ffi-pred.html", "Free For Instantiation capture-avoidance predicate symbol (Fm.FFI, ClassTerm.FFI)", "\\mathrm{FFI}"),
  ("ClassTerm",      "symbols/expression-sort.html", "Syntactic Class Term sort (Class.Expression / ClassTerm)", "\\mathsf{ClassTerm}"),
  ("NFV",            "symbols/nfv-pred.html", "Not Free Variable eigenvariable predicate symbol (NFV)", "\\mathrm{NFV}"),
  ("Fresh",          "symbols/fresh-pred.html", "Variable freshness predicate symbol (Fresh)", "\\mathrm{Fresh}"),
  ("Name",           "symbols/name-sort.html", "Syntactic variable-name sort (Name)", "\\mathsf{Name}"),
  ("Bool",           "symbols/bool-sort.html", "Semantic Boolean truth-value type (Bool)", "\\mathsf{Bool}"),
  ("true",           "symbols/bool-true.html", "Boolean truth value (true : Bool, distinct from formula Verum T / top and Unit type)", "\\mathsf{true}"),
  ("false",          "symbols/bool-false.html", "Boolean falsity value (false : Bool, distinct from formula Falsum F / bottom and Void type)", "\\mathsf{false}"),
  ("Unit",           "symbols/unit-type.html", ("Unit / Singleton Top type in " ^ nameMKTD3 ^ "-system (Unit : Type"), "\\mathsf{Unit}"),
  ("Void",           "symbols/void-type.html", ("Void / Empty Bottom type in " ^ nameMKTD3 ^ "-system (Void : Type"), "\\mathsf{Void}"),
  ("Prop",           "symbols/prop-sort.html", "Curry-Howard Universe of Propositions (Prop)", "\\mathsf{Prop}"),
  ("A",              "symbols/variables.html", "Class variable or type variable A", "A"),
  ("B",              "symbols/variables.html", "Class variable or family variable B", "B"),
  ("C",              "symbols/variables.html", "Class variable C", "C"),
  ("D",              "symbols/variables.html", "Class variable D", "D"),
  ("F",              "symbols/variables.html", "Class variable F (relation / family / class-function)", "F"),
  ("G",              "symbols/variables.html", "Context expression variable G (G : Ctx.Expression)", "G"),
  ("K",              "symbols/variables.html", "Class variable K", "K"),
  ("L",              "symbols/variables.html", "Class variable L (Dunaev class-list)", "L"),
  ("Q",              "symbols/variables.html", "Class variable Q (successor-inductive class)", "Q"),
  (s_te,              "symbols/variables.html", "Type-family variable " ^ s_te, "T_e"),
  ("T_e",            "symbols/variables.html", "Type-family variable T_e", "T_e"),
  ("U",              "symbols/variables.html", "Class variable U (Grothendieck/Tarski universe)", "U"),
  ("W",              "symbols/variables.html", "Class variable W", "W"),
  ("X",              "symbols/variables.html", "Class variable or type variable X", "X"),
  ("Y",              "symbols/variables.html", "Class variable Y", "Y"),
  ("Z",              "symbols/variables.html", "Class variable Z", "Z"),
  ("a",              "symbols/variables.html", "Class variable a", "a"),
  ("b",              "symbols/variables.html", "Class variable or boolean variable b", "b"),
  ("c",              "symbols/variables.html", "Class variable c", "c"),
  ("f",              "symbols/variables.html", "Class variable f (function / family)", "f"),
  ("g",              "symbols/variables.html", "Class variable g (function)", "g"),
  ("k",              "symbols/variables.html", "Class expression variable k (k : Class.Expression)", "k"),
  ("m",              "symbols/variables.html", "Class variable m (natural number)", "m"),
  ("n",              "symbols/variables.html", "Class variable n (natural number / tag index)", "n"),
  ("p",              "symbols/variables.html", "Proposition or pair variable p", "p"),
  ("q",              "symbols/variables.html", "Class variable q", "q"),
  ("s",              "symbols/variables.html", "Class variable s", "s"),
  ("t",              "symbols/variables.html", "Term expression variable t (t : X.Expression)", "t"),
  (st1,              "symbols/variables.html", "Branch term variable " ^ st1, "t_1"),
  (st2,              "symbols/variables.html", "Branch term variable " ^ st2, "t_2"),
  ("t1",             "symbols/variables.html", "Branch term variable t1", "t_1"),
  ("t2",             "symbols/variables.html", "Branch term variable t2", "t_2"),
  ("u",              "symbols/variables.html", "Class variable u", "u"),
  ("v",              "symbols/variables.html", "Variable-name variable v (v : Variable) or class variable v", "v"),
  ("w",              "symbols/variables.html", "Class variable w", "w"),
  ("x",              "symbols/variables.html", "Class variable x (or variable-name variable x : Name)", "x"),
  ("y",              "symbols/variables.html", "Class variable y", "y"),
  ("z",              "symbols/variables.html", "Class variable z", "z")
];

val shared_utf8_operators : (string * string * string * string) list = [
  (s_code,               "symbols/enc.html", "Goedel-Dunaev syntactic class code superscript", "{}^{\\mathsf{code}}"),
  ((g_greek_small_mu ^ "_Variable"), "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Variable sort (mu_Variable)", "\\mu_{\\mathsf{Variable}}"),
  ((g_greek_small_mu ^ "_Nat"),      "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Nat sort (mu_Nat)", "\\mu_{\\mathsf{Nat}}"),
  ((g_greek_small_mu ^ "_A"),        "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  (g_proportion,      "symbols/typing-colon.html", "Meta-level AST constructor typing double-colon :: (Isabelle/Pure style, distinct from object-level typing : and class membership in)", "{::}"),
  (g_long_rightwards_double_arrow_from_bar,      "symbols/func-arrow.html", ("Meta-level functional AST constructor / higher-order binder arrow ==> (Isabelle/HOL4 style: genuine functional type in the metatheory, distinct from formula implication -->, " ^ nameMKTD3 ^ " type arrow ->, and set-function graph notation)"), "{\\color{#c084fc}{\\Longrightarrow}}"),
  (g_rightwards_arrow_from_bar,      "symbols/expression-sort.html", "AST constructor display / surface notation projection |-> (dStr)", "\\mapsto"),
  (g_ring_operator,      "symbols/func-arrow.html", "Meta-level constructor composition (o)", "\\circ"),
  ((g_there_exists ^ "!"),     "symbols/exists-uniq-binder.html", "Exists and unique quantifier binder", "\\exists!"),
  (g_math_script_cap_t,  "symbols/theory-tau.html", "Recursively Enumerable Base Class Theory T", "\\mathcal{T}"),
  (g_script_cap_f,  "symbols/theory-fau.html", "Non-r.e. Theory F of the Intended Model", "\\mathcal{F}"),
  (g_math_script_cap_w,  "symbols/variables.html", "Theory variable W (W : Theory)", "\\mathcal{W}"),
  (g_math_script_cap_v,  "symbols/universal-class-const.html", "Universal class of all sets V", "\\mathcal{V}"),
  (g_math_script_cap_p,  "symbols/power-op.html", "Powerclass / Exponent unary functional symbol", "\\mathcal{P}"),
  (g_math_bold_small_alpha,  "symbols/formula-metavariables.html", ("Formula variable alpha (" ^ g_math_bold_small_alpha ^ " : Fm)"), "\\boldsymbol{\\alpha}"),
  (g_math_bold_small_beta,  "symbols/formula-metavariables.html", ("Formula variable beta (" ^ g_math_bold_small_beta ^ " : Fm)"), "\\boldsymbol{\\beta}"),
  (g_math_bold_small_gamma,  "symbols/formula-metavariables.html", ("Formula variable gamma (" ^ g_math_bold_small_gamma ^ " : Fm)"), "\\boldsymbol{\\gamma}"),
  (g_math_bold_small_phi,  "symbols/formula-metavariables.html", ("Formula variable phi (" ^ g_math_bold_small_phi ^ " : Fm)"), "\\boldsymbol{\\varphi}"),
  (g_math_bold_small_psi,  "symbols/formula-metavariables.html", ("Formula variable psi (" ^ g_math_bold_small_psi ^ " : Fm)"), "\\boldsymbol{\\psi}"),
  (g_math_bold_small_chi,  "symbols/formula-metavariables.html", ("Formula variable chi (" ^ g_math_bold_small_chi ^ " : Fm)"), "\\boldsymbol{\\chi}"),
  (g_math_left_white_square_bracket,      "symbols/antiquotation.html", "Left antiquotation bracket", "[\\![ "),
  (g_math_right_white_square_bracket,      "symbols/antiquotation.html", "Right antiquotation bracket", " ]\\!]"),
  (g_left_white_curly_bracket,      "symbols/metalevel-brackets.html", "Left variable-name bracket {| x |}", "\\{\\!\\lvert "),
  (g_right_white_curly_bracket,      "symbols/metalevel-brackets.html", "Right variable-name bracket {| x |}", "\\rvert\\!\\}"),
  (g_z_notation_left_image_bracket,      "symbols/explicit-substitution.html", "Left bracket of the explicit substitution e(|t/x|) (ESubst)", "\\llparenthesis "),
  (g_z_notation_right_image_bracket,      "symbols/explicit-substitution.html", "Right bracket of the explicit substitution e(|t/x|) (ESubst)", "\\rrparenthesis "),
  (g_single_left_pointing_angle_quotation_mark,      "symbols/quotation.html", "Left object-language syntactic quotation bracket &lt;phi&gt;", "\\langle "),
  (g_single_right_pointing_angle_quotation_mark,      "symbols/quotation.html", "Right object-language syntactic quotation bracket &lt;phi&gt;", "\\rangle "),
  (g_math_left_angle_bracket,      "symbols/quotation.html", "Left quotation angle bracket (LaTeX form of the quotation)", "\\langle "),
  (g_math_right_angle_bracket,      "symbols/quotation.html", "Right quotation angle bracket (LaTeX form of the quotation)", "\\rangle "),
  (g_rightwards_arrow_with_hook,      "symbols/emb.html", "Syntactic / semantic theory embedding arrow (Emb)", "\\hookrightarrow"),
  (g_math_double_struck_digit_one,  "symbols/unit-type.html", ("Unit / Top type in " ^ nameMKTD3 ^ "-system (ASCII: Unit, LaTeX: 1 / top)"), "\\mathbf{1}"),
  (g_math_double_struck_digit_zero,  "symbols/void-type.html", ("Void / Empty / Bottom type in " ^ nameMKTD3 ^ "-system (ASCII: Void, LaTeX: 0 / bottom)"), "\\mathbf{0}"),
  ((g_leftwards_arrow ^ g_rightwards_arrow), "symbols/iff-conn.html", ("Logical bi-implication / equivalence connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;--&gt; / longleftrightarrow: leftarrow+rightarrow)"), "\\longleftrightarrow"),
  (g_long_left_right_arrow,      "symbols/iff-conn.html", ("Logical bi-implication / equivalence connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;--&gt; / longleftrightarrow)"), "\\longleftrightarrow"),
  (g_left_right_double_arrow,      "symbols/iff-conn.html", ("Logical bi-implication / equivalence connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;--&gt; / longleftrightarrow / Leftrightarrow)"), "\\Leftrightarrow"),
  ((g_em_dash ^ g_rightwards_arrow), "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1 ^ "-system: --&gt; / longrightarrow)"), "\\longrightarrow"),
  (("-" ^ g_rightwards_arrow),     "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1 ^ "-system: --&gt; / longrightarrow)"), "\\longrightarrow"),
  (g_long_rightwards_arrow,      "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1 ^ "-system: --&gt; / longrightarrow)"), "\\longrightarrow"),
  (g_rightwards_double_arrow,      "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1 ^ "-system: --&gt; / longrightarrow / Rightarrow)"), "\\Rightarrow"),
  (g_leftwards_double_arrow,      "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;-- / Leftarrow)"), "\\Leftarrow"),
  (g_long_leftwards_double_arrow,      "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;-- / Longleftarrow)"), "\\Longleftarrow"),
  ((g_em_dash ^ g_leftwards_arrow_from_bar), "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;-- / longleftarrow)"), "\\longleftarrow"),
  ((g_leftwards_arrow_from_bar ^ "-"),     "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1 ^ "-system: &lt;-- / leftarrow-)"), "\\leftarrow"),
  (g_left_right_arrow,      "symbols/type-iff.html", ("Type-level equivalence / bi-arrow (" ^ nameMKTD3 ^ "-system: &lt;-&gt; / leftrightarrow)"), "\\leftrightarrow"),
  (g_rightwards_arrow,      "symbols/func-arrow.html", ("Function space / type arrow (" ^ nameMKTD3 ^ "-system: -&gt; / rightarrow)"), "\\rightarrow"),
  (g_leftwards_arrow_from_bar,      "symbols/func-arrow.html", ("Leftward arrow (" ^ nameMKTD3 ^ "-system: &lt;- / leftarrow)"), "\\leftarrow"),
  (g_multiplication_sign,          "symbols/prod-type.html", ("Binary Cartesian product type in " ^ nameMKTD3 ^ "-system (ASCII: *, LaTeX: times)"), "\\times"),
  (g_logical_and,      "symbols/and-conn.html", "Logical conjunction connective", "\\land"),
  (g_logical_or,      "symbols/or-conn.html", "Logical disjunction connective", "\\lor"),
  (g_up_tack,      "symbols/bot-const.html", "Falsum / logical falsity constant", "\\bot"),
  (g_down_tack,      "symbols/top-const.html", "Verum / logical truth constant", "\\top"),
  (g_for_all,      "symbols/forall-binder.html", "Universal quantifier binder", "\\forall"),
  (g_there_exists,      "symbols/exists-binder.html", "Existential quantifier binder", "\\exists"),
  (g_element_of,      "symbols/in-pred.html", "Class membership binary predicate symbol", "\\in"),
  (g_not_an_element_of,      "symbols/notin-pred.html", "Negated class membership binary predicate symbol", "\\notin"),
  (g_subset_of_or_equal_to,      "symbols/sub-pred.html", "Subclass inclusion binary predicate symbol", "\\subseteq"),
  (g_empty_set,      "symbols/emptyset-const.html", "Empty set / empty class constant", "\\emptyset"),
  (g_n_ary_union,      "symbols/bigunion-op.html", "Unary union functional symbol", "\\bigcup"),
  (g_n_ary_intersection,      "symbols/biginter-op.html", "Unary intersection functional symbol", "\\bigcap"),
  (g_union,      "symbols/binunion-op.html", "Binary union functional symbol", "\\cup"),
  (g_intersection,      "symbols/bininter-op.html", "Binary intersection functional symbol", "\\cap"),
  (g_right_tack,      "symbols/turnstile-derivability.html", "Formal derivability turnstile predicate symbol", "\\vdash"),
  ((g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal), "symbols/turnstile-derivability.html", "Gentzen horizontal inference bar separating rule premises (above) from conclusion (below)", "\\dfrac"),
  (* [WHY] must be the glyph of s_less_eq in libs/notation.ML (not loaded yet here), otherwise the
     LaTeX export passes the raw character through and pdflatex fails (#8123). *)
  (g_precedes_or_equal_to,      "symbols/card-leq-pred.html", "Less than or equal in cardinality predicate symbol", "\\preccurlyeq"),
  (g_precedes,      "symbols/card-lt-pred.html", "Strictly less in cardinality predicate symbol", "\\prec"),
  (g_identical_to,      "symbols/definitional-eq.html", "Definitional / syntactic identity symbol", "\\equiv"),
  (g_greek_cap_sigma,          "symbols/sigma-binder.html", "Dependent sum binder / type constructor (Sigma)", "\\Sigma"),
  (g_greek_cap_pi,          "symbols/pi-binder.html", "Dependent product binder / type constructor (Pi)", "\\Pi"),
  (g_greek_small_lamda,          "symbols/lambda-binder.html", "Lambda abstraction binder", "\\lambda"),
  (g_greek_small_iota,          "symbols/iota-binder.html", "Definite description binder", "\\iota"),
  (g_greek_small_epsilon,          "symbols/eps-binder.html", "Hilbert epsilon choice binder over sets", "\\varepsilon"),
  (g_greek_lunate_epsilon_symbol,  "symbols/eps-class-binder.html", "Hilbert epsilon choice binder over classes", "\\epsilon"),
  (g_greek_small_kappa,          "symbols/class-comprehension.html", "Class comprehension binder { x | phi }", "\\kappa"),
  (g_greek_small_omega,          "symbols/omega-const.html", "Smallest successor-inductive ordinal and subseteq-minimal successor-inductive class", "\\omega"),
  (g_not_sign,          "symbols/neg-conn.html", "Logical negation connective", "\\neg"),
  ("[]",                "symbols/empty-list-const.html", "Empty hypothesis context []", "[\\,]"),
  ("{",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi }", "\\{"),
  ("}",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi }", "\\}"),
  ("|",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi }", "\\mid"),
  (":",                 "symbols/typing-colon.html", "Typing colon", ":"),
  ("@",                 "symbols/stored-type-brackets.html", "Printer annotation: [x @ S] shows the sort S of the written symbol x (not the typing colon)", "@"),
  ("!",                 "symbols/uniq-binder.html", "At-most-one / uniqueness quantifier binder", "!"),
  ("/",                 "symbols/implicit-substitution.html", "Substitution [t/x]", "/"),
  ("0",                 "symbols/numeral-0.html", "von Neumann natural number 0 = empty set", "0"),
  ("1",                 "symbols/numeral-1.html", "von Neumann natural number 1 = {0}", "1"),
  ("2",                 "symbols/numeral-2.html", "von Neumann natural number 2 = {0,1}", "2"),
  ("3",                 "symbols/numeral-3.html", "von Neumann natural number 3 = {0,1,2}", "3"),
  (g_not_equal_to,      "symbols/neq-pred.html", "Extensional inequality binary predicate symbol", "\\neq"),
  ("=",                 "symbols/eq-pred.html", "Extensional equality binary predicate symbol", "=")
];

fun match_prefix_list s i [] = NONE
  | match_prefix_list s i ((pat, href, title, ltx) :: rest) =
      let
        val plen = String.size pat
        val slen = String.size s
      in
        if i + plen <= slen andalso String.substring(s, i, plen) = pat then
          SOME (plen, pat, href, title, ltx)
        else
          match_prefix_list s i rest
      end;

(* Contextual mixfix scanner for { ... | ... } (CpKappa), {a, b} (CpSymbol UPair), {a} (CpSymbol Singleton) *)
datatype brace_kind = BraceComprehension | BraceUPair | BraceSingleton;

fun scan_brace_kind s j len depth has_bar has_comma =
  if j >= len then
    if has_bar then BraceComprehension
    else if has_comma then BraceUPair
    else BraceSingleton
  else
    let val c = String.sub(s, j)
    in
      if c = #"<" then
        let
          fun skip_tag k =
            if k >= len then len
            else if String.sub(s, k) = #">" then k + 1
            else skip_tag (k + 1)
        in
          scan_brace_kind s (skip_tag (j + 1)) len depth has_bar has_comma
        end
      else if c = c_esc then
        let
          fun skip_ansi k =
            if k >= len then len
            else if String.sub(s, k) = #"m" then k + 1
            else skip_ansi (k + 1)
        in
          scan_brace_kind s (skip_ansi (j + 1)) len depth has_bar has_comma
        end
      else if c = #"{" then
        scan_brace_kind s (j + 1) len (depth + 1) has_bar has_comma
      else if c = #"}" then
        if depth = 0 then
          if has_bar then BraceComprehension
          else if has_comma then BraceUPair
          else BraceSingleton
        else
          scan_brace_kind s (j + 1) len (depth - 1) has_bar has_comma
      else if c = #"|" andalso depth = 0 then
        scan_brace_kind s (j + 1) len depth true has_comma
      else if c = #"," andalso depth = 0 then
        scan_brace_kind s (j + 1) len depth has_bar true
      else
        scan_brace_kind s (j + 1) len depth has_bar has_comma
    end;

fun brace_kind_meta BraceComprehension =
      ("symbols/class-comprehension.html",
       ("Class comprehension { x | " ^ g_greek_kai_symbol ^ " } (AST constructor: CpKappa, binder)"),
       "\\{", " \\mid ", "\\}")
  | brace_kind_meta BraceUPair =
      ("symbols/upair-op.html",
       "Unordered pair {a, b} (AST constructor: CpSymbol UPair, functional symbol)",
       "\\{", " \\mid ", "\\}")
  | brace_kind_meta BraceSingleton =
      ("symbols/singleton-op.html",
       "Singleton set {a} (AST constructor: CpSymbol Singleton, functional symbol)",
       "\\{", " \\mid ", "\\}");

(* Deterministic Git Commit Hash & Commit Timestamp Helpers (#8082, #8086) *)
fun git_head_info () =
  let
    val tmp = OS.FileSys.tmpName ()
    val quoted = "'" ^ String.translate (fn #"'" => "'\"'\"'" | c => str c) tmp ^ "'"
    fun read_info () =
      if OS.Process.isSuccess (OS.Process.system ("git log -1 --format='%H %ct' HEAD > " ^ quoted)) then
        let
          val ins = TextIO.openIn tmp
          val row = TextIO.inputLine ins
          val _ = TextIO.closeIn ins
        in
          case String.tokens Char.isSpace (Option.getOpt (row, "")) of
              [hash, epoch] =>
                (case LargeInt.fromString epoch of
                    SOME sec => (hash, Date.fromTimeUniv (Time.fromSeconds sec))
                  | NONE => raise Fail "Invalid Git commit timestamp")
            | _ => raise Fail "Invalid Git commit metadata"
        end
      else raise Fail "Cannot identify the prover revision for the generated build"
    val result = read_info () handle e => (OS.FileSys.remove tmp; raise e)
    val _ = OS.FileSys.remove tmp
  in result end;

fun get_git_build_hash () = String.substring (#1 (git_head_info ()), 0, 7);
fun get_git_commit_time_utc () = #2 (git_head_info ());

fun format_git_build_info (hash, d_utc) : string * string * string * string =
  let
    val short_hash = String.substring (hash, 0, 7)
    val iso_str = Date.fmt "%Y-%m-%dT%H:%M:%SZ" d_utc
    val disp_str = Date.fmt "%Y-%m-%d %H:%M:%S UTC" d_utc
    val ymd_str = Date.fmt "%Y-%m-%d" d_utc
  in
    (short_hash, iso_str, disp_str, ymd_str)
  end;

fun get_git_build_info () = format_git_build_info (git_head_info ());

(* The template is independent of the build. The linked record holds the
   revision and timestamp for both assistants, including when opened offline. *)
fun build_stamp_html (rel_root : string) : string =
  htAA [htAttr "href" (rel_root ^ "BUILD.json"), htFlag "data-build-json"] "Build details";

(* [WHY] operator 2026-12-03: pages are very long, so nothing goes at the end of a page.  The
   provenance line (generator, sources, build, changelog, notation registry, glossary) is shown
   at the top of every generated page; this is the one place that spells it.  Its look is the
   CSS class "page-provenance" of each generator's stylesheet.
   [generator] is the generator path, [sources_html] the already formatted source list.
   [changelog]: only MKTD1 has a changelog page (changelog.html, written by its generator); the
   pages of MKTD2 and MKTD3 linked it although it is not about them (2026-12-10). *)
fun page_provenance_html {generator : string, sources_html : string, rel_root : string,
                          changelog : bool} : string =
  htDivA [htAttr "class" "page-provenance"]
    ("Generated by " ^ htCode generator ^ " from " ^ sources_html ^ ". " ^ htBr ^
     build_stamp_html rel_root ^
     (if changelog then " &bull; " ^ htAA [htAttr "href" (rel_root ^ "changelog.html")] (nameMKTD1 ^ " changelog") else "") ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "symbols.html")] "Notation Registry" ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "glossary.html")] "Glossary");

structure HtmlCommon =
struct
  datatype brace_kind = datatype brace_kind
  val str_replace = str_replace
  val strip_ansi = strip_ansi
  val strip_html_tags = strip_html_tags
  val trim_spaces = trim_spaces
  val clean_plain_text = clean_plain_text
  val html_escape = html_escape
  val json_escape = json_escape
  val write_file = write_file
  val generated_out_dir_override = generated_out_dir_override
  val resolve_generated_out_dir = resolve_generated_out_dir
  val match_prefix_list = match_prefix_list
  val scan_brace_kind = scan_brace_kind
  val brace_kind_meta = brace_kind_meta
  val get_git_build_hash = get_git_build_hash
  val build_stamp_html = build_stamp_html
  val page_provenance_html = page_provenance_html
  val get_git_commit_time_utc = get_git_commit_time_utc
  val get_git_build_info = get_git_build_info
end;

(* ---------------- Outline sections (operator 2026-12-08) ----------------
   [WHY] The outlines were one flat list of 300+ statements. They are now a tree of collapsible
   sections defined in program/outlines/<theory>_sections.txt (format: program/outlines/README.md).
   Every section is expanded by default; only lemma groups are collapsed (the lemmas proved for
   one theorem, congruence rules, other lemmas: they are not needed on their own), and a spec
   heading marked [closed] (operator 2026-12-08). The outline starts with the type declarations
   ("Types") and the constants ("Constants") that no section places. Inside a
   section its own rows come first, constants, axioms, definitions, theorems (stable, so the spec
   order holds within one kind), then its subsections. A section marked {Name} is a
   namespace: it may hold its own constants and axioms, and gives its rows the derived names
   Name__row (anchor ids and tooltips only; the real names do not change, operator 2026-12-08).
   Entries keep their numbers; the tree only groups them. Both generators build their rows and
   call outline_tree. *)
val outline_typing_colon =
  htAA [htAttr "href" "symbols/typing-colon.html", htAttr "class" "sym-link"] ":";

type outline_row = {name : string, kind : string, html : string, text : string}

datatype outline_node =
    OlSection of {title : string, expanded : bool, namespace : string option,
                  children : outline_node list}
  | OlItem of outline_row * outline_node list          (* the row, its lemmas *)

datatype outline_spec_line =
    OlsHeading of int * string * bool * string option   (* level, title, expanded, namespace *)
  | OlsEntry of string
  | OlsLemma of string                                  (* indented: lemma of the entry above *)

fun read_outline_spec (fname: string) : outline_spec_line list =
  let
    val candidates = ["outlines/" ^ fname, "program/outlines/" ^ fname, "../program/outlines/" ^ fname,
                      "/botworkspace/set_theory_prover/program/outlines/" ^ fname]
    fun try_open [] = raise Fail ("Cannot open outline spec: " ^ fname)
      | try_open (p :: ps) =
          (let val ins = TextIO.openIn p val c = TextIO.inputAll ins in TextIO.closeIn ins; c end)
          handle IO.Io _ => try_open ps
    fun trim s = Substring.string (Substring.dropr Char.isSpace (Substring.dropl Char.isSpace (Substring.full s)))
    val closedMark = "[closed]"
    (* a trailing {Name} marks a structure *)
    fun structureMark s =
      if String.isSuffix "}" s then
        case List.rev (String.fields (fn c => c = #"{") s) of
            nm :: (rest as _ :: _) =>
              let val name = String.substring (nm, 0, String.size nm - 1) in
                if name <> "" andalso CharVector.all (fn c => Char.isAlphaNum c orelse c = #"_") name
                then (trim (String.concatWith "{" (List.rev rest)), SOME name)
                else raise Fail ("outline spec: bad structure name {" ^ name ^ "}")
              end
          | _ => (s, NONE)
      else (s, NONE)
    fun parse line =
      let val t = trim line in
        if t = "" orelse String.isPrefix "#" t then NONE
        else if String.isPrefix "=" t then
          let
            val level = Substring.size (Substring.takel (fn c => c = #"=") (Substring.full t))
            val (rest, namespace) = structureMark (trim (String.extract (t, level, NONE)))
            val closed = String.isSuffix closedMark rest
            val title = if closed then trim (String.substring (rest, 0, String.size rest - String.size closedMark)) else rest
          in SOME (OlsHeading (level, title, not closed, namespace)) end
        else if Char.isSpace (String.sub (line, 0)) then SOME (OlsLemma t)
        else SOME (OlsEntry t)
      end
  in List.mapPartial parse (String.fields (fn c => c = #"\n") (try_open candidates)) end;

(* Order of the kinds inside a section: type declarations, constants, axioms (and postulates),
   definitions, theorems and rules. *)
fun outline_kind_rank (k : string) : int =
  (* the first word: "Axm Schema" ranks as Axm *)
  case String.tokens Char.isSpace k of
    "Typ" :: _ => 0 | "Sort" :: _ => 0 | "Symb" :: _ => 1 | "Axm" :: _ => 2 | "Pst" :: _ => 2 | "Def" :: _ => 3 | _ => 4;

(* A section's children: its own rows first, sorted stably by kind rank, then its subsections in
   spec order. *)
fun outline_sort_children (cs : outline_node list) : outline_node list =
  let
    val (rows, sections) = List.partition (fn OlItem _ => true | OlSection _ => false) cs
    fun rank (OlItem ({kind, ...}, _)) = outline_kind_rank kind
      | rank (OlSection _) = 5
    fun insert x [] = [x]
      | insert x (y :: ys) = if rank x < rank y then x :: y :: ys else y :: insert x ys
  in List.foldl (fn (x, acc) => insert x acc) [] rows @ sections end;

(* Builds the tree. items: every row, in number order, type declarations (kind "Typ") and
   symbols (kind symbolWord, "Symb") included; lemmas
   likewise (kind "Lem"). owner l: the entry a lemma belongs to when the spec does not say (e.g. a
   membership lemma belongs to its definition); extra l: the name of a collapsed trailing section
   for lemmas that belong to no entry (e.g. "Congruence rules"). Unplaced type declarations and
   constants form the leading sections "Types" and "Constants", other unplaced entries the
   section "Not yet sorted"; an entry placed twice or an unknown name is an error. *)
fun outline_tree {spec : outline_spec_line list,
                  items : outline_row list,
                  lemmas : outline_row list,
                  owner : string -> string option,
                  extra : string -> string option} : outline_node list =
  let
    fun lookup (xs : outline_row list) n = List.find (fn r => #name r = n) xs
    fun section (title, expanded, namespace, children) =
      OlSection {title = title, expanded = expanded, namespace = namespace,
                 children = outline_sort_children children}
    (* explicit lemma owners from the spec *)
    fun explicit [] _ acc = acc
      | explicit (OlsEntry e :: r) _ acc = explicit r (SOME e) acc
      | explicit (OlsLemma l :: r) (SOME e) acc = explicit r (SOME e) ((l, e) :: acc)
      | explicit (OlsLemma l :: _) NONE _ = raise Fail ("outline spec: lemma " ^ l ^ " before any entry")
      | explicit (OlsHeading _ :: r) _ acc = explicit r NONE acc
    val expl = explicit spec NONE []
    val _ = List.app (fn (l, _) => if Option.isSome (lookup lemmas l) then ()
                                   else raise Fail ("outline spec: unknown lemma " ^ l)) expl
    fun ownerOf l = case List.find (fn (m, _) => m = l) expl of SOME (_, e) => SOME e | NONE => owner l
    fun lemmaNodes e =
      List.mapPartial (fn r => if ownerOf (#name r) = SOME e then SOME (OlItem (r, [])) else NONE) lemmas
    val placed = List.mapPartial (fn OlsEntry e => SOME e | _ => NONE) spec
    fun isPlaced e = List.exists (fn x => x = e) placed
    val _ = List.app (fn e =>
              (if Option.isSome (lookup items e) then () else raise Fail ("outline spec: unknown entry " ^ e);
               if List.length (List.filter (fn x => x = e) placed) > 1
               then raise Fail ("outline spec: entry placed twice: " ^ e) else ())) placed
    fun item r = OlItem (r, lemmaNodes (#name r))
    fun itemNamed e = case lookup items e of SOME r => item r | NONE => raise Fail e
    (* sections from the flat spec: a heading of level n takes everything up to the next heading
       of level <= n *)
    fun build level lines =
      case lines of
          [] => ([], [])
        | OlsHeading (n, title, ex, st) :: rest =>
            if n <= level then ([], lines)
            else
              let val (children, rest') = build n rest
                  val (siblings, rest'') = build level rest'
              in (section (title, ex, st, children) :: siblings, rest'') end
        | OlsEntry e :: rest => let val (sib, r) = build level rest in (itemNamed e :: sib, r) end
        | OlsLemma _ :: rest => build level rest
    val (tree, _) = build 0 spec
    val unplaced = List.filter (fn r => not (isPlaced (#name r))) items
    fun isType r = outline_kind_rank (#kind (r : outline_row)) = 0
    val unplacedTypes = List.filter isType unplaced
    fun isVariable (row : outline_row) = List.exists (fn kind => kind = #kind row) ["Var", "Metavar", "Param"]
    val variables = List.filter isVariable unplaced
    val unplacedConstants = List.filter (fn r => #kind r = symbolWord) unplaced
    val notations = List.filter (fn r => #kind r = notationWord) unplaced
    val judgements = List.filter (fn r => #kind r = judgementWord) unplaced
    val unplacedOthers = List.filter (fn r => not (isType r orelse isVariable r) andalso
      #kind r <> symbolWord andalso #kind r <> notationWord andalso #kind r <> judgementWord) unplaced
    val orphanLemmas = List.filter (fn r =>
      case ownerOf (#name r) of SOME e => not (isPlaced e) | NONE => true) lemmas
    fun extraName l = case extra l of SOME n => n | NONE => "Other lemmas"
    val extraTitles =
      List.foldl (fn (r, acc) => let val n = extraName (#name r) in
                    if List.exists (fn x => x = n) acc then acc else acc @ [n] end) [] orphanLemmas
    val extraSections =
      List.map (fn n => section (n, false, NONE,
        List.mapPartial (fn r => if extraName (#name r) = n then SOME (OlItem (r, [])) else NONE) orphanLemmas))
        extraTitles
    fun leading (title, rs) = if List.null rs then [] else [section (title, true, NONE, List.map item rs)]
    val unsorted = if List.null unplacedOthers then []
                   else [section ("Not yet sorted", true, NONE, List.map item unplacedOthers)]
  in leading ("Types", unplacedTypes) @ leading ("Judgements", judgements) @ leading ("Notation", notations) @ leading ("Variables and parameters", variables) @ leading ("Constants", unplacedConstants) @
     tree @ unsorted @ extraSections end;

fun outline_count (OlSection {children, ...}) = List.foldl (fn (c, n) => n + outline_count c) 0 children
  | outline_count (OlItem (_, ls)) = 1 + List.length ls;

(* The derived name of a row inside structure S: S__name (display only). *)
fun outline_derived_name (st : string option) (name : string) : string =
  case st of SOME s => s ^ "__" ^ name | NONE => name;

(* Only links in formulas are redirected. A row's name still opens its standalone page,
   and bound occurrences keep the anchors of their own binders. *)
fun outline_map_hrefs f html =
  let
    fun walk s =
      let val (beforeAttr, rest) = Substring.position "href=\"" s
      in if Substring.isEmpty rest then Substring.string s else
        let val value = Substring.triml 6 rest
            val (href, after) = Substring.splitl (fn c => c <> #"\"") value
        in if Substring.isEmpty after then raise Fail "outline: unterminated href"
           else let val path = Substring.string href
                    val target = f path
                    val provenance = if target = path then "" else "data-symbol-page=\"" ^ path ^ "\" "
                in Substring.string beforeAttr ^ provenance ^ "href=\"" ^ target ^ "\"" ^
                   walk (Substring.triml 1 after) end end
      end
  in walk (Substring.full html) end;

fun outline_name_href (r : outline_row) =
  let val (_, tail) = Substring.position "class=\"ol-name\" href=\"" (Substring.full (#html r))
      val marker = "class=\"ol-name\" href=\""
  in if Substring.isEmpty tail then raise Fail ("outline: missing name link for " ^ #name r)
     else Substring.string (Substring.takel (fn c => c <> #"\"") (Substring.triml (size marker) tail)) end;

fun outline_prepare {aliases, tree} =
  let
    val paths = HashArray.hash 512 : string HashArray.hash
    val anchors = HashArray.hash 512 : string HashArray.hash
    fun index st (OlItem (r, children)) =
          (HashArray.update (paths, outline_name_href r, #name r);
           HashArray.update (anchors, #name r, outline_derived_name st (#name r));
           List.app (index st) children)
      | index st (OlSection {namespace, children, ...}) =
          List.app (index (case namespace of NONE => st | SOME _ => namespace)) children
    val _ = List.app (index NONE) tree
    val _ = List.app (fn (path, name) =>
              if Option.isSome (HashArray.sub (anchors, name)) then HashArray.update (paths, path, name)
              else raise Fail ("outline: missing destination " ^ name ^ " for " ^ path)) aliases
    fun target path =
      case HashArray.sub (paths, path) of SOME name => "#" ^ valOf (HashArray.sub (anchors, name))
        | NONE => path
    val next = ref 0
    fun prepare (OlItem (r, children)) =
          let val _ = next := !next + 1
              val n = Int.toString (!next)
              val (num, tail) = Substring.position htSpanClose (Substring.full (#html r))
              val (tag, old) = Substring.splitl (fn c => c <> #">") num
              val width = Substring.size old - 1
              val number = n ^ CharVector.tabulate (Int.max (1, width - size n), fn _ => #" ")
              val (nameLink, afterName) = Substring.position htAClose tail
              val html = Substring.string tag ^ ">" ^ number ^ Substring.string nameLink ^
                         outline_map_hrefs target (Substring.string afterName)
              val row = {name = #name r, kind = #kind r, html = html,
                         text = number ^ String.extract (#text r, width, NONE)}
          in OlItem (row, List.map prepare children) end
      | prepare (OlSection {title, expanded, namespace, children}) =
          OlSection {title = title, expanded = expanded, namespace = namespace,
                     children = List.map prepare children}
  in List.map prepare tree end;

fun outline_tree_html (nodes : outline_node list) : string =
  let
    fun details cls expanded summary body =
      htDetailsA ([htAttr "class" cls] @ (if expanded then [htFlag "open"] else []))
        (htSummaryA [htAttr "class" "ol-head"] summary ^ body)
    fun row st (r : outline_row) =
      let val d = outline_derived_name st (#name r)
      in htSpanA ([htAttr "id" d] @ (if Option.isSome st then [htAttr "title" d] else [])) (#html r) end
    fun node st (n as OlSection {title, expanded, namespace, children}) =
          let val st' = case namespace of SOME _ => namespace | NONE => st in
            details "ol-sec" expanded (html_escape title ^ " (" ^ Int.toString (outline_count n) ^ ")" ^
                                       (case namespace of SOME s => "   structure " ^ html_escape s | NONE => ""))
              (String.concat (List.map (node st') children))
          end
      | node st (OlItem (r, [])) = row st r
      | node st (OlItem (r, ls)) =
          row st r ^ details "ol-lemmas" false ("Lemmas proved for it (" ^ Int.toString (List.length ls) ^ ")")
                       (String.concat (List.map (node st) ls))
  in String.concat (List.map (node NONE) nodes) end;

fun outline_tree_text (nodes : outline_node list) : string =
  let
    (* a row text ends with a newline; the derived name goes before it *)
    fun row st (r : outline_row) =
      case st of
          NONE => #text r
        | SOME _ =>
            let val t = #text r
                val body = if String.isSuffix "\n" t then String.substring (t, 0, String.size t - 1) else t
            in body ^ "   [" ^ outline_derived_name st (#name r) ^ "]\n" end
    fun node st depth (OlSection {title, expanded, namespace, children}) =
          let val st' = case namespace of SOME _ => namespace | NONE => st in
            "\n" ^ CharVector.tabulate (depth + 1, fn _ => #"=") ^ " " ^ title ^
            (case namespace of SOME s => "   {structure " ^ s ^ "}" | NONE => "") ^
            (if expanded then "" else "   [collapsed on the page]") ^ "\n" ^
            (* [WHY] a subsection starts with its own blank line; only rows need one here *)
            (case children of OlSection _ :: _ => "" | _ => "\n") ^
            String.concat (List.map (node st' (depth + 1)) children)
          end
      | node st _ (OlItem (r, [])) = row st r
      | node st depth (OlItem (r, ls)) =
          row st r ^ "         lemmas proved for it:\n" ^
          indent (String.concat (List.map (node st depth) ls))
    (* [WHY] a lemma row is indented by the width of the number column (7), so it starts under
       the kind and name of the entry it belongs to; the page does the same with 7ch *)
    and indent text =
      String.concatWith "\n" (List.map (fn l => if l = "" then l else "       " ^ l)
                                         (String.fields (fn c => c = #"\n") text))
  in String.concat (List.map (node NONE 0) nodes) end;

use "site/shared_theorems.ML";  (* the field "In Systems"; uses the outline functions above *)
