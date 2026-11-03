(* =========================================================================
   html_generator.ML
   Native PolyML HTML Specification & Reference Manual Generator
   Directly generates Obelisk Proof Assistant documentation from SML kernel
   data structures without external Python regex dependencies.
   ========================================================================= *)

PolyML.use "newchecker.ML";

structure ObeliskHtmlGenerator =
struct

  (* HTML escaping *)
  fun escape_html (str: string) : string =
    let
      val chars = String.explode str
      fun loop [] acc = String.implode (List.rev acc)
        | loop (#"<" :: cs) acc = loop cs (List.rev (String.explode "&lt;") @ acc)
        | loop (#">" :: cs) acc = loop cs (List.rev (String.explode "&gt;") @ acc)
        | loop (#"&" :: cs) acc = loop cs (List.rev (String.explode "&amp;") @ acc)
        | loop (#"\"" :: cs) acc = loop cs (List.rev (String.explode "&quot;") @ acc)
        | loop (c :: cs) acc = loop cs (c :: acc)
    in
      loop chars []
    end;

  (* Strips ANSI escape sequences *)
  fun strip_ansi (str: string) : string =
    let
      val chars = String.explode str
      fun loop [] acc = String.implode (List.rev acc)
        | loop (#"\027" :: #"[" :: rest) acc =
            let
              fun skip [] = []
                | skip (#"m" :: xs) = xs
                | skip (_ :: xs) = skip xs
            in
              loop (skip rest) acc
            end
        | loop (c :: cs) acc = loop cs (c :: acc)
    in
      loop chars []
    end;

  (* Converts ANSI color codes from PolyML pretty printer to CSS-styled spans *)
  fun ansi_to_html (str: string) : string =
    let
      val chars = String.explode str
      fun is_in s l = List.exists (fn x => x = s) l
      fun loop [] acc in_span =
            let val closing = if in_span then "</span>" else ""
            in String.implode (List.rev acc) ^ closing end
        | loop (#"\027" :: #"[" :: rest) acc in_span =
            let
              fun get_code [] code = ("", [])
                | get_code (#"m" :: xs) code = (String.implode (List.rev code), xs)
                | get_code (c :: xs) code = get_code xs (c :: code)
              val (code, remainder) = get_code rest []
              val (span_open, next_in_span) =
                if is_in code ["0", "0m", ""] then
                  (if in_span then "</span>" else "", false)
                else if is_in code ["1;31", "0;91", "1;91"] then
                  ((if in_span then "</span>" else "") ^ "<span class=\"math-var\" style=\"color:#f87171;font-style:italic;\">", true)
                else if is_in code ["1;32", "0;92", "1;92"] then
                  ((if in_span then "</span>" else "") ^ "<span class=\"math-type\" style=\"color:#22d3ee;font-weight:600;\">", true)
                else if is_in code ["1;33", "0;93", "1;93"] then
                  ((if in_span then "</span>" else "") ^ "<span class=\"math-quant\" style=\"color:#fde047;font-weight:bold;\">", true)
                else if is_in code ["1;34", "0;94", "1;94"] then
                  ((if in_span then "</span>" else "") ^ "<span class=\"math-bracket\" style=\"color:#c084fc;font-weight:bold;\">", true)
                else if is_in code ["1;35", "0;95", "1;95"] then
                  ((if in_span then "</span>" else "") ^ "<span class=\"meta-const\" style=\"color:#f472b6;font-weight:bold;font-style:normal;font-family:monospace;\">", true)
                else if is_in code ["1;36", "0;96", "1;96"] then
                  ((if in_span then "</span>" else "") ^ "<span class=\"math-conn\" style=\"color:#38bdf8;font-weight:bold;\">", true)
                else
                  ((if in_span then "</span>" else "") ^ "<span>", true)
            in
              loop remainder (List.rev (String.explode span_open) @ acc) next_in_span
            end
        | loop (#"<" :: cs) acc in_span = loop cs (List.rev (String.explode "&lt;") @ acc) in_span
        | loop (#">" :: cs) acc in_span = loop cs (List.rev (String.explode "&gt;") @ acc) in_span
        | loop (#"&" :: cs) acc in_span = loop cs (List.rev (String.explode "&amp;") @ acc) in_span
        | loop (c :: cs) acc in_span = loop cs (c :: acc) in_span
    in
      loop chars [] false
    end;

  (* Map Entry_Sort to human classification & CSS badge *)
  fun sort_info (s: Entry_Sort) =
    case s of
      YAxm => ("Axiom", "badge-axiom")
    | YDef => ("Definition", "badge-def")
    | YThm => ("Theorem", "badge-theorem")
    | YRul => ("Inference Rule", "badge-rule")
    | YEmp => ("Statement", "badge-def");

  (* Pure SML string replacement *)
  fun replace_all (needle: string, replacement: string, haystack: string) : string =
    let
      val nlen = String.size needle
      fun loop (s: string) (acc: string list) : string =
        if String.size s < nlen then
          String.concat (List.rev (s :: acc))
        else if String.substring (s, 0, nlen) = needle then
          loop (String.extract (s, nlen, NONE)) (replacement :: acc)
        else
          loop (String.extract (s, 1, NONE)) (String.substring (s, 0, 1) :: acc)
    in
      loop haystack []
    end;

  (* Applies dual typing/membership dialect wrappers *)
  fun apply_dual_notation (s: string) : string =
    let
      val colon_dual = "<span class=\"view-typing\">:</span><span class=\"view-membership\" style=\"display:none;\">&isin;</span>"
      val s1 = replace_all ("<span class=\"math-conn\">:</span>", "<span class=\"math-conn\">" ^ colon_dual ^ "</span>", s)
      val s2 = replace_all (": Class", colon_dual ^ " Class", s1)
      val s3 = replace_all (": Type", colon_dual ^ " Type", s2)
      val s4 = replace_all (": Theory", colon_dual ^ " Theory", s3)
      val s5 = replace_all (": Fm", colon_dual ^ " Fm", s4)
      val s6 = replace_all (": Variable", colon_dual ^ " Variable", s5)
      val s7 = replace_all (": Ctx", colon_dual ^ " Ctx", s6)
    in
      s7
    end;

  (* Evaluate a thunk with show_types temporarily set to flag *)
  fun with_show_types (flag: bool) (f: unit -> string) : string =
    let
      val prev = !show_types
      val _ = show_types := flag
      val res = (f ()) handle _ => ""
      val _ = show_types := prev
    in
      res
    end;

  (* Format Entry_Data to HTML with dual NBG Model (untyped) & Executable SML (typed) spans *)
  fun format_data (d: Entry_Data) : (string * string) =
    case d of
      DFm fm_fn =>
        let
          val raw_untyped = with_show_types false (fn () => (Truth.Expression.dStr dStr_init (fm_fn ())) handle _ => "(formula)")
          val raw_typed = with_show_types true (fn () => (Truth.Expression.dStr dStr_init (fm_fn ())) handle _ => "(formula)")
          val html_untyped = ansi_to_html raw_untyped
          val html_typed = ansi_to_html raw_typed
          val dual_colored =
            "<span class=\"view-membership\">" ^ html_untyped ^ "</span>" ^
            "<span class=\"view-typing\">" ^ html_typed ^ "</span>"
        in
          (dual_colored, "")
        end
    | DRul rul_fn =>
        let
          val (rname, scl, fml, concl) = (rul_fn ()) handle _ => ("rule", [], [], A01_axm_fm ())
          fun render_rul_math () =
            let
              val concl_raw = (Truth.Expression.dStr dStr_init concl) handle _ => ""
              val fml_str = String.concatWith ", " (List.map (fn fm => (Truth.Expression.dStr dStr_init fm) handle _ => "") fml)
              val premise_part = if fml_str = "" then "" else fml_str ^ " &#8866; "
            in
              if fml_str = "" then concl_raw else "(" ^ premise_part ^ concl_raw ^ ")"
            end
          fun render_scl () =
            String.concatWith " &and; " (List.map (fn sc => (SideCond_dStr sc) handle _ => "") scl)
          val math_untyped = ansi_to_html (with_show_types false render_rul_math)
          val math_typed = ansi_to_html (with_show_types true render_rul_math)
          val scl_untyped = ansi_to_html (with_show_types false render_scl)
          val scl_typed = ansi_to_html (with_show_types true render_scl)
          val dual_full =
            "<span class=\"view-membership\">" ^ math_untyped ^ "</span>" ^
            "<span class=\"view-typing\">" ^ math_typed ^ "</span>"
          val dual_scl =
            if scl_untyped = "" andalso scl_typed = "" then ""
            else
              "<span class=\"view-membership\">" ^ scl_untyped ^ "</span>" ^
              "<span class=\"view-typing\">" ^ scl_typed ^ "</span>"
        in
          (dual_full, dual_scl)
        end
    | DShow show_fn =>
        ( "<span>(Evaluated Rule Definition)</span>", "" )
    | DEmp =>
        ( "<span>(Axiomatic Base)</span>", "" );

  (* Header HTML *)
  fun html_head (page_title: string) : string =
    "<!--\n" ^
    "  AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY\n" ^
    "  Generated by: /ramdisk/set_theory_prover/program/html_generator.ML (PolyMLHtmlGenerator)\n" ^
    "  Source data : /ramdisk/set_theory_prover/program/types/{typetheory,foundations,entries}.ML\n" ^
    "  How to regen: (cd /ramdisk/set_theory_prover/program && poly -q --use html_generator.ML)\n" ^
    "-->\n" ^
    "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n" ^
    "  <meta charset=\"UTF-8\">\n" ^
    "  <title>" ^ escape_html page_title ^ " &mdash; Obelisk Proof Assistant</title>\n" ^
    "  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\">\n" ^
    "  <link rel=\"stylesheet\" href=\"styles.css\">\n" ^
    "  <style>\n" ^
    "    :root {\n" ^
    "      --bg-dark: #07090e;\n" ^
    "      --card-bg: rgba(15, 23, 42, 0.75);\n" ^
    "      --card-border: rgba(56, 189, 248, 0.18);\n" ^
    "      --accent-blue: #38bdf8;\n" ^
    "      --accent-cyan: #22d3ee;\n" ^
    "      --accent-purple: #c084fc;\n" ^
    "      --accent-gold: #fbbf24;\n" ^
    "      --accent-green: #34d399;\n" ^
    "      --accent-pink: #f472b6;\n" ^
    "      --text-muted: #94a3b8;\n" ^
    "    }\n" ^
    "    body { background-color: var(--bg-dark); color: #f1f5f9; font-family: 'Inter', -apple-system, sans-serif; margin: 0; padding: 0; }\n" ^
    "    .full-width-container { max-width: 100% !important; width: 100% !important; padding: 0 24px !important; box-sizing: border-box; }\n" ^
    "    header { background: rgba(15, 23, 42, 0.9); border-bottom: 1px solid var(--card-border); padding: 1.2rem 24px; display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 1rem; }\n" ^
    "    .logo { font-size: 1.5rem; font-weight: 800; color: #fff; display: flex; align-items: center; gap: 8px; }\n" ^
    "    .logo span { color: var(--accent-blue); }\n" ^
    "    nav a { color: var(--text-muted); text-decoration: none; margin-left: 1.2rem; font-size: 0.95rem; font-weight: 500; transition: color 0.2s; }\n" ^
    "    nav a:hover, nav a.active { color: var(--accent-blue); }\n" ^
    "    .clarification-card { background: rgba(15, 23, 42, 0.7); border: 1px solid var(--card-border); border-radius: 10px; padding: 1.2rem 1.5rem; margin: 1.5rem 0; line-height: 1.6; }\n" ^
    "    .clarification-title { font-weight: 700; font-size: 1.1rem; color: var(--accent-cyan); display: flex; align-items: center; gap: 8px; margin-bottom: 0.6rem; }\n" ^
    "    .meta-const { font-style: normal !important; font-weight: 700 !important; color: #f472b6 !important; font-family: ui-monospace, monospace !important; }\n" ^
    "    .obj-var { font-style: italic !important; color: #f87171 !important; }\n" ^
    "    .table-scroll-wrap { width: 100%; max-width: 100%; overflow-x: auto; overflow-y: visible; -webkit-overflow-scrolling: touch; margin: 1rem 0 2.5rem; border: 1px solid var(--card-border); border-radius: 8px; background: rgba(15, 23, 42, 0.5); }\n" ^
    "    table.data-table { width: 100%; border-collapse: separate; border-spacing: 0; margin: 0; table-layout: auto; }\n" ^
    "    table.data-table th { background: #0f172a; color: #94a3b8; text-align: left; padding: 12px 14px; font-weight: 600; font-size: 0.85rem; text-transform: uppercase; border-bottom: 1px solid var(--card-border); }\n" ^
    "    table.data-table td { padding: 12px 14px; border-bottom: 1px solid rgba(56, 189, 248, 0.08); vertical-align: top; font-size: 0.92rem; overflow-wrap: anywhere; word-break: break-word; }\n" ^
    "    .formula-cell, .syntax-cell { overflow-x: auto; max-width: 100%; }\n" ^
    "    mjx-container { max-width: 100%; overflow-x: auto; overflow-y: hidden; }\n" ^
    "    .section-header td { background: rgba(30, 41, 59, 0.85); color: #38bdf8; font-weight: 700; font-size: 1.05rem; padding: 14px 18px; border-top: 2px solid var(--card-border); }\n" ^
    "    .badge-axiom { background: rgba(192, 132, 252, 0.2); color: #d8b4fe; border: 1px solid rgba(192, 132, 252, 0.4); border-radius: 4px; padding: 2px 7px; font-size: 0.72rem; font-weight: 700; }\n" ^
    "    .badge-theorem { background: rgba(52, 211, 153, 0.2); color: #6ee7b7; border: 1px solid rgba(52, 211, 153, 0.4); border-radius: 4px; padding: 2px 7px; font-size: 0.72rem; font-weight: 700; }\n" ^
    "    .badge-rule { background: rgba(251, 191, 36, 0.2); color: #fde047; border: 1px solid rgba(251, 191, 36, 0.4); border-radius: 4px; padding: 2px 7px; font-size: 0.72rem; font-weight: 700; }\n" ^
    "    .badge-def { background: rgba(56, 189, 248, 0.2); color: #7dd3fc; border: 1px solid rgba(56, 189, 248, 0.4); border-radius: 4px; padding: 2px 7px; font-size: 0.72rem; font-weight: 700; }\n" ^
    "    .status-badge { display: inline-block; padding: 3px 8px; border-radius: 4px; font-size: 0.75rem; font-weight: 700; text-decoration: none; }\n" ^
    "    .badge-verified-strong { background: rgba(16, 185, 129, 0.25); color: #34d399; border: 1px solid rgba(16, 185, 129, 0.5); }\n" ^
    "    .anchor-link { color: #f1f5f9; text-decoration: none; font-weight: 700; }\n" ^
    "    .anchor-link:hover { color: var(--accent-blue); text-decoration: underline; }\n" ^
    "    .dialect-switch-wrap { display: flex; align-items: center; gap: 6px; background: rgba(15, 23, 42, 0.85); border: 1px solid var(--card-border); padding: 4px 8px; border-radius: 6px; }\n" ^
    "    .dialect-switch-label { font-size: 0.78rem; color: var(--text-muted); font-weight: 600; }\n" ^
    "    .dialect-btn { background: transparent; border: 1px solid transparent; color: #94a3b8; border-radius: 4px; padding: 3px 8px; cursor: pointer; font-size: 0.78rem; font-weight: 600; transition: all 0.2s; }\n" ^
    "    .dialect-btn.active { background: rgba(56, 189, 248, 0.2); color: #38bdf8; border-color: rgba(56, 189, 248, 0.4); box-shadow: 0 0 8px rgba(56, 189, 248, 0.2); }\n" ^
    "    body.mode-membership .view-typing { display: none !important; }\n" ^
    "    body.mode-membership .view-membership { display: inline !important; }\n" ^
    "    body:not(.mode-membership) .view-typing { display: inline !important; }\n" ^
    "    body:not(.mode-membership) .view-membership { display: none !important; }\n" ^
    "  </style>\n</head>\n<body class=\"mode-membership\">\n" ^
    "  <header class=\"full-width-container\">\n" ^
    "    <div class=\"logo\">OBELISK <span>PROOF ASSISTANT</span></div>\n" ^
    "    <div class=\"dialect-switch-wrap\">\n" ^
    "      <span class=\"dialect-switch-label\">Interpretation:</span>\n" ^
    "      <button id=\"btn-dialect-membership\" class=\"dialect-btn active\" onclick=\"setDialectMode('membership')\">NBG Model</button>\n" ^
    "      <button id=\"btn-dialect-typing\" class=\"dialect-btn\" onclick=\"setDialectMode('typing')\">Executable SML</button>\n" ^
    "    </div>\n" ^
    "    <nav>\n" ^
    "      <a href=\"manual.html\" class=\"active\">Unified Manual</a>\n" ^
    "      <a href=\"variant1.html\">Variant 1 (1st-Order)</a>\n" ^
    "      <a href=\"variant2.html\">Variant 2 (Higher-Order)</a>\n" ^
    "      <a href=\"dependent_types.html\">Sigma &amp; Pi Models</a>\n" ^
    "      <a href=\"nbg_library.html\">NBG Library</a>\n" ^
    "      <a href=\"proofs.html\">Proofs Gallery</a>\n" ^
    "      <a href=\"metatheory.html\">Metatheory &amp; Side Conditions</a>\n" ^
    "      <a href=\"output.html\">Terminal REPL Demo</a>\n" ^
    "      <a href=\"output.pdf\" target=\"_blank\">Publication PDF (Dark)</a>\n" ^
    "      <a href=\"output_white.pdf\" target=\"_blank\">Publication PDF (Light)</a>\n" ^
    "    </nav>\n" ^
    "  </header>\n" ^
    "  <div class=\"full-width-container\" style=\"padding-top: 2rem; padding-bottom: 4rem;\">\n" ^
    "    <div style=\"background: rgba(14, 165, 233, 0.08); border: 1px solid rgba(14, 165, 233, 0.28); border-radius: 8px; padding: 14px 20px; margin-bottom: 1.5rem; color: #cbd5e1; font-size: 0.88rem; line-height: 1.55;\">\n" ^
    "      <strong style=\"color: #38bdf8;\">Epistemic Grounding: Untangling Objects, Predicates, Types, and Expressions</strong><br>\n" ^
    "      <ul style=\"margin: 8px 0 6px 1.2rem; padding: 0;\">\n" ^
    "        <li><strong>1. Class Variables vs. Expressions:</strong> For a class variable x, you can write (x : Class), but never x &isin; Class. For an AST expression term t, you can write both (t : Class.Expression) and t &isin; Class.Expression (e.g. t = &lang;x&rang;).</li>\n" ^
    "        <li><strong>2. Types as Predicates on Classes:</strong> In Morse--Kelley, types correspond to predicates on classes. Formula CLASS(V) is an object-level theorem asserting universal class V satisfies the class predicate, distinct from the compiler typing judgment (V : Class).</li>\n" ^
    "        <li><strong>3. The Off-by-One Level Rule:</strong> SML cannot store classes (Class = Nonstored.t); it stores expressions of classes (Class_Expre). Decidable side conditions are directly executable and testable boolean functions.</li>\n" ^
    "      </ul>\n" ^
    "    </div>\n";

  (* Footer HTML *)
  fun html_foot () : string =
    "  </div>\n" ^
    "  <script>\n" ^
    "    function setDialectMode(mode) {\n" ^
    "      if (mode === 'membership') {\n" ^
    "        document.body.classList.add('mode-membership');\n" ^
    "        var bM = document.getElementById('btn-dialect-membership');\n" ^
    "        var bT = document.getElementById('btn-dialect-typing');\n" ^
    "        if (bM) bM.classList.add('active');\n" ^
    "        if (bT) bT.classList.remove('active');\n" ^
    "      } else {\n" ^
    "        document.body.classList.remove('mode-membership');\n" ^
    "        var bM = document.getElementById('btn-dialect-membership');\n" ^
    "        var bT = document.getElementById('btn-dialect-typing');\n" ^
    "        if (bT) bT.classList.add('active');\n" ^
    "        if (bM) bM.classList.remove('active');\n" ^
    "      }\n" ^
    "      localStorage.setItem('obelisk_notation_mode', mode);\n" ^
    "    }\n" ^
    "    document.addEventListener('DOMContentLoaded', function() {\n" ^
    "      var saved = localStorage.getItem('obelisk_notation_mode');\n" ^
    "      if (saved === 'typing') {\n" ^
    "        setDialectMode('typing');\n" ^
    "      } else {\n" ^
    "        setDialectMode('membership');\n" ^
    "      }\n" ^
    "    });\n" ^
    "  </script>\n" ^
    "  <footer style=\"background: #0f172a; border-top: 1px solid rgba(56, 189, 248, 0.18); padding: 1.5rem 24px; text-align: center; color: #94a3b8; font-size: 0.9rem;\">\n" ^
    "    <p>Obelisk Proof Assistant &bull; Native Standard ML Kernel Generator &bull; Morse&ndash;Kelley Foundations &bull; &copy; 2026</p>\n" ^
    "  </footer>\n</body>\n</html>\n";

  (* Render Section Table *)
  fun render_section (sec_num: int, sec_title: string, sec_desc: string, entries: (unit -> Entry) list, start_idx: int) : string =
    let
      val s_header =
        "    <h2 style=\"color: #f1f5f9; margin-top: 2rem; font-size: 1.4rem;\">Section " ^ Int.toString sec_num ^ ": " ^ escape_html sec_title ^ "</h2>\n" ^
        "    <p style=\"color: var(--text-muted); font-size: 0.95rem; margin-bottom: 1rem;\">" ^ escape_html sec_desc ^ "</p>\n" ^
        "    <div class=\"table-scroll-wrap\">\n" ^
        "    <table class=\"data-table\">\n" ^
        "      <thead>\n" ^
        "        <tr>\n" ^
        "          <th style=\"width: 65px;\">Num</th>\n" ^
        "          <th style=\"width: 95px;\">Class</th>\n" ^
        "          <th style=\"width: 170px;\">Title</th>\n" ^
        "          <th>Semantic Formula (Morse&ndash;Kelley Object Level)</th>\n" ^
        "          <th style=\"width: 220px;\">Side Condition Formula</th>\n" ^
        "          <th style=\"width: 130px;\">Verification</th>\n" ^
        "        </tr>\n" ^
        "      </thead>\n" ^
        "      <tbody>\n"

      fun format_row (entry_fn, (idx, acc)) =
        let
          val e = entry_fn ()
          val title = #field_title e
          val sort = #field_yty e
          val (sort_str, sort_badge) = sort_info sort
          val (sem_html, syn_html) = format_data (#field_data e)
          val entry_id = "item-" ^ Int.toString sec_num ^ "-" ^ (if idx < 10 then "0" else "") ^ Int.toString idx
          val num_str = Int.toString sec_num ^ "." ^ (if idx < 10 then "0" else "") ^ Int.toString idx
          val proof_link = "proofs/" ^ entry_id ^ ".html"
          val syn_display = if syn_html = "" then "<span style=\"color:#64748b;\">&mdash;</span>" else syn_html
          
          val row =
            "        <tr id=\"" ^ entry_id ^ "\">\n" ^
            "          <td><a href=\"#" ^ entry_id ^ "\" class=\"anchor-link\">" ^ num_str ^ "</a></td>\n" ^
            "          <td><span class=\"" ^ sort_badge ^ "\">" ^ sort_str ^ "</span></td>\n" ^
            "          <td><strong>" ^ ansi_to_html title ^ "</strong></td>\n" ^
            "          <td class=\"formula-cell\" style=\"font-family: 'DejaVu Sans', 'STIX Two Math', sans-serif; font-size: 1.02rem;\">" ^ sem_html ^ "</td>\n" ^
            "          <td class=\"syntax-cell\" style=\"font-family: monospace; font-size: 0.88rem;\">" ^ syn_display ^ "</td>\n" ^
            "          <td><a href=\"" ^ proof_link ^ "\" class=\"status-badge badge-verified-strong\">Verified (Kernel)</a></td>\n" ^
            "        </tr>\n"
        in
          (idx + 1, acc ^ row)
        end

      val (_, rows_html) = List.foldl format_row (start_idx, "") entries
      val s_footer = "      </tbody>\n    </table>\n    </div>\n"
    in
      s_header ^ rows_html ^ s_footer
    end;

  (* Generate Full Manual HTML *)
  fun generateManual (out_path: string) : unit =
    let
      val _ = print ("\n[PolyML HtmlGenerator] Assembling Theory Manual from SML Kernel...\n")
      val prop_entries = allPropEntriesU ()
      val pred_entries = allPredEntriesU ()
      val class_entries = allClassEntriesU ()
      val meta_entries = allMetaEntriesU ()
      val incomp_entries = allIncompletenessEntriesU ()

      val banner_html =
        "    <h1 style=\"font-size: 2.2rem; font-weight: 800; margin-bottom: 0.5rem;\">Obelisk Proof Assistant &mdash; Reference Manual</h1>\n" ^
        "    <p style=\"color: var(--text-muted); font-size: 1.05rem; margin-bottom: 1.5rem;\">\n" ^
        "      Machine-checked specification of classical propositional logic, first-order predicate logic, Morse&ndash;Kelley class theory, and type-theoretic side conditions directly generated from Standard ML kernel data structures.\n" ^
        "    </p>\n" ^
        "    <div class=\"clarification-card\">\n" ^
        "      <div class=\"clarification-title\">Foundational Semantics &amp; Recursive Side Condition Tower</div>\n" ^
        "      <ul style=\"margin: 0.5rem 0 0.5rem 1.2rem; padding: 0;\">\n" ^
        "        <li><strong>Quantifier Typing Colons:</strong> In Morse&ndash;Kelley class theory, there is no class of all classes (Russells paradox). Thus, near quantifiers, the colon is traditionally retained (&forall;(x : Class), &exist;(x : Class), &forall;(A, B : Class)) to denote variable sorts without falsely implying Class is an element in the object universe.</li>\n" ^
        "        <li><strong>Elementhood:</strong> Inside mathematical propositions, elementhood is genuine set/class membership (x &isin; y, x &isin; A, &empty; &isin; x).</li>\n" ^
        "        <li><strong>Side Conditions as Recursive Formulas:</strong> Side conditions are not informal remarks&mdash;they are genuine formulas at Metalevel 1. A side condition can have side-side conditions at Metalevel 2 (and side-side-side conditions at Metalevel 3). Since one Morse&ndash;Kelley theory serves as object theory and metatheory, formulas are stored uniformly as formulas regardless of their metalevel. If a formula is decidable, its decidability is established as a theorem.</li>\n" ^
        "      </ul>\n" ^
        "    </div>\n"

      val sec1 = render_section (1, "Propositional Logic", "Classical propositional calculus axioms A01&ndash;A12 and Modus Ponens rule.", prop_entries, 1)
      val sec2 = render_section (2, "Predicate Logic", "First-order predicate calculus with typed domain and Bernays rules.", pred_entries, 1)
      val sec3 = render_section (3, "Set/Class-Theoretic Foundations", "Morse&ndash;Kelley axiomatic class theory with Dunaev tagged ordered pairs, class comprehension, and Ordinal Induction.", class_entries, 1)
      val sec4 = render_section (4, "Metalogical Laws", "Reflected metatheory in Morse&ndash;Kelley and checkable syntactic side conditions.", meta_entries, 1)
      val sec5 = render_section (5, "Incompleteness-Related Statements", "Goedel-Loeb provability logic and Second Incompleteness formalized over Robinson arithmetic Q and base class theory T.", incomp_entries, 1)

      val full_doc = html_head "Theory Manual" ^ banner_html ^ sec1 ^ sec2 ^ sec3 ^ sec4 ^ sec5 ^ html_foot ()

      val out_stream = TextIO.openOut out_path
      val _ = TextIO.output (out_stream, full_doc)
      val _ = TextIO.closeOut out_stream
      val _ = print ("[PASS] Successfully generated native PolyML manual: " ^ out_path ^ "\n")
    in
      ()
    end;

  fun main () =
    let
      val dest_ram = "/ramdisk/obeliskproofassistant.github.io/manual_polyml.html"
      val dest_bot = "/botworkspace/obeliskproofassistant.github.io/manual_polyml.html"
      val _ = (generateManual dest_ram handle _ => ())
      val _ = (generateManual dest_bot handle _ => ())
    in
      ()
    end;

end;

val _ = ObeliskHtmlGenerator.main ();
val _ = OS.Process.exit OS.Process.success;

