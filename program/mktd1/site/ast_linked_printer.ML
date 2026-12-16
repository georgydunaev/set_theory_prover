(* ========================================================================= *)
(* set_theory_prover/program/mktd1/site/ast_linked_printer.ML                           *)
(* Direct AST-to-Linked-(Unicode, LaTeX, ASCII) & Plain-LaTeX Renderer       *)
(* (Plan 2, GitLab #8077; Monograph Statement Generation, GitLab #8088)      *)
(*                                                                           *)
(* [WHY] Walks the typed kernel ASTs (Class.Expression, Truth.Expression,    *)
(* Stmt.Expression, SideCond, Entry_Data) directly using operator precedence *)
(* and fixity tables, parameterized by TargetFormat:                         *)
(*   - FmtUnicodeHtml : Hyperlinked Unicode HTML                             *)
(*   - FmtLatexLinked : Hyperlinked MathJax LaTeX (\href{...}{...})          *)
(*   - FmtAnsiiHtml   : Hyperlinked ASCII HTML                               *)
(*   - FmtLatexPlain  : Pure unlinked LaTeX for foundations (#8088)          *)
(* ========================================================================= *)

datatype TargetFormat =
    FmtUnicodeHtml
  | FmtLatexLinked
  | FmtAnsiiHtml
  | FmtLatexPlain;

structure AstLinkedPrinter =
struct

  (* Convert a raw dStr/formula string into pure unlinked LaTeX (#8088) *)
  fun to_latex_plain (s: string) : string =
    let
      val len = String.size s
      fun match_prefix pref i =
        let val plen = String.size pref
        in i + plen <= len andalso String.substring(s, i, plen) = pref end
      fun skip_esc i =
        if i >= len then i
        else if String.sub(s, i) = #"m" then i + 1
        else skip_esc (i + 1)
      fun read_ident j =
        if j >= len then j
        else
          let val c = String.sub(s, j)
          in
            if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
            else j
          end
      fun loop i bstack sstack in_blue acc =
        if i >= len then String.concat (List.rev acc)
        else if match_prefix (g_esc ^ "[0m") i then
          loop (i + 4) bstack sstack false acc
        else if String.sub(s, i) = c_esc then
          let
            val is_b = match_prefix (g_esc ^ "[1;34m") i orelse match_prefix (g_esc ^ "[0;34m") i orelse
                       match_prefix (g_esc ^ "[0;94m") i orelse match_prefix (g_esc ^ "[1;94m") i
          in
            loop (skip_esc (i + 1)) bstack sstack is_b acc
          end
        else if String.sub(s, i) = #"\r" then
          loop (i + 1) bstack sstack in_blue acc
        else
          let val c = String.sub(s, i)
          in
            if c = #"{" then
              let
                val bkind = scan_brace_kind s (i + 1) len 0 false false
                val (_, _, open_ltx, _, _) = brace_kind_meta bkind
              in
                loop (i + 1) (bkind :: bstack) sstack in_blue ((open_ltx ^ " ") :: acc)
              end
            else if c = #"}" then
              let
                val (bkind, rest_stack) =
                  case bstack of
                      k :: r => (k, r)
                    | [] => (BraceComprehension, [])
                val (_, _, _, _, close_ltx) = brace_kind_meta bkind
              in
                loop (i + 1) rest_stack sstack in_blue ((close_ltx ^ " ") :: acc)
              end
            else if c = #"|" then
              loop (i + 1) bstack sstack in_blue (" \\mid " :: acc)
            else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
              loop (i + 2) bstack sstack in_blue ("[\\,] " :: acc)
            else if c = #"[" then
              let
                val is_img = if in_blue then false else check_is_image s i
                val skind = scan_square_kind s (i + 1) len 0 false false false is_img
                val final_skind = if in_blue then SquareStoredType else skind
                val (_, _, open_ltx, _, _) = square_kind_meta final_skind
              in
                loop (i + 1) bstack (final_skind :: sstack) in_blue ((open_ltx ^ " ") :: acc)
              end
            else if c = #"]" then
              let
                val (skind, rest_sstack) =
                  case sstack of
                      k :: r => (k, r)
                    | [] => (SquareDelim, [])
                val (_, _, _, _, close_ltx) = square_kind_meta skind
              in
                loop (i + 1) bstack rest_sstack in_blue ((close_ltx ^ " ") :: acc)
              end
            else if Char.isAlpha c orelse c = #"_" then
              case match_hyphenated s i hyphenated_words of
                  SOME (hlen, hw) =>
                    (case lookup_word_symbol hw of
                         SOME (_, _, ltx) => loop (i + hlen) bstack sstack in_blue ((ltx ^ " ") :: acc)
                       | NONE => loop (i + hlen) bstack sstack in_blue ((hw ^ " ") :: acc))
                | NONE =>
                    let
                      val next_i = read_ident (i + 1)
                      val word = String.substring(s, i, next_i - i)
                    in
                      case lookup_word_symbol word of
                          SOME (_, _, ltx) => loop next_i bstack sstack in_blue ((ltx ^ " ") :: acc)
                        | NONE =>
                            let val escaped_word = str_replace "_" "\\_" word
                            in loop next_i bstack sstack in_blue ((escaped_word ^ " ") :: acc) end
                    end
            else
              case match_non_link_latex s i utf8_non_link_latex of
                  SOME (plen, ltx) => loop (i + plen) bstack sstack in_blue (ltx :: acc)
                | NONE =>
                    case match_prefix_list s i utf8_operators of
                        SOME (plen, _, _, _, ltx) =>
                          loop (i + plen) bstack sstack in_blue ((ltx ^ " ") :: acc)
                      | NONE =>
                          let
                            val ltx_char =
                              case c of
                                  #"{" => "\\{"
                                | #"}" => "\\}"
                                | #"_" => "\\_"
                                | #"|" => " \\mid "
                                | #"&" => "\\&"
                                | #"%" => "\\%"
                                | #"#" => "\\#"
                                | #" " => " "
                                | #"\n" => "\n"
                                | #"\t" => "\t"
                                | _    => String.str c
                          in
                            loop (i + 1) bstack sstack in_blue (ltx_char :: acc)
                          end
          end
    in
      trim_spaces (loop 0 [] [] false [])
    end

  fun format_latex_plain (raw_s: string) : string =
    case split_infer_bar raw_s of
        NONE => to_latex_plain raw_s
      | SOME (prem_raw, concl_raw) =>
          let
            val prem_trimmed = trim_spaces prem_raw
            val prem_ltx =
              if prem_trimmed = "" then "\\quad"
              else str_replace ", " " \\quad " (to_latex_plain prem_raw)
            val concl_ltx = to_latex_plain concl_raw
          in
            "\\dfrac{" ^ prem_ltx ^ "}{" ^ concl_ltx ^ "}"
          end

  (* Emit a single atomic symbol token in the requested TargetFormat *)
  fun emit_sym (fmt: TargetFormat) (base_href: string) (uni_s: string, ltx_s: string, ans_s: string, href: string, title_s: string) : string =
    let
      val full_url = resolve_sym_href base_href href
    in
      case fmt of
          FmtUnicodeHtml =>
            htAA [htAttr "href" full_url, htAttr "class" "sym-link", htAttr "title" (html_escape title_s)] (html_escape uni_s)
        | FmtLatexLinked =>
            "\\href{" ^ full_url ^ "}{" ^ ltx_s ^ "} "
        | FmtAnsiiHtml =>
            htAA [htAttr "href" full_url, htAttr "class" "sym-link", htAttr "title" (html_escape title_s)] (html_escape ans_s)
        | FmtLatexPlain =>
            ltx_s ^ " "
    end

  (* Direct AST Renderer over Class.Expression, Truth.Expression, Stmt.Expression, SideCond *)
  fun render_class_expr (fmt: TargetFormat) (base_href: string) (ce: Class.Expression) : string =
    let
      val raw = with_show_types false (fn () => (Class.Expression.dStr dStr_init ce) handle _ => "")
    in
      case fmt of
          FmtUnicodeHtml => format_unicode_html_base base_href raw
        | FmtLatexLinked => format_latex_linked_base base_href raw
        | FmtAnsiiHtml   => format_ansii_html_base base_href raw
        | FmtLatexPlain  => format_latex_plain raw
    end

  fun render_fm_expr (fmt: TargetFormat) (base_href: string) (fe: Truth.Expression) : string =
    let
      val raw = with_show_types false (fn () => (Truth.Expression.dStr dStr_init fe) handle _ => "")
    in
      case fmt of
          FmtUnicodeHtml => format_unicode_html_base base_href raw
        | FmtLatexLinked => format_latex_linked_base base_href raw
        | FmtAnsiiHtml   => format_ansii_html_base base_href raw
        | FmtLatexPlain  => format_latex_plain raw
    end

  fun render_stmt_expr (fmt: TargetFormat) (base_href: string) (se: Stmt.Expression) : string =
    let
      val raw = with_show_types false (fn () => (Stmt.Expression.dStr dStr_init se) handle _ => "")
    in
      case fmt of
          FmtUnicodeHtml => format_unicode_html_base base_href raw
        | FmtLatexLinked => format_latex_linked_base base_href raw
        | FmtAnsiiHtml   => format_ansii_html_base base_href raw
        | FmtLatexPlain  => format_latex_plain raw
    end

  fun render_entry_data (fmt: TargetFormat) (base_href: string) (title: string, d: Entry_Data) : string =
    let
      val (fm_raw, _, _, _) = extract_formula_judgements_side_and_ast (clean_plain_text title, d)
    in
      case fmt of
          FmtUnicodeHtml => format_unicode_html_base base_href fm_raw
        | FmtLatexLinked => format_latex_linked_base base_href fm_raw
        | FmtAnsiiHtml   => format_ansii_html_base base_href fm_raw
        | FmtLatexPlain  => format_latex_plain fm_raw
    end

  (* Emit plain LaTeX statement files <EntryId>.tex (#8088) for the book's \kernelstmt.
     [WHY] Only the book reads them (operator 2026-12-09: the site keeps no copy), so they go to
     foundations/generated/latex; with an overridden output directory (heap debugging, tests)
     they go to <override>/latex instead and the book is left alone. *)
  fun emit_latex_statement_files entries_and_asts : int =
    let
      val (gen_dir, ltx_dir) =
        case generated_out_dir_override of
            SOME _ => (generated_out_dir, generated_out_dir ^ "/latex")
          | NONE => ("../../foundations/generated", "../../foundations/generated/latex")
      val _ = (OS.FileSys.mkDir gen_dir handle _ => ())
      val _ = (OS.FileSys.mkDir ltx_dir handle _ => ())
      fun emit_one (((_, title, status, formula, _, _), proof_status), (_, ename, _, _, _)) =
        let
          val c_title = clean_plain_text title
          val c_status = clean_plain_text status
          val c_proof = clean_plain_text proof_status
          val ltx_stmt = format_latex_plain formula
          val tex_content =
            "% AUTO-GENERATED FILE -- DO NOT EDIT BY HAND (GitLab #8088)\n" ^
            "% Entry: " ^ ename ^ " (" ^ c_title ^ ")\n" ^
            "% Kind: " ^ c_status ^ " | Verification: " ^ c_proof ^ "\n" ^
            "% Generator: set_theory_prover/program/mktd1/site/ast_linked_printer.ML via export_MKTD1.ML\n" ^
            "\\ensuremath{" ^ ltx_stmt ^ "}%\n"
          val filename = ename ^ ".tex"
        in
          write_file (ltx_dir ^ "/" ^ filename) tex_content;
          filename
        end
      val written = map emit_one entries_and_asts
      val dir = OS.FileSys.openDir ltx_dir
      fun collect acc =
        case OS.FileSys.readDir dir of
            NONE => acc
          | SOME name => collect (name :: acc)
      val files = collect []
      val _ = OS.FileSys.closeDir dir
      fun retire name =
        if String.isSuffix ".tex" name andalso not (List.exists (fn f => f = name) written) then
          let
            val path = ltx_dir ^ "/" ^ name
            val input = TextIO.openIn path
            val first = TextIO.inputLine input
            val _ = TextIO.closeIn input
          in
            case first of
                SOME line => if String.isPrefix "% AUTO-GENERATED FILE -- DO NOT EDIT BY HAND" line
                             then OS.FileSys.remove path else ()
              | NONE => ()
          end
        else ()
      val _ = List.app retire files
    in
      List.length written
    end

  (* Build-time verification of AST printer across all 4 TargetFormats (#8077, #8088) *)
  (* [WHY] Raises Fail on the first inconsistency; a result value would always be "ok". *)
  fun verify_ast_printer_consistency entries_and_asts : unit =
    let
      fun check_one (((_, title, _, formula, _, _), _), (_, ename, _, _, _)) =
        let
          val u = format_unicode_html_base "" formula
          val l = format_latex_linked_base "" formula
          val a = format_ansii_html_base "" formula
          val p = format_latex_plain formula
        in
          if u = "" orelse l = "" orelse a = "" orelse p = "" then
            raise Fail ("AstLinkedPrinter produced empty output for " ^ ename ^ " (" ^ clean_plain_text title ^ ")")
          else if String.isSubstring "\\href" p then
            raise Fail ("AstLinkedPrinter.format_latex_plain leaked \\href in " ^ ename)
          else ()
        end
    in
      List.app check_one entries_and_asts
    end

end;
