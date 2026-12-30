(* ========================================================================= *)
(* set_theory_prover/program/shared/html/html_common.ML                                  *)
(* Shared SML HTML, Plain-Text, JSON Escaping & File I/O Helpers             *)
(* Used by MKTD1A_html_generator.ML, symbol_pages.ML,                        *)
(* dependent_html_common.ML (MKTD2_html_generator.ML)                       *)
(* and the export scripts export_MKTD{1,2,3}.ML.                             *)
(*                                                                           *)
(* [WHY] De-duplicates string replacement, ANSI/HTML stripping, whitespace   *)
(* normalization, HTML/JSON escaping, and output file writers across the     *)
(* Pure SML documentation and theory database generators (Ticket #8068).     *)
(* [SEE: docs/want/PRESENTATION_RULES.md]                                       *)
(* ========================================================================= *)

(* [WHY] Glyph names (g_esc, c_esc, ...) and HTML functions (htCode, ...) for the strings below. This file is loaded before the
   pedestal libraries, so it loads them itself; shared/libs/unicodedefs.ML is pure constants. *)
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML";
use "shared/html/symbol_systems.ML";
use "shared/html/htmltags.ML";  (* the only place that spells HTML tags *)

(* [WHY] A page or data file that belongs to one system carries the system
   name as a prefix (MKTD1A_outline.html, MKTD3_library.json), never as a postfix, so that the
   internal names are unambiguous. tools/publish_pages.py publishes a page MKTDn_x.html under
   the file MKTDn/MKTDn_x.html with the short URL MKTDn/x.html (a symlink); data files keep the
   full name in generated/. Every such name is built here. *)
fun system_file system rest = system ^ "_" ^ rest;
fun system_index_page system = system_file system "index.html";

(* [WHY] Some pages named only MKTD1A and MKTD3. The systems are listed here
   once, in order (ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE); every page links the
   index pages of the others and of the theories ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath, which have no pedestal. *)
val all_systems = [nameNBGT, nameMKTDS, nameMKTD1A, nameMKTD2, nameMKTD3, nameBASE];
fun other_systems_nav current =
  List.map (fn s => (system_index_page s, s)) (List.filter (fn s => s <> current) (nameZFCT :: all_systems @ [nameROCQ, nameLEAN3, nameLEAN4, nameHOTT, nameDIHOTT, nameANTT, nameHIOBTT, nameCUAGDA, nameSIMPLEXTT,
    nameISABELLE,
    nameMETAMATH]));

(* [WHY] The list of all MKTD1A entries is named here once; every link and file name uses these.
   The page is an index of names (#8217). The logical address entries_page ^ "#" ^ name stands for
   the entry itself: tools/publish_pages.py resolves it to the section page that shows its row. *)
val entries_stem = system_file nameMKTD1A "entries";
val entries_page = entries_stem ^ ".html";

(* [WHY] The look of the generated pages is css/obelisk_pages.css in the site repository
   (by AGENTS.md principle 7, one change in one file). rel_root is the path from the page to
   generated/. *)
fun pages_css_link rel_root =
  htLinkA [htAttr "rel" "stylesheet", htAttr "href" (rel_root ^ "../css/obelisk_pages.css")];
fun formula_display_assets rel_root =
  htLinkA [htAttr "rel" "stylesheet", htAttr "href" (rel_root ^ "../css/formula_display.css")] ^
  "\n  " ^ htScriptA [htAttr "src" (rel_root ^ "../js/formula_display.js"), htFlag "defer"] "";

(* [WHY] (operator, 2026-12-20) Two downloads: SYSTEM.obt is a theory file with its proofs, which
   ./obelisk compile checks; SYSTEM_outline.txt is the outline as text, without proofs, and is not
   checked. A system has the theory file when one exists (theory_file_systems): ZFCT, ROCQ, LEAN3, LEAN4,
   HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath are written as theory files (program/obt/), and MKTD3 is written as one from its
   .mktd3 files (mktd3/theories/library_to_obt.ML). Their outline is the theory file itself, so they
   have no SYSTEM_outline.txt. *)
fun outline_theory_file system = system ^ ".obt";
fun outline_text_file system = system_file (system) "outline.txt";
val theory_file_systems = [nameZFCT, nameMKTD1B, nameROCQ, nameLEAN3, nameLEAN4, nameHOTT, nameDIHOTT, nameANTT, nameHIOBTT, nameCUAGDA, nameSIMPLEXTT,
  nameISABELLE,
  nameMETAMATH,
  nameMKTD3];
fun has_theory_file system = List.exists (fn s => s = system) theory_file_systems;

(* [WHY] (operator, 2026-12-18) An outline is downloadable in every format it has, shown as
   "[mktd3|obt|html|pdf]": first the source in the system's own format, named after the system in
   lower case (operator, 2026-12-20: "[zfct|obt|html|pdf]", "[nbgt|...]", "[mktd1|...]", "[mktd2|...]",
   linked before its generator exists, decision mktd3/outline-downloads): mktd3 the MKTD3 library as one file (library_to_obt.ML), mktd2 its
   MKTD2 records (MKTD2_html_generator.ML); then obt the theory file with its proofs where there is one,
   txt the outline without proofs where the outline is not the theory file, html the outline page as one
   file that works offline, named after the system (operator, 2026-12-20: "MKTD3.html", not
   "outline.html"; tools/outline_standalone.py), pdf the outline page typeset (tools/outline_pdfs.py);
   both in the PDF lane, site paths, not under generated/.
   Links are logical names, relative to generated/. The other outlines (BASE, ROCQ, LEAN3, LEAN4, HoTT,
   AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath) have no source link until the operator names their formats. *)
val outline_source_systems = [nameZFCT, nameNBGT, nameMKTDS, nameMKTD1A, nameMKTD2, nameMKTD3];
(* the files of MKTD1A have the extension .mktd1 (decision mktd1/two-outlines) *)
fun outline_source_format system = if system = nameMKTD1A then "mktd1" else String.map Char.toLower system;
fun outline_source_file system = system ^ "." ^ outline_source_format system;
val outline_mktd2_file = outline_source_file nameMKTD2;
fun outline_formats system =
  (if List.exists (fn s => s = system) outline_source_systems
   then [(outline_source_format system, outline_source_file system)] else []) @
  (if has_theory_file system then [("obt", outline_theory_file system)] else []) @
  (if has_theory_file system then [] else [("txt", outline_text_file system)]) @
  [("html", "../outlines/" ^ system ^ ".html"),
   ("pdf", "../outlines/" ^ system ^ ".pdf")];
fun outline_downloads system =
  "[" ^ String.concatWith "|" (List.map (fn (format, file) =>
    htAA [htAttr "href" file, htFlag "download"] format) (outline_formats system)) ^ "]";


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
   resolves those URLs against the final assistant and page role.
   [WHY] The systems are rendered by independent processes. A generator that
   publishes its own pages writes to the shared site while another one runs, and MKTD2 and MKTD3
   pages are routed with the report MKTD1A publishes. tools/export_site.sh therefore names the stage
   (OBELISK_STAGE_DIR, one per system) and publishes all stages itself, in a fixed order, after
   every generator has finished. A generator run alone makes its stage and publishes it. *)
val given_export_stage : string option =
  case OS.Process.getEnv "OBELISK_STAGE_DIR" of SOME "" => NONE | other => other;

fun page_export_stage () =
  case given_export_stage of
      SOME dir => dir
    | NONE => let val dir = OS.FileSys.tmpName ()
              in OS.FileSys.remove dir; OS.FileSys.mkDir dir; dir end;

fun publish_pages owner stage =
  let fun quote s = "'" ^ String.translate (fn #"'" => "'\"'\"'" | c => str c) s ^ "'"
      val command = String.concatWith " " ["python3 ../tools/publish_pages.py", owner,
                                             quote stage, quote generated_out_dir]
  in if Option.isSome given_export_stage orelse OS.Process.isSuccess (OS.Process.system command) then ()
     else raise Fail ("Page publication failed for " ^ owner ^ "; staging directory: " ^ stage)
  end;

(* [WHY] #8086: every page is written once; copies under a second name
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
  "MKTD3_library.txt", "proofs.txt", "dependent_types.txt",
  "metatheory.txt", "symbols.txt",
  (* parts of MKTD1A_entries.md, entry for entry the same; nothing linked to them *)
  "dependent_types.md", "metatheory.md",
  (* the MKTD3 library in one file, under the former name of its format (#8469) *)
  "MKTD3.nbg",
  "MKTD1A_entries.txt"]
  (* a theory file without proofs, replaced by outline_text_file (2026-12-20) *)
  @ List.map outline_theory_file (List.filter (not o has_theory_file) all_systems)
  (* the outline text of a system whose outline is its theory file *)
  @ List.map outline_text_file theory_file_systems
  (* the library of MKTD3 as Markdown: the theory file and the JSON file have its content *)
  @ ["MKTD3_library.md"];

(* [WHY] The outlines are named after their language; since 2026-12-09 with
   the system as a prefix (system_file above). Every page, link and index entry uses these stems. *)
val outline_mktd1_stem = system_file nameMKTD1A "outline";
val outline_mktd3_stem = system_file nameMKTD3 "outline";
val outline_mktd2_stem = system_file nameMKTD2 "outline";
(* The records of the dependent-type library (MKTD3) and of its strict part (MKTD2). *)
val mktd3_library_stem = system_file nameMKTD3 "library";
val mktd2_library_stem = system_file nameMKTD2 "library";
val mktd2_entries_page = system_file nameMKTD2 "entries.html";
(* [WHY] A row that stands for a family (type or symbol parameters, or a
   sort indexed by a sort) is labelled with its kind and this word: "Thm Schema", "Typ Schema". *)
val schemaWord = "Schema";
(* [WHY] In the outlines a constant or other symbol is declared with the kind
   "Symb" (formerly "Con") and its type at the metalevel; its notation follows as a separate
   command "Notation"; explanations are comments, which start with "#". (Morty, 2026-12-30) A comment, this
   sign included, is green (.ol-comment, the colour halfway between the outline's green and its gray); its links and its
   formulas (.formula) have the colours that they have elsewhere. js/formula_display.js of the site finds the formulas of a
   comment in which none is marked. *)
val symbolWord = "Symb";
val notationWord = "Notation";

(* How a name is written with its arguments: the language of the rows "Notation NAME FORM" (NOTATION.txt,
   section 6). Every form is an instance of the last one, a pattern with one _ for each argument. *)
datatype NotationForm =
    NfSymbol of string                (* symbol "T"          T             no arguments *)
  | NfLetters of string               (* letters "x y"       the letters for variables of this kind *)
  | NfInfix of string                 (* infix "in"          x in y *)
  | NfPrefix of string                (* prefix "~"          ~ x *)
  | NfPostfix of string               (* postfix "set"       x set *)
  | NfCall of string                  (* call "isCard"       isCard(x), F(x, y): the arguments in parentheses *)
  | NfApply of string                 (* apply "isCard"      (isCard x), (F x y): all in parentheses, with spaces *)
  | NfBrackets of string * string     (* brackets "{" "}"    {x, y} *)
  | NfBinder of string                (* binder "!"          !(x : A)(b) *)
  | NfMixfix of string                (* mixfix "_ : _ -> _" *)

fun notation_form form =
  let fun q s = "\"" ^ s ^ "\""
  in case form of
         NfSymbol s => "symbol " ^ q s | NfLetters s => "letters " ^ q s
       | NfInfix s => "infix " ^ q s | NfPrefix s => "prefix " ^ q s | NfPostfix s => "postfix " ^ q s
       | NfCall s => "call " ^ q s | NfApply s => "apply " ^ q s
       | NfBrackets (l, r) => "brackets " ^ q l ^ " " ^ q r
       | NfBinder s => "binder " ^ q s
       | NfMixfix s => "mixfix " ^ q s end;

(* The form of what a printer printed for a name applied to the variables args.
   [WHY] Read off the printer's output, so a row cannot differ from what the pages show. *)
fun notation_form_of (args : string list) (shown : string) : NotationForm =
  let
    val n = size shown
    val shown = if n > 1 andalso String.sub (shown, 0) = #"(" andalso String.sub (shown, n - 1) = #")"
                then String.substring (shown, 1, n - 2) else shown
    val commas = String.concatWith ", " args
    (* what is left of s without this beginning and this end *)
    fun between (l, r) s =
      if String.isPrefix l s andalso String.isSuffix r s andalso size s > size l + size r
      then SOME (String.substring (s, size l, size s - size l - size r)) else NONE
    fun isWord c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
    fun one_piece s = not (Char.contains s #" ") andalso not (Char.contains s #"(")
    fun pattern rest =
      if Substring.isEmpty rest then ""
      else let val (w, rest) = Substring.splitl isWord rest
               val (other, rest) = Substring.splitl (not o isWord) rest
               val w = Substring.string w
           in (if List.exists (fn a => a = w) args then "_" else w) ^ Substring.string other ^ pattern rest end
    fun infixForm () = case args of
        [x, y] => (case between (x ^ " ", " " ^ y) shown of SOME s => if one_piece s then SOME (NfInfix s) else NONE | NONE => NONE)
      | _ => NONE
    fun callForm () = case between ("", "(" ^ commas ^ ")") shown of
        SOME s => if one_piece s then SOME (NfCall s) else NONE | NONE => NONE
    fun bracketForm () = case (String.isSubstring commas shown, Substring.position commas (Substring.full shown)) of
        (true, (l, r)) =>
          let val l = Substring.string l val r = String.extract (Substring.string r, size commas, NONE)
              fun outside s = s <> "" andalso not (List.exists isWord (String.explode s)) andalso one_piece s
          in if outside l andalso outside r then SOME (NfBrackets (l, r)) else NONE end
      | _ => NONE
  in
    case List.mapPartial (fn f => f ()) [infixForm, callForm, bracketForm] of
        form :: _ => form
      | [] => NfMixfix (pattern (Substring.full shown))
  end;
val commentMark = "#";
fun outline_comment_text s = if s = "" then "" else commentMark ^ " " ^ s;
(* body: html *)
fun outline_comment_span body = htSpanA [htAttr "class" "ol-comment"] (commentMark ^ " " ^ body);
fun outline_comment_html s = if s = "" then "" else outline_comment_span (html_escape s);

(* [WHY] (operator, 2026-12-19) Every outline begins with a comment: what the theory is, why it is called so, what
   it is good for, and a link to its official source. The texts are docs/reference/outline_intros.txt. An outline
   without a text there is an error, so a new system cannot be published without one. *)
val outline_intros_file = "../docs/reference/outline_intros.txt";
fun outline_intro system =
  let
    val file = TextIO.openIn outline_intros_file
    val lines = String.fields (fn c => c = #"\n") (TextIO.inputAll file) before TextIO.closeIn file
    fun section [] = raise Fail (outline_intros_file ^ " has no text for " ^ system)
      | section (line :: rest) = if line = "@ " ^ system then body rest else section rest
    and body [] = []
      | body (line :: rest) = if line = "" orelse String.isPrefix "@ " line then [] else line :: body rest
  in section lines end;
fun outline_intro_text system = String.concat (List.map (fn line => outline_comment_text line ^ "\n") (outline_intro system));
fun outline_intro_html system =
  let
    (* the page is shown in a frame of the portal, so an outside page opens in a tab of its own *)
    fun word w = if String.isPrefix "https://" w
                 then htAA [htAttr "href" w, htAttr "target" "_blank", htAttr "rel" "noopener"] w
                 else html_escape w
    fun line s = outline_comment_span (String.concatWith " " (List.map word (String.fields (fn c => c = #" ") s)))
  in String.concat (List.map (fn s => line s ^ "\n") (outline_intro system)) end;

(* The portal supplies the persistent toolbar. The same document remains
   navigable when a reader opens an outline directly. *)
(* numbers: the width of the column of numbers (outline_number_width) *)
fun outline_document (theory, numbers, rows) =
  let
    val title = theory ^ " outline"
    val standalone = htHeaderA [htAttr "class" "outline-heading"]
      (htH1 title ^ htNavA [htAttr "aria-label" "Outline navigation"]
        (htAA [htAttr "href" "../index.html"] "Obelisk home" ^ " &middot; " ^
         outline_downloads theory))
    val head = htMetaA [htAttr "charset" "UTF-8"] ^
      htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1"] ^
      htTitle title ^ pages_css_link "" ^ formula_display_assets ""
  in htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"]
       (htHead head ^ htBodyA [htAttr "class" "outline-page"]
         (standalone ^ htMain (htDivA [htAttr "class" "outline", htAttr "style" ("--numbers: " ^ Int.toString numbers ^ "ch")]
                                   (outline_intro_html theory ^ rows)))) end;


(* Names used in the tables below; the same values as shared/libs/unicodedefs.ML, repeated because
   this file is loaded before the pedestal. *)
val s_if_dep = "if_dep";
val s_te = ("T" ^ g_latin_subscript_small_e);
val st1 = ("t" ^ g_subscript_one);
val st2 = ("t" ^ g_subscript_two);
val s_code = (g_modifier_small_c ^ g_modifier_small_o ^ g_modifier_small_d ^ g_modifier_small_e);

(* Symbol tables shared by MKTD1A_html_generator.ML and dependent_html_common.ML (#8097): one entry per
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
  ("isSet",          "symbols/set-pred.html", "Is a set unary predicate symbol", "\\mathsf{isSet}"),
  (* [WHY] Postfix predicates follow their argument ("c set"); TeX math drops the
     plain space, so the leading thin space keeps "c set" from printing as "cset". *)
  ("set",            "symbols/set-pred.html", "Is a set unary predicate symbol", "\\,\\mathsf{set}"),
  ("proper",         "symbols/proper-pred.html", "Is a proper class unary predicate symbol", "\\,\\mathsf{proper}"),
  ("isTransClass",             "symbols/trans-pred.html", "Transitivity unary predicate symbol", "\\mathrm{isTransClass}"),
  ("isOrdClass",            "symbols/ord-pred.html", "Ordinality unary predicate symbol", "\\mathrm{isOrdClass}"),
  ("ON",             "symbols/on-const.html", "Class of all ordinal sets ON constant", "\\mathbf{ON}"),
  ("Dom",            "symbols/dom-op.html", "Domain unary functional symbol", "\\mathrm{Dom}"),
  ("dom",            "symbols/set-valued-domain-op.html", "Set-valued domain unary functional symbol", "\\mathrm{dom}"),
  ("ran",            "symbols/set-valued-range-op.html", "Set-valued range unary functional symbol", "\\mathrm{ran}"),
  ("IF",             "symbols/class-if-then-else.html", "Conditional between formulas IF-THEN-ELSE-FI", "\\mathbf{IF}"),
  ("CIF",             "symbols/class-if-then-else.html", "Class conditional CIF-THEN-ELSE-FI functional symbol", "\\mathbf{CIF}"),
  ("THEN",           "symbols/class-if-then-else.html", "Class conditional CIF-THEN-ELSE-FI functional symbol", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/class-if-then-else.html", "Class conditional CIF-THEN-ELSE-FI functional symbol", "\\mathbf{ELSE}"),
  ("FI",             "symbols/class-if-then-else.html", "Class conditional CIF-THEN-ELSE-FI functional symbol", "\\mathbf{FI}"),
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
  ("isFunc",         "symbols/func-pred.html", "Function predicate / sort", "\\mathsf{isFunc}"),
  ("semi-singleton", "symbols/semi-singleton-pred.html", "Has at most one element unary predicate symbol", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "symbols/sss-pred.html", "Semi-singleton subset binary predicate symbol", "\\mathsf{sss}"),
  ("isHereditary",     "symbols/hereditary-pred.html", "Is hereditary unary predicate symbol", "\\mathsf{isHereditary}"),
  ("isPowerful",       "symbols/powerful-pred.html", "Is powerful unary predicate symbol", "\\mathsf{isPowerful}"),
  ("isPairful",        "symbols/pairful-pred.html", "Is pairful unary predicate symbol", "\\mathsf{isPairful}"),
  ("isTight",          "symbols/tight-pred.html", "Is tight unary predicate symbol", "\\mathsf{isTight}"),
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
  ("isPureGraph",      "definitions/def_pure_graph.html", "Pure graph predicate isPureGraph(G): every member is an ordered pair of sets", "\\mathrm{isPureGraph}"),
  ("MPaths",         "definitions/def_m_paths.html", "Class MPaths of finite address codes of M-type trees", "\\mathrm{MPaths}"),
  ("MTail",          "definitions/def_m_tail.html", "Subtree MTail(t, c) of an M-type tree after the first letter c", "\\mathrm{MTail}"),
  ("MKeysEnabled", "definitions/def_m_keys_enabled.html", "MKeysEnabled(B, t): every key of the tree t is empty or starts with an enabled letter", "\\mathrm{MKeysEnabled}"),
  ("MInvariant",     "definitions/def_m_invariant.html", "Observation invariant MInvariant(B, X) defining the M-type", "\\mathrm{MInvariant}"),
  ("WType",          "symbols/w-type-op.html", "W-type WType(B) of well-founded trees", "\\mathrm{W}"),
  ("isNatModel",       "symbols/nat-model-pred.html", "Set-theoretic model of natural numbers unary predicate symbol (isNatModel)", "\\mathsf{isNatModel}"),
  ("isIndClass",            "symbols/ind-pred.html", "Is successor-inductive (Peano-inductive) unary predicate symbol", "\\mathrm{isIndClass}"),
  ("isCard",           "symbols/card-pred.html", "Is a cardinal unary predicate symbol", "\\mathrm{isCard}"),
  ("class-preuniverse",    "symbols/class-preuniverse-pred.html", "Class satisfying the five preuniverse closure conditions", "\\text{class-preuniverse}"),
  ("class-universe",       "symbols/class-universe-pred.html", "Class-preuniverse containing omega", "\\text{class-universe}"),
  ("universe",       "symbols/universe-pred.html", "Is a Grothendieck/Tarski universe unary predicate symbol", "\\mathsf{universe}"),
  ("isLimitOrd",       "symbols/limit-ord-pred.html", "Successor-closed ordinal class", "\\mathrm{isLimitOrd}"),
  ("isNonemptyLimitOrd", "definitions/def_nonempty_limit_ordinal_class.html", "Nonempty successor-closed ordinal class", "\\mathrm{isNonemptyLimitOrd}"),
  ("TaggedElement", "definitions/def_tagged_element.html", "Tagged element at a coordinate", "\\mathrm{TaggedElement}"),
  ("isClassList", "definitions/def_class_lists.html", "Finite marker list of classes", "\\mathrm{isClassList}"),
  ("IdentityClassFunction", "definitions/def_identity_class_function.html", "Identity class function on all sets", "\\mathrm{IdentityClassFunction}"),
  ("ClassSum", "definitions/def_class_sum.html", "The disjoint sum of two classes", "\\mathrm{ClassSum}"),
  ("ClassProduct", "definitions/def_class_product.html", "The product of two classes: the pairs (a, b) with a in A and b in B", "\\mathrm{ClassProduct}"),
  ("OneBranch", "definitions/def_one_branch.html", "OneBranch(c): the function on set1 with value c", "\\mathrm{OneBranch}"),
  ("TwoBranches", "definitions/def_two_branches.html", "TwoBranches(c, d): the function on set2 with values c and d", "\\mathrm{TwoBranches}"),
  ("StateRelations", "definitions/def_state_relations.html", "StateRelations(S): the relations on the class S of states", "\\mathrm{StateRelations}"),
  ("ProgramLabels", "definitions/def_program_labels.html", "ProgramLabels(S): the labels of the nodes of programs", "\\mathrm{ProgramLabels}"),
  ("LabelBranches", "definitions/def_label_branches.html", "LabelBranches(l): the branches below a node with label l", "\\mathrm{LabelBranches}"),
  ("ProgramSignature", "definitions/def_program_signature.html", "ProgramSignature(S): the labels of programs with their branches", "\\mathrm{ProgramSignature}"),
  ("Programs", "definitions/def_programs.html", "Programs(S): the programs on the states S, as trees", "\\mathrm{Programs}"),
  ("StepProgram", "definitions/def_step_program.html", "StepProgram(r): the program that makes one step of the relation r", "\\mathrm{StepProgram}"),
  ("SequenceProgram", "definitions/def_sequence_program.html", "SequenceProgram(c, d): first c, then d", "\\mathrm{SequenceProgram}"),
  ("IfProgram", "definitions/def_if_program.html", "IfProgram(b, c, d): if b then c else d", "\\mathrm{IfProgram}"),
  ("WhileProgram", "definitions/def_while_program.html", "WhileProgram(b, c): while b do c", "\\mathrm{WhileProgram}"),
  ("RelationComposition", "definitions/def_relation_composition.html", "RelationComposition(p, q): first p, then q", "\\mathrm{RelationComposition}"),
  ("RelationChoice", "definitions/def_relation_choice.html", "RelationChoice(b, p, q): p from the states in b, q from the others", "\\mathrm{RelationChoice}"),
  ("LoopClosed", "definitions/def_loop_closed.html", "LoopClosed(S, b, p, R): R is closed under the steps of the loop", "\\mathrm{LoopClosed}"),
  ("LoopRelation", "definitions/def_loop_relation.html", "LoopRelation(S, b, p): the least relation closed under the steps of the loop", "\\mathrm{LoopRelation}"),
  ("IdentityRelation", "definitions/def_identity_relation.html", "IdentityRelation(S): the pairs (s, s) with s in S", "\\mathrm{IdentityRelation}"),
  ("Outcomes", "definitions/def_outcomes.html", "Outcomes(p, s): the states t with (s, t) in p", "\\mathrm{Outcomes}"),
  ("ProgramStep", "definitions/def_program_step.html", "ProgramStep(S, l, k): the relation of a node with label l, from the relations k below it", "\\mathrm{ProgramStep}"),
  ("ProgramAlgebra", "definitions/def_program_algebra.html", "ProgramAlgebra(S): the function that sends (l, k) to ProgramStep(S, l, k)", "\\mathrm{ProgramAlgebra}"),
  ("Sem", "definitions/def_program_semantics.html", "Sem(S): the function that sends each program to its relation on states", "\\mathrm{Sem}"),
  ("SkipProgram", "definitions/def_skip_program.html", "SkipProgram(S): the program that does not change the state", "\\mathrm{SkipProgram}"),
  ("BranchSignature", "definitions/def_branch_signature.html", "BranchSignature(L): the labels in L with their branches", "\\mathrm{BranchSignature}"),
  ("LabelledTrees", "definitions/def_labelled_trees.html", "LabelledTrees(L): the trees with labels in L", "\\mathrm{LabelledTrees}"),
  ("TreeRecursion", "definitions/def_tree_recursion.html", "TreeRecursion(L, X, a): the function from these trees to X with the step a", "\\mathrm{TreeRecursion}"),
  ("States", "definitions/def_states.html", "States(N): the functions from the names N to the natural numbers", "\\mathrm{States}"),
  ("ExpressionLabels", "definitions/def_expression_labels.html", "ExpressionLabels(N): the labels of the nodes of expressions", "\\mathrm{ExpressionLabels}"),
  ("Expressions", "definitions/def_expressions.html", "Expressions(N): the expressions with variables in N, as trees", "\\mathrm{Expressions}"),
  ("VariableExpression", "definitions/def_variable_expression.html", "VariableExpression(x): the variable x", "\\mathrm{VariableExpression}"),
  ("NumeralExpression", "definitions/def_numeral_expression.html", "NumeralExpression(n): the natural number n", "\\mathrm{NumeralExpression}"),
  ("SumExpression", "definitions/def_sum_expression.html", "SumExpression(e, f): the expression e + f", "\\mathrm{SumExpression}"),
  ("ExpressionStep", "definitions/def_expression_step.html", "ExpressionStep(s, l, k): the value of a node with label l, from the values k below it", "\\mathrm{ExpressionStep}"),
  ("ExpressionAlgebra", "definitions/def_expression_algebra.html", "ExpressionAlgebra(s): the function that sends (l, k) to ExpressionStep(s, l, k)", "\\mathrm{ExpressionAlgebra}"),
  ("ExpressionValue", "definitions/def_expression_value.html", "ExpressionValue(N, s): the function that sends each expression to its value in the state s", "\\mathrm{ExpressionValue}"),
  ("ConditionLabels", "definitions/def_condition_labels.html", "ConditionLabels(N): the labels of the nodes of conditions", "\\mathrm{ConditionLabels}"),
  ("Conditions", "definitions/def_conditions.html", "Conditions(N): the conditions with variables in N, as trees", "\\mathrm{Conditions}"),
  ("EqualityCondition", "definitions/def_equality_condition.html", "EqualityCondition(e, f): the condition e = f", "\\mathrm{EqualityCondition}"),
  ("NegatedCondition", "definitions/def_negated_condition.html", "NegatedCondition(b): the condition not b", "\\mathrm{NegatedCondition}"),
  ("ConditionStep", "definitions/def_condition_step.html", "ConditionStep(N, s, l, k): the truth value of a node with label l, from the truth values k below it", "\\mathrm{ConditionStep}"),
  ("ConditionAlgebra", "definitions/def_condition_algebra.html", "ConditionAlgebra(N, s): the function that sends (l, k) to ConditionStep(N, s, l, k)", "\\mathrm{ConditionAlgebra}"),
  ("ConditionValue", "definitions/def_condition_value.html", "ConditionValue(N, s): the function that sends each condition to its truth value in the state s", "\\mathrm{ConditionValue}"),
  ("Updated", "definitions/def_updated.html", "Updated(s, x, n): the state s with the value n for x", "\\mathrm{Updated}"),
  ("AssignmentRelation", "definitions/def_assignment_relation.html", "AssignmentRelation(N, x, e): the pairs of a state and the state after x := e", "\\mathrm{AssignmentRelation}"),
  ("AssignmentProgram", "definitions/def_assignment_program.html", "AssignmentProgram(N, x, e): the program x := e", "\\mathrm{AssignmentProgram}"),
  ("TrueStates", "definitions/def_true_states.html", "TrueStates(N, b): the states in which the condition b is true", "\\mathrm{TrueStates}"),
  ("IfZeroProgram", "definitions/def_if_zero_program.html", "IfZeroProgram(N, x, y): if x = 0 then y := 1 else y := 2", "\\mathrm{IfZeroProgram}"),
  ("HoareTriple", "definitions/def_hoare_triple.html", "HoareTriple(S, P, c, Q): every end state of c started in P is in Q", "\\mathrm{HoareTriple}"),
  ("Substitutions", "definitions/def_substitutions.html", "Substitutions: the maps s : omega -> omega with s(0) = 0 and s(1) = 1", "\\mathrm{Substitutions}"),
  ("CubeSizes", "definitions/def_cube_sizes.html", "CubeSizes: the natural numbers that contain 0 and 1", "\\mathrm{CubeSizes}"),
  ("Cut", "definitions/def_cut.html", "Cut(n): keeps the coordinates below n and sends the others to 0", "\\mathrm{Cut}"),
  ("Walls", "definitions/def_walls.html", "Walls(n): the pairs (j, c) of a direction j below n and an end c", "\\mathrm{Walls}"),
  ("OpenBox", "definitions/def_open_box.html", "OpenBox(n, w): the substitutions that lie on a wall other than w", "\\mathrm{OpenBox}"),
  ("HasSize", "definitions/def_has_size.html", "HasSize(A, n, x): the cube x uses only the coordinates below n", "\\mathrm{HasSize}"),
  ("MovesCompose", "definitions/def_moves_compose.html", "MovesCompose(X, A): moving a cube of X by s and then by t is moving it by their composite", "\\mathrm{MovesCompose}"),
  ("SubstitutionAction", "definitions/def_substitution_action.html", "SubstitutionAction(X, A): A lets the substitutions act on the cubes of X", "\\mathrm{SubstitutionAction}"),
  ("CubicalSet", "definitions/def_cubical_set.html", "CubicalSet(X, A): X is a class of cubes on which A lets the substitutions act", "\\mathrm{CubicalSet}"),
  ("BoxContents", "definitions/def_box_contents.html", "BoxContents(X, A, n, w, b): b puts cubes of X on the open box, in agreement with the action", "\\mathrm{BoxContents}"),
  ("BoxIn", "definitions/def_box_in.html", "BoxIn(X, A, n, w, b): b is the contents of an open box of cubes of X", "\\mathrm{BoxIn}"),
  ("HasWalls", "definitions/def_has_walls.html", "HasWalls(A, n, w, b, x): on the open box the cube x has the walls b", "\\mathrm{HasWalls}"),
  ("Filler", "definitions/def_filler.html", "Filler(X, A, n, w, b, x): the cube x has the walls b on the open box", "\\mathrm{Filler}"),
  ("KanComplex", "definitions/def_kan_complex.html", "KanComplex(X, A): a cubical set in which every open box has a filler", "\\mathrm{KanComplex}"),
  ("CubeOnBox", "definitions/def_cube_on_box.html", "CubeOnBox(A, n, w, x): the walls of x other than w", "\\mathrm{CubeOnBox}"),
  ("PathOfCubes", "definitions/def_path_of_cubes.html", "PathOfCubes(X, A, n, x, y, z): z leads from x to y in the direction n", "\\mathrm{PathOfCubes}"),
  ("JoinLaw", "definitions/def_join_law.html", "JoinLaw(A, n, w, b, x, y, s, z): z is the value at s of the box with the ends x and y and the walls b", "\\mathrm{JoinLaw}"),
  ("TwoFillers", "definitions/def_two_fillers.html", "TwoFillers(X, A, n, w, b, x, y): x and y are fillers of the box b", "\\mathrm{TwoFillers}"),
  ("Join", "definitions/def_join.html", "Join(A, n, w, b, x, y): the box with the ends x and y and the old walls b", "\\mathrm{Join}"),
  ("GivenCube", "definitions/def_given_cube.html", "GivenCube(k): the cube k of the given cubical set, in the free Kan complex", "\\mathrm{GivenCube}"),
  ("FillCube", "definitions/def_fill_cube.html", "FillCube(n, w, b, s): the filler of the box b moved by s, as a new cube", "\\mathrm{FillCube}"),
  ("MovedFiller", "definitions/def_moved_filler.html", "MovedFiller(n, w, b, s): b(s) on the box, and FillCube(n, w, b, s) off the box", "\\mathrm{MovedFiller}"),
  ("FreeAction", "definitions/def_free_action.html", "FreeAction(A): the action of the substitutions on the free Kan complex", "\\mathrm{FreeAction}"),
  ("NewCube", "definitions/def_new_cube.html", "NewCube(X, A, n, w, b, s): a box with contents b in X, and a substitution s of the coordinates below n", "\\mathrm{NewCube}"),
  ("FreeClosed", "definitions/def_free_closed.html", "FreeClosed(K, A, X): X has the cubes of K and the moved fillers of its boxes", "\\mathrm{FreeClosed}"),
  ("FreeKan", "definitions/def_free_kan.html", "FreeKan(K, A): the least class with the cubes of K and the moved fillers of its boxes", "\\mathrm{FreeKan}"),
  ("CubicalMap", "definitions/def_cubical_map.html", "CubicalMap(K, A, Y, B, f): f sends cubes to cubes and agrees with the actions", "\\mathrm{CubicalMap}"),
  ("ImageOfBox", "definitions/def_image_of_box.html", "ImageOfBox(n, u, b, g): the contents b of a box, sent through g", "\\mathrm{ImageOfBox}"),
  ("FillerChoice", "definitions/def_filler_choice.html", "FillerChoice(Y, B, c): c gives a filler of every box of Y", "\\mathrm{FillerChoice}"),
  ("PreservesFillers", "definitions/def_preserves_fillers.html", "PreservesFillers(K, A, Y, B, c, g): g sends added fillers to the fillers chosen by c", "\\mathrm{PreservesFillers}"),
  ("FreeExtension", "definitions/def_free_extension.html", "FreeExtension(K, A, Y, B, f, c, g): g extends f and sends new fillers to the fillers chosen by c", "\\mathrm{FreeExtension}"),
  ("RelatedBox", "definitions/def_related_box.html", "RelatedBox(Y, B, R, n, w, b, d): R relates the box b to the box d of Y, wall by wall", "\\mathrm{RelatedBox}"),
  ("LiftedBox", "definitions/def_lifted_box.html", "LiftedBox(K, A, Y, B, R, n, w, b, d, s): a new cube, with a box d of Y related to its box b by R", "\\mathrm{LiftedBox}"),
  ("GivenValue", "definitions/def_given_value.html", "GivenValue(K, f, p): p is a pair of a given cube k and its image f(k)", "\\mathrm{GivenValue}"),
  ("FilledValue", "definitions/def_filled_value.html", "FilledValue(K, A, Y, B, c, R, p): p is a pair of a new cube and the chosen filler of the related box, moved in the same way", "\\mathrm{FilledValue}"),
  ("ExtensionClosed", "definitions/def_extension_closed.html", "ExtensionClosed(K, A, Y, B, f, c, R): R relates given cubes and new fillers to their images", "\\mathrm{ExtensionClosed}"),
  ("Extension", "definitions/def_extension.html", "Extension(K, A, Y, B, f, c): the least relation closed under the steps of the extension", "\\mathrm{Extension}"),
  ("ExtensionData", "definitions/def_extension_data.html", "ExtensionData(K, A, Y, B, f, c): f is a cubical map from K to Y, and c chooses the fillers of the boxes of Y", "\\mathrm{ExtensionData}"),
  ("UniquelyRelated", "definitions/def_uniquely_related.html", "UniquelyRelated(X, R): the members of X that R relates to exactly one z", "\\mathrm{UniquelyRelated}"),
  ("ChosenFiller", "definitions/def_chosen_filler.html", "ChosenFiller(Y, B, a): a filler of the box a = ((n, w), b), chosen by the choice operator", "\\mathrm{ChosenFiller}"),
  ("ChosenFillers", "definitions/def_chosen_fillers.html", "ChosenFillers(Y, B): the function that sends a box to its chosen filler", "\\mathrm{ChosenFillers}"),
  ("PointAction", "definitions/def_point_action.html", "PointAction: every substitution leaves the point set0 where it is", "\\mathrm{PointAction}"),
  ("ShiftMap", "definitions/def_shift_map.html", "ShiftMap: moves every direction up by one and keeps the ends 0 and 1", "\\mathrm{ShiftMap}"),
  ("Prepend", "definitions/def_prepend.html", "Prepend(v, s): sends the direction 2 to v and the shifted coordinates as s does", "\\mathrm{Prepend}"),
  ("LiftedMap", "definitions/def_lifted_map.html", "LiftedMap(s): s on the shifted coordinates, with the direction 2 kept", "\\mathrm{LiftedMap}"),
  ("AtEnd", "definitions/def_at_end.html", "AtEnd(v): puts v for the direction 2 and moves the other directions back", "\\mathrm{AtEnd}"),
  ("LiftedWall", "definitions/def_lifted_wall.html", "LiftedWall(w): the wall w = (j, c) with its direction moved up by one", "\\mathrm{LiftedWall}"),
  ("NoWall", "definitions/def_no_wall.html", "NoWall: a pair that is no wall of any cube", "\\mathrm{NoWall}"),
  ("WallAbove", "definitions/def_wall_above.html", "WallAbove(n, u, v): v is the wall over u, one size larger", "\\mathrm{WallAbove}"),
  ("TubeValue", "definitions/def_tube_value.html", "TubeValue(A, o, d, x, y, s): the cube that the tube has at s", "\\mathrm{TubeValue}"),
  ("Tube", "definitions/def_tube.html", "Tube(A, b, o, d, x, y): the box b with the paths d on its sides and the ends x and y", "\\mathrm{Tube}"),
  ("PathFamily", "definitions/def_path_family.html", "PathFamily(X, A, n, u, d): d puts a path on every place of the open box, in agreement with the action", "\\mathrm{PathFamily}"),
  ("FitsEnd", "definitions/def_fits_end.html", "FitsEnd(X, A, n, u, d, e, x): the cube x has the walls that the paths d have at their end e", "\\mathrm{FitsEnd}"),
  ("TubeData", "definitions/def_tube_data.html", "TubeData(X, A, n, v, u, d, x, y): the paths d and the cubes x and y at their ends fit together", "\\mathrm{TubeData}"),
  ("FillsTube", "definitions/def_fills_tube.html", "FillsTube(X, A, n, v, u, d, x, y, z): z is a filler of the tube around d with the ends x and y", "\\mathrm{FillsTube}"),
  ("StillPoint", "definitions/def_still_point.html", "StillPoint(X, A, a): every substitution leaves the cube a of X where it is", "\\mathrm{StillPoint}"),
  ("PathsTo", "definitions/def_paths_to.html", "PathsTo(X, A, a): the cubes of X that are a at the end 1 of the direction 2", "\\mathrm{PathsTo}"),
  ("PathAction", "definitions/def_path_action.html", "PathAction(A): the action of the substitutions on the cubes of paths", "\\mathrm{PathAction}"),
  ("StartMap", "definitions/def_start_map.html", "StartMap(A): sends each path to its start", "\\mathrm{StartMap}"),
  ("Contraction", "definitions/def_contraction.html", "Contraction(X, A, a, h): h sends each cube x to a path from x to the point a", "\\mathrm{Contraction}"),
  ("FreePathBox", "definitions/def_free_path_box.html", "FreePathBox(K, A, a, n, w, d): d is the contents of a box of paths to the point a", "\\mathrm{FreePathBox}"),
  ("FillerStartsAt", "definitions/def_filler_starts_at.html", "FillerStartsAt(K, A, a, n, w, d, x, z): z is a filler of the box d of paths, and it starts at x", "\\mathrm{FillerStartsAt}"),
  ("PathFillerFrom", "definitions/def_path_filler_from.html", "PathFillerFrom(A, a, n, w, d, x): the filler of the box d of paths to a, with the cube x at the start", "\\mathrm{PathFillerFrom}"),
  ("PathFiller", "definitions/def_path_filler.html", "PathFiller(A, a, n, w, d): the filler of the box d of paths to a, with an added filler at the start", "\\mathrm{PathFiller}"),
  ("PathFillers", "definitions/def_path_fillers.html", "PathFillers(A, a): the function that sends a box of paths to a to its path filler", "\\mathrm{PathFillers}"),
  ("ContractsInFree", "definitions/def_contracts_in_free.html", "ContractsInFree(K, A, a, f): f sends each given cube to a path to a, in the free Kan complex", "\\mathrm{ContractsInFree}"),
  ("FreeContraction", "definitions/def_free_contraction.html", "FreeContraction(K, A, a, f): sends every cube of the free Kan complex to a path to a, as f does for the given cubes", "\\mathrm{FreeContraction}"),
  ("ContractedCubes", "definitions/def_contracted_cubes.html", "ContractedCubes(K, A, a, f): the cubes x that FreeContraction(K, A, a, f) sends to a path that starts at x", "\\mathrm{ContractedCubes}"),
  ("Chain", "definitions/def_chain.html", "Chain: the points (l, k) of the paths from l to l + 1, for all natural numbers l", "\\mathrm{Chain}"),
  ("ChainPoint", "definitions/def_chain_point.html", "ChainPoint(l, m): the point of the path l at the coordinate m", "\\mathrm{ChainPoint}"),
  ("ChainAction", "definitions/def_chain_action.html", "ChainAction: a substitution moves the coordinate of a point of the chain", "\\mathrm{ChainAction}"),
  ("ChainSquare", "definitions/def_chain_square.html", "ChainSquare(l, p): a square with the path l, the path p from l to 0, and the constant path at 0", "\\mathrm{ChainSquare}"),
  ("NextPath", "definitions/def_next_path.html", "NextPath(l, p): the path from l + 1 to 0 that the square over the path l gives", "\\mathrm{NextPath}"),
  ("PathToBase", "definitions/def_path_to_base.html", "PathToBase(l, p): p is a path from the point l of the chain to the point 0", "\\mathrm{PathToBase}"),
  ("SquareToBase", "definitions/def_square_to_base.html", "SquareToBase(l, p, q): q is a square over the path l of the chain that contracts it to the point 0, with the side p", "\\mathrm{SquareToBase}"),
  ("ChainPaths", "definitions/def_chain_paths.html", "ChainPaths: the function that sends l to a path from l to 0", "\\mathrm{ChainPaths}"),
  ("ChainContraction", "definitions/def_chain_contraction.html", "ChainContraction: sends each point of the chain to a path from it to 0", "\\mathrm{ChainContraction}"),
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
  ("isLimitCard", "definitions/def_limit_cardinal.html", "A limit cardinal: a nonempty cardinal that is not a successor cardinal", "\\mathrm{isLimitCard}"),
  ("Functions", "definitions/def_functions_class.html", "The class of functions from a class X to a class A", "\\mathrm{Functions}"),
  ("Cofinality", "definitions/def_cofinality.html", "The cofinality of an ordinal", "\\mathrm{Cofinality}"),
  ("isIndexedUnionClosed", "symbols/indexed-union-closed-pred.html", "Indexed-union closure unary predicate symbol", "\\mathrm{isIndexedUnionClosed}"),
  ("isVStageSequence",     "symbols/v-stage-laws-pred.html", "Von Neumann cumulative hierarchy recursion laws predicate symbol", "\\mathrm{isVStageSequence}"),
  ("VStageGraph",    "symbols/v-stage-graph-const.html", "Canonical von Neumann cumulative hierarchy graph constant", "\\mathrm{VStageGraph}"),
  ("SetRankLaws",    "symbols/set-rank-laws-pred.html", "Mirimanoff-von Neumann set rank recursion laws binary predicate symbol", "\\mathrm{SetRankLaws}"),
  ("SetRankGraph",   "symbols/set-rank-graph-const.html", "Canonical Mirimanoff-von Neumann set rank graph constant", "\\mathrm{SetRankGraph}"),
  ("Restrict",       "symbols/restrict-op.html", "Domain restriction binary functional symbol Restrict(F, A)", "\\mathrm{Restrict}"),
  ("Succ", "definitions/def_successor.html", "Successor Succ(a) = a u {a}", "\\mathrm{Succ}"),
  ("TotalOn", "definitions/def_total_on.html", "TotalOn(f, A): f has a pair (x, y) for every x in A", "\\mathrm{TotalOn}"),
  ("isSingleValued", "definitions/def_single_valued.html", "isSingleValued(f): f has at most one pair (x, y) for each x", "\\mathrm{isSingleValued}"),
  ("MapsInto", "definitions/def_maps_into.html", "MapsInto(F, A, U): F(x) is in U for every x in A", "\\mathrm{MapsInto}"),
  ("FamEqOver", "definitions/def_family_equality_over.html", "FamEqOver(F, G, A): F and G agree on A", "\\mathrm{FamEqOver}"),
  ("FamEq", "definitions/def_family_equality.html", "FamEq(F, G): F and G have the same domain and agree on it", "\\mathrm{FamEq}"),
  ("FamInOver", "definitions/def_family_membership_over.html", "FamInOver(F, G, A): F(x) belongs to G(x) for every x in A", "\\mathrm{FamInOver}"),
  ("FamIn", "definitions/def_family_membership.html", "FamIn(F, G): F and G have the same domain, and F(x) belongs to G(x) for every x in it", "\\mathrm{FamIn}"),
  ("GraphAgree", "definitions/def_graph_agreement.html", "GraphAgree(g, h): if g and h have the same value at pr1(z), then z is an element of both or of neither", "\\mathrm{GraphAgree}"),
  ("RecursionLaw", "definitions/def_recursion_law.html", "Recursion law RecursionLaw(F, G, A): F(B) = G(Restrict(F, B)) for every B in A", "\\mathrm{RecursionLaw}"),
  ("ApproxOn", "definitions/def_approximation_on.html", "ApproxOn(G, f, A): f is a G-approximation with domain A", "\\mathrm{ApproxOn}"),
  ("RecSolution", "definitions/def_recursion_solution.html", "RecSolution(G, F): F is a global G-recursion class-function on ON", "\\mathrm{RecSolution}"),
  ("MCoalgHom", "definitions/def_m_coalgebra_hom.html", "MCoalgHom(B, X, a, s, h): h is a coalgebra homomorphism from (X, a, s) into MType(B)", "\\mathrm{MCoalgHom}"),
  ("WRecursionLaw", "definitions/def_w_recursion_law.html", "WRecursionLaw(B, X, a, h): h satisfies the law of recursion on WType(B) for the algebra a on X", "\\mathrm{WRecursionLaw}"),
  ("WAlgHom", "definitions/def_w_algebra_hom.html", "WAlgHom(B, X, a, h): h is an algebra homomorphism from WType(B) to (X, a)", "\\mathrm{WAlgHom}"),
  ("isAlephSequence", "definitions/def_aleph_sequence.html", "isAlephSequence(A): A(b) is the b-th infinite cardinal for every ordinal b", "\\mathrm{isAlephSequence}"),
  ("isInaccessible", "definitions/def_inaccessible.html", "isInaccessible(k): k is a strongly inaccessible cardinal", "\\mathrm{isInaccessible}"),
  ("OneBitLonger", "definitions/def_one_bit_longer.html", "OneBitLonger(N): the pairs (b, n) of a bit b and a list n in N", "\\mathrm{OneBitLonger}"),
  ("isNameClosed", "definitions/def_name_closed.html", "isNameClosed(N): N contains the empty name and is closed under adding a character of 8 bits", "\\mathrm{isNameClosed}"),
  ("NameCodes", "definitions/def_name_codes.html", "NameCodes: the lists of bits of names", "\\mathrm{NameCodes}"),
  ("VariableCodes", "definitions/def_variable_codes.html", "VariableCodes: the codes (8, n) of class variables", "\\mathrm{VariableCodes}"),
  ("UnaryClosed", "definitions/def_unary_closed.html", "UnaryClosed(k, A, R): R contains the codes with tag k and one part in A", "\\mathrm{UnaryClosed}"),
  ("BinaryClosed", "definitions/def_binary_closed.html", "BinaryClosed(k, A, B, R): R contains the codes with tag k and parts in A and B", "\\mathrm{BinaryClosed}"),
  ("TernaryClosed", "definitions/def_ternary_closed.html", "TernaryClosed(k, A, B, C, R): R contains the codes with tag k and parts in A, B and C", "\\mathrm{TernaryClosed}"),
  ("ConnectiveClosed", "definitions/def_connective_closed.html", "ConnectiveClosed(F, R): R contains the codes built by a connective from parts in F", "\\mathrm{ConnectiveClosed}"),
  ("AtomClosed", "definitions/def_atom_closed.html", "AtomClosed(T, L, R): R contains the codes of atomic formulas with terms in T and lists in L", "\\mathrm{AtomClosed}"),
  ("ListClosed", "definitions/def_list_closed.html", "ListClosed(T, L, R): R contains the empty list and the lists with first member in T and rest in L", "\\mathrm{ListClosed}"),
  ("FormulaBinderClosed", "definitions/def_formula_binder_closed.html", "FormulaBinderClosed(T, F): F is closed under the codes of formulas that bind a variable", "\\mathrm{FormulaBinderClosed}"),
  ("TermBinderClosed", "definitions/def_term_binder_closed.html", "TermBinderClosed(T, F): T is closed under the codes of class terms that bind a variable", "\\mathrm{TermBinderClosed}"),
  ("SyntaxClosed", "definitions/def_syntax_closed.html", "SyntaxClosed(T, F, L): T, F, L are closed under the formation of codes of terms, formulas and lists of terms", "\\mathrm{SyntaxClosed}"),
  ("TermCodes", "definitions/def_term_codes.html", "TermCodes: the codes of class terms", "\\mathrm{TermCodes}"),
  ("FormulaCodes", "definitions/def_formula_codes.html", "FormulaCodes: the codes of formulas", "\\mathrm{FormulaCodes}"),
  ("ArgumentCodes", "definitions/def_argument_codes.html", "ArgumentCodes: the lists of codes of class terms", "\\mathrm{ArgumentCodes}"),
  ("OtherNameClosed", "definitions/def_other_name_closed.html", "OtherNameClosed(k, x, R): R contains the codes with tag k of the variables other than x", "\\mathrm{OtherNameClosed}"),
  ("NotFreeBinderClosed", "definitions/def_not_free_binder_closed.html", "NotFreeBinderClosed(k, x, R): the rule for a name x that is not free behind the binder with tag k", "\\mathrm{NotFreeBinderClosed}"),
  ("NotFreeNamedBinderClosed", "definitions/def_not_free_named_binder_closed.html", "NotFreeNamedBinderClosed(k, x, R): the rule for a name x that is not free behind a defined binder", "\\mathrm{NotFreeNamedBinderClosed}"),
  ("NotFreeBindingClosed", "definitions/def_not_free_binding_closed.html", "NotFreeBindingClosed(k, x, V, S, R): the rule for a name x that is not free in a let or an explicit substitution", "\\mathrm{NotFreeBindingClosed}"),
  ("NotFreeFormulaBinderClosed", "definitions/def_not_free_formula_binder_closed.html", "NotFreeFormulaBinderClosed(x, R): the rules for a name x that is not free, for formulas that bind a variable", "\\mathrm{NotFreeFormulaBinderClosed}"),
  ("NotFreeTermBinderClosed", "definitions/def_not_free_term_binder_closed.html", "NotFreeTermBinderClosed(x, R): the rules for a name x that is not free, for class terms that bind a variable", "\\mathrm{NotFreeTermBinderClosed}"),
  ("NotFreeClosed", "definitions/def_not_free_closed.html", "NotFreeClosed(x, R): R is closed under the rules for codes in which the name x is not free", "\\mathrm{NotFreeClosed}"),
  ("NotFreeCodes", "definitions/def_not_free_codes.html", "NotFreeCodes(x): the codes in which the name x is not free", "\\mathrm{NotFreeCodes}"),
  ("RelatedIn", "definitions/def_related_in.html", "RelatedIn(R, A, p, q): p and q are in A and R relates p to q", "\\mathrm{RelatedIn}"),
  ("TaggedRelated", "definitions/def_tagged_related.html", "TaggedRelated(R, k, c, d): R relates the codes with tag k and contents c and d", "\\mathrm{TaggedRelated}"),
  ("NullaryCompatible", "definitions/def_nullary_compatible.html", "NullaryCompatible(k, R): R relates the code with tag k and no parts to itself", "\\mathrm{NullaryCompatible}"),
  ("UnaryCompatible", "definitions/def_unary_compatible.html", "UnaryCompatible(k, A, R): the former with tag k and one part in A is compatible with R", "\\mathrm{UnaryCompatible}"),
  ("BinaryCompatible", "definitions/def_binary_compatible.html", "BinaryCompatible(k, A, B, R): the former with tag k and parts in A and B is compatible with R", "\\mathrm{BinaryCompatible}"),
  ("TernaryCompatible", "definitions/def_ternary_compatible.html", "TernaryCompatible(k, A, B, C, R): the former with tag k and parts in A, B and C is compatible with R", "\\mathrm{TernaryCompatible}"),
  ("isConnectiveCompatible", "definitions/def_connective_compatible.html", "isConnectiveCompatible(R): the connectives on codes are compatible with R", "\\mathrm{isConnectiveCompatible}"),
  ("VariableSubstitution", "definitions/def_variable_substitution.html", "VariableSubstitution(k, x, s, S, R): R relates the variable x to s and every other variable to itself", "\\mathrm{VariableSubstitution}"),
  ("SymbolCompatible", "definitions/def_symbol_compatible.html", "SymbolCompatible(k, R): the defined symbols with tag k are compatible with R", "\\mathrm{SymbolCompatible}"),
  ("isListCompatible", "definitions/def_list_compatible.html", "isListCompatible(R): the lists of codes of terms are compatible with R", "\\mathrm{isListCompatible}"),
  ("ScopeSubstitution", "definitions/def_scope_substitution.html", "ScopeSubstitution(x, s, y, A, p, q, R): q in A is p in A with s for x in the scope of the name y, by R and without capture", "\\mathrm{ScopeSubstitution}"),
  ("BinderCompatible", "definitions/def_binder_compatible.html", "BinderCompatible(k, x, s, R): the rule for putting s for x behind the binder with tag k", "\\mathrm{BinderCompatible}"),
  ("NamedBinderCompatible", "definitions/def_named_binder_compatible.html", "NamedBinderCompatible(k, x, s, R): the rule for putting s for x behind a defined binder", "\\mathrm{NamedBinderCompatible}"),
  ("BindingCompatible", "definitions/def_binding_compatible.html", "BindingCompatible(k, x, s, V, S, R): the rule for putting s for x in a let or an explicit substitution", "\\mathrm{BindingCompatible}"),
  ("FormulaBinderCompatible", "definitions/def_formula_binder_compatible.html", "FormulaBinderCompatible(x, s, R): the rules for putting s for x in formulas that bind a variable", "\\mathrm{FormulaBinderCompatible}"),
  ("TermBinderCompatible", "definitions/def_term_binder_compatible.html", "TermBinderCompatible(x, s, R): the rules for putting s for x in class terms that bind a variable", "\\mathrm{TermBinderCompatible}"),
  ("SubstitutionClosed", "definitions/def_substitution_closed.html", "SubstitutionClosed(x, s, R): R is closed under the rules for putting s for the name x in a code", "\\mathrm{SubstitutionClosed}"),
  ("SubstitutionPairs", "definitions/def_substitution_pairs.html", "SubstitutionPairs(x, s): the pairs (c, d) where d is c with s put for the name x", "\\mathrm{SubstitutionPairs}"),
  ("isContextClosed", "definitions/def_context_closed.html", "isContextClosed(R): R contains the empty list and is closed under adding the code of a formula", "\\mathrm{isContextClosed}"),
  ("ContextCodes", "definitions/def_context_codes.html", "ContextCodes: the lists of codes of formulas", "\\mathrm{ContextCodes}"),
  ("SequentCodes", "definitions/def_sequent_codes.html", "SequentCodes: the pairs of the code of a context and the code of a formula", "\\mathrm{SequentCodes}"),
  ("ContextMemberClosed", "definitions/def_context_member_closed.html", "ContextMemberClosed(R): R is closed under the rules for a formula in a context", "\\mathrm{ContextMemberClosed}"),
  ("ContextMemberPairs", "definitions/def_context_member_pairs.html", "ContextMemberPairs: the pairs (p, g) with the formula p in the context g", "\\mathrm{ContextMemberPairs}"),
  ("ContextInclusion", "definitions/def_context_inclusion.html", "ContextInclusion(g, h): every formula of the context g is in the context h", "\\mathrm{ContextInclusion}"),
  ("ImplicationCode", "definitions/def_implication_code.html", "ImplicationCode(p, q): code of an implication", "\\mathrm{ImplicationCode}"),
  ("AssumptionRule", "definitions/def_assumption_rule.html", "AssumptionRule(R): rule for sequents: an assumption", "\\mathrm{AssumptionRule}"),
  ("InclusionRule", "definitions/def_inclusion_rule.html", "InclusionRule(R): rule for sequents: a larger context", "\\mathrm{InclusionRule}"),
  ("DetachmentRule", "definitions/def_detachment_rule.html", "DetachmentRule(R): rule for sequents: modus ponens", "\\mathrm{DetachmentRule}"),
  ("DischargeRule", "definitions/def_discharge_rule.html", "DischargeRule(R): rule for sequents: discharge of an assumption", "\\mathrm{DischargeRule}"),
  ("PropositionalRules", "definitions/def_propositional_rules.html", "PropositionalRules(R): classes of sequents closed under the four propositional rules", "\\mathrm{PropositionalRules}"),
  ("UniversalCode", "definitions/def_universal_code.html", "UniversalCode(x, p): code of a universally quantified formula", "\\mathrm{UniversalCode}"),
  ("ExistentialCode", "definitions/def_existential_code.html", "ExistentialCode(x, p): code of an existentially quantified formula", "\\mathrm{ExistentialCode}"),
  ("NotFreeInContext", "definitions/def_not_free_in_context.html", "NotFreeInContext(y, g): a name that is not free in a context", "\\mathrm{NotFreeInContext}"),
  ("TermInstance", "definitions/def_term_instance.html", "TermInstance(x, s, p, q): an instance of a formula at a term", "\\mathrm{TermInstance}"),
  ("FreshInstance", "definitions/def_fresh_instance.html", "FreshInstance(x, y, p, q): an instance of a formula at a new name", "\\mathrm{FreshInstance}"),
  ("InstanceRule", "definitions/def_instance_rule.html", "InstanceRule(R): rule for sequents: an instance of a universal formula", "\\mathrm{InstanceRule}"),
  ("GeneralizationRule", "definitions/def_generalization_rule.html", "GeneralizationRule(R): rule for sequents: a universal formula", "\\mathrm{GeneralizationRule}"),
  ("WitnessRule", "definitions/def_witness_rule.html", "WitnessRule(R): rule for sequents: a witness", "\\mathrm{WitnessRule}"),
  ("ChoiceOfNameRule", "definitions/def_choice_of_name_rule.html", "ChoiceOfNameRule(R): rule for sequents: use of an existential formula", "\\mathrm{ChoiceOfNameRule}"),
  ("QuantifierRules", "definitions/def_quantifier_rules.html", "QuantifierRules(R): classes of sequents closed under the four quantifier rules", "\\mathrm{QuantifierRules}"),
  ("NegationCode", "definitions/def_negation_code.html", "NegationCode(p): code of a negation", "\\mathrm{NegationCode}"),
  ("ConjunctionCode", "definitions/def_conjunction_code.html", "ConjunctionCode(p, q): code of a conjunction", "\\mathrm{ConjunctionCode}"),
  ("EmptyConjunctionCode", "definitions/def_empty_conjunction_code.html", "EmptyConjunctionCode: code of the conjunction of no formulas", "\\mathrm{EmptyConjunctionCode}"),
  ("EmptyDisjunctionCode", "definitions/def_empty_disjunction_code.html", "EmptyDisjunctionCode: code of the disjunction of no formulas", "\\mathrm{EmptyDisjunctionCode}"),
  ("DisjunctionCode", "definitions/def_disjunction_code.html", "DisjunctionCode(p, q): code of a disjunction", "\\mathrm{DisjunctionCode}"),
  ("BiconditionalCode", "definitions/def_biconditional_code.html", "BiconditionalCode(p, q): code of a biconditional", "\\mathrm{BiconditionalCode}"),
  ("FalsityCode", "definitions/def_falsity_code.html", "FalsityCode: code of the false formula", "\\mathrm{FalsityCode}"),
  ("TruthCode", "definitions/def_truth_code.html", "TruthCode: code of the true formula", "\\mathrm{TruthCode}"),
  ("ImplicationAxiom", "definitions/def_implication_axiom.html", "ImplicationAxiom(z): codes of the axioms for implication", "\\mathrm{ImplicationAxiom}"),
  ("ConjunctionAxiom", "definitions/def_conjunction_axiom.html", "ConjunctionAxiom(z): codes of the axioms for conjunction", "\\mathrm{ConjunctionAxiom}"),
  ("DisjunctionAxiom", "definitions/def_disjunction_axiom.html", "DisjunctionAxiom(z): codes of the axioms for disjunction", "\\mathrm{DisjunctionAxiom}"),
  ("NegationAxiom", "definitions/def_negation_axiom.html", "NegationAxiom(z): codes of the axioms for negation, falsity and truth", "\\mathrm{NegationAxiom}"),
  ("BiconditionalAxiom", "definitions/def_biconditional_axiom.html", "BiconditionalAxiom(z): codes of the axioms for the biconditional", "\\mathrm{BiconditionalAxiom}"),
  ("PropositionalAxiom", "definitions/def_propositional_axiom.html", "PropositionalAxiom(z): codes of the axioms for the connectives", "\\mathrm{PropositionalAxiom}"),
  ("SethoodName", "definitions/def_sethood_name.html", "SethoodName: code of the name of the predicate 'is a set'", "\\mathrm{SethoodName}"),
  ("EqualityName", "definitions/def_equality_name.html", "EqualityName: code of the name of the equality of classes", "\\mathrm{EqualityName}"),
  ("VariableCode", "definitions/def_variable_code.html", "VariableCode(x): code of the variable with the name x", "\\mathrm{VariableCode}"),
  ("MembershipCode", "definitions/def_membership_code.html", "MembershipCode(s, t): code of the formula that says that s is a member of t", "\\mathrm{MembershipCode}"),
  ("SethoodCode", "definitions/def_sethood_code.html", "SethoodCode(s): code of the formula that says that s is a set", "\\mathrm{SethoodCode}"),
  ("EqualityCode", "definitions/def_equality_code.html", "EqualityCode(s, t): code of the formula that says that the classes s and t are equal", "\\mathrm{EqualityCode}"),
  ("ComprehensionCode", "definitions/def_comprehension_code.html", "ComprehensionCode(x, p): code of the class of the sets x with p", "\\mathrm{ComprehensionCode}"),
  ("EpsilonCode", "definitions/def_epsilon_code.html", "EpsilonCode(x, p): code of a chosen set x with p", "\\mathrm{EpsilonCode}"),
  ("ClassEpsilonCode", "definitions/def_class_epsilon_code.html", "ClassEpsilonCode(x, p): code of a chosen class x with p", "\\mathrm{ClassEpsilonCode}"),
  ("FormulaSubstitutionCode", "definitions/def_formula_substitution_code.html", "FormulaSubstitutionCode(x, s, p): code of the formula p with an explicit substitution of s for x", "\\mathrm{FormulaSubstitutionCode}"),
  ("TermSubstitutionCode", "definitions/def_term_substitution_code.html", "TermSubstitutionCode(x, s, t): code of the term t with an explicit substitution of s for x", "\\mathrm{TermSubstitutionCode}"),
  ("FormulaLetCode", "definitions/def_formula_let_code.html", "FormulaLetCode(x, s, p): code of the formula: let x = s in p", "\\mathrm{FormulaLetCode}"),
  ("TermLetCode", "definitions/def_term_let_code.html", "TermLetCode(x, s, t): code of the term: let x = s in t", "\\mathrm{TermLetCode}"),
  ("ConditionalCode", "definitions/def_conditional_code.html", "ConditionalCode(p, s, t): code of the term: if p then s else t", "\\mathrm{ConditionalCode}"),
  ("FreshForTerms", "definitions/def_fresh_for_terms.html", "FreshForTerms(y, s, t): a name that is not free in two terms", "\\mathrm{FreshForTerms}"),
  ("ComprehensionAxiom", "definitions/def_comprehension_axiom.html", "ComprehensionAxiom(z): codes of the axioms for comprehension", "\\mathrm{ComprehensionAxiom}"),
  ("ChoiceAxiom", "definitions/def_choice_axiom.html", "ChoiceAxiom(z): codes of the axioms for the chosen set and the chosen class", "\\mathrm{ChoiceAxiom}"),
  ("FormulaSubstitutionAxiom", "definitions/def_formula_substitution_axiom.html", "FormulaSubstitutionAxiom(z): codes of the axioms for an explicit substitution in a formula", "\\mathrm{FormulaSubstitutionAxiom}"),
  ("TermSubstitutionAxiom", "definitions/def_term_substitution_axiom.html", "TermSubstitutionAxiom(z): codes of the axioms for an explicit substitution in a term", "\\mathrm{TermSubstitutionAxiom}"),
  ("FormulaLetAxiom", "definitions/def_formula_let_axiom.html", "FormulaLetAxiom(z): codes of the axioms for let in a formula", "\\mathrm{FormulaLetAxiom}"),
  ("TermLetAxiom", "definitions/def_term_let_axiom.html", "TermLetAxiom(z): codes of the axioms for let in a term", "\\mathrm{TermLetAxiom}"),
  ("ConditionalAxiom", "definitions/def_conditional_axiom.html", "ConditionalAxiom(z): codes of the axioms for the conditional term", "\\mathrm{ConditionalAxiom}"),
  ("Bit0", "definitions/def_bit_0.html", "Bit0(n): the bit 0 in front of a list", "\\mathrm{Bit0}"),
  ("Bit1", "definitions/def_bit_1.html", "Bit1(n): the bit 1 in front of a list", "\\mathrm{Bit1}"),
  ("Bits00", "definitions/def_bits_00.html", "Bits00(n): the bits 0, 0 in front of a list", "\\mathrm{Bits00}"),
  ("Bits01", "definitions/def_bits_01.html", "Bits01(n): the bits 0, 1 in front of a list", "\\mathrm{Bits01}"),
  ("Bits10", "definitions/def_bits_10.html", "Bits10(n): the bits 1, 0 in front of a list", "\\mathrm{Bits10}"),
  ("Bits11", "definitions/def_bits_11.html", "Bits11(n): the bits 1, 1 in front of a list", "\\mathrm{Bits11}"),
  ("Bits0000", "definitions/def_bits_0000.html", "Bits0000(n): the bits 0, 0, 0, 0 in front of a list", "\\mathrm{Bits0000}"),
  ("Bits0001", "definitions/def_bits_0001.html", "Bits0001(n): the bits 0, 0, 0, 1 in front of a list", "\\mathrm{Bits0001}"),
  ("Bits0010", "definitions/def_bits_0010.html", "Bits0010(n): the bits 0, 0, 1, 0 in front of a list", "\\mathrm{Bits0010}"),
  ("Bits0011", "definitions/def_bits_0011.html", "Bits0011(n): the bits 0, 0, 1, 1 in front of a list", "\\mathrm{Bits0011}"),
  ("Bits0100", "definitions/def_bits_0100.html", "Bits0100(n): the bits 0, 1, 0, 0 in front of a list", "\\mathrm{Bits0100}"),
  ("Bits0101", "definitions/def_bits_0101.html", "Bits0101(n): the bits 0, 1, 0, 1 in front of a list", "\\mathrm{Bits0101}"),
  ("Bits0110", "definitions/def_bits_0110.html", "Bits0110(n): the bits 0, 1, 1, 0 in front of a list", "\\mathrm{Bits0110}"),
  ("Bits0111", "definitions/def_bits_0111.html", "Bits0111(n): the bits 0, 1, 1, 1 in front of a list", "\\mathrm{Bits0111}"),
  ("Bits1000", "definitions/def_bits_1000.html", "Bits1000(n): the bits 1, 0, 0, 0 in front of a list", "\\mathrm{Bits1000}"),
  ("Bits1001", "definitions/def_bits_1001.html", "Bits1001(n): the bits 1, 0, 0, 1 in front of a list", "\\mathrm{Bits1001}"),
  ("Bits1010", "definitions/def_bits_1010.html", "Bits1010(n): the bits 1, 0, 1, 0 in front of a list", "\\mathrm{Bits1010}"),
  ("Bits1011", "definitions/def_bits_1011.html", "Bits1011(n): the bits 1, 0, 1, 1 in front of a list", "\\mathrm{Bits1011}"),
  ("Bits1100", "definitions/def_bits_1100.html", "Bits1100(n): the bits 1, 1, 0, 0 in front of a list", "\\mathrm{Bits1100}"),
  ("Bits1101", "definitions/def_bits_1101.html", "Bits1101(n): the bits 1, 1, 0, 1 in front of a list", "\\mathrm{Bits1101}"),
  ("Bits1110", "definitions/def_bits_1110.html", "Bits1110(n): the bits 1, 1, 1, 0 in front of a list", "\\mathrm{Bits1110}"),
  ("Bits1111", "definitions/def_bits_1111.html", "Bits1111(n): the bits 1, 1, 1, 1 in front of a list", "\\mathrm{Bits1111}"),
  ("AtMostOneName", "definitions/def_at_most_one_name.html", "AtMostOneName: code of the name of the binder AtMostOne", "\\mathrm{AtMostOneName}"),
  ("ExistsUniqueName", "definitions/def_exists_unique_name.html", "ExistsUniqueName: code of the name of the binder ExistsUnique", "\\mathrm{ExistsUniqueName}"),
  ("DescriptionName", "definitions/def_description_name.html", "DescriptionName: code of the name of the binder Description", "\\mathrm{DescriptionName}"),
  ("AtMostOneCode", "definitions/def_at_most_one_code.html", "AtMostOneCode(x, p): code of the formula that says that at most one x has p", "\\mathrm{AtMostOneCode}"),
  ("ExistsUniqueCode", "definitions/def_exists_unique_code.html", "ExistsUniqueCode(x, p): code of the formula that says that exactly one x has p", "\\mathrm{ExistsUniqueCode}"),
  ("DescriptionCode", "definitions/def_description_code.html", "DescriptionCode(x, p): code of the term for the only x with p", "\\mathrm{DescriptionCode}"),
  ("AtMostOneAxiom", "definitions/def_at_most_one_axiom.html", "AtMostOneAxiom(z): codes of the defining axioms of the binder AtMostOne", "\\mathrm{AtMostOneAxiom}"),
  ("ExistsUniqueAxiom", "definitions/def_exists_unique_axiom.html", "ExistsUniqueAxiom(z): codes of the defining axioms of the binder ExistsUnique", "\\mathrm{ExistsUniqueAxiom}"),
  ("DescriptionAxiom", "definitions/def_description_axiom.html", "DescriptionAxiom(z): codes of the defining axioms of the binder Description", "\\mathrm{DescriptionAxiom}"),
  ("LogicalAxiom", "definitions/def_logical_axiom.html", "LogicalAxiom(z): codes of the axioms with a letter for a formula or a term", "\\mathrm{LogicalAxiom}"),
  ("AxiomRule", "definitions/def_axiom_rule.html", "AxiomRule(D, R): rule for sequents: an axiom", "\\mathrm{AxiomRule}"),
  ("DerivationRules", "definitions/def_derivation_rules.html", "DerivationRules(D, R): classes of sequents closed under all rules", "\\mathrm{DerivationRules}"),
  ("DerivableSequents", "definitions/def_derivable_sequents.html", "DerivableSequents(D): codes of the derivable sequents", "\\mathrm{DerivableSequents}"),
  ("Provable", "definitions/def_provable.html", "Provable(D, p): provability on codes", "\\mathrm{Provable}"),
  ("EmptySetCode", "definitions/def_empty_set_code.html", "EmptySetCode: code of the term for the empty set", "\\mathrm{EmptySetCode}"),
  ("NumeralCode", "definitions/def_numeral_code.html", "NumeralCode(n): code of the numeral with the digits n", "\\mathrm{NumeralCode}"),
  ("PairCode", "definitions/def_pair_code.html", "PairCode(s, t): code of the pair of the terms s and t", "\\mathrm{PairCode}"),
  ("hasNumeralCodes1To6", "definitions/def_numeral_codes_1_to_6.html", "hasNumeralCodes1To6(R): classes with the code terms of set1 to set6", "\\mathrm{hasNumeralCodes1To6}"),
  ("hasNumeralCodes7To11", "definitions/def_numeral_codes_7_to_11.html", "hasNumeralCodes7To11(R): classes with the code terms of set7 to set11", "\\mathrm{hasNumeralCodes7To11}"),
  ("hasNumeralCodes12To16", "definitions/def_numeral_codes_12_to_16.html", "hasNumeralCodes12To16(R): classes with the code terms of set12 to set16", "\\mathrm{hasNumeralCodes12To16}"),
  ("hasNumeralCodes17To21", "definitions/def_numeral_codes_17_to_21.html", "hasNumeralCodes17To21(R): classes with the code terms of set17 to set21", "\\mathrm{hasNumeralCodes17To21}"),
  ("hasNumeralCodes22To26", "definitions/def_numeral_codes_22_to_26.html", "hasNumeralCodes22To26(R): classes with the code terms of set22 to set26", "\\mathrm{hasNumeralCodes22To26}"),
  ("isCodeTermClosed", "definitions/def_code_term_closed.html", "isCodeTermClosed(R): classes closed under the rules for code terms", "\\mathrm{isCodeTermClosed}"),
  ("CodeTermPairs", "definitions/def_code_term_pairs.html", "CodeTermPairs: the pairs (c, t) with t the code of the term that denotes c", "\\mathrm{CodeTermPairs}"),
  ("CodeImage", "definitions/def_code_image.html", "CodeImage(x, s, K, a, b): a and b are codes in K, and putting s for x takes a to b", "\\mathrm{CodeImage}"),
  ("NameCodesCode", "definitions/def_name_codes_code.html", "NameCodesCode: code of the class term NameCodes", "\\mathrm{NameCodesCode}"),
  ("VariableCodesCode", "definitions/def_variable_codes_code.html", "VariableCodesCode: code of the class term VariableCodes", "\\mathrm{VariableCodesCode}"),
  ("TermCodesCode", "definitions/def_term_codes_code.html", "TermCodesCode: code of the class term TermCodes", "\\mathrm{TermCodesCode}"),
  ("FormulaCodesCode", "definitions/def_formula_codes_code.html", "FormulaCodesCode: code of the class term FormulaCodes", "\\mathrm{FormulaCodesCode}"),
  ("ArgumentCodesCode", "definitions/def_argument_codes_code.html", "ArgumentCodesCode: code of the class term ArgumentCodes", "\\mathrm{ArgumentCodesCode}"),
  ("OneBitLongerCode", "definitions/def_one_bit_longer_code.html", "OneBitLongerCode(t): code of the class term OneBitLonger(N)", "\\mathrm{OneBitLongerCode}"),
  ("isClosedTermCode", "definitions/def_closed_term_code.html", "isClosedTermCode(t): code of a term in which no name is free", "\\mathrm{isClosedTermCode}"),
  ("InclusionCode", "definitions/def_inclusion_code.html", "InclusionCode(a, b): code of the formula that every member of a is a member of b", "\\mathrm{InclusionCode}"),
  ("PairStepCode", "definitions/def_pair_step_code.html", "PairStepCode(a, b, r): code of the formula that a class contains the pairs", "\\mathrm{PairStepCode}"),
  ("UnaryStepCode", "definitions/def_unary_step_code.html", "UnaryStepCode(k, a, r): code of the formula for a formation step with one part", "\\mathrm{UnaryStepCode}"),
  ("BinaryStepCode", "definitions/def_binary_step_code.html", "BinaryStepCode(k, a, b, r): code of the formula for a formation step with two parts", "\\mathrm{BinaryStepCode}"),
  ("TernaryStepAtCode", "definitions/def_ternary_step_at_code.html", "TernaryStepAtCode(k, a, b, c, r, s, t, u): code of the formula for a formation step with three given parts", "\\mathrm{TernaryStepAtCode}"),
  ("DerivesTernaryStep", "definitions/def_derives_ternary_step.html", "DerivesTernaryStep(D, k, a, b, c, r): a formation step with three parts is provable", "\\mathrm{DerivesTernaryStep}"),
  ("TernaryStepCode", "definitions/def_ternary_step_code.html", "TernaryStepCode(k, a, b, c, r): code of the formula for a formation step with three parts", "\\mathrm{TernaryStepCode}"),
  ("BitStepCode", "definitions/def_bit_step_code.html", "BitStepCode: code of the formula about one bit more", "\\mathrm{BitStepCode}"),
  ("DerivesMember", "definitions/def_derives_member.html", "DerivesMember(D, c, r): provable membership of a set in a class", "\\mathrm{DerivesMember}"),
  ("DerivesNameSteps", "definitions/def_derives_name_steps.html", "DerivesNameSteps(D): the steps for names are provable", "\\mathrm{DerivesNameSteps}"),
  ("DerivesVariableSteps", "definitions/def_derives_variable_steps.html", "DerivesVariableSteps(D): the steps for variables are provable", "\\mathrm{DerivesVariableSteps}"),
  ("DerivesNegationSteps", "definitions/def_derives_negation_steps.html", "DerivesNegationSteps(D): the formation steps for falsity, truth, the empty conjunction, the empty disjunction and negations are provable", "\\mathrm{DerivesNegationSteps}"),
  ("DerivesConnectiveSteps", "definitions/def_derives_connective_steps.html", "DerivesConnectiveSteps(D): the formation steps for implications, conjunctions, disjunctions and biconditionals are provable", "\\mathrm{DerivesConnectiveSteps}"),
  ("DerivesQuantifierSteps", "definitions/def_derives_quantifier_steps.html", "DerivesQuantifierSteps(D): the formation steps for membership, formula variables and the two quantifiers are provable", "\\mathrm{DerivesQuantifierSteps}"),
  ("DerivesPredicateSteps", "definitions/def_derives_predicate_steps.html", "DerivesPredicateSteps(D): the formation steps for predicate symbols, defined binders of formulas and conditional formulas are provable", "\\mathrm{DerivesPredicateSteps}"),
  ("DerivesFormulaBindingSteps", "definitions/def_derives_formula_binding_steps.html", "DerivesFormulaBindingSteps(D): the formation steps for explicit substitution and let in formulas are provable", "\\mathrm{DerivesFormulaBindingSteps}"),
  ("DerivesComprehensionSteps", "definitions/def_derives_comprehension_steps.html", "DerivesComprehensionSteps(D): the formation steps for variables, comprehensions and the two epsilon terms are provable", "\\mathrm{DerivesComprehensionSteps}"),
  ("DerivesOperatorSteps", "definitions/def_derives_operator_steps.html", "DerivesOperatorSteps(D): the formation steps for operator symbols, defined binders of terms and conditional terms are provable", "\\mathrm{DerivesOperatorSteps}"),
  ("DerivesTermBindingSteps", "definitions/def_derives_term_binding_steps.html", "DerivesTermBindingSteps(D): the formation steps for explicit substitution and let in terms are provable", "\\mathrm{DerivesTermBindingSteps}"),
  ("DerivesArgumentSteps", "definitions/def_derives_argument_steps.html", "DerivesArgumentSteps(D): the formation steps for the empty list of terms and a list with one term more are provable", "\\mathrm{DerivesArgumentSteps}"),
  ("DerivesSyntaxSteps", "definitions/def_derives_syntax_steps.html", "DerivesSyntaxSteps(D): all formation steps are provable", "\\mathrm{DerivesSyntaxSteps}"),
  ("isBitListClosed", "definitions/def_bit_list_closed.html", "isBitListClosed(R): classes closed under one bit more", "\\mathrm{isBitListClosed}"),
  ("BitLists", "definitions/def_bit_lists.html", "BitLists: lists of bits", "\\mathrm{BitLists}"),
  ("PairNotEmptyCode", "definitions/def_pair_not_empty_code.html", "PairNotEmptyCode: code of the formula that a pair is not empty", "\\mathrm{PairNotEmptyCode}"),
  ("EmptyNotPairCode", "definitions/def_empty_not_pair_code.html", "EmptyNotPairCode: code of the formula that the empty set is no pair", "\\mathrm{EmptyNotPairCode}"),
  ("FirstPartsDifferCode", "definitions/def_first_parts_differ_code.html", "FirstPartsDifferCode: code of the formula that pairs with different first parts differ", "\\mathrm{FirstPartsDifferCode}"),
  ("SecondPartsDifferCode", "definitions/def_second_parts_differ_code.html", "SecondPartsDifferCode: code of the formula that pairs with different second parts differ", "\\mathrm{SecondPartsDifferCode}"),
  ("DerivesPairFacts", "definitions/def_derives_pair_facts.html", "DerivesPairFacts(D): the facts about pairs are provable", "\\mathrm{DerivesPairFacts}"),
  ("DerivesUnequal", "definitions/def_derives_unequal.html", "DerivesUnequal(D, c, d): provable inequality of two sets", "\\mathrm{DerivesUnequal}"),
  ("NotFreeCodesCode", "definitions/def_not_free_codes_code.html", "NotFreeCodesCode(t): code of the class term NotFreeCodes(x)", "\\mathrm{NotFreeCodesCode}"),
  ("SubstitutionPairsCode", "definitions/def_substitution_pairs_code.html", "SubstitutionPairsCode(t, u): code of the class term SubstitutionPairs(x, s)", "\\mathrm{SubstitutionPairsCode}"),
  ("LetterXCode", "definitions/def_letter_x_code.html", "LetterXCode: code of the variable x", "\\mathrm{LetterXCode}"),
  ("LetterYCode", "definitions/def_letter_y_code.html", "LetterYCode: code of the variable y", "\\mathrm{LetterYCode}"),
  ("LetterSCode", "definitions/def_letter_s_code.html", "LetterSCode: code of the variable s", "\\mathrm{LetterSCode}"),
  ("LetterPCode", "definitions/def_letter_p_code.html", "LetterPCode: code of the variable p", "\\mathrm{LetterPCode}"),
  ("LetterQCode", "definitions/def_letter_q_code.html", "LetterQCode: code of the variable q", "\\mathrm{LetterQCode}"),
  ("LetterUCode", "definitions/def_letter_u_code.html", "LetterUCode: code of the variable u", "\\mathrm{LetterUCode}"),
  ("LetterVCode", "definitions/def_letter_v_code.html", "LetterVCode: code of the variable v", "\\mathrm{LetterVCode}"),
  ("LetterACode", "definitions/def_letter_a_code.html", "LetterACode: code of the variable a", "\\mathrm{LetterACode}"),
  ("LetterBCode", "definitions/def_letter_b_code.html", "LetterBCode: code of the variable b", "\\mathrm{LetterBCode}"),
  ("ForAllVariableCode", "definitions/def_for_all_variable_code.html", "ForAllVariableCode(v, p): code of a formula with a universal quantifier, from the code of its variable", "\\mathrm{ForAllVariableCode}"),
  ("BoundVariableCode", "definitions/def_bound_variable_code.html", "BoundVariableCode(t): code term of a bound variable, from the code term of its name", "\\mathrm{BoundVariableCode}"),
  ("ScopeName", "definitions/def_scope_name.html", "ScopeName: name of the symbol ScopeSubstitution", "\\mathrm{ScopeName}"),
  ("ScopeCode", "definitions/def_scope_code.html", "ScopeCode(x, s, y, a, p, q): code of a formula with the symbol ScopeSubstitution", "\\mathrm{ScopeCode}"),
  ("IfRelatedCode", "definitions/def_if_related_code.html", "IfRelatedCode(a, p, q, u): code of a formula with a premise about a substitution pair", "\\mathrm{IfRelatedCode}"),
  ("IfNotFreeCode", "definitions/def_if_not_free_code.html", "IfNotFreeCode(a, p, u): code of a formula with a premise that x is not free", "\\mathrm{IfNotFreeCode}"),
  ("NotFreeNullaryStepCode", "definitions/def_not_free_nullary_step_code.html", "NotFreeNullaryStepCode(k): code of the formula that x is not free in codes without parts", "\\mathrm{NotFreeNullaryStepCode}"),
  ("NotFreeUnaryStepCode", "definitions/def_not_free_unary_step_code.html", "NotFreeUnaryStepCode(k, a): code of the formula that x is not free in codes with one part", "\\mathrm{NotFreeUnaryStepCode}"),
  ("NotFreeBinaryStepCode", "definitions/def_not_free_binary_step_code.html", "NotFreeBinaryStepCode(k, a, b): code of the formula that x is not free in codes with two parts", "\\mathrm{NotFreeBinaryStepCode}"),
  ("NotFreeTernaryStepCode", "definitions/def_not_free_ternary_step_code.html", "NotFreeTernaryStepCode(k, a, b, c): code of the formula that x is not free in codes with three parts", "\\mathrm{NotFreeTernaryStepCode}"),
  ("NotFreeSymbolStepCode", "definitions/def_not_free_symbol_step_code.html", "NotFreeSymbolStepCode(k, a): code of the formula that x is not free in codes of a symbol with a list of arguments", "\\mathrm{NotFreeSymbolStepCode}"),
  ("NotFreeVariableStepCode", "definitions/def_not_free_variable_step_code.html", "NotFreeVariableStepCode(k): code of the formula that x is not free in the codes of variables other than x", "\\mathrm{NotFreeVariableStepCode}"),
  ("NotFreeListStepCode", "definitions/def_not_free_list_step_code.html", "NotFreeListStepCode(a, b): code of the formula that x is not free in lists of terms", "\\mathrm{NotFreeListStepCode}"),
  ("NotFreeBinderStepCode", "definitions/def_not_free_binder_step_code.html", "NotFreeBinderStepCode(k, a): code of the formula that x is not free in codes with a bound variable", "\\mathrm{NotFreeBinderStepCode}"),
  ("NotFreeNamedBinderStepCode", "definitions/def_not_free_named_binder_step_code.html", "NotFreeNamedBinderStepCode(k, a): code of the formula that x is not free in codes of defined binders", "\\mathrm{NotFreeNamedBinderStepCode}"),
  ("NotFreeBindingStepCode", "definitions/def_not_free_binding_step_code.html", "NotFreeBindingStepCode(k, a, b): code of the formula that x is not free in codes of let and explicit substitution", "\\mathrm{NotFreeBindingStepCode}"),
  ("OwnBinderStepCode", "definitions/def_own_binder_step_code.html", "OwnBinderStepCode(k, a): code of the formula that x is not free in codes with a bound variable that bind x", "\\mathrm{OwnBinderStepCode}"),
  ("OwnNamedBinderStepCode", "definitions/def_own_named_binder_step_code.html", "OwnNamedBinderStepCode(k, a): code of the formula that x is not free in codes of defined binders that bind x", "\\mathrm{OwnNamedBinderStepCode}"),
  ("OwnBindingStepCode", "definitions/def_own_binding_step_code.html", "OwnBindingStepCode(k, a, b): code of the formula that x is not free in codes of let and explicit substitution that bind x", "\\mathrm{OwnBindingStepCode}"),
  ("SubstitutionNullaryStepCode", "definitions/def_substitution_nullary_step_code.html", "SubstitutionNullaryStepCode(k): code of the formula for a substitution in codes without parts", "\\mathrm{SubstitutionNullaryStepCode}"),
  ("SubstitutionUnaryStepCode", "definitions/def_substitution_unary_step_code.html", "SubstitutionUnaryStepCode(k, a): code of the formula for a substitution in codes with one part", "\\mathrm{SubstitutionUnaryStepCode}"),
  ("SubstitutionBinaryStepCode", "definitions/def_substitution_binary_step_code.html", "SubstitutionBinaryStepCode(k, a, b): code of the formula for a substitution in codes with two parts", "\\mathrm{SubstitutionBinaryStepCode}"),
  ("SubstitutionTernaryStepCode", "definitions/def_substitution_ternary_step_code.html", "SubstitutionTernaryStepCode(k, a, b, c): code of the formula for a substitution in codes with three parts", "\\mathrm{SubstitutionTernaryStepCode}"),
  ("SubstitutionSymbolStepCode", "definitions/def_substitution_symbol_step_code.html", "SubstitutionSymbolStepCode(k, a): code of the formula for a substitution in codes of a symbol with a list of arguments", "\\mathrm{SubstitutionSymbolStepCode}"),
  ("SubstitutionVariableStepCode", "definitions/def_substitution_variable_step_code.html", "SubstitutionVariableStepCode(k): code of the formula for a substitution in the codes of variables other than x", "\\mathrm{SubstitutionVariableStepCode}"),
  ("SubstitutionListStepCode", "definitions/def_substitution_list_step_code.html", "SubstitutionListStepCode(a, b): code of the formula for a substitution in lists of terms", "\\mathrm{SubstitutionListStepCode}"),
  ("SubstitutionBinderStepCode", "definitions/def_substitution_binder_step_code.html", "SubstitutionBinderStepCode(k, a): code of the formula for a substitution in codes with a bound variable", "\\mathrm{SubstitutionBinderStepCode}"),
  ("SubstitutionNamedBinderStepCode", "definitions/def_substitution_named_binder_step_code.html", "SubstitutionNamedBinderStepCode(k, a): code of the formula for a substitution in codes of defined binders", "\\mathrm{SubstitutionNamedBinderStepCode}"),
  ("SubstitutionBindingStepCode", "definitions/def_substitution_binding_step_code.html", "SubstitutionBindingStepCode(k, a, b): code of the formula for a substitution in codes of let and explicit substitution", "\\mathrm{SubstitutionBindingStepCode}"),
  ("OwnVariableStepCode", "definitions/def_own_variable_step_code.html", "OwnVariableStepCode(k, a): code of the formula that x becomes s", "\\mathrm{OwnVariableStepCode}"),
  ("BoundScopeCode", "definitions/def_bound_scope_code.html", "BoundScopeCode: code of the formula for a substitution below the binder of x", "\\mathrm{BoundScopeCode}"),
  ("PartScopeCode", "definitions/def_part_scope_code.html", "PartScopeCode: code of the formula for a substitution where x is not free", "\\mathrm{PartScopeCode}"),
  ("ValueScopeCode", "definitions/def_value_scope_code.html", "ValueScopeCode: code of the formula for a substitution without capture", "\\mathrm{ValueScopeCode}"),
  ("DerivesNotFreeNegationSteps", "definitions/def_derives_not_free_negation_steps.html", "DerivesNotFreeNegationSteps(D): the formulas that x is not free are provable: falsity, truth, the empty conjunction, the empty disjunction and negations", "\\mathrm{DerivesNotFreeNegationSteps}"),
  ("DerivesNotFreeConnectiveSteps", "definitions/def_derives_not_free_connective_steps.html", "DerivesNotFreeConnectiveSteps(D): the formulas that x is not free are provable: implications, conjunctions, disjunctions and biconditionals", "\\mathrm{DerivesNotFreeConnectiveSteps}"),
  ("DerivesNotFreeQuantifierSteps", "definitions/def_derives_not_free_quantifier_steps.html", "DerivesNotFreeQuantifierSteps(D): the formulas that x is not free are provable: membership, formula variables and the two quantifiers", "\\mathrm{DerivesNotFreeQuantifierSteps}"),
  ("DerivesNotFreePredicateSteps", "definitions/def_derives_not_free_predicate_steps.html", "DerivesNotFreePredicateSteps(D): the formulas that x is not free are provable: predicate symbols, defined binders of formulas and conditional formulas", "\\mathrm{DerivesNotFreePredicateSteps}"),
  ("DerivesNotFreeFormulaBindingSteps", "definitions/def_derives_not_free_formula_binding_steps.html", "DerivesNotFreeFormulaBindingSteps(D): the formulas that x is not free are provable: explicit substitution and let in formulas", "\\mathrm{DerivesNotFreeFormulaBindingSteps}"),
  ("DerivesNotFreeComprehensionSteps", "definitions/def_derives_not_free_comprehension_steps.html", "DerivesNotFreeComprehensionSteps(D): the formulas that x is not free are provable: variables, comprehensions and the two epsilon terms", "\\mathrm{DerivesNotFreeComprehensionSteps}"),
  ("DerivesNotFreeOperatorSteps", "definitions/def_derives_not_free_operator_steps.html", "DerivesNotFreeOperatorSteps(D): the formulas that x is not free are provable: operator symbols, defined binders of terms and conditional terms", "\\mathrm{DerivesNotFreeOperatorSteps}"),
  ("DerivesNotFreeTermBindingSteps", "definitions/def_derives_not_free_term_binding_steps.html", "DerivesNotFreeTermBindingSteps(D): the formulas that x is not free are provable: explicit substitution and let in terms", "\\mathrm{DerivesNotFreeTermBindingSteps}"),
  ("DerivesNotFreeArgumentSteps", "definitions/def_derives_not_free_argument_steps.html", "DerivesNotFreeArgumentSteps(D): the formulas that x is not free are provable: lists of terms", "\\mathrm{DerivesNotFreeArgumentSteps}"),
  ("DerivesOwnQuantifierSteps", "definitions/def_derives_own_quantifier_steps.html", "DerivesOwnQuantifierSteps(D): the formulas for the case that x is bound are provable: the two quantifiers", "\\mathrm{DerivesOwnQuantifierSteps}"),
  ("DerivesOwnPredicateSteps", "definitions/def_derives_own_predicate_steps.html", "DerivesOwnPredicateSteps(D): the formulas for the case that x is bound are provable: defined binders of formulas", "\\mathrm{DerivesOwnPredicateSteps}"),
  ("DerivesOwnFormulaBindingSteps", "definitions/def_derives_own_formula_binding_steps.html", "DerivesOwnFormulaBindingSteps(D): the formulas for the case that x is bound are provable: explicit substitution and let in formulas", "\\mathrm{DerivesOwnFormulaBindingSteps}"),
  ("DerivesOwnComprehensionSteps", "definitions/def_derives_own_comprehension_steps.html", "DerivesOwnComprehensionSteps(D): the formulas for the case that x is bound are provable: comprehensions and the two epsilon terms", "\\mathrm{DerivesOwnComprehensionSteps}"),
  ("DerivesOwnOperatorSteps", "definitions/def_derives_own_operator_steps.html", "DerivesOwnOperatorSteps(D): the formulas for the case that x is bound are provable: defined binders of terms", "\\mathrm{DerivesOwnOperatorSteps}"),
  ("DerivesOwnTermBindingSteps", "definitions/def_derives_own_term_binding_steps.html", "DerivesOwnTermBindingSteps(D): the formulas for the case that x is bound are provable: explicit substitution and let in terms", "\\mathrm{DerivesOwnTermBindingSteps}"),
  ("DerivesNotFreeSteps", "definitions/def_derives_not_free_steps.html", "DerivesNotFreeSteps(D): all formulas that x is not free are provable", "\\mathrm{DerivesNotFreeSteps}"),
  ("DerivesSubstitutionNegationSteps", "definitions/def_derives_substitution_negation_steps.html", "DerivesSubstitutionNegationSteps(D): the formulas for substitution are provable: falsity, truth, the empty conjunction, the empty disjunction and negations", "\\mathrm{DerivesSubstitutionNegationSteps}"),
  ("DerivesSubstitutionConnectiveSteps", "definitions/def_derives_substitution_connective_steps.html", "DerivesSubstitutionConnectiveSteps(D): the formulas for substitution are provable: implications, conjunctions, disjunctions and biconditionals", "\\mathrm{DerivesSubstitutionConnectiveSteps}"),
  ("DerivesSubstitutionQuantifierSteps", "definitions/def_derives_substitution_quantifier_steps.html", "DerivesSubstitutionQuantifierSteps(D): the formulas for substitution are provable: membership, formula variables and the two quantifiers", "\\mathrm{DerivesSubstitutionQuantifierSteps}"),
  ("DerivesSubstitutionPredicateSteps", "definitions/def_derives_substitution_predicate_steps.html", "DerivesSubstitutionPredicateSteps(D): the formulas for substitution are provable: predicate symbols, defined binders of formulas and conditional formulas", "\\mathrm{DerivesSubstitutionPredicateSteps}"),
  ("DerivesSubstitutionFormulaBindingSteps", "definitions/def_derives_substitution_formula_binding_steps.html", "DerivesSubstitutionFormulaBindingSteps(D): the formulas for substitution are provable: explicit substitution and let in formulas", "\\mathrm{DerivesSubstitutionFormulaBindingSteps}"),
  ("DerivesSubstitutionComprehensionSteps", "definitions/def_derives_substitution_comprehension_steps.html", "DerivesSubstitutionComprehensionSteps(D): the formulas for substitution are provable: variables, comprehensions and the two epsilon terms", "\\mathrm{DerivesSubstitutionComprehensionSteps}"),
  ("DerivesSubstitutionOperatorSteps", "definitions/def_derives_substitution_operator_steps.html", "DerivesSubstitutionOperatorSteps(D): the formulas for substitution are provable: operator symbols, defined binders of terms and conditional terms", "\\mathrm{DerivesSubstitutionOperatorSteps}"),
  ("DerivesSubstitutionTermBindingSteps", "definitions/def_derives_substitution_term_binding_steps.html", "DerivesSubstitutionTermBindingSteps(D): the formulas for substitution are provable: explicit substitution and let in terms", "\\mathrm{DerivesSubstitutionTermBindingSteps}"),
  ("DerivesSubstitutionArgumentSteps", "definitions/def_derives_substitution_argument_steps.html", "DerivesSubstitutionArgumentSteps(D): the formulas for substitution are provable: lists of terms", "\\mathrm{DerivesSubstitutionArgumentSteps}"),
  ("DerivesScopeSteps", "definitions/def_derives_scope_steps.html", "DerivesScopeSteps(D): the formulas for substitution below a binder are provable", "\\mathrm{DerivesScopeSteps}"),
  ("DerivesSubstitutionSteps", "definitions/def_derives_substitution_steps.html", "DerivesSubstitutionSteps(D): all formulas for substitution are provable", "\\mathrm{DerivesSubstitutionSteps}"),
  ("ContextMembers", "definitions/def_context_members.html", "ContextMembers(l): the class of the formulas in the list l", "\\mathrm{ContextMembers}"),
  ("isListConjunctionClosed", "definitions/def_list_conjunction_closed.html", "isListConjunctionClosed(R): R is closed under the rules for the conjunction of a list", "\\mathrm{isListConjunctionClosed}"),
  ("ListConjunctionPairs", "definitions/def_list_conjunction_pairs.html", "ListConjunctionPairs: the pairs of a list of formulas and the code of its conjunction", "\\mathrm{ListConjunctionPairs}"),
  ("ListConjunctionCode", "definitions/def_list_conjunction_code.html", "ListConjunctionCode(l): code of the conjunction of the formulas in the list l", "\\mathrm{ListConjunctionCode}"),
  ("isListDisjunctionClosed", "definitions/def_list_disjunction_closed.html", "isListDisjunctionClosed(R): R is closed under the rules for the disjunction of a list", "\\mathrm{isListDisjunctionClosed}"),
  ("ListDisjunctionPairs", "definitions/def_list_disjunction_pairs.html", "ListDisjunctionPairs: the pairs of a list of formulas and the code of its disjunction", "\\mathrm{ListDisjunctionPairs}"),
  ("ListDisjunctionCode", "definitions/def_list_disjunction_code.html", "ListDisjunctionCode(l): code of the disjunction of the formulas in the list l", "\\mathrm{ListDisjunctionCode}"),
  ("ContextCodesCode", "definitions/def_context_codes_code.html", "ContextCodesCode: code of the class term ContextCodes", "\\mathrm{ContextCodesCode}"),
  ("ContextMemberPairsCode", "definitions/def_context_member_pairs_code.html", "ContextMemberPairsCode: code of the class term ContextMemberPairs", "\\mathrm{ContextMemberPairsCode}"),
  ("ContextMembersCode", "definitions/def_context_members_code.html", "ContextMembersCode(t): code of the class term ContextMembers(l), for the code t of l", "\\mathrm{ContextMembersCode}"),
  ("ContextInclusionCode", "definitions/def_context_inclusion_code.html", "ContextInclusionCode(s, t): code of the formula ContextInclusion(g, h), for the codes s of g and t of h", "\\mathrm{ContextInclusionCode}"),
  ("NotFreeInContextCode", "definitions/def_not_free_in_context_code.html", "NotFreeInContextCode(s, t): code of the formula NotFreeInContext(x, g), for the codes s of x and t of g", "\\mathrm{NotFreeInContextCode}"),
  ("FirstMemberStepCode", "definitions/def_first_member_step_code.html", "FirstMemberStepCode: code of the formula that p is in the context that begins with p", "\\mathrm{FirstMemberStepCode}"),
  ("LaterMemberStepCode", "definitions/def_later_member_step_code.html", "LaterMemberStepCode: code of the formula that a formula of the rest is in the longer context", "\\mathrm{LaterMemberStepCode}"),
  ("EmptyInclusionStepCode", "definitions/def_empty_inclusion_step_code.html", "EmptyInclusionStepCode: code of the formula that the empty context is included in every context", "\\mathrm{EmptyInclusionStepCode}"),
  ("LongerInclusionStepCode", "definitions/def_longer_inclusion_step_code.html", "LongerInclusionStepCode: code of the formula for the inclusion of a context with one formula more", "\\mathrm{LongerInclusionStepCode}"),
  ("EmptyNotFreeStepCode", "definitions/def_empty_not_free_step_code.html", "EmptyNotFreeStepCode: code of the formula that x is not free in the empty context", "\\mathrm{EmptyNotFreeStepCode}"),
  ("LongerNotFreeStepCode", "definitions/def_longer_not_free_step_code.html", "LongerNotFreeStepCode: code of the formula that x is not free in a context with one formula more", "\\mathrm{LongerNotFreeStepCode}"),
  ("MemberOfStepCode", "definitions/def_member_of_step_code.html", "MemberOfStepCode: code of the formula that p is in ContextMembers(q) if p is in q", "\\mathrm{MemberOfStepCode}"),
  ("DerivesContextSteps", "definitions/def_derives_context_steps.html", "DerivesContextSteps(D): the formulas about contexts, and those that x is not free, are provable", "\\mathrm{DerivesContextSteps}"),
  ("DerivesInclusion", "definitions/def_derives_inclusion.html", "DerivesInclusion(D, g, h): the inclusion of g in h is provable from D for all code terms of g and h", "\\mathrm{DerivesInclusion}"),
  ("DerivesNotFreeInContext", "definitions/def_derives_not_free_in_context.html", "DerivesNotFreeInContext(D, y, g): that y is not free in g is provable from D for all code terms of y and g", "\\mathrm{DerivesNotFreeInContext}"),
  ("UniversalCodeTerm", "definitions/def_universal_code_term.html", "UniversalCodeTerm(a, b): code of the class term for the code of the formula with the universal quantifier, written with pairs", "\\mathrm{UniversalCodeTerm}"),
  ("ImplicationCodeTerm", "definitions/def_implication_code_term.html", "ImplicationCodeTerm(a, b): code of the class term for the code of the implication, written with pairs", "\\mathrm{ImplicationCodeTerm}"),
  ("ConjunctionCodeTerm", "definitions/def_conjunction_code_term.html", "ConjunctionCodeTerm(a, b): code of the class term for the code of the conjunction, written with pairs", "\\mathrm{ConjunctionCodeTerm}"),
  ("EmptyConjunctionCodeTerm", "definitions/def_empty_conjunction_code_term.html", "EmptyConjunctionCodeTerm: code of the class term for the code of the empty conjunction, written with pairs", "\\mathrm{EmptyConjunctionCodeTerm}"),
  ("DisjunctionCodeTerm", "definitions/def_disjunction_code_term.html", "DisjunctionCodeTerm(a, b): code of the class term for the code of the disjunction, written with pairs", "\\mathrm{DisjunctionCodeTerm}"),
  ("EmptyDisjunctionCodeTerm", "definitions/def_empty_disjunction_code_term.html", "EmptyDisjunctionCodeTerm: code of the class term for the code of the empty disjunction, written with pairs", "\\mathrm{EmptyDisjunctionCodeTerm}"),
  ("NegationCodeTerm", "definitions/def_negation_code_term.html", "NegationCodeTerm(a): code of the class term for the code of the negation, written with pairs", "\\mathrm{NegationCodeTerm}"),
  ("FalsityCodeTerm", "definitions/def_falsity_code_term.html", "FalsityCodeTerm: code of the class term for the code of falsity, written with pairs", "\\mathrm{FalsityCodeTerm}"),
  ("TruthCodeTerm", "definitions/def_truth_code_term.html", "TruthCodeTerm: code of the class term for the code of truth, written with pairs", "\\mathrm{TruthCodeTerm}"),
  ("BiconditionalCodeTerm", "definitions/def_biconditional_code_term.html", "BiconditionalCodeTerm(a, b): code of the class term for the code of the biconditional, written with pairs", "\\mathrm{BiconditionalCodeTerm}"),
  ("MembershipCodeTerm", "definitions/def_membership_code_term.html", "MembershipCodeTerm(a, b): code of the class term for the code of the membership, written with pairs", "\\mathrm{MembershipCodeTerm}"),
  ("VariableCodeTerm", "definitions/def_variable_code_term.html", "VariableCodeTerm(a): code of the class term for the code of the variable, written with pairs", "\\mathrm{VariableCodeTerm}"),
  ("ComprehensionCodeTerm", "definitions/def_comprehension_code_term.html", "ComprehensionCodeTerm(a, b): code of the class term for the code of the comprehension, written with pairs", "\\mathrm{ComprehensionCodeTerm}"),
  ("SethoodCodeTerm", "definitions/def_sethood_code_term.html", "SethoodCodeTerm(k, a): code of the class term for the code of the formula that says that a class term is a set, written with pairs", "\\mathrm{SethoodCodeTerm}"),
  ("ExistentialCodeTerm", "definitions/def_existential_code_term.html", "ExistentialCodeTerm(a, b): code of the class term for the code of the formula with the existential quantifier, written with pairs", "\\mathrm{ExistentialCodeTerm}"),
  ("EpsilonCodeTerm", "definitions/def_epsilon_code_term.html", "EpsilonCodeTerm(a, b): code of the class term for the code of the epsilon term for sets, written with pairs", "\\mathrm{EpsilonCodeTerm}"),
  ("FormulaSubstitutionCodeTerm", "definitions/def_formula_substitution_code_term.html", "FormulaSubstitutionCodeTerm(a, b, c): code of the class term for the code of the explicit substitution in a formula, written with pairs", "\\mathrm{FormulaSubstitutionCodeTerm}"),
  ("ClassEpsilonCodeTerm", "definitions/def_class_epsilon_code_term.html", "ClassEpsilonCodeTerm(a, b): code of the class term for the code of the epsilon term for classes, written with pairs", "\\mathrm{ClassEpsilonCodeTerm}"),
  ("EqualityCodeTerm", "definitions/def_equality_code_term.html", "EqualityCodeTerm(k, a, b): code of the class term for the code of the equality, written with pairs", "\\mathrm{EqualityCodeTerm}"),
  ("TermSubstitutionCodeTerm", "definitions/def_term_substitution_code_term.html", "TermSubstitutionCodeTerm(a, b, c): code of the class term for the code of the explicit substitution in a class term, written with pairs", "\\mathrm{TermSubstitutionCodeTerm}"),
  ("FormulaLetCodeTerm", "definitions/def_formula_let_code_term.html", "FormulaLetCodeTerm(a, b, c): code of the class term for the code of the let expression that is a formula, written with pairs", "\\mathrm{FormulaLetCodeTerm}"),
  ("TermLetCodeTerm", "definitions/def_term_let_code_term.html", "TermLetCodeTerm(a, b, c): code of the class term for the code of the let expression that is a class term, written with pairs", "\\mathrm{TermLetCodeTerm}"),
  ("ConditionalCodeTerm", "definitions/def_conditional_code_term.html", "ConditionalCodeTerm(a, b, c): code of the class term for the code of the conditional class term, written with pairs", "\\mathrm{ConditionalCodeTerm}"),
  ("AtMostOneCodeTerm", "definitions/def_at_most_one_code_term.html", "AtMostOneCodeTerm(k, a, b): code of the class term for the code of the formula that says that there is at most one, written with pairs", "\\mathrm{AtMostOneCodeTerm}"),
  ("ExistsUniqueCodeTerm", "definitions/def_exists_unique_code_term.html", "ExistsUniqueCodeTerm(k, a, b): code of the class term for the code of the formula that says that there is exactly one, written with pairs", "\\mathrm{ExistsUniqueCodeTerm}"),
  ("DescriptionCodeTerm", "definitions/def_description_code_term.html", "DescriptionCodeTerm(k, a, b): code of the class term for the code of the class term for the only class with a property, written with pairs", "\\mathrm{DescriptionCodeTerm}"),
  ("LogicalAxiomCode", "definitions/def_logical_axiom_code.html", "LogicalAxiomCode(t): code of the formula LogicalAxiom(z), for the code t of z", "\\mathrm{LogicalAxiomCode}"),
  ("ImplicationAxiomStep1Code", "definitions/def_implication_axiom_step1_code.html", "ImplicationAxiomStep1Code: code of the closed formula that every formula of this form is a logical axiom: if p, then if q, then p", "\\mathrm{ImplicationAxiomStep1Code}"),
  ("ImplicationAxiomStep2Code", "definitions/def_implication_axiom_step2_code.html", "ImplicationAxiomStep2Code: code of the closed formula that every formula of this form is a logical axiom: if p gives that q gives u, and p gives q, then p gives u", "\\mathrm{ImplicationAxiomStep2Code}"),
  ("ConjunctionAxiomStep1Code", "definitions/def_conjunction_axiom_step1_code.html", "ConjunctionAxiomStep1Code: code of the closed formula that every formula of this form is a logical axiom: if p and q, then p", "\\mathrm{ConjunctionAxiomStep1Code}"),
  ("ConjunctionAxiomStep2Code", "definitions/def_conjunction_axiom_step2_code.html", "ConjunctionAxiomStep2Code: code of the closed formula that every formula of this form is a logical axiom: if p and q, then q", "\\mathrm{ConjunctionAxiomStep2Code}"),
  ("ConjunctionAxiomStep3Code", "definitions/def_conjunction_axiom_step3_code.html", "ConjunctionAxiomStep3Code: code of the closed formula that every formula of this form is a logical axiom: if p, then if q, then p and q", "\\mathrm{ConjunctionAxiomStep3Code}"),
  ("ConjunctionAxiomStep4Code", "definitions/def_conjunction_axiom_step4_code.html", "ConjunctionAxiomStep4Code: code of the closed formula that every formula of this form is a logical axiom: the empty conjunction", "\\mathrm{ConjunctionAxiomStep4Code}"),
  ("DisjunctionAxiomStep1Code", "definitions/def_disjunction_axiom_step1_code.html", "DisjunctionAxiomStep1Code: code of the closed formula that every formula of this form is a logical axiom: if p, then p or q", "\\mathrm{DisjunctionAxiomStep1Code}"),
  ("DisjunctionAxiomStep2Code", "definitions/def_disjunction_axiom_step2_code.html", "DisjunctionAxiomStep2Code: code of the closed formula that every formula of this form is a logical axiom: if q, then p or q", "\\mathrm{DisjunctionAxiomStep2Code}"),
  ("DisjunctionAxiomStep3Code", "definitions/def_disjunction_axiom_step3_code.html", "DisjunctionAxiomStep3Code: code of the closed formula that every formula of this form is a logical axiom: if p gives u and q gives u, then p or q gives u", "\\mathrm{DisjunctionAxiomStep3Code}"),
  ("DisjunctionAxiomStep4Code", "definitions/def_disjunction_axiom_step4_code.html", "DisjunctionAxiomStep4Code: code of the closed formula that every formula of this form is a logical axiom: the empty disjunction gives p", "\\mathrm{DisjunctionAxiomStep4Code}"),
  ("NegationAxiomStep1Code", "definitions/def_negation_axiom_step1_code.html", "NegationAxiomStep1Code: code of the closed formula that every formula of this form is a logical axiom: if not p, then p gives falsity", "\\mathrm{NegationAxiomStep1Code}"),
  ("NegationAxiomStep2Code", "definitions/def_negation_axiom_step2_code.html", "NegationAxiomStep2Code: code of the closed formula that every formula of this form is a logical axiom: if p gives q and p gives not q, then not p", "\\mathrm{NegationAxiomStep2Code}"),
  ("NegationAxiomStep3Code", "definitions/def_negation_axiom_step3_code.html", "NegationAxiomStep3Code: code of the closed formula that every formula of this form is a logical axiom: falsity gives p", "\\mathrm{NegationAxiomStep3Code}"),
  ("NegationAxiomStep4Code", "definitions/def_negation_axiom_step4_code.html", "NegationAxiomStep4Code: code of the closed formula that every formula of this form is a logical axiom: p or not p", "\\mathrm{NegationAxiomStep4Code}"),
  ("NegationAxiomStep5Code", "definitions/def_negation_axiom_step5_code.html", "NegationAxiomStep5Code: code of the closed formula that every formula of this form is a logical axiom: truth", "\\mathrm{NegationAxiomStep5Code}"),
  ("BiconditionalAxiomStep1Code", "definitions/def_biconditional_axiom_step1_code.html", "BiconditionalAxiomStep1Code: code of the closed formula that every formula of this form is a logical axiom: if p is equivalent to q, then p gives q", "\\mathrm{BiconditionalAxiomStep1Code}"),
  ("BiconditionalAxiomStep2Code", "definitions/def_biconditional_axiom_step2_code.html", "BiconditionalAxiomStep2Code: code of the closed formula that every formula of this form is a logical axiom: if p is equivalent to q, then q gives p", "\\mathrm{BiconditionalAxiomStep2Code}"),
  ("BiconditionalAxiomStep3Code", "definitions/def_biconditional_axiom_step3_code.html", "BiconditionalAxiomStep3Code: code of the closed formula that every formula of this form is a logical axiom: if p gives q and q gives p, then p is equivalent to q", "\\mathrm{BiconditionalAxiomStep3Code}"),
  ("ComprehensionAxiomStep1Code", "definitions/def_comprehension_axiom_step1_code.html", "ComprehensionAxiomStep1Code: code of the closed formula that every formula of this form is a logical axiom: a member of a comprehension has the property", "\\mathrm{ComprehensionAxiomStep1Code}"),
  ("ComprehensionAxiomStep2Code", "definitions/def_comprehension_axiom_step2_code.html", "ComprehensionAxiomStep2Code(k): code of the closed formula that every formula of this form is a logical axiom: a set with the property is a member of the comprehension", "\\mathrm{ComprehensionAxiomStep2Code}"),
  ("ChoiceAxiomStep1Code", "definitions/def_choice_axiom_step1_code.html", "ChoiceAxiomStep1Code(k): code of the closed formula that every formula of this form is a logical axiom: if some set has the property, then the epsilon term is one", "\\mathrm{ChoiceAxiomStep1Code}"),
  ("ChoiceAxiomStep2Code", "definitions/def_choice_axiom_step2_code.html", "ChoiceAxiomStep2Code: code of the closed formula that every formula of this form is a logical axiom: if some class has the property, then the epsilon term for classes has it", "\\mathrm{ChoiceAxiomStep2Code}"),
  ("FormulaSubstitutionAxiomStepCode", "definitions/def_formula_substitution_axiom_step_code.html", "FormulaSubstitutionAxiomStepCode: code of the closed formula that every formula of this form is a logical axiom: explicit substitution in a formula is substitution", "\\mathrm{FormulaSubstitutionAxiomStepCode}"),
  ("TermSubstitutionAxiomStepCode", "definitions/def_term_substitution_axiom_step_code.html", "TermSubstitutionAxiomStepCode(k): code of the closed formula that every formula of this form is a logical axiom: explicit substitution in a class term is substitution", "\\mathrm{TermSubstitutionAxiomStepCode}"),
  ("FormulaLetAxiomStepCode", "definitions/def_formula_let_axiom_step_code.html", "FormulaLetAxiomStepCode(k): code of the closed formula that every formula of this form is a logical axiom: the meaning of let in formulas", "\\mathrm{FormulaLetAxiomStepCode}"),
  ("TermLetAxiomStepCode", "definitions/def_term_let_axiom_step_code.html", "TermLetAxiomStepCode(k): code of the closed formula that every formula of this form is a logical axiom: the meaning of let in class terms", "\\mathrm{TermLetAxiomStepCode}"),
  ("TermLetAxiomFormCode", "definitions/def_term_let_axiom_form_code.html", "TermLetAxiomFormCode(k): code of the class term for the form of the axiom for let in class terms, at the letters of the closed formula", "\\mathrm{TermLetAxiomFormCode}"),
  ("ConditionalAxiomStepCode", "definitions/def_conditional_axiom_step_code.html", "ConditionalAxiomStepCode(k): code of the closed formula that every formula of this form is a logical axiom: the meaning of the conditional class term", "\\mathrm{ConditionalAxiomStepCode}"),
  ("ConditionalAxiomFormCode", "definitions/def_conditional_axiom_form_code.html", "ConditionalAxiomFormCode(k): code of the class term for the form of the axiom for the conditional class term, at the letters of the closed formula", "\\mathrm{ConditionalAxiomFormCode}"),
  ("AtMostOneAxiomStepCode", "definitions/def_at_most_one_axiom_step_code.html", "AtMostOneAxiomStepCode(k, m): code of the closed formula that every formula of this form is a logical axiom: the meaning of there is at most one", "\\mathrm{AtMostOneAxiomStepCode}"),
  ("AtMostOneAxiomFormCode", "definitions/def_at_most_one_axiom_form_code.html", "AtMostOneAxiomFormCode(k, m): code of the class term for the form of the axiom for there is at most one, at the letters of the closed formula", "\\mathrm{AtMostOneAxiomFormCode}"),
  ("ExistsUniqueAxiomStepCode", "definitions/def_exists_unique_axiom_step_code.html", "ExistsUniqueAxiomStepCode(k, m): code of the closed formula that every formula of this form is a logical axiom: the meaning of there is exactly one", "\\mathrm{ExistsUniqueAxiomStepCode}"),
  ("DescriptionAxiomStepCode", "definitions/def_description_axiom_step_code.html", "DescriptionAxiomStepCode(k, m, n): code of the closed formula that every formula of this form is a logical axiom: the meaning of the class term for the only class with a property", "\\mathrm{DescriptionAxiomStepCode}"),
  ("DescriptionAxiomFormCode", "definitions/def_description_axiom_form_code.html", "DescriptionAxiomFormCode(k, m, n): code of the class term for the form of the axiom for the class term for the only class with a property, at the letters of the closed formula", "\\mathrm{DescriptionAxiomFormCode}"),
  ("DerivesConnectiveAxiomSteps", "definitions/def_derives_connective_axiom_steps.html", "DerivesConnectiveAxiomSteps(D): the formulas about the forms of the axioms for implication, conjunction and disjunction are provable", "\\mathrm{DerivesConnectiveAxiomSteps}"),
  ("DerivesNegationAxiomSteps", "definitions/def_derives_negation_axiom_steps.html", "DerivesNegationAxiomSteps(D): the formulas about the forms of the axioms for negation and equivalence are provable", "\\mathrm{DerivesNegationAxiomSteps}"),
  ("DerivesSchemaSteps", "definitions/def_derives_schema_steps.html", "DerivesSchemaSteps(D, a, b): the formulas about the forms of the axioms for comprehension, choice, substitution, let and the conditional class term are provable, for the code terms a, b of two names", "\\mathrm{DerivesSchemaSteps}"),
  ("DerivesUniquenessSteps", "definitions/def_derives_uniqueness_steps.html", "DerivesUniquenessSteps(D, b, c, d, e): the formulas about the axioms for there is at most one, there is exactly one and the only class with a property are provable, for the code terms b, c, d, e of four names", "\\mathrm{DerivesUniquenessSteps}"),
  ("DerivesAxiomSteps", "definitions/def_derives_axiom_steps.html", "DerivesAxiomSteps(D): all formulas about the forms of the logical axioms, and those for substitution, are provable", "\\mathrm{DerivesAxiomSteps}"),
  ("DerivesAxiom", "definitions/def_derives_axiom.html", "DerivesAxiom(D, z): that z is a logical axiom is provable from D for all code terms of z", "\\mathrm{DerivesAxiom}"),
  ("DerivableSequentsCode", "definitions/def_derivable_sequents_code.html", "DerivableSequentsCode(t): code of the class term DerivableSequents(D), for the code t of D", "\\mathrm{DerivableSequentsCode}"),
  ("ProvableCode", "definitions/def_provable_code.html", "ProvableCode(s, t): code of the formula Provable(D, p), for the codes s of D and t of p", "\\mathrm{ProvableCode}"),
  ("TermInstanceCode", "definitions/def_term_instance_code.html", "TermInstanceCode(x, s, p, q): code of a formula with the symbol TermInstance, for the codes x, s, p, q of its arguments", "\\mathrm{TermInstanceCode}"),
  ("FreshInstanceCode", "definitions/def_fresh_instance_code.html", "FreshInstanceCode(x, y, p, q): code of a formula with the symbol FreshInstance, for the codes x, y, p, q of its arguments", "\\mathrm{FreshInstanceCode}"),
  ("LogicalAxiomStepCode", "definitions/def_logical_axiom_step_code.html", "LogicalAxiomStepCode: code of the closed formula that a logical axiom is derivable from every context", "\\mathrm{LogicalAxiomStepCode}"),
  ("MemberAxiomStepCode", "definitions/def_member_axiom_step_code.html", "MemberAxiomStepCode: code of the closed formula that a member of the class a of axioms is derivable from every context", "\\mathrm{MemberAxiomStepCode}"),
  ("AssumptionStepCode", "definitions/def_assumption_step_code.html", "AssumptionStepCode: code of the closed formula that a formula of the context is derivable from the context", "\\mathrm{AssumptionStepCode}"),
  ("InclusionStepCode", "definitions/def_inclusion_step_code.html", "InclusionStepCode: code of the closed formula that what is derivable from a context is derivable from every context that includes it", "\\mathrm{InclusionStepCode}"),
  ("DetachmentStepCode", "definitions/def_detachment_step_code.html", "DetachmentStepCode: code of the closed formula that q is derivable if p and the implication from p to q are derivable", "\\mathrm{DetachmentStepCode}"),
  ("DischargeStepCode", "definitions/def_discharge_step_code.html", "DischargeStepCode: code of the closed formula that the implication from p to q is derivable if q is derivable with p in front of the context", "\\mathrm{DischargeStepCode}"),
  ("InstanceStepCode", "definitions/def_instance_step_code.html", "InstanceStepCode: code of the closed formula that an instance of a derivable universal formula is derivable", "\\mathrm{InstanceStepCode}"),
  ("GeneralizationStepCode", "definitions/def_generalization_step_code.html", "GeneralizationStepCode: code of the closed formula that a universal formula is derivable if its instance at a name that is not free is derivable", "\\mathrm{GeneralizationStepCode}"),
  ("WitnessStepCode", "definitions/def_witness_step_code.html", "WitnessStepCode: code of the closed formula that an existential formula is derivable if an instance of it is derivable", "\\mathrm{WitnessStepCode}"),
  ("ChoiceOfNameStepCode", "definitions/def_choice_of_name_step_code.html", "ChoiceOfNameStepCode: code of the closed formula that a formula that is derivable from an instance at a name that is not free is derivable from the existential formula", "\\mathrm{ChoiceOfNameStepCode}"),
  ("TermInstanceStepCode", "definitions/def_term_instance_step_code.html", "TermInstanceStepCode: code of the closed formula that TermInstance follows from its parts", "\\mathrm{TermInstanceStepCode}"),
  ("FreshInstanceStepCode", "definitions/def_fresh_instance_step_code.html", "FreshInstanceStepCode: code of the closed formula that FreshInstance follows from its parts", "\\mathrm{FreshInstanceStepCode}"),
  ("ProvableStepCode", "definitions/def_provable_step_code.html", "ProvableStepCode: code of the closed formula that p is provable from a if the sequent with the empty context and the conclusion p is derivable", "\\mathrm{ProvableStepCode}"),
  ("DerivesClosure", "definitions/def_derives_closure.html", "DerivesClosure(D): the formulas about contexts, logical axioms and the rules of derivations are provable", "\\mathrm{DerivesClosure}"),
  ("DiagonalPairs", "definitions/def_diagonal_pairs.html", "DiagonalPairs(y): pairs (c, d) with d the result of putting the code term of c for the name y in c", "\\mathrm{DiagonalPairs}"),
  ("CodeTermPairsCode", "definitions/def_code_term_pairs_code.html", "CodeTermPairsCode: code of the class term CodeTermPairs", "\\mathrm{CodeTermPairsCode}"),
  ("DiagonalPairsCode", "definitions/def_diagonal_pairs_code.html", "DiagonalPairsCode(t): code of the class term DiagonalPairs(y), for the code t of y", "\\mathrm{DiagonalPairsCode}"),
  ("PairTermStepCode", "definitions/def_pair_term_step_code.html", "PairTermStepCode(n): code of the closed formula that code terms of two codes give the code term of their pair, for the code term n of the name of the pair", "\\mathrm{PairTermStepCode}"),
  ("DiagonalStepCode", "definitions/def_diagonal_step_code.html", "DiagonalStepCode: code of the closed formula that a pair is in DiagonalPairs(y) if its second part is the result with a code term of the first", "\\mathrm{DiagonalStepCode}"),
  ("SecondPartStepCode", "definitions/def_second_part_step_code.html", "SecondPartStepCode: code of the closed formula that the second part of a pair in DiagonalPairs(y) is a set", "\\mathrm{SecondPartStepCode}"),
  ("SameSecondPartStepCode", "definitions/def_same_second_part_step_code.html", "SameSecondPartStepCode: code of the closed formula that a class with one second part of p in DiagonalPairs(y) has every other one", "\\mathrm{SameSecondPartStepCode}"),
  ("DerivedCodeTermPairs", "definitions/def_derived_code_term_pairs.html", "DerivedCodeTermPairs(D): codes z for which it is provable from D that z is in CodeTermPairs", "\\mathrm{DerivedCodeTermPairs}"),
  ("DerivesCodeTermSteps", "definitions/def_derives_code_term_steps.html", "DerivesCodeTermSteps(D): it is provable from D how the pairs of a code and its code term are formed", "\\mathrm{DerivesCodeTermSteps}"),
  ("DerivesDiagonalSteps", "definitions/def_derives_diagonal_steps.html", "DerivesDiagonalSteps(D): the formulas about substitution, code terms and DiagonalPairs(y) are provable", "\\mathrm{DerivesDiagonalSteps}"),
  ("DerivesClosureCode", "definitions/def_derives_closure_code.html", "DerivesClosureCode(t): code of the formula DerivesClosure(D), for the code t of D", "\\mathrm{DerivesClosureCode}"),
  ("DetachmentInsideStepCode", "definitions/def_detachment_inside_step_code.html", "DetachmentInsideStepCode: code of the closed formula that q is provable from a if p and the implication from p to q are", "\\mathrm{DetachmentInsideStepCode}"),
  ("ProvableCodeTerm", "definitions/def_provable_code_term.html", "ProvableCodeTerm(n, m, v, q): code of the code term of the formula that p is provable from the members of l, for the codes v and q of the code terms of l and p", "\\mathrm{ProvableCodeTerm}"),
  ("ProvableName", "definitions/def_provable_name.html", "ProvableName: code of the name Provable", "\\mathrm{ProvableName}"),
  ("ContextMembersName", "definitions/def_context_members_name.html", "ContextMembersName: code of the name ContextMembers", "\\mathrm{ContextMembersName}"),
  ("ReflectionStepCode", "definitions/def_reflection_step_code.html", "ReflectionStepCode(n, m): code of the closed formula that what is provable from a list is provably provable from it, for the code terms n and m of the names Provable and ContextMembers", "\\mathrm{ReflectionStepCode}"),
  ("DerivesLoebSteps", "definitions/def_derives_loeb_steps.html", "DerivesLoebSteps(l, k): the formulas for L" ^ g_latin_small_o_with_diaeresis ^ "b's theorem are provable from the members of l, where k is the code term of l", "\\mathrm{DerivesLoebSteps}"),
  ("TransfiniteApprox", "symbols/transfinite-approx-pred.html", "Transfinite recursion approximation binary predicate symbol TransfiniteApprox(G, g)", "\\mathrm{TransfiniteApprox}"),
  ("TransfiniteRec", "symbols/transfinite-rec-op.html", "Canonical transfinite recursion class-function graph operator TransfiniteRec(G)", "\\mathrm{TransfiniteRec}"),
  ("VonNeumannStepG", "symbols/von-neumann-step-g-op.html", "Von Neumann cumulative hierarchy transfinite step generator VonNeumannStepG(f)", "\\mathrm{VonNeumannStepG}"),
  ("SubstVar",       "symbols/subst-var-op.html", "Reduced variable-substitution operator on classes SubstVar(t, x, v) = CIF v = x THEN t ELSE v FI", "\\mathrm{SubstVar}"),
  ("H",              "symbols/variables.html", "Class variable H (class-function / relation)", "H"),
  ("h",              "symbols/variables.html", "Class variable h (function / approximation)", "h"),
  ("I",              "symbols/variables.html", "Class variable I (index set)", "I"),
  ("R",              "symbols/variables.html", "Class variable R (rank operator graph or relation)", "R"),
  ("let",            "symbols/let-binder.html", "Explicit let-binder let x = t in e", "\\mathsf{let}"),
  ("in",             "symbols/let-binder.html", "Scope keyword of the explicit let-binder", "\\mathsf{in}"),
  ("Type",           "symbols/type-sort.html", (nameMKTD1A ^ " type sort and " ^ nameMKTD3 ^ " universe levels"), "\\mathsf{Type}"),
  ("Ctx",            "symbols/ctx-sort.html", "Typing & Hypothesis Context sort (Ctx)", "\\mathsf{Ctx}"),
  ("Fm",             "symbols/fm-sort.html", "Object Formula syntactic sort (Fm = Bool.Expression)", "\\mathsf{Fm}"),
  ("Variable",       "symbols/variable-sort.html", "Syntactic variable identifier sort (Variable)", "\\mathsf{Variable}"),
  ("Expression",     "symbols/expression-sort.html", "Parameterized syntactic AST expression sort constructor (A.Expression)", "\\mathsf{Expression}"),
  ("Stmt",           "symbols/stmt-sort.html", "Metatheoretic Sequent / Statement sort (Stmt)", "\\mathsf{Stmt}"),
  ("Theory",         "symbols/theory-sort.html", ("Object & Metatheory sort (Theory; " ^ nameMKTD1A ^ "-theory in " ^ nameMKTD1A ^ "-system, " ^ nameMKTD3 ^ "-theory in " ^ nameMKTD3 ^ "-system)"), "\\mathsf{Theory}"),
  ("Prf",            "symbols/prf-sort.html", "Formal Proof Certificate sort (Prf)", "\\mathsf{Prf}"),
  ("Term",           "symbols/lcewip-sort.html", "Sort of terms (Term; the expressions of terms have the sort Term.Expression)", "\\mathsf{Term}"),
  ("LOE",            "symbols/lcewip-sort.html", "Large Object Expression sort (LOE = Large.Obj.Expression)", "\\mathsf{LOE}"),
  ("LCEWIP",         "symbols/lcewip-sort.html", "Polymorphic Term Expression sort (Term.Expression, formerly LCEWIP)", "\\mathsf{Term.Expression}"),
  ("Enc",            "symbols/enc.html", "Syntax & Context Variable Encoding functional symbol", "\\mathsf{Enc}"),
  ("Emb",            "symbols/emb.html", "Structure-Preserving Syntactic & Semantic Embedding functional symbol (Emb)", "\\mathsf{Emb}"),
  ("Fm.FV",          "symbols/fv-op.html", "Formula Free Variables functional symbol (Fm.FV : Fm -> Class.Expression)", "\\mathrm{Fm.FV}"),
  ("Ctx.FV",         "symbols/fv-op.html", "Context Free Variables functional symbol (Ctx.FV : Ctx.Expression -> Class.Expression)", "\\mathrm{Ctx.FV}"),
  ("ClassTerm.FV",   "symbols/fv-op.html", "Class-Term Free Variables functional symbol (ClassTerm.FV : Class.Expression -> Class.Expression)", "\\mathrm{ClassTerm.FV}"),
  ("FV",             "symbols/fv-op.html", "Free Variables functional symbol (Fm.FV, Ctx.FV, ClassTerm.FV)", "\\mathrm{FV}"),
  ("Fm.IFV",         "symbols/ifv-pred.html", "Formula Is-Free-Variable binary predicate symbol (Fm.IFV : Variable.Expression * Fm -> Fm)", "\\mathrm{Fm.IFV}"),
  ("Ctx.IFV",        "symbols/ifv-pred.html", "Context Is-Free-Variable binary predicate symbol (Ctx.IFV : Variable.Expression * Ctx.Expression -> Fm)", "\\mathrm{Ctx.IFV}"),
  ("ClassTerm.IFV",  "symbols/ifv-pred.html", "Class-Term Is-Free-Variable binary predicate symbol (ClassTerm.IFV : Variable.Expression * Class.Expression -> Fm)", "\\mathrm{ClassTerm.IFV}"),
  ("IFV",            "symbols/ifv-pred.html", "Is Free Variable binary predicate symbol (Fm.IFV, Ctx.IFV, ClassTerm.IFV)", "\\mathrm{IFV}"),
  ("Fm.FFI",         "symbols/ffi-pred.html", "Formula Free-For-Instantiation ternary predicate symbol (Fm.FFI : X.Expression * Variable.Expression * Fm -> Fm)", "\\mathrm{Fm.FFI}"),
  ("ClassTerm.FFI",  "symbols/ffi-pred.html", "Class-Term Free-For-Instantiation ternary predicate symbol (ClassTerm.FFI : X.Expression * Variable.Expression * Class.Expression -> Fm)", "\\mathrm{ClassTerm.FFI}"),
  ("FFI",            "symbols/ffi-pred.html", "Free For Instantiation capture-avoidance predicate symbol (Fm.FFI, ClassTerm.FFI)", "\\mathrm{FFI}"),
  ("ClassTerm",      "symbols/expression-sort.html", "Syntactic Class Term sort (Class.Expression / ClassTerm)", "\\mathsf{ClassTerm}"),
  ("NFV",            "symbols/nfv-pred.html", "Not Free Variable eigenvariable predicate symbol (NFV)", "\\mathrm{NFV}"),
  ("Fresh",          "symbols/fresh-pred.html", "Variable freshness predicate symbol (Fresh)", "\\mathrm{Fresh}"),
  ("Name",           "symbols/name-sort.html", "Syntactic variable-name sort (Name)", "\\mathsf{Name}"),
  ("Bool",           "symbols/bool-sort.html", "Semantic Boolean truth-value type (Bool)", "\\mathsf{Bool}"),
  ("true",           "symbols/bool-true.html", "Boolean truth value (true : Bool, distinct from the formula Verum T / top and the proposition True)", "\\mathsf{true}"),
  ("false",          "symbols/bool-false.html", "Boolean falsity value (false : Bool, distinct from the formula Falsum F / bottom and the proposition False)", "\\mathsf{false}"),
  ("Unit",           "symbols/unit-type.html", ("Data type Unit of " ^ nameMKTD3 ^ ", Sum(True, False), with one element"), "\\mathsf{Unit}"),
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
]
(* the numerals set0, ..., set26 (numeral_certs, mktd1/pedestal/06_definitions.ML) *)
@ List.tabulate (27, fn k => let val n = Int.toString k in
    ("set" ^ n, "definitions/def_set" ^ n ^ ".html", "The numeral set" ^ n, "\\mathrm{set}_{" ^ n ^ "}") end);

val shared_utf8_operators : (string * string * string * string) list = [
  (s_code,               "symbols/enc.html", "Goedel-Dunaev syntactic class code superscript", "{}^{\\mathsf{code}}"),
  ((g_greek_small_mu ^ "_Variable"), "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Variable sort (mu_Variable)", "\\mu_{\\mathsf{Variable}}"),
  ((g_greek_small_mu ^ "_Nat"),      "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Nat sort (mu_Nat)", "\\mu_{\\mathsf{Nat}}"),
  ((g_greek_small_mu ^ "_A"),        "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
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
  (g_math_left_angle_bracket,      "symbols/quotation.html", "Left quotation angle bracket", "\\langle "),
  (g_math_right_angle_bracket,      "symbols/quotation.html", "Right quotation angle bracket", "\\rangle "),
  (g_rightwards_arrow_with_hook,      "symbols/emb.html", "Syntactic / semantic theory embedding arrow (Emb)", "\\hookrightarrow"),
  (g_math_double_struck_digit_one,  "symbols/True.html", ("The proposition True of " ^ nameMKTD3 ^ " (ASCII: True)"), "\\mathbf{1}"),
  (g_math_double_struck_digit_zero,  "symbols/False.html", ("The proposition False of " ^ nameMKTD3 ^ " (ASCII: False)"), "\\mathbf{0}"),
  ((g_leftwards_arrow ^ g_rightwards_arrow), "symbols/iff-conn.html", ("Logical bi-implication / equivalence connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;--&gt; / longleftrightarrow: leftarrow+rightarrow)"), "\\longleftrightarrow"),
  (g_long_left_right_arrow,      "symbols/iff-conn.html", ("Logical bi-implication / equivalence connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;--&gt; / longleftrightarrow)"), "\\longleftrightarrow"),
  (g_left_right_double_arrow,      "symbols/iff-conn.html", ("Logical bi-implication / equivalence connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;--&gt; / longleftrightarrow / Leftrightarrow)"), "\\Leftrightarrow"),
  ((g_em_dash ^ g_rightwards_arrow), "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1A ^ "-system: --&gt; / longrightarrow)"), "\\longrightarrow"),
  (("-" ^ g_rightwards_arrow),     "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1A ^ "-system: --&gt; / longrightarrow)"), "\\longrightarrow"),
  (g_long_rightwards_arrow,      "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1A ^ "-system: --&gt; / longrightarrow)"), "\\longrightarrow"),
  (g_rightwards_double_arrow,      "symbols/impl-conn.html", ("Material implication connective on formulas (" ^ nameMKTD1A ^ "-system: --&gt; / longrightarrow / Rightarrow)"), "\\Rightarrow"),
  (g_leftwards_double_arrow,      "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;-- / Leftarrow)"), "\\Leftarrow"),
  (g_long_leftwards_double_arrow,      "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;-- / Longleftarrow)"), "\\Longleftarrow"),
  ((g_em_dash ^ g_leftwards_arrow_from_bar), "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;-- / longleftarrow)"), "\\longleftarrow"),
  ((g_leftwards_arrow_from_bar ^ "-"),     "symbols/impl-conn.html", ("Converse implication connective on formulas (" ^ nameMKTD1A ^ "-system: &lt;-- / leftarrow-)"), "\\leftarrow"),
  (g_left_right_arrow,      "symbols/type-iff.html", ("Type-level equivalence / bi-arrow (" ^ nameMKTD3 ^ "-system: &lt;-&gt; / leftrightarrow)"), "\\leftrightarrow"),
  (g_rightwards_arrow,      "symbols/func-arrow.html", ("Function space / type arrow (" ^ nameMKTD3 ^ "-system: -&gt; / rightarrow)"), "\\rightarrow"),
  (g_leftwards_arrow_from_bar,      "symbols/func-arrow.html", ("Leftward arrow (" ^ nameMKTD3 ^ "-system: &lt;- / leftarrow)"), "\\leftarrow"),
  (g_multiplication_sign,          "symbols/prod-type.html", ("Binary Cartesian product type in " ^ nameMKTD3 ^ "-system (ASCII: *)"), "\\times"),
  (g_logical_and,      "symbols/and-conn.html", "Logical conjunction connective", "\\land"),
  (g_logical_or,      "symbols/or-conn.html", "Logical disjunction connective", "\\lor"),
  (g_n_ary_logical_and, "symbols/and-conn.html", "Conjunction of a finite list of formulas", "\\bigwedge"),
  (g_n_ary_logical_or, "symbols/or-conn.html", "Disjunction of a finite list of formulas", "\\bigvee"),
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
  (* [WHY] must be the glyph of s_less_eq in shared/libs/notation.ML (not loaded yet here), otherwise the
     LaTeX export passes the raw character through and pdflatex fails (#8123). *)
  (g_precedes_or_equal_to,      "symbols/card-leq-pred.html", "Less than or equal in cardinality predicate symbol", "\\preccurlyeq"),
  (g_precedes,      "symbols/card-lt-pred.html", "Strictly less in cardinality predicate symbol", "\\prec"),
  (g_identical_to,      "symbols/definitional-eq.html", "Definitional / syntactic identity symbol", "\\equiv"),
  (g_greek_cap_sigma,          "symbols/sigma-binder.html", "Dependent sum unary functional symbol Sigma(B), applied to a family B", "\\Sigma"),
  (g_greek_cap_pi,          "symbols/pi-binder.html", "Dependent product unary functional symbol Pi(B), applied to a family B", "\\Pi"),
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

(* [WHY] Pages are very long, so nothing goes at the end of a page.  The
   provenance line (generator, sources, build, changelog, notation registry, glossary) is shown
   at the top of every generated page; this is the one place that spells it.  Its look is the
   CSS class "page-provenance" of each generator's stylesheet.
   [generator] is the generator path, [sources_html] the already formatted source list.
   [changelog]: only MKTD1A has a changelog page (changelog.html, written by its generator); the
   pages of MKTD2 and MKTD3 linked it although it is not about them (2026-12-10). *)
fun page_provenance_html {generator : string, sources_html : string, rel_root : string,
                          changelog : bool} : string =
  htDivA [htAttr "class" "page-provenance"]
    ("Generated by " ^ htCode generator ^ " from " ^ sources_html ^ ". " ^ htBr ^
     build_stamp_html rel_root ^
     (if changelog then " &bull; " ^ htAA [htAttr "href" (rel_root ^ "changelog.html")] (nameMKTD1A ^ " changelog") else "") ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "symbols.html")] "Notation Registry" ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "glossary.html")] "Glossary");

structure HtmlCommon =
struct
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
  val get_git_build_hash = get_git_build_hash
  val build_stamp_html = build_stamp_html
  val page_provenance_html = page_provenance_html
  val get_git_commit_time_utc = get_git_commit_time_utc
  val get_git_build_info = get_git_build_info
end;

(* ---------------- Outline sections ----------------
   [WHY] The outlines were one flat list of 300+ statements. They are now a tree of collapsible
   sections defined in program/<system>/outline.txt (format: program/shared/html/outline_format.md).
   Only sections nest: a definition, a lemma and a theorem are rows of one form, in the order of the
   spec, so a row stands after the rows it uses. Every section is expanded by default but the last ones,
   with the lemmas that the spec does not place, and a spec heading marked [closed]. The outline starts with the type declarations
   ("Types") and the constants ("Constants") that no section places. Inside a
   section its own rows come first, constants, axioms, then definitions, lemmas and theorems (stable, so
   the spec order holds within one rank), then its subsections. A section marked {Name} is a
   namespace: it may hold its own constants and axioms, and gives its rows the derived names
   Name__row (anchor ids and tooltips only; the real names do not change). A section marked {signature}
   holds only declarations and definitions, and outline_tree refuses any other row in it.
   Entries keep their numbers; the tree only groups them. Both generators build their rows and
   call outline_tree. *)

(* The line under a theorem of an outline, Proof. (...) QED., starts where the kind of the row starts. The link leads to the page with the proof;
   js/formula_display.js shows the element proof_id of that page in the outline instead.
   [WHY] The outline does not contain the proofs: they are many times longer than the statements. *)
val proof_id = "proof";
fun outline_proof_line href =
  htSpanA [htAttr "class" "ol-proof"]
    ("Proof. " ^ htAA [htAttr "class" "ol-dots", htAttr "href" href, htAttr "title" "Show the proof"] "(...)" ^ " QED.") ^ "\n";

(* number: what the column of numbers shows, with an address if it is a link. html and text begin with the kind; the other
   lines of a row are indented by two.
   [WHY] The number is a field of its own. It was the beginning of html and of text, and four functions cut it out again: a
   number in another form, 6.21, stayed in the text file (2026-12-27). *)
type outline_row = {name : string, kind : string, number : {shown : string, href : string option}, html : string, text : string}
(* outline_prepare numbers the rows *)
fun unnumbered_row {name, kind, html, text} : outline_row =
  {name = name, kind = kind, number = {shown = "", href = NONE}, html = html, text = text};

datatype outline_mark = Unmarked | Structure of string | Signature

(* the structure around the rows of a section with this mark, inside the structure outer *)
fun outline_scope (outer : string option) (Structure s) = SOME s
  | outline_scope outer _ = outer;

datatype outline_node =
    OlSection of {title : string, expanded : bool, mark : outline_mark,
                  children : outline_node list}
  | OlItem of outline_row
  | OlNote of {html : string, text : string}   (* a comment, with its line end; it has no number *)

datatype outline_spec_line =
    OlsHeading of int * string * bool * outline_mark   (* level, title, expanded, mark *)
  | OlsEntry of string
  | OlsPlace of string   (* [name]: rows or sections that the generator supplies *)

fun read_outline_spec (fname: string) : outline_spec_line list =
  let
    val candidates = [fname, "program/" ^ fname, "../program/" ^ fname]
    fun try_open [] = raise Fail ("Cannot open outline spec: " ^ fname)
      | try_open (p :: ps) =
          (let val ins = TextIO.openIn p val c = TextIO.inputAll ins in TextIO.closeIn ins; c end)
          handle IO.Io _ => try_open ps
    fun trim s = Substring.string (Substring.dropr Char.isSpace (Substring.dropl Char.isSpace (Substring.full s)))
    val closedMark = "[closed]"
    (* a trailing {signature} marks a signature, any other {Name} a structure *)
    fun structureMark s =
      if String.isSuffix "}" s then
        case List.rev (String.fields (fn c => c = #"{") s) of
            nm :: (rest as _ :: _) =>
              let val name = String.substring (nm, 0, String.size nm - 1) in
                if name <> "" andalso CharVector.all (fn c => Char.isAlphaNum c orelse c = #"_") name
                then (trim (String.concatWith "{" (List.rev rest)), if name = "signature" then Signature else Structure name)
                else raise Fail ("outline spec: bad structure name {" ^ name ^ "}")
              end
          | _ => (s, Unmarked)
      else (s, Unmarked)
    fun parse line =
      let val t = trim line in
        if t = "" orelse String.isPrefix "#" t then NONE
        else if String.isPrefix "=" t then
          let
            val level = Substring.size (Substring.takel (fn c => c = #"=") (Substring.full t))
            val (rest, mark) = structureMark (trim (String.extract (t, level, NONE)))
            val closed = String.isSuffix closedMark rest
            val title = if closed then trim (String.substring (rest, 0, String.size rest - String.size closedMark)) else rest
          in SOME (OlsHeading (level, title, not closed, mark)) end
        else if String.isPrefix "[" t andalso String.isSuffix "]" t then SOME (OlsPlace (String.substring (t, 1, size t - 2)))
        else SOME (OlsEntry t)
      end
  in List.mapPartial parse (String.fields (fn c => c = #"\n") (try_open candidates)) end;

(* The outline of a library written in .mktd3 files (PLAN 11 step 4, #8422): section "T" and
   subsection "T" are headings, term theorem NAME an entry, use "f" the entries of f where it is used
   first, as the MKTD3 loader (program/mktd3/theories/pedestal_term_reader.ML) reads them.
   [WHY] Display only: the loader decides what the theorems are; this reads the same lines for the
   pages, also in generators that do not load the MKTD3 pedestal. *)
fun read_nbg_outline_spec (fname: string) : outline_spec_line list =
  let
    val seen = ref ([] : string list)
    fun locate f =
      case List.find (fn p => OS.FileSys.access (p, []))
             [f, "program/" ^ f, "../program/" ^ f] of
        SOME p => p
      | NONE => raise Fail ("Cannot open .mktd3 file: " ^ f)
    fun dirOf f = case List.rev (String.fields (fn c => c = #"/") f) of
                    _ :: rest => String.concatWith "/" (List.rev ("" :: rest)) | [] => ""
    fun quoted line = case String.fields (fn c => c = #"\"") line of _ :: q :: _ => q | _ => ""
    fun words line = String.tokens Char.isSpace line
    fun file f =
      if List.exists (fn g => g = f) (!seen) then []
      else
        let
          val _ = seen := f :: !seen
          val text = let val ins = TextIO.openIn (locate f) val c = TextIO.inputAll ins in TextIO.closeIn ins; c end
          fun line l =
            case words l of
              "use" :: q :: _ => if String.isPrefix "\"" q then file (dirOf f ^ quoted l) else []   (* else the entries to use in a label *)
            | "section" :: _ => [OlsHeading (1, quoted l, true, Unmarked)]
            | "subsection" :: _ => [OlsHeading (2, quoted l, true, Unmarked)]
            | "term" :: "theorem" :: name :: _ => [OlsEntry name]
            | _ => []
        in List.concat (List.map line (String.fields (fn c => c = #"\n") text)) end
  in file fname end;

(* Order of the kinds inside a section: type declarations, constants, axioms (and postulates), then
   definitions, lemmas, theorems and rules. *)
fun outline_kind_rank (k : string) : int =
  (* the first word: "Axm Schema" ranks as Axm *)
  case String.tokens Char.isSpace k of
    "Typ" :: _ => 0 | "Sort" :: _ => 0 | "Symb" :: _ => 1 | "Axm" :: _ => 2 | "Pst" :: _ => 2 | _ => 3;

(* A section's children: its own rows first, sorted stably by kind rank, then its subsections in
   spec order. *)
fun outline_sort_children (cs : outline_node list) : outline_node list =
  let
    val (rows, sections) = List.partition (fn OlSection _ => false | _ => true) cs
    fun rank (OlItem {kind, ...}) = outline_kind_rank kind
      | rank (OlNote _) = ~1
      | rank (OlSection _) = 4
    fun insert x [] = [x]
      | insert x (y :: ys) = if rank x < rank y then x :: y :: ys else y :: insert x ys
  in List.foldl (fn (x, acc) => insert x acc) [] rows @ sections end;

(* Builds the tree. items: every row, in number order, type declarations (kind "Typ") and
   symbols (kind symbolWord, "Symb") included; lemmas
   likewise (kind "Lem"). The spec places both. follows l: the row after which a lemma stands that the
   spec does not place (e.g. a membership lemma after its definition); extra l: the name of a collapsed
   trailing section for the other lemmas (e.g. "Congruence rules"). Unplaced type declarations and
   constants form the leading sections "Types" and "Constants", other unplaced entries the
   section "Not yet sorted"; an entry placed twice or an unknown name is an error.
   places: what stands at the lines [name] of the spec. At [membership] stand the lemmas that follow the rows above
   that line, instead of behind their rows. *)
fun outline_tree {spec : outline_spec_line list,
                  items : outline_row list,
                  lemmas : outline_row list,
                  places : (string * outline_node list) list,
                  follows : string -> string option,
                  extra : string -> string option} : outline_node list =
  let
    fun lookup (xs : outline_row list) n = List.find (fn r => #name r = n) xs
    fun section (title, expanded, mark, children) =
      let
        fun declares (OlItem {name, kind, ...}) =
              outline_kind_rank kind < 2 orelse hd (String.tokens Char.isSpace kind) = "Def" orelse
              isSome (follows name) orelse   (* a lemma that states what its definition says *)
              raise Fail ("outline: the signature " ^ title ^ " has the row " ^ name ^ ", which is no declaration or definition")
          | declares (OlSection {children, ...}) = List.all declares children
          | declares (OlNote _) = true
        val _ = if mark = Signature then ignore (List.all declares children) else ()
      in OlSection {title = title, expanded = expanded, mark = mark, children = outline_sort_children children} end
    val placed = List.mapPartial (fn OlsEntry e => SOME e | _ => NONE) spec
    fun isPlaced e = List.exists (fn x => x = e) placed
    val _ = List.app (fn e =>
              (if Option.isSome (lookup (items @ lemmas) e) then () else raise Fail ("outline spec: unknown entry " ^ e);
               if List.length (List.filter (fn x => x = e) placed) > 1
               then raise Fail ("outline spec: entry placed twice: " ^ e) else ())) placed
    val unplacedLemmas = List.filter (fn r => not (isPlaced (#name r))) lemmas
    fun followers r = List.map OlItem (List.filter (fn l => follows (#name l) = SOME (#name r)) unplacedLemmas)
    fun entry e = case lookup (items @ lemmas) e of SOME r => r | NONE => raise Fail e
    val membership = "membership"
    fun above [] = []
      | above (OlsPlace p :: rest) = if p = membership then [] else above rest
      | above (OlsEntry e :: rest) = e :: above rest
      | above (_ :: rest) = above rest
    val collected = if List.exists (fn l => l = OlsPlace membership) spec then above spec else []
    (* a row and the lemmas that follow it *)
    fun item r = OlItem r :: (if List.exists (fn e => e = #name r) collected then [] else followers r)
    fun placeNamed p =
      if p = membership then List.concat (List.map (followers o entry) collected)
      else case List.find (fn (n, _) => n = p) places of
               SOME (_, nodes) => nodes
             | NONE => raise Fail ("outline spec: unknown place [" ^ p ^ "]")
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
        | OlsEntry e :: rest => let val (sib, r) = build level rest in (item (entry e) @ sib, r) end
        | OlsPlace p :: rest => let val (sib, r) = build level rest in (placeNamed p @ sib, r) end
    val (tree, _) = build 0 spec
    val unplaced = List.filter (fn r => not (isPlaced (#name r))) items
    fun isType r = outline_kind_rank (#kind (r : outline_row)) = 0
    val unplacedTypes = List.filter isType unplaced
    fun isVariable (row : outline_row) = List.exists (fn kind => kind = #kind row) ["Var", "Metavar", "Param"]
    val variables = List.filter isVariable unplaced
    val unplacedConstants = List.filter (fn r => #kind r = symbolWord) unplaced
    val notations = List.filter (fn r => #kind r = notationWord) unplaced
    val unplacedOthers = List.filter (fn r => not (isType r orelse isVariable r) andalso
      #kind r <> symbolWord andalso #kind r <> notationWord) unplaced
    val orphanLemmas = List.filter (fn r =>
      case follows (#name r) of SOME e => not (isPlaced e) | NONE => true) unplacedLemmas
    fun extraName l = case extra l of SOME n => n | NONE => "Other lemmas"
    val extraTitles =
      List.foldl (fn (r, acc) => let val n = extraName (#name r) in
                    if List.exists (fn x => x = n) acc then acc else acc @ [n] end) [] orphanLemmas
    val extraSections =
      List.map (fn n => section (n, false, Unmarked,
        List.mapPartial (fn r => if extraName (#name r) = n then SOME (OlItem r) else NONE) orphanLemmas))
        extraTitles
    fun leading (title, rs) = if List.null rs then [] else [section (title, true, Unmarked, List.concat (List.map item rs))]
    val unsorted = if List.null unplacedOthers then []
                   else [section ("Not yet sorted", true, Unmarked, List.concat (List.map item unplacedOthers))]
  in leading ("Types", unplacedTypes) @ leading ("Notation", notations) @ leading ("Variables and parameters", variables) @ leading ("Constants", unplacedConstants) @
     tree @ unsorted @ extraSections end;

fun outline_count (OlSection {children, ...}) = List.foldl (fn (c, n) => n + outline_count c) 0 children
  | outline_count (OlItem _) = 1
  | outline_count (OlNote _) = 0;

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

(* [WHY] (operator, 2026-12-18) definitions: (row, definition) pairs. When both rows are in the tree,
   the row's number links to its own page (where its name linked) and its name to the definition's
   row in the outline: "92 Symb isIndexedUnionClosed" goes to "Def def_indexed_union_closed". *)
fun outline_prepare {aliases, definitions, tree} =
  let
    val paths = HashArray.hash 512 : string HashArray.hash
    val anchors = HashArray.hash 512 : string HashArray.hash
    fun index st (OlItem r) =
          (HashArray.update (paths, outline_name_href r, #name r);
           HashArray.update (anchors, #name r, outline_derived_name st (#name r)))
      | index st (OlSection {mark, children, ...}) = List.app (index (outline_scope st mark)) children
      | index _ (OlNote _) = ()
    val _ = List.app (index NONE) tree
    val _ = List.app (fn (path, name) =>
              if Option.isSome (HashArray.sub (anchors, name)) then HashArray.update (paths, path, name)
              else raise Fail ("outline: missing destination " ^ name ^ " for " ^ path)) aliases
    fun target path =
      case HashArray.sub (paths, path) of SOME name => "#" ^ valOf (HashArray.sub (anchors, name))
        | NONE => path
    val next = ref 0
    fun prepare (OlItem r) =
          let val _ = next := !next + 1
              val n = Int.toString (!next)
              val (nameLink, afterName) = Substring.position htAClose (Substring.full (#html r))
              val definition =
                case List.find (fn (row, _) => row = #name r) definitions of
                    SOME (_, d) => Option.map (fn a => (d, a)) (HashArray.sub (anchors, d))
                  | NONE => NONE
              val (numberLink, shownName) =
                case definition of
                    NONE => (NONE, Substring.string nameLink)
                  | SOME (_, anchor) =>
                      let val own = outline_name_href r
                          val marker = "href=\"" ^ own ^ "\""
                          val (head, rest) = Substring.position marker nameLink
                      in (SOME own,
                          Substring.string head ^ "href=\"#" ^ anchor ^ "\"" ^
                          Substring.string (Substring.triml (size marker) rest)) end
              val html = shownName ^ outline_map_hrefs target (Substring.string afterName)
          in OlItem {name = #name r, kind = #kind r, number = {shown = n, href = numberLink}, html = html, text = #text r} end
      | prepare (OlSection {title, expanded, mark, children}) =
          OlSection {title = title, expanded = expanded, mark = mark,
                     children = List.map prepare children}
      | prepare (n as OlNote _) = n
  in List.map prepare tree end;

(* The width of the column of numbers: the longest number and a space (operator, 2026-12-27). The numbers of some
   systems are positions such as 1528, of others a section and a position, 6.194. *)
fun outline_number_width (nodes : outline_node list) =
  let fun longest (OlItem {number, ...}, n) = Int.max (n, size (#shown number))
        | longest (OlSection {children, ...}, n) = List.foldl longest n children
        | longest (OlNote _, n) = n
  in List.foldl longest 0 nodes + 1 end;

fun outline_tree_html (nodes : outline_node list) : string =
  let
    (* [WHY] The column has its width from the style (outline_number_width). Spaces that fill it up would lie over the kind
       and the name of the row and take the clicks on them. The one space separates them in copied text. *)
    fun number_cell {shown, href} = htSpanA [htAttr "class" "ol-num"]
      ((case href of NONE => shown | SOME address => htAA [htAttr "href" address] shown) ^ " ")
    fun details cls expanded summary body =
      htDetailsA ([htAttr "class" cls] @ (if expanded then [htFlag "open"] else []))
        (htSummaryA [htAttr "class" "ol-head"] summary ^ body)
    fun row st (r : outline_row) =
      let val d = outline_derived_name st (#name r)
      in htSpanA ([htAttr "id" d] @ (if Option.isSome st then [htAttr "title" d] else [])) (number_cell (#number r) ^ #html r) end
    fun node st (n as OlSection {title, expanded, mark, children}) =
          let val st' = outline_scope st mark in
            details "ol-sec" expanded (html_escape title ^ " (" ^ Int.toString (outline_count n) ^ ")" ^
                                       (case mark of Structure s => "   structure " ^ html_escape s | Signature => "   signature" | Unmarked => ""))
              (String.concat (List.map (node st') children))
          end
      | node st (OlItem r) = row st r
      | node _ (OlNote {html, ...}) = html
  in String.concat (List.map (node NONE) nodes) end;

(* The rows of the tree without the numbers. Section titles and remarks are comments of a theory file. *)
fun outline_tree_text (nodes : outline_node list) : string =
  let
    fun row st (r : outline_row) =
      let val (first, others) = Substring.splitl (fn c => c <> #"\n") (Substring.full (#text r))
      in
        Substring.string first ^
        (if Option.isSome st then "   " ^ outline_comment_text (outline_derived_name st (#name r)) else "") ^
        Substring.string others
      end
    fun node st depth (OlSection {title, mark, children, ...}) =
          let val st' = outline_scope st mark in
            "\n" ^ commentMark ^ " " ^ CharVector.tabulate (depth + 1, fn _ => #"=") ^ " " ^ title ^
            (case mark of Structure s => "   {structure " ^ s ^ "}" | Signature => "   {signature}" | Unmarked => "") ^ "\n" ^
            (* [WHY] a subsection starts with its own blank line; only rows need one here *)
            (case children of OlSection _ :: _ => "" | _ => "\n") ^
            String.concat (List.map (node st' (depth + 1)) children)
          end
      | node st _ (OlItem r) = row st r
      | node _ _ (OlNote {text, ...}) = text
  in String.concat (List.map (node NONE 0) nodes) end;

(* The theory file of an outline whose entries have no .obt source.
   sections: the file that places the entries, if there is one. *)
(* A theory file as parts of pages, coloured (tools/view_obt.py): "rules" gives its rule blocks with their
   comments, "Thm_NAME" the proof of a theorem. path: from program/. *)
(* [WHY] A theory file may use others (DIHoTT uses hott.obt). The pages and the download show one complete file, so everything
   reads the text that tools/theory_files.py joins; for a file that uses none it is the file. *)
fun theory_file_text path =
  let
    val out = OS.FileSys.tmpName ()
    val ok = OS.Process.isSuccess (OS.Process.system ("python3 ../tools/theory_files.py " ^ path ^ " " ^ out))
    val i = TextIO.openIn out
    val text = TextIO.inputAll i before TextIO.closeIn i
  in OS.FileSys.remove out; if ok then text else raise Fail ("the text of " ^ path ^ " was not written") end;

fun theory_file_fragments path : string -> string option =
  let
    val dir = OS.FileSys.tmpName ()
    val _ = OS.FileSys.remove dir handle OS.SysErr _ => ()
    fun read file = let val i = TextIO.openIn file in TextIO.inputAll i before TextIO.closeIn i end
  in
    let val whole = dir ^ ".obt"
        val out = TextIO.openOut whole
        val () = TextIO.output (out, theory_file_text path) before TextIO.closeOut out
        val ok = OS.Process.isSuccess (OS.Process.system ("python3 ../tools/view_obt.py " ^ whole ^ " --fragments " ^ dir))
    in OS.FileSys.remove whole; if ok then () else raise Fail ("the fragments of " ^ path ^ " were not written") end;
    fn name => let val file = dir ^ "/" ^ name ^ ".html"
               in if OS.FileSys.access (file, []) then SOME (read file) else NONE end
  end;

(* The first section of an outline: the rules of the theory file path. notes: what the reader must know about them. *)
fun outline_rules_html path notes rules =
  htDetailsA [htAttr "class" "ol-sec", htFlag "open"]
    (htSummaryA [htAttr "class" "ol-head"] ("Rules, as written in " ^ html_escape path) ^
     htDivA [htAttr "class" "obt"]
       (String.concat (List.map (fn n => outline_comment_html n ^ "\n") notes) ^
        (if null notes then "" else "\n") ^ rules));

(* The same section in the file that the outline gives for download. *)
fun outline_rules_text path notes =
  let
    val i = TextIO.openIn path
    val lines = String.fields (fn c => c = #"\n") (TextIO.inputAll i) before TextIO.closeIn i
    (* the comment at the beginning is about the file *)
    fun body ("" :: rest) = rest | body (_ :: rest) = body rest | body [] = []
  in "\n# = Rules\n\n" ^ String.concat (List.map (fn n => "# " ^ n ^ "\n") notes) ^ "\n" ^
     String.concatWith "\n" (body lines) end;

(* rules: the text of the first section (outline_rules_text), or "" *)
fun outline_text {system, source, generator, sections, kinds, rules, tree} =
  String.concat (List.map (fn line => outline_comment_text line ^ "\n")
    ([outline_text_file system,
      "AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.",
      "Source: " ^ source,
      "Generator: " ^ generator] @
     (case sections of SOME file => ["Sections: " ^ file] | NONE => []) @
     ["An entry: kind, name; statement. Kinds: " ^ kinds ^ ".",
      "The statements are written in the notation of the outline, without proofs; this file is not checked."] @
     (if has_theory_file system
      then ["The theory file with the proofs, which ./obelisk compile checks: " ^ outline_theory_file system ^ "."]
      else []))) ^
  "\n" ^ outline_intro_text system ^
  rules ^ outline_tree_text tree;

use "shared/html/used_by.ML";
use "shared/html/shared_theorems.ML";  (* the field "In Systems"; uses the outline functions above *)
