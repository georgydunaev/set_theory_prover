(* ========================================================================= *)
(* set_theory_prover/program/html_common.ML                                  *)
(* Shared SML HTML, Plain-Text, JSON Escaping & File I/O Helpers             *)
(* Used across html_generator.ML (MKTD1-system / MKTD1-prover / MKTD1-theory), *)
(* symbol_pages.ML, nbg_html_generator.ML (MKTD2-system / MKTD2-prover /     *)
(* MKTD2-theory), and export_theory_db.ML.                                   *)
(*                                                                           *)
(* [WHY] De-duplicates string replacement, ANSI/HTML stripping, whitespace   *)
(* normalization, HTML/JSON escaping, and output file writers across the     *)
(* Pure SML documentation and theory database generators (Ticket #8068).     *)
(* [SEE: docs/PURE_SML_GENERATOR_ARCHITECTURE.md]                            *)
(* ========================================================================= *)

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
          if c = #"\027" then loop (skip_esc (i + 1)) acc
          else if c = #"\r" then loop (i + 1) acc
          else loop (i + 1) (c :: acc)
        end
  in
    loop 0 []
  end;

fun strip_html_tags s =
  let
    val len = String.size s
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
          if c = #"<" then loop (skip_tag (i + 1)) acc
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

fun write_file path content =
  let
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

(* Contextual mixfix scanner for { ... | ... } (CpKappa), {a, b} (CpUPair), {a} (CpSingleton) *)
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
      else if c = #"\027" then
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
       "Class comprehension { x | \207\151 } (AST constructor: CpKappa, binder)",
       "\\{", " \\mid ", "\\}")
  | brace_kind_meta BraceUPair =
      ("symbols/upair-op.html",
       "Unordered pair {a, b} (AST constructor: CpUPair, functional symbol)",
       "\\{", " \\mid ", "\\}")
  | brace_kind_meta BraceSingleton =
      ("symbols/singleton-op.html",
       "Singleton set {a} (AST constructor: CpSingleton, functional symbol)",
       "\\{", " \\mid ", "\\}");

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
end;
