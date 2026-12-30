(**
  program/mktd1/site/mktd1_linked_text.ML
  Coloured terminal text as HTML, the address of a symbol page, and the ASCII form of a sign. The links in formulas and in
  formation rules come from the syntax trees (mktd1_tree_printer.ML).
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.
**)

fun ansi_to_html s =
  let
    val len = String.size s
    fun close_all 0 acc = acc
      | close_all n acc = close_all (n - 1) (htSpanClose :: acc)

    fun match_prefix pref i =
      let
        val plen = String.size pref
      in
        i + plen <= len andalso String.substring(s, i, plen) = pref
      end

    val codes = [
      ((g_esc ^ "[1;30m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[1;31m"), (htSpanOpenA [htAttr "class" "ansi-bold-red"])),
      ((g_esc ^ "[1;32m"), (htSpanOpenA [htAttr "class" "ansi-bold-green"])),
      ((g_esc ^ "[1;33m"), (htSpanOpenA [htAttr "class" "ansi-bold-yellow"])),
      ((g_esc ^ "[1;34m"), (htSpanOpenA [htAttr "class" "ansi-bold-blue"])),
      ((g_esc ^ "[1;35m"), (htSpanOpenA [htAttr "class" "ansi-bold-magenta"])),
      ((g_esc ^ "[1;36m"), (htSpanOpenA [htAttr "class" "ansi-bold-cyan"])),
      ((g_esc ^ "[1;37m"), (htSpanOpenA [htAttr "class" "ansi-bold-white"])),
      ((g_esc ^ "[0;30m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[0;31m"), (htSpanOpenA [htAttr "class" "ansi-light-red"])),
      ((g_esc ^ "[0;32m"), (htSpanOpenA [htAttr "class" "ansi-light-green"])),
      ((g_esc ^ "[0;33m"), (htSpanOpenA [htAttr "class" "ansi-yellow"])),
      ((g_esc ^ "[0;34m"), (htSpanOpenA [htAttr "class" "ansi-light-blue"])),
      ((g_esc ^ "[0;35m"), (htSpanOpenA [htAttr "class" "ansi-light-magenta"])),
      ((g_esc ^ "[0;36m"), (htSpanOpenA [htAttr "class" "ansi-cyan"])),
      ((g_esc ^ "[0;37m"), (htSpanOpenA [htAttr "class" "ansi-white"])),
      ((g_esc ^ "[0;90m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[0;91m"), (htSpanOpenA [htAttr "class" "ansi-light-red"])),
      ((g_esc ^ "[0;92m"), (htSpanOpenA [htAttr "class" "ansi-light-green"])),
      ((g_esc ^ "[0;93m"), (htSpanOpenA [htAttr "class" "ansi-light-yellow"])),
      ((g_esc ^ "[0;94m"), (htSpanOpenA [htAttr "class" "ansi-light-blue"])),
      ((g_esc ^ "[0;95m"), (htSpanOpenA [htAttr "class" "ansi-light-magenta"])),
      ((g_esc ^ "[0;96m"), (htSpanOpenA [htAttr "class" "ansi-light-cyan"])),
      ((g_esc ^ "[0;97m"), (htSpanOpenA [htAttr "class" "ansi-white"])),
      ((g_esc ^ "[1;90m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[1;91m"), (htSpanOpenA [htAttr "class" "ansi-bold-red"])),
      ((g_esc ^ "[1;92m"), (htSpanOpenA [htAttr "class" "ansi-bold-green"])),
      ((g_esc ^ "[1;93m"), (htSpanOpenA [htAttr "class" "ansi-bold-yellow"])),
      ((g_esc ^ "[1;94m"), (htSpanOpenA [htAttr "class" "ansi-bold-blue"])),
      ((g_esc ^ "[1;95m"), (htSpanOpenA [htAttr "class" "ansi-bold-magenta"])),
      ((g_esc ^ "[1;96m"), (htSpanOpenA [htAttr "class" "ansi-bold-cyan"])),
      ((g_esc ^ "[1;97m"), (htSpanOpenA [htAttr "class" "ansi-bold-white"])),
      ((g_esc ^ "[44m"),   (htSpanOpenA [htAttr "class" "ansi-bg-blue"]))
    ]

    fun find_code i [] = NONE
      | find_code i ((code, tag) :: rest) =
          if match_prefix code i then SOME (String.size code, tag)
          else find_code i rest

    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)

    fun loop i open_spans acc =
      if i >= len then
        String.concat (List.rev (close_all open_spans acc))
      else if match_prefix (g_esc ^ "[0m") i then
        loop (i + 4) 0 (close_all open_spans acc)
      else if String.sub(s, i) = c_esc then
        case find_code i codes of
            SOME (clen, tag) => loop (i + clen) (open_spans + 1) (tag :: acc)
          | NONE => loop (skip_esc (i + 1)) open_spans acc
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) open_spans acc
      else
        let
          val c = String.sub(s, i)
          val escaped =
            case c of
                #"&" => "&amp;"
              | #"<" => "&lt;"
              | #">" => "&gt;"
              | _ => String.str c
        in
          loop (i + 1) open_spans (escaped :: acc)
        end
  in
    loop 0 0 []
  end;

fun resolve_sym_href base_href href =
  if String.isPrefix "#" href then base_href ^ href
  else
    let val rel_root = if String.isPrefix "../" base_href then "../" else ""
    in rel_root ^ href end;

(* The ASCII form of a text and of one sign; the table is AnsiiParser.signsInAscii (mktd1/ansii_parser.ML). *)
fun collapse_double_spaces s =
  if String.isSubstring "  " s then
    collapse_double_spaces (str_replace "  " " " s)
  else s;

fun unicode_str_to_ansii s =
  collapse_double_spaces (List.foldl (fn ((sign, ascii), acc) => str_replace sign ascii acc) s AnsiiParser.signsInAscii);

fun sign_to_ansii sign =
  case List.find (fn (s, _) => s = sign) AnsiiParser.signsInAscii of
      SOME (_, ascii) => ascii
    | NONE => sign;
