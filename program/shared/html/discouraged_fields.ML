(* program/shared/html/discouraged_fields.ML: the label "usage discouraged" (shared/libs/discouraged_usage.ML) on the pages and
   in the outline of a system that gives its labels as a list. What is shown: docs/want/PRESENTATION_RULES.md, "Discouraged
   usage". MKTD1A shows the same with its linked comments (mktd1/site/mktd1_entry_rows.ML, mktd1_outline.ML).
   Loaded by shared/html/minimal_system_pages.ML and mktd3/site/dependent_html_common.ML. *)

structure DiscouragedFields =
struct
  type labels = (string * DiscouragedUsage.Advice) list

  fun advice (labels : labels) name = Option.map #2 (List.find (fn (n, _) => n = name) labels)
  fun reason_html root reason =
    htAA [htAttr "href" (root ^ "glossary/math.html#discouraged-usage")] (DiscouragedUsage.reasonName reason)
  fun list names = String.concatWith ", " names

  (* the rows of the page of an entry, (label, html). root: from the page to the root of the site pages; link: the html of a
     name with a link to its page *)
  fun fields (labels : labels) root (link : string -> string) name : (string * string) list =
    let
      fun named what names = if null names then "" else ". " ^ what ^ ": " ^ list (List.map link names)
      val better = List.filter (fn (_, {use, ...} : DiscouragedUsage.Advice) => DiscouragedUsage.member use name) labels
    in
      (case advice labels name of
           NONE => []
         | SOME {reason, use, allowed} =>
             [("Usage discouraged",
               reason_html root reason ^ named "Use instead" use ^ named "Uses that are allowed" allowed ^ ".")]) @
      (if null better then [] else [("To be used instead of", list (List.map (link o #1) better) ^ ".")])
    end

  (* the comment under the entry in the outline, "" without a label *)
  fun comment reasonOf link labels name =
    case advice labels name of
        NONE => ""
      | SOME {reason, use, ...} =>
          "usage discouraged: " ^ reasonOf reason ^ (if null use then "" else "; use instead: " ^ list (List.map link use))
  fun outline_text (labels : labels) name =
    outline_comment_text (comment DiscouragedUsage.reasonName (fn n => n) labels name)
  fun outline_html (labels : labels) link name =
    case comment (reason_html "") link labels name of
        "" => ""
      | c => htSpanA [htAttr "class" "ol-comment"] (commentMark ^ " " ^ c)
end;
