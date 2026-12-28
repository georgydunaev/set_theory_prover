(* program/shared/html/displayed_names.ML: a printed formula with marked names of variables (shared/libs/marked_names.ML) as
   HTML and as plain text.
   Loaded by shared/html/minimal_system_pages.ML and mktd3/site/dependent_html_common.ML, after html_common.ML. *)

use "shared/libs/display_name.ML";
use "shared/libs/marked_names.ML";

structure DisplayedNames =
struct
  open MarkedNames
  val html = replaced html_escape (DisplayName.html {old = html_escape, subscript = htSub})
end;
