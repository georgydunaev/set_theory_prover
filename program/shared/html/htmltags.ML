(* program/shared/html/htmltags.ML: the only SML file that spells HTML tags and attributes.

   [WHY] Rule "one change in one file": a generator never writes "<code>" or "</strong>"; it calls
   the functions below. To change how something is marked up (another tag, a CSS class, an
   attribute) everywhere, change its one definition here.
   Two layers, as for characters (shared/libs/unicodedefs.ML glyphs, shared/libs/notation.ML roles):
     - element layer: htElem / htOpen / htClose and one function per tag (htCode, htStrong, ...);
     - role layer, at the end: what a piece of a page IS (an entry reference, a field name, ...),
       mapped to its markup. Generators should prefer role functions where one exists.
   Pure Standard ML, no dependencies; tests/test_html_in_source.py checks that no other SML
   file contains an HTML tag in a string. *)

(* ---- element layer ---------------------------------------------------- *)

type htAttrs = string list;

(* An attribute is its own text, starting with a space: htAttr "class" "x" = " class=\"x\"",
   htFlag "async" = " async". *)
fun htAttr key value = " " ^ key ^ "=\"" ^ value ^ "\"";
fun htFlag key = " " ^ key;

fun htOpenA tag (attrs : htAttrs) = "<" ^ tag ^ String.concat attrs ^ ">";
fun htOpen tag = htOpenA tag [];
fun htClose tag = "</" ^ tag ^ ">";
fun htElemA tag (attrs : htAttrs) body = htOpenA tag attrs ^ body ^ htClose tag;
fun htElem tag body = htElemA tag [] body;
fun htVoidA tag (attrs : htAttrs) = htOpenA tag attrs;
fun htVoid tag = htOpen tag;

fun htClass c : htAttrs = [htAttr "class" c];


(* Document parts that are not elements. *)
val htDoctype = "<!DOCTYPE html>";
val htCommentOpen = "<!--";
val htCommentClose = "-->";
fun htComment body = htCommentOpen ^ body ^ htCommentClose;

(* ---- one function family per tag ---------------------------------------
   htX body, htXA attrs body: the whole element; htXOpen(A) / hXClose: its two halves, for
   elements whose content is produced elsewhere (page headers and footers). Void elements
   (br, meta, ...) have only htX / hXA. *)

fun htA body = htElem "a" body;
fun htAA attrs body = htElemA "a" attrs body;
val htAOpen = htOpen "a";
fun htAOpenA attrs = htOpenA "a" attrs;
val htAClose = htClose "a";

fun htBody body = htElem "body" body;
fun htBodyA attrs body = htElemA "body" attrs body;
val htBodyOpen = htOpen "body";
fun htBodyOpenA attrs = htOpenA "body" attrs;
val htBodyClose = htClose "body";

val htBr = htVoid "br";
fun htBrA attrs = htVoidA "br" attrs;

fun htButton body = htElem "button" body;
fun htButtonA attrs body = htElemA "button" attrs body;
val htButtonOpen = htOpen "button";
fun htButtonOpenA attrs = htOpenA "button" attrs;
val htButtonClose = htClose "button";

fun htCode body = htElem "code" body;
fun htCodeA attrs body = htElemA "code" attrs body;
val htCodeOpen = htOpen "code";
fun htCodeOpenA attrs = htOpenA "code" attrs;
val htCodeClose = htClose "code";

fun htDiv body = htElem "div" body;
fun htDivA attrs body = htElemA "div" attrs body;
val htDivOpen = htOpen "div";
fun htDivOpenA attrs = htOpenA "div" attrs;
val htDivClose = htClose "div";

fun htEm body = htElem "em" body;
fun htEmA attrs body = htElemA "em" attrs body;
val htEmOpen = htOpen "em";
fun htEmOpenA attrs = htOpenA "em" attrs;
val htEmClose = htClose "em";

fun htFooter body = htElem "footer" body;
fun htFooterA attrs body = htElemA "footer" attrs body;
val htFooterOpen = htOpen "footer";
fun htFooterOpenA attrs = htOpenA "footer" attrs;
val htFooterClose = htClose "footer";

fun htH1 body = htElem "h1" body;
fun htH1A attrs body = htElemA "h1" attrs body;
val htH1Open = htOpen "h1";
fun htH1OpenA attrs = htOpenA "h1" attrs;
val htH1Close = htClose "h1";

fun htH2 body = htElem "h2" body;
fun htH2A attrs body = htElemA "h2" attrs body;
val htH2Open = htOpen "h2";
fun htH2OpenA attrs = htOpenA "h2" attrs;
val htH2Close = htClose "h2";

fun htHead body = htElem "head" body;
fun htHeadA attrs body = htElemA "head" attrs body;
val htHeadOpen = htOpen "head";
fun htHeadOpenA attrs = htOpenA "head" attrs;
val htHeadClose = htClose "head";

fun htHeader body = htElem "header" body;
fun htHeaderA attrs body = htElemA "header" attrs body;
val htHeaderOpen = htOpen "header";
fun htHeaderOpenA attrs = htOpenA "header" attrs;
val htHeaderClose = htClose "header";

fun htHtml body = htElem "html" body;
fun htHtmlA attrs body = htElemA "html" attrs body;
val htHtmlOpen = htOpen "html";
fun htHtmlOpenA attrs = htOpenA "html" attrs;
val htHtmlClose = htClose "html";

fun htLi body = htElem "li" body;
fun htLiA attrs body = htElemA "li" attrs body;
val htLiOpen = htOpen "li";
fun htLiOpenA attrs = htOpenA "li" attrs;
val htLiClose = htClose "li";

fun htMain body = htElem "main" body;
fun htMainA attrs body = htElemA "main" attrs body;
val htMainOpen = htOpen "main";
fun htMainOpenA attrs = htOpenA "main" attrs;
val htMainClose = htClose "main";

val htMeta = htVoid "meta";
fun htMetaA attrs = htVoidA "meta" attrs;
fun htLinkA attrs = htVoidA "link" attrs;

fun htNav body = htElem "nav" body;
fun htNavA attrs body = htElemA "nav" attrs body;
val htNavOpen = htOpen "nav";
fun htNavOpenA attrs = htOpenA "nav" attrs;
val htNavClose = htClose "nav";

fun htOl body = htElem "ol" body;
fun htOlA attrs body = htElemA "ol" attrs body;
val htOlOpen = htOpen "ol";
fun htOlOpenA attrs = htOpenA "ol" attrs;
val htOlClose = htClose "ol";

fun htP body = htElem "p" body;
fun htPA attrs body = htElemA "p" attrs body;
val htPOpen = htOpen "p";
fun htPOpenA attrs = htOpenA "p" attrs;
val htPClose = htClose "p";

fun htPre body = htElem "pre" body;
fun htPreA attrs body = htElemA "pre" attrs body;
val htPreOpen = htOpen "pre";
fun htPreOpenA attrs = htOpenA "pre" attrs;
val htPreClose = htClose "pre";

fun htNoscript body = htElem "noscript" body;
fun htScript body = htElem "script" body;
fun htScriptA attrs body = htElemA "script" attrs body;
val htScriptOpen = htOpen "script";
fun htScriptOpenA attrs = htOpenA "script" attrs;
val htScriptClose = htClose "script";

fun htSection body = htElem "section" body;
fun htSectionA attrs body = htElemA "section" attrs body;
(* Collapsible block (outlines): <details> with a <summary> line; htFlag "open" expands it. *)
fun htDetailsA attrs body = htElemA "details" attrs body;
fun htSummaryA attrs body = htElemA "summary" attrs body;
val htSectionOpen = htOpen "section";
fun htSectionOpenA attrs = htOpenA "section" attrs;
val htSectionClose = htClose "section";

fun htSmall body = htElem "small" body;
fun htSmallA attrs body = htElemA "small" attrs body;
val htSmallOpen = htOpen "small";
fun htSmallOpenA attrs = htOpenA "small" attrs;
val htSmallClose = htClose "small";

fun htSpan body = htElem "span" body;
fun htSpanA attrs body = htElemA "span" attrs body;
val htSpanOpen = htOpen "span";
fun htSpanOpenA attrs = htOpenA "span" attrs;
val htSpanClose = htClose "span";

fun htStrong body = htElem "strong" body;
fun htStrongA attrs body = htElemA "strong" attrs body;
val htStrongOpen = htOpen "strong";
fun htStrongOpenA attrs = htOpenA "strong" attrs;
val htStrongClose = htClose "strong";

fun htStyle body = htElem "style" body;
fun htStyleA attrs body = htElemA "style" attrs body;
val htStyleOpen = htOpen "style";
fun htStyleOpenA attrs = htOpenA "style" attrs;
val htStyleClose = htClose "style";

fun htSub body = htElem "sub" body;
fun htSubA attrs body = htElemA "sub" attrs body;
val htSubOpen = htOpen "sub";
fun htSubOpenA attrs = htOpenA "sub" attrs;
val htSubClose = htClose "sub";

fun htTable body = htElem "table" body;
fun htTableA attrs body = htElemA "table" attrs body;
val htTableOpen = htOpen "table";
fun htTableOpenA attrs = htOpenA "table" attrs;
val htTableClose = htClose "table";

fun htTbody body = htElem "tbody" body;
fun htTbodyA attrs body = htElemA "tbody" attrs body;
val htTbodyOpen = htOpen "tbody";
fun htTbodyOpenA attrs = htOpenA "tbody" attrs;
val htTbodyClose = htClose "tbody";

fun htTd body = htElem "td" body;
fun htTdA attrs body = htElemA "td" attrs body;
val htTdOpen = htOpen "td";
fun htTdOpenA attrs = htOpenA "td" attrs;
val htTdClose = htClose "td";

fun htTh body = htElem "th" body;
fun htThA attrs body = htElemA "th" attrs body;
val htThOpen = htOpen "th";
fun htThOpenA attrs = htOpenA "th" attrs;
val htThClose = htClose "th";

fun htThead body = htElem "thead" body;
fun htTheadA attrs body = htElemA "thead" attrs body;
val htTheadOpen = htOpen "thead";
fun htTheadOpenA attrs = htOpenA "thead" attrs;
val htTheadClose = htClose "thead";

fun htTitle body = htElem "title" body;
fun htTitleA attrs body = htElemA "title" attrs body;
val htTitleOpen = htOpen "title";
fun htTitleOpenA attrs = htOpenA "title" attrs;
val htTitleClose = htClose "title";

fun htTr body = htElem "tr" body;
fun htTrA attrs body = htElemA "tr" attrs body;
val htTrOpen = htOpen "tr";
fun htTrOpenA attrs = htOpenA "tr" attrs;
val htTrClose = htClose "tr";

fun htUl body = htElem "ul" body;
fun htUlA attrs body = htElemA "ul" attrs body;
val htUlOpen = htOpen "ul";
fun htUlOpenA attrs = htOpenA "ul" attrs;
val htUlClose = htClose "ul";

(* ---- role layer --------------------------------------------------------- *)

(* Repeated symbol tooltips (#8184).
   [WHY] A formula links each symbol to its page and explains it in a title tooltip.  The same
   few explanations ("Parenthesis", "Bound class variable x") repeat tens of thousands of times
   on the large pages, which made mktd1_entries.html several megabytes larger than needed.
   htCompactSymTips keeps the first link with a given explanation as it is; every later link
   with the same explanation gets data-tip="k" instead, k numbering the distinct explanations.
   A hidden table at the end of the page lists them once, and a small script copies each one
   back into the title of its links when the page loads.  A page without repeats, or without a
   closing body tag, is returned unchanged. *)
val htSymTipKey = htAttr "class" "sym-link" ^ " title=\"";
val htSymTipsScript =
  "(function(){var t=document.querySelectorAll('.sym-tips span');" ^
  "var a=document.querySelectorAll('a[data-tip]');" ^
  "for(var i=0;i<a.length;i++){var s=t[+a[i].getAttribute('data-tip')];if(s)a[i].title=s.title;}})();";

fun htCompactSymTips (page : string) : string =
  let
    val n = String.size page
    val key = htSymTipKey
    val klen = String.size key
    val bodyEnd = htBodyClose
    val blen = String.size bodyEnd
    fun lastBodyClose j =
      if j < 0 then NONE
      else if String.substring (page, j, blen) = bodyEnd then SOME j
      else lastBodyClose (j - 1)
    fun findKey i =
      if i + klen > n then NONE
      else if String.sub (page, i) = #" " andalso String.substring (page, i, klen) = key then SOME i
      else findKey (i + 1)
    fun endQuote j = if j >= n orelse String.sub (page, j) = #"\"" then j else endQuote (j + 1)
    fun lookup _ [] = NONE
      | lookup t ((u, k) :: rest) = if t = u then SOME k else lookup t rest
    fun loop i stop pieces table count repeats =
      case findKey i of
          NONE => (String.substring (page, i, stop - i) :: pieces, table, repeats)
        | SOME j =>
            if j >= stop then (String.substring (page, i, stop - i) :: pieces, table, repeats)
            else
              let
                val ts = j + klen
                val te = endQuote ts
                val t = String.substring (page, ts, te - ts)
              in
                case lookup t table of
                    NONE =>
                      loop (te + 1) stop (String.substring (page, i, te + 1 - i) :: pieces)
                        ((t, count) :: table) (count + 1) repeats
                  | SOME k =>
                      loop (te + 1) stop
                        ((htAttr "class" "sym-link" ^ htAttr "data-tip" (Int.toString k))
                           :: String.substring (page, i, j - i) :: pieces)
                        table count (repeats + 1)
              end
  in
    case (if n < blen then NONE else lastBodyClose (n - blen)) of
        NONE => page
      | SOME stop =>
          let
            val (pieces, table, repeats) = loop 0 stop [] [] 0 0
          in
            if repeats = 0 then page
            else
              let
                val tips = String.concat (List.map (fn (t, _) => htSpanA [htAttr "title" t] "") (List.rev table))
              in
                String.concat (List.rev pieces)
                ^ htDivA [htAttr "class" "sym-tips", htFlag "hidden"] tips ^ "\n"
                ^ htScript htSymTipsScript ^ "\n"
                ^ String.substring (page, stop, n - stop)
              end
          end
  end;
