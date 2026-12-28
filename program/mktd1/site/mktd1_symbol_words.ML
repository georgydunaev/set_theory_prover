(**
  program/mktd1/site/mktd1_symbol_words.ML
  Words and operators of MKTD1A formulas that link to a symbol page (tables only).
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.
**)

(* [WHY] one table for all generators (#8097): html_common.ML shared_word_symbols *)
val word_symbols = shared_word_symbols;

fun lookup_word_symbol w =
  Option.map (fn (_, href, title, ltx) => (href, title, ltx))
    (List.find (fn (sym, _, _, _) => sym = w) word_symbols);

(* Operator/UTF-8 symbol lookup table ordered by longest match first *)
(* [WHY] one table for all generators (#8097): html_common.ML shared_utf8_operators *)
val utf8_operators = shared_utf8_operators;
