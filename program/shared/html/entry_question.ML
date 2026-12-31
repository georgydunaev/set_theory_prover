(* program/shared/html/entry_question.ML: the last row of the page of an entry, "Question": a link that opens an issue on
   GitHub with the system and the name of the entry filled in, so that a reader need not say which entry is meant.
   Morty, 2026-12-30. Used by the pages of all systems; a label or a sentence is changed here only. *)

structure EntryQuestion =
struct
  val label = "Question"
  val issues = "https://github.com/georgydunaev/set_theory_prover/issues/new"

  (* a text as a part of an address: every byte but letters, digits and - . _ as %XY *)
  fun escaped text =
    String.translate (fn c =>
      if Char.isAlphaNum c orelse Char.contains "-._" c then str c
      else "%" ^ StringCvt.padLeft #"0" 2 (Int.fmt StringCvt.HEX (ord c))) text

  fun address system name =
    issues ^ "?title=" ^ escaped (system ^ ", " ^ name ^ ": ") ^
    "&amp;body=" ^ escaped ("Entry: " ^ name ^ " of " ^ system ^ "\n\nMy question, or what is wrong or unclear:\n\n")

  fun cell system name =
    htAA [htAttr "href" (address system name)] "Ask about this entry" ^ " on GitHub (needs an account there)"
end;
