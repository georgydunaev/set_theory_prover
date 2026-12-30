(* program/mktd3/pedestal/mktd3_pedestal.ML: loads the pedestal of MKTD3, its files in order. It works from the repository root
   and from program/. [WHY] The one place that says which files are trusted and in which order; what loads the pedestal names this
   file. It loads no other file, so the pedestal stands alone (tests/test_pedestals_decoupled.py). Two lists of all modules (all_obelisk_modules.ML, site/export_certificates_and_bundles.ML) name the files themselves,
   because they load the lexer and the parser in between or put the text of each file into a bundle. *)
val () =
  let val folder = if OS.FileSys.access ("mktd3/pedestal/dependent_syntax.ML", []) then "" else "program/"
  in List.app (fn file => use (folder ^ file))
    ["mktd3/pedestal/dependent_syntax.ML",
     "mktd3/pedestal/dependent_substitution.ML",
     "mktd3/pedestal/dependent_reduction.ML",
     "mktd3/pedestal/dependent_definitions.ML",
     "mktd3/pedestal/dependent_eval.ML",
     "mktd3/pedestal/dependent_typechecker.ML"] end;
