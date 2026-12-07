(* Run from program/ with poly --script ../tests/test_mktd2_references.ML. *)
use "libs/unicodedefs.ML";
use "dependent_syntax.ML";
use "dependent_eval.ML";
use "dependent_typechecker.ML";
use "verified_theorems.ML";
use "symbol_systems.ML";
use "mktd2_symbol_references.ML";

local
  open MKTD2References
  fun check label ok = if ok then () else raise Fail label
  fun entry slug role : reference =
    {slug = slug, role = role, title = slug, explanation = "", related = []}
  fun rejects reason refs =
    let val result = (build refs; NONE) handle Fail msg => SOME msg
    in check ("Expected diagnostic: " ^ reason) (result = SOME reason) end
in
  val _ = rejects "Duplicate primary symbol: EmptySet"
            [entry "first" (primary "EmptySet"), entry "second" (primary "EmptySet")]
  val _ = rejects "EmptySet: unknown definition def_missing"
            [entry "empty" (defined "EmptySet" "def_missing")]
  val _ = rejects "EmptySet: expected checked definition axm_extensionality"
            [entry "empty" (defined "EmptySet" "axm_extensionality")]
  val _ = rejects "bracket: unknown kernel constant Missing" [entry "bracket" (NotationFor "Missing")]
  val _ = rejects ("Duplicate page destination: " ^ symbolPage "Nat") [entry "Nat" Standalone]

  val _ = check "EmptySet definition"
    (case lookup "EmptySet" of SOME {definition = SOME th, ...} => #name th = "def_empty_set" | _ => false)
  val _ = check "Nat default page" (declarationPage "Nat" = symbolPage "Nat")
  val _ = check "Bracket notation"
    (List.exists (fn n => #href n = symbolPage "square-brackets" andalso #target n = SOME "DOPair")
       (#notation index) andalso declarationPage "DOPair" = symbolPage "opair-op")
  val _ = check "Extensionality shares its checked record"
    (case lookup "axm_extensionality" of
       SOME {kind = RecordedAxiom, href, ...} => href = recordPage "axm_extensionality"
     | _ => false)
end;
