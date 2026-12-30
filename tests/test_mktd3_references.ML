(* Run from program/ with poly --script ../tests/test_mktd3_references.ML. *)
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML";
use "mktd3/pedestal/dependent_syntax.ML";
use "mktd3/pedestal/dependent_substitution.ML";
use "mktd3/pedestal/dependent_reduction.ML";
use "mktd3/pedestal/dependent_definitions.ML";
use "mktd3/pedestal/dependent_eval.ML";
use "mktd3/pedestal/dependent_typechecker.ML";
use "mktd3/library/verified_theorems.ML";
use "shared/html/symbol_systems.ML";
use "mktd2/mktd2_classification.ML";
use "mktd3/site/mktd3_symbol_references.ML";

local
  open MKTD3References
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
  val _ = rejects "bracket: unknown pedestal constant Missing" [entry "bracket" (NotationFor "Missing")]
  val _ = rejects ("Duplicate page destination: " ^ symbolPage "Nat") (entry "Nat" Standalone :: registry)

  val _ = check "EmptySet definition"
    (case lookup "EmptySet" of SOME {definition = SOME th, ...} => #name th = "def_empty_set" | _ => false)
  val _ = check "Nat default page" (declarationPage "Nat" = symbolPage "Nat")
  (* 2026-12-09: punctuation has no page of its own; the brackets of [A, B] link to the
     declaration page of the pair (MKTD2_html_generator.ML writes it) *)
  val _ = check "Bracket notation"
    (not (List.exists (fn n => List.exists (fn p => #href n = symbolPage p)
                         ["square-brackets", "delimiters-brackets", "comma-delim", "dot-delim", "parentheses"])
            (#notation index))
     andalso declarationPage "DOPair" = symbolPage "opair-op")
  val _ = check "Extensionality shares its checked record"
    (case lookup "axm_extensionality" of
       SOME {kind = RecordedAxiom, href, ...} => href = recordPage "axm_extensionality"
     | _ => false)
  (* GitHub #349: a quantifier over predicates on classes, hidden in the body of a definition (Leib), and a definition
     that uses this one (Uses). Both have a type that MKTD2 allows. *)
  local
    open DependentSyntax DependentDefinitions
    val c = Var "%1" and d = Var "%2"
    val leib = Pi ("P", Pi ("w", TClass, TProp), Pi ("h", App (Var "P", c), App (Var "P", d)))
    val ctx = List.foldl (fn (x, g) => DependentTypeChecker.define g x) VerifiedTheorems.globalTheoremContext
                [DefPred ("LeibTest", 2, leib),
                 DefPred ("UsesLeibTest", 1, App (App (Const "LeibTest", c), c)),
                 DefPred ("PlainTest", 2, Pi ("z", TClass, Pi ("h", App (App (Const "In", Var "z"), c), App (App (Const "In", Var "z"), d))))]
    val fault = MKTD2Classification.constantFault
  in
    val _ = List.app (fn n => check (n ^ ": its type alone is allowed")
              (case MKTD2Classification.classifyConstant (DependentTypeChecker.infer ctx (Const n)) of
                 MKTD2Classification.NotStrict _ => false | _ => true)) ["LeibTest", "UsesLeibTest", "PlainTest"]
    val _ = check "a definition that quantifies over predicates is outside MKTD2" (isSome (fault "LeibTest"))
    val _ = check "so is a definition that uses it" (isSome (fault "UsesLeibTest"))
    val _ = check "an ordinary definition is in MKTD2" (fault "PlainTest" = NONE)
  end
end;
