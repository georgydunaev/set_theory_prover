(* Shared front-end elaboration must reach the MKTD3 kernel. *)
use "program/libs/unicodedefs.ML"; use "program/libs/system_names.ML"; use "program/dependent_syntax.ML";
use "program/dependent_eval.ML";
use "program/dependent_typechecker.ML";
use "program/verified_theorems.ML";
use "program/nbg_compiler.ML";
use "program/nbg_surface_compiler.ML";
use "program/nbg_kernel_bridge.ML";

structure SliceW =
struct
  open NBGCompiler
  open NBGSurfaceCompiler
  open NBGKernelBridge
  fun accepted (_, NONE) = true | accepted _ = false
  fun allAccepted src = List.all accepted
    (elaborateDeclarations (extractCheckedTheoremsFromString src))
  val aliases = extractCheckedTheoremsFromString
    ("formula Identity = Top -> Top; " ^
     "theorem first : (Identity) = fn (h : Top) => h; " ^
     "theory MK; theorem second : (Identity) = first; " ^
     "theorem third : Top = second unit;")
  val unsupported = extractCheckedTheoremsFromString
    "theorem unknown_symbol : forall (x : Class). mystery(x) = mystery(x) = Lam (x : Class) => refl(mystery(x));"
  val mismatch = elaborateExpectedWith []
    ("wrong_statement", NBG_Predicative, TEq (CUniv, CEmpty), ERefl CUniv)
  val bad : CheckedTheorem = {
    name = "bad", theory = NBG_Predicative, formula = TBottom,
    proofTerm = EUnit, proofSize = 1, normalizedSize = 1
  }
  val dependent : CheckedTheorem = {
    name = "dependent", theory = NBG_Predicative, formula = TBottom,
    proofTerm = EVar "bad", proofSize = 1, normalizedSize = 1
  }
  val many = String.concat (List.tabulate (30, fn i =>
    "theorem independent" ^ Int.toString i ^ " : Top = unit; "))
  val hygienePrograms = [
    ("heredity with class named Y", ETLam ("Y", ClassSort, ETLam ("Z", ClassSort, EAxHeredity (FVar "Y", FVar "Z")))),
    ("left injection with hypothesis named _f", ELam ("_f", TTop, EInl (EVar "_f", TBottom))),
    ("right injection with hypothesis named _g", ELam ("_g", TTop, EInr (EVar "_g", TBottom))),
    ("injection with class named _Ci", ETLam ("_Ci", ClassSort, EInl (ERefl (FVar "_Ci"), TBottom))),
    ("excluded middle with class named _n", ETLam ("_n", ClassSort, ELEM (TEq (FVar "_n", FVar "_n")))),
    ("heredity with class named _h", ETLam ("_h", ClassSort, ETLam ("Z", ClassSort, EAxHeredity (FVar "_h", FVar "Z")))),
    ("existential introduction with hypothesis named C", ELam ("C", TTop, EPack (CEmpty, EVar "C", TSigma ("x", ClassSort, TTop)))),
    ("implication with class named underscore", ETLam ("_", ClassSort, ELam ("h", TTop, ERefl (FVar "_"))))
  ]
  val results = [
    ("resolved formula aliases and earlier lemmas", List.all accepted (elaborateDeclarations aliases)),
    ("per-declaration theory survives a later directive",
      #theory (hd aliases) = NBG_Predicative andalso #theory (List.nth (aliases, 1)) = MK_Impredicative),
    ("kernel checks the declared statement", Option.isSome (#2 mismatch)),
    ("tag-indexed projection and its two specializations",
      allAccepted ("theorem first_at_tag : forall (L:Class). pr1(L) = pr(set1)(L) = Lam (L:Class) => refl(pr1(L)); " ^
                   "theorem second_at_tag : forall (L:Class). pr2(L) = pr(set2)(L) = Lam (L:Class) => refl(pr2(L)); " ^
                   "theorem at_tag : forall (s:Class). forall (L:Class). pr(s)(L) = { a | TaggedElement(a, s) in L } = " ^
                   "Lam (s:Class) => Lam (L:Class) => refl(pr(s)(L));")),
    ("specialized extensionality uses the existing kernel proof",
      elaborateAndCheck ("extensionality", NBG_Predicative, EAxExt (CEmpty, CUniv)) = NONE),
    ("unknown symbols cannot be certified by front-end reflexivity",
      not (List.exists accepted (elaborateDeclarations unsupported))),
    ("failed proofs never become assumptions for later declarations",
      not (List.exists accepted (elaborateDeclarations [bad, dependent]))),
    ("newest declaration shadows an older theorem",
      allAccepted ("theorem lemma : Top -> Top = fn (h : Top) => h; " ^
                   "theorem lemma : Top = unit; theorem latest : Top = lemma;")),
    ("unrelated earlier proofs do not cause exponential rechecking", allAccepted many),
    ("valid set-sorted quantifier elaborates with its sethood guard",
      allAccepted "theorem set_refl : forall (x : Set). x = x = Lam (x : Set) => refl(x);")
  ]
  val results = results @ List.map (fn (name, proof) =>
    (name, elaborateAndCheck (name, NBG_Predicative, proof) = NONE)) hygienePrograms
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_w: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "NBG kernel bridge regressions"
end;
