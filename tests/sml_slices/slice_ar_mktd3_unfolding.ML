(* The conversion of proof expressions (ProofExpressions.unfoldType) must not hold where the one of the
   MKTD3 pedestal fails (#8509): each formula former and each class former is compared with what it
   unfolds to, in the pedestal. *)
List.app use ["program/shared/libs/unicodedefs.ML", "program/shared/libs/system_names.ML",
  "program/mktd3/pedestal/dependent_syntax.ML", "program/mktd3/pedestal/dependent_substitution.ML",
  "program/mktd3/pedestal/dependent_reduction.ML", "program/mktd3/pedestal/dependent_definitions.ML",
  "program/mktd3/pedestal/dependent_eval.ML",
  "program/mktd3/pedestal/dependent_typechecker.ML", "program/mktd3/library/verified_theorems.ML",
  "program/mktd3/surface/proof_expressions.ML", "program/mktd3/surface/proof_expression_reader.ML",
  "program/mktd3/surface/proof_expression_to_pedestal.ML", "program/mktd3/surface/proof_expression_tactics.ML"];

structure SliceAR =
struct
  open ProofExpressions
  val a = FVar "a" and b = FVar "b" and c = FVar "c"
  val pedestalContext =
    List.map (fn x => (x, DependentSyntax.TClass)) ["a", "b", "c"] @ ProofExpressionToPedestal.crossCheckContext

  (* the pedestal accepts a proof of t as a proof of u *)
  fun convertible (t, u) =
    let
      open DependentSyntax
      val tr = ProofExpressionToPedestal.translateNBGTypeToDependent []
    in
      (DependentTypeChecker.check pedestalContext
         (Lam ("h", tr t, Let ("k", tr u, Var "h", Var "k"))) (Pi ("_", tr t, tr u)); true)
      handle DependentTypeChecker.TypeError _ => false
    end

  val formulas =
    [TSet a, TProper a, TSub (a, b), TTrans a, TOrd a, TInd a, TLimitOrd a, TNonemptyLimitOrd a,
     THereditary a, TPowerful a, TPairful a, TTight a, TClassPreuniverse a, TClassUniverse a, TUniverse a,
     TCardLess (a, b), TCardLessEq (a, b), TFunc (a, b, c), TInjective (a, b, c),
     TFamily (FamilyEqual, a, b, NONE), TFamily (FamilyEqual, a, b, SOME c),
     TFamily (FamilyMember, a, b, NONE), TFamily (FamilyMember, a, b, SOME c),
     TNeg (TSet a), TIff (TSet a, TSet b), TOr (TSet a, TSet b), TProd (TSet a, TSet b)]
  val classes =
    [CEmpty, CUniv, COmega, COn, Const "set1", Const "set2", CSingleton a, CUPair (a, b), COPair (a, b),
     CDOPair (a, b), CPr1 a, CPr2 a, CBinUnion (a, b), CBinInter (a, b), CDiff (a, b), CUnion a, CInter a,
     CPower a, CSucc a, CKappa ("x", TSub (FVar "x", a)), Fn ("Image", [a, b]), Fn ("pr", [a, b]),
     Fn ("Dom", [a]), Fn ("ValOf", [a, b]),
     (* nested: a membership inside a membership *)
     CPower (CBinUnion (a, CSingleton b)), CUnion (CDiff (a, CPower b)), CInter (COPair (a, CSucc b))]
  val unfolded = formulas @ List.concat (List.map (fn k => [TIn (c, k), TIn (k, c), TEq (k, c)]) classes)

  fun refused proof = (ignore (typeCheckWithTheory MK_Impredicative [] proof); false) handle TypeError _ => true
  (* what NBG says of the class {x | phi}: phi must quantify over sets only *)
  fun predicative phi = (ignore (typeCheckWithTheory NBG_Predicative [] (EAxCompr ("x", phi, CEmpty))); true) handle TypeError _ => false
  fun accepted proof = ProofExpressionToPedestal.elaborateAndCheck ("test", MK_Impredicative, proof) = NONE
  fun under (h, ty) body =
    ProofExpressionTactics.introAllVars [("a", ClassSort), ("b", ClassSort), ("c", ClassSort)] (ELam (h, ty, body))
  (* the members of a u b, read as a comprehension *)
  val inUnion = TIn (c, CBinUnion (a, b))
  val asComprehension =
    EApp (EFst (EAxCompr ("x", TOr (TIn (FVar "x", a), TIn (FVar "x", b)), c)), EVar "h")

  val checks =
    List.map (fn t => (typeToString t, convertible (t, unfoldType t))) unfolded
    @ List.map (fn (n, ty) => ("the postulate " ^ n, accepted (EAxiom (n, ty)))) initialNBGContext
    @ [("the pedestal comparison can fail", not (convertible (TSet a, TSet b))),
       ("union, pairing and infinity have pedestal proofs",
          List.all accepted [EAxInfinity, ProofExpressionTactics.introAllVars [("a", ClassSort)] (EAxUnion a),
            ProofExpressionTactics.introAllVars [("a", ClassSort), ("b", ClassSort)] (EAxPairing (a, b))]),
       ("the definition of Set has a pedestal proof", accepted (ProofExpressionTactics.introAllVars [("a", ClassSort)] (EAxSetDef a))),
       ("limitation of size and both forms of global choice have pedestal proofs",
          List.all accepted [ProofExpressionTactics.introAllVars [("a", ClassSort)] (EAxLimitationOfSize a),
            ProofExpressionTactics.introAllVars [("a", ClassSort)] (EAxGlobalChoice ("x", TIn (FVar "x", a))),
            ProofExpressionTactics.introAllVars [("a", ClassSort), ("b", ClassSort)]
              (EAxGlobalChoiceExt ("x", TIn (FVar "x", a), TIn (FVar "x", b)))]),
       ("NBG has {x | x c= a}, but no comprehension over a comparison of sizes, which says that some class is a function",
          predicative (TSub (FVar "x", a)) andalso not (predicative (TCardLessEq (FVar "x", a))) andalso not (predicative (TCardLess (FVar "x", a)))),
       ("compr on a named class operation is refused", refused (under ("h", inUnion) asComprehension)),
       ("a named class operation is unfolded",
          accepted (under ("h", inUnion) (ProofExpressionTactics.elimMember (c, CBinUnion (a, b)) (EVar "h")))),
       ("compr applies to a difference, which is a comprehension",
          accepted (under ("h", TIn (c, CDiff (a, b)))
            (EApp (EFst (EAxCompr ("x", TProd (TIn (FVar "x", a), TNeg (TIn (FVar "x", b))), c)), EVar "h"))))]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ar FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ar: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
end;
