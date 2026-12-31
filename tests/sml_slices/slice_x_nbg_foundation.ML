(* Foundation is elaborated from class induction, not trusted as a new axiom. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/mktd3_pedestal.ML";
use "program/mktd3/library/verified_theorems.ML";
use "program/mktd3/surface/proof_expressions.ML";
use "program/mktd3/surface/proof_expression_reader.ML";
use "program/mktd3/surface/proof_expression_to_pedestal.ML";
use "program/mktd3/surface/proof_expression_tactics.ML";
structure SliceX =
struct
  open DependentSyntax VerifiedTheorems
  fun rejects f = (f (); false) handle DependentTypeChecker.TypeError _ => true
  val x = Var "x"
  val a = Var "A"
  val ctx = [("x", TClass), ("A", TClass), ("sx", IsSet x),
             ("sub", Subset x a)] @ globalTheoremContext
  val powerMember = In x (Power a)
  val guardTests = [
    ("power membership requires sethood", rejects (fn () =>
      DependentTypeChecker.check ctx (Var "sub") powerMember)),
    ("set subset enters the power class",
      (DependentTypeChecker.check ctx (Pair (Var "sx", Var "sub")) powerMember; true)),
    ("power membership exposes sethood",
      (DependentTypeChecker.check (("hp", powerMember) :: ctx)
        (Let ("p", And (IsSet x) (Subset x a), Var "hp", Fst (Var "p"))) (IsSet x); true))
  ]
  val proofs = [
    ("general foundation schema", ProofExpressions.EAxiom ("pst_foundation", ProofExpressions.axFoundation))
  ] @ List.map (fn name => ("foundation binder " ^ name,
      ProofExpressions.ETLam (name, ProofExpressions.ClassSort,
        ProofExpressions.EAxFoundation (ProofExpressions.FVar name)))) ["X", "C", "noMin", "nonempty"]
  fun checked (name, proof) =
    case ProofExpressionToPedestal.elaborateAndCheck (name, ProofExpressions.NBG_Predicative, proof) of
      NONE => (name, true)
    | SOME reason => (print (name ^ ": " ^ reason ^ "\n"); (name, false))
  (* the theorems of nbg_regularity.mktd3, without impredicative classes *)
  val regularity = ["proofNoSelfMembership", "proofNoTwoCycle", "proofUniversalClassNotSet", "proofMembershipIrrefl", "proofMembershipAsym"]
  fun predicative (d : ProofExpressionReader.CheckedTheorem) =
    if List.exists (fn n => n = #name d) regularity
    then { name = #name d, theoryName = #theoryName d, theory = ProofExpressions.NBG_Predicative, formula = #formula d,
           proofTerm = #proofTerm d, proofSize = #proofSize d, normalizedSize = #normalizedSize d }
    else d
  val verdicts = ProofExpressionToPedestal.elaborateDeclarations
    (List.map predicative (ProofExpressionReader.extractCheckedTheorems "program/mktd3/library/nbg_regularity.mktd3"))
  fun regular name =
    case List.find (fn (n, _) => n = name) verdicts of
      SOME (_, NONE) => (name, true)
    | SOME (_, SOME reason) => (print (name ^ ": " ^ reason ^ "\n"); (name, false))
    | NONE => (name, false)
  val results = guardTests @ List.map checked proofs @ List.map regular regularity
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_x: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "foundation bridge regressions"
end;
