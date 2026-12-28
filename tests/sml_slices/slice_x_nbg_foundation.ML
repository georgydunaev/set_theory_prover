(* Foundation is elaborated from class induction, not trusted as a new axiom. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/library/verified_theorems.ML";
use "program/mktd3/surface/proof_expressions.ML";
use "program/mktd3/surface/proof_expression_reader.ML";
use "program/mktd3/surface/proof_expression_to_pedestal.ML";
use "program/mktd3/surface/proof_expression_tactics.ML";
use "program/mktd3/library/nbg_regularity.ML";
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
    ("general foundation schema", ProofExpressions.EAxiom ("pst_foundation", ProofExpressions.axFoundation)),
    ("no self membership", NBGRegularity.proofNoSelfMembership),
    ("no two cycle", NBGRegularity.proofNoTwoCycle),
    ("universal class is not a set", NBGRegularity.proofUniversalClassNotSet),
    ("membership is irreflexive", NBGRegularity.proofMembershipIrrefl),
    ("membership is asymmetric", NBGRegularity.proofMembershipAsym)
  ] @ List.map (fn name => ("foundation binder " ^ name,
      ProofExpressions.ETLam (name, ProofExpressions.ClassSort,
        ProofExpressions.EAxFoundation (ProofExpressions.FVar name)))) ["X", "C", "noMin", "nonempty"]
  fun checked (name, proof) =
    case ProofExpressionToPedestal.elaborateAndCheck (name, ProofExpressions.NBG_Predicative, proof) of
      NONE => (name, true)
    | SOME reason => (print (name ^ ": " ^ reason ^ "\n"); (name, false))
  val results = guardTests @ List.map checked proofs
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_x: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "foundation bridge regressions"
end;
