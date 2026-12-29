(* The premise of Löb's theorem for one list l, GitHub #111 (plan 10, step 6).

   l is the list of the definitions and closed axioms in the proofs of all closed formulas in DerivesLoebSteps, and of those in
   mktd1_loeb_list_steps.ML. Result, for each code term k of l:
     thm_loeb_steps_of_the_list                DerivesLoebSteps(l,k),
     thm_loeb_for_the_list                     Löb's theorem for l, without that premise,
     thm_second_incompleteness_for_the_list    the same for the second incompleteness theorem.
   The work is done in pieces: mktd1_closure_list_kit.ML; it needs about 10 GB of memory, more than the list of mktd1_closure_list.ML, for the proof of D3
   is translated too. *)
use "experiments/mktd1_loeb_list_steps.ML";

structure LoebListExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxProvabilityCodeKit SyntaxDiagonalKit
       SyntaxLoebKit ProofCodesKit ClosureListKit LoebListSteps
  val () = List.app formStep (indexed closureSteps)
  val () = List.app groupStep groups
  val () = List.app pairStep pairFacts
  val steps = List.rev (!SyntaxClosedFormulaKit.proved)
  val {list,asContext,advance,step,...} = work {name = "axioms_of_loeb",steps = steps,needed = steps}
in
  val advance = advance
  fun assemble () =
    LoebListAssembly.assemble {list = list,inT = ThmWithPrf.InT,
      derivable = fn p => let val D = contextMembers list in rw asContext (provable (D,p)) (step (D,p)) end}
end
end;
