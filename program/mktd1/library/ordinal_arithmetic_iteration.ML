(* Transfinite iteration of a class function, the common source of ordinal
   sums, products and powers.  OrdIteration(S,a) is the class function F on ON with
     F(b) = a U U{S(F(c)) | c in b}      for every ordinal b,
   for any set a and any S.  The canonical graph is the intersection of all solutions, as for VStageGraph.  This file has
   the definitions and the steps for the library files written in SML; the theorems are in
   mktd1/theories/ordinal_iteration.mktd1. *)
use "mktd1/theories/binary_unions.mktd1";
use "mktd1/theories/set_images.mktd1";
use "mktd1/library/von_neumann_stages.ML";
structure OrdinalIterationKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit
in
  fun cup t = EInject (CHUnion t)
  fun classFn f = EInject (HPClassFunc f)
  fun binCup (s,t) = EInject (CHBinUnion (s,t))
  fun classSymbol (name,args) = EInject (HC (CpSymbol (name,false,map lo args)))
  fun predSymbol (name,args) = EInject (HP (TpSymbol (name,false,map lo args)))

  (* {y | exists c. c in D /\ y = S(F(c))},  y and c given *)
  fun familyWith (y,c) (S,F,D) = CKappa (ClassBound y
    (Ex c (And (In (EVar c) D) (Eq (EVar y) (app S (app F (EVar c)))))))
  fun stepValueWith ys (S,a,F,D) = binCup (a,cup (familyWith ys (S,F,D)))
  fun lawWith (b,y,c) (S,a,F) = Fa b (Impl (In (EVar b) on)
    (Eq (app F (EVar b)) (stepValueWith (y,c) (S,a,F,EVar b))))
  fun isSolution (S,a,F) = predSymbol ("OrdIterationSolution",[S,a,F])
  fun iterationStep (S,a,f) = classSymbol ("OrdIterationStep",[S,a,f])
  fun iteration (S,a) = classSymbol ("OrdIteration",[S,a])
end
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  val def_ordinal_iteration_step_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_iteration_step", params = [vS,va,vf],
    extra_bound = [vy,vc],
    lhs = fn [S,a,f] => iterationStep (S,a,f) | _ => raise (excErr "OrdIterationStep arity"),
    rhs = fn [S,a,f] => (fn [y,c] => stepValueWith (y,c) (S,a,f,dom f)
      | _ => raise (excErr "OrdIterationStep binders"))
      | _ => raise (excErr "OrdIterationStep arguments") }
  val def_ordinal_iteration_solution_cert = PedestalDefinitions.new_pred_definition {
    name = "def_ordinal_iteration_solution", params = [vS,va,vF],
    extra_bound = [vb,vy,vc],
    lhs = fn [S,a,F] => isSolution (S,a,F) | _ => raise (excErr "OrdIterationSolution arity"),
    rhs = fn [S,a,F] => (fn [b,y,c] =>
        And (And (classFn F) (Eq (dom F) on)) (lawWith (b,y,c) (S,a,F))
      | _ => raise (excErr "OrdIterationSolution binders"))
      | _ => raise (excErr "OrdIterationSolution arguments") }
  val def_ordinal_iteration_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_iteration", params = [vS,va], extra_bound = [vF,vz],
    lhs = fn [S,a] => iteration (S,a) | _ => raise (excErr "OrdIteration arity"),
    rhs = fn [S,a] => (fn [F,z] =>
        CKappa (ClassBound z (Fa F
          (Impl (isSolution (S,a,EVar F)) (In (EVar z) (EVar F)))))
      | _ => raise (excErr "OrdIteration binders"))
      | _ => raise (excErr "OrdIteration arguments") }
end;
