(* Transfinite iteration of a class function, the common source of ordinal
   sums, products and powers.  OrdIteration(S,a) is the class function F on ON with
     F(b) = a U U{S(F(c)) | c in b}      for every ordinal b,
   for any set a and any S.  The canonical graph is the intersection of all solutions, as for VStageGraph.  This file has
   the definitions and the steps for the library files written in SML; the theorems are in
   mktd1/theories/ordinal_iteration.mktd1. *)
use "mktd1/theories/binary_unions.mktd1";
use "mktd1/library/set_images.ML";
use "mktd1/library/von_neumann_stages.ML";
structure OrdinalIterationKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit
in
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

  fun inLeft b m =        (* m : x in a ==> x in a U b *)
    into (citeLaw (Mktd1Reader.theorem "thm_left_subclass_of_binary_union") [#2 (dest_in (concl m)),b] []) m
  fun inRight a m =       (* m : x in b ==> x in a U b *)
    into (citeLaw (Mktd1Reader.theorem "thm_right_subclass_of_binary_union") [a,#2 (dest_in (concl m))] []) m
  fun binCases (a,b) m left right =
    let val (x,_) = dest_in (concl m)
        val either = citeLaw (Mktd1Reader.theorem "thm_binary_union_member_cases") [a,b,x] [m]
        val g = gl_of m
    in orE either (left (hyp (In x a :: g) (In x a))) (right (hyp (In x b :: g) (In x b))) end
  (* Extensionality: both directions as maps on membership proofs. *)
  fun extensional g A B there back =
    let val v = DefGen.fresh_var ()
        fun side X Y move = subI X Y v (move (hyp (In (EVar v) X :: g) (In (EVar v) X)))
    in eqI (side A B there) (side B A back) end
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

structure OrdinalIterationLaws =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  fun binSet sa sb =
    use (allE (Mktd1Reader.theorem "lem_binary_union_set") [valOf (setPart (concl sa)),valOf (setPart (concl sb))]) (both sa sb)
  (* a family with fresh binders *)
  fun family (S,F,D) = familyWith (DefGen.fresh_var (),DefGen.fresh_var ()) (S,F,D)
  (* K = family of S F D.  bIn : c in D, zIn : z in S(F(c)), set : S(F(c)) set ==> z in U K *)
  fun famIntro K (S,F) cIn zIn set =
    let val (c,_) = dest_in (concl cIn)
        val g = gl_of zIn
        val t = app S (app F c)
        val rule = kappa_iff K t
        val ex = #2 (dest_and (rhsOf rule))
    in unionIntro (bwd rule (andI (lift g set) (exI ex c (andI (lift g cIn) (eqRefl g t))))) zIn end
  (* m : z in U K ==> k c (c in D) (z in S(F(c))) (S(F(c)) set) *)
  fun famElim K (S,F) m k =
    unionElim m (fn y => fn info =>
      let val parts = fwd (kappa_iff K y) (andE1 info)
          val (z,_) = dest_in (concl m)
      in choose (andE2 parts) (fn c => fn cInfo =>
           let val g = gl_of cInfo
               val eq = andE2 cInfo
               val t = app S (app F c)
           in k c (andE1 cInfo) (rw eq (In z t) (lift g (andE2 info)))
                (rw eq (Set t) (lift g (andE1 parts))) end) end)
  (* setD : D set ==> the family over D is a set *)
  fun famSet K (S,F) D setD =
    let fun operation c = app S (app F c)
        val wv = DefGen.fresh_var ()
        fun reps m =
          let val (y,_) = dest_in (concl m)
              val target = Ex wv (And (In (EVar wv) D) (Eq (operation (EVar wv)) y))
          in choose (andE2 (fwd (kappa_iff K y) m)) (fn c => fn info =>
               exI target c (andI (andE1 info) (eqSym (andE2 info)))) end
    in setOfRange setD K operation reps end
  (* Two step values agree when the domains and the values of F do.
     domEq : D = D',  same m : F(c) = F'(c) for m : c in D'  ==>  a U U K = a U U K' *)
  fun stepCong a (K,S,F) (K',F') domEq same =
    let val g = gl_of domEq
        val (D,D') = dest_eq (concl domEq)
        fun there m = famElim K (S,F) m (fn c => fn cIn => fn zIn => fn set =>
          let val gg = gl_of zIn
              val cIn' = rw (lift gg domEq) (In c D') (lift gg cIn)
              val eq = same cIn'
              val (z,_) = dest_in (concl zIn)
              val t = app S (app F' c)
          in famIntro K' (S,F') cIn' (rw eq (In z t) zIn) (rw eq (Set t) (lift gg set)) end)
        fun back m = famElim K' (S,F') m (fn c => fn cIn => fn zIn => fn set =>
          let val gg = gl_of zIn
              val eq = eqSym (same (lift gg cIn))
              val (z,_) = dest_in (concl zIn)
              val t = app S (app F c)
          in famIntro K (S,F) (rw (eqSym (lift gg domEq)) (In c D) (lift gg cIn))
                      (rw eq (In z t) zIn) (rw eq (Set t) (lift gg set)) end)
    in extensional g (binCup (a,cup K)) (binCup (a,cup K'))
         (fn m => binCases (a,cup K) m (inLeft (cup K')) (fn r => inRight a (there r)))
         (fn m => binCases (a,cup K') m (inLeft (cup K)) (fn r => inRight a (back r))) end
  fun solutionFacts m =
    case concl m of EInject (HP (TpSymbol (_,_,[s,a,f]))) =>
      fwd (unf def_ordinal_iteration_solution_cert (map (fn EInject (HLO (VClass c)) => c | _ => err "class") [s,a,f])) m
    | _ => err "solution"
  (* core : unfolded facts of F,  m : b in ON  ==>  F(b) = a U U{...} *)
  fun equationAt core m = use (allE (andE2 core) [#1 (dest_in (concl m))]) m
  fun familyOf eq = case #2 (dest_eq (concl eq)) of
      EInject h => (case #2 (valOf (destCHBinUnion h)) of
                      EInject u => valOf (destCHUnion u) | _ => err "step union")
    | _ => err "step value"
end
end;
