(* Transfinite iteration of a class function, the common source of ordinal
   sums, products and powers.  OrdIteration(S,a) is the class function F on ON with
     F(b) = a U U{S(F(c)) | c in b}      for every ordinal b,
   for any set a and any S.  Existence comes from thm_transfinite_recursion;
   the canonical graph is the intersection of all solutions, as for VStageGraph. *)
use "mktd1/theories/dependent_products.mktd1";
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

  (* set a, set b ==> a U b set, through the union of the pair {a,b} *)
  fun binUnionIn setA m = (* m : x in b *)
    let val (x,b) = dest_in (concl m) and a = valOf (setPart (concl setA))
    in bwd (elem def_binunion_cert [a,b] x) (andI (in_set m) (orI2 (In x a) m)) end
  val thm_left_subclass_of_binary_union = lawUnder "thm_left_subclass_of_binary_union" [va,vb] (fn _ => [])
    (fn [a,b] => (fn _ =>
        let val v = DefGen.fresh_var () val x = EVar v val m = hyp [In x a] (In x a)
        in subI a (binCup (a,b)) v (bwd (elem def_binunion_cert [a,b] x) (andI (in_set m) (orI1 (In x b) m))) end)
      | _ => err "union")
  val thm_right_subclass_of_binary_union = lawUnder "thm_right_subclass_of_binary_union" [va,vb] (fn _ => [])
    (fn [a,b] => (fn _ =>
        let val v = DefGen.fresh_var () val x = EVar v val m = hyp [In x b] (In x b)
        in subI b (binCup (a,b)) v (bwd (elem def_binunion_cert [a,b] x) (andI (in_set m) (orI2 (In x a) m))) end)
      | _ => err "union")
  val thm_binary_union_member_cases = lawUnder "thm_binary_union_member_cases" [va,vb,vx]
    (fn [a,b,x] => [In x (binCup (a,b))] | _ => err "union")
    (fn [a,b,x] => (fn [m] => andE2 (fwd (elem def_binunion_cert [a,b] x) m) | _ => err "union") | _ => err "union")
  fun inLeft b m =        (* m : x in a ==> x in a U b *)
    into (citeLaw thm_left_subclass_of_binary_union [#2 (dest_in (concl m)),b] []) m
  fun inRight a m =       (* m : x in b ==> x in a U b *)
    into (citeLaw thm_right_subclass_of_binary_union [a,#2 (dest_in (concl m))] []) m
  fun binCases (a,b) m left right =
    let val (x,_) = dest_in (concl m)
        val either = citeLaw thm_binary_union_member_cases [a,b,x] [m]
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

(* Unions of two sets and of two ordinals. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
  val a = EVar va and b = EVar vb
  val av = DefGen.fresh_var () and bv = DefGen.fresh_var ()
  val A = EVar av and B = EVar bv
  val g = [And (Set A) (Set B)]
  val sets = hyp g (And (Set A) (Set B))
  val setA = andE1 sets and setB = andE2 sets
  val pairSet = andE1 (use (allE (Mktd1Reader.theorem "thm_unordered_set_pair") [A,B]) sets)
  val unionSet = use (allE thm_union_set_from_tarski [up (A,B)]) pairSet
  fun inPair t setT eqs = bwd (elem def_upair_cert [A,B] t) (andI setT eqs)
  fun toUnion m = binCases (A,B) m
    (fn l => unionIntro (lift (gl_of l) (inPair A setA (orI1 (Eq A B) (eqRefl g A)))) l)
    (fn r => unionIntro (lift (gl_of r) (inPair B setB (orI2 (Eq B A) (eqRefl g B)))) r)
  fun fromUnion m =
    let val (x,_) = dest_in (concl m)
    in unionElim m (fn y => fn info =>
      let val h = andE2 (fwd (elem def_upair_cert [A,B] y) (andE1 info))
          val (l,r) = dest_or (concl h)
          val gg = gl_of info
          fun go into' e = let val ge = e :: gg in into' (rw (hyp ge e) (In x (#2 (dest_eq e))) (lift ge (andE2 info))) end
      in orE h (go (inLeft B) l) (go (inRight A) r) end) end
  val same = extensional g (cup (up (A,B))) (binCup (A,B)) fromUnion toUnion
  val binSet = renamed [va,vb] (allI av (allI bv (impI (rw same (Set (binCup (A,B))) unionSet))))

  val go = And (In A on) (In B on) :: []
  val both' = hyp go (And (In A on) (In B on))
  val mA = andE1 both' and mB = andE2 both'
  val C = binCup (A,B)
  (* sub : b c= a ==> a U b = a;  sub : a c= b ==> a U b = b *)
  fun absorbRight sub = extensional (gl_of sub) C A
        (fn m => binCases (A,B) m (fn l => l) (fn r => into sub r)) (inLeft B)
  fun absorbLeft sub = extensional (gl_of sub) C B
        (fn m => binCases (A,B) m (fn l => into sub l) (fn r => r)) (inRight A)
  fun take eq m = rw (eqSym eq) (In C on) (lift (gl_of eq) m)
  val onUnion = byCases (trichotomy mA mB)
    (fn lt => take (absorbLeft (inside lt (lift (gl_of lt) mB))) mB)
    (fn eq => take (absorbLeft (eq_sub1 eq)) mB)
    (fn gt => take (absorbRight (inside gt (lift (gl_of gt) mA))) mA)
in
  val lem_binary_union_set = DefGen.verify "lem_binary_union_set" binSet
  val lem_ordinal_binary_union = DefGen.verify "lem_ordinal_binary_union"
    (renamed [va,vb] (allI av (allI bv (impI onUnion))))
end;

structure OrdinalIterationLaws =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  fun binSet sa sb =
    use (allE lem_binary_union_set [valOf (setPart (concl sa)),valOf (setPart (concl sb))]) (both sa sb)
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

(* Existence, for every set a and every S. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  val sv = DefGen.fresh_var () and av = DefGen.fresh_var ()
  val S = EVar sv and a = EVar av
  val base = [Set a]
  val setA = hyp base (Set a)
  fun stepOf f = iterationStep (S,a,f)
  fun stepLaw f = unf def_ordinal_iteration_step_cert [S,a,f]
  val fnv = DefGen.fresh_var ()
  val stepSet =
    let val f = EVar fnv
        val gf = Set f :: base
        val domSet = use (allE thm_set_domain [f]) (hyp gf (Set f))
        val law = stepLaw f
        val K = familyOf law
        val unionSet = use (allE thm_union_set_from_tarski [K]) (famSet K (S,f) (dom f) domSet)
    in rw (lift gf (eqSym law)) (Set (stepOf f)) (binSet (lift gf setA) unionSet) end
  val lem_ordinal_iteration_step_set = DefGen.verify "lem_ordinal_iteration_step_set"
    (renamed [vS,va,vf] (allI sv (allI av (allI fnv (impI (impI stepSet))))))
  fun setAt m = use (use (allE lem_ordinal_iteration_step_set [S,a,#1 (dest_in (concl m))])
                         (lift (gl_of m) setA)) (in_set m)
  val {graph,cf,value,inDomain,fromDomain,...} = classFunctionGraph base eSets stepOf setAt
  val domEq = extensional base (dom graph) eSets fromDomain inDomain
  val recursion = use (allE thm_transfinite_recursion [graph]) (andI (lift base cf) domEq)
  val (existsF,_) = TypeFormerModels.eu_parts recursion
  val target = Ex vF (isSolution (S,a,EVar vF))
  val fv = DefGen.fresh_var ()
  val built = exE_as fv existsF (fn h =>
    let
      val F = EVar fv
      val g = h :: base
      val facts = fwd (unf def_recursion_solution_cert [graph,F]) (hyp g h)
      val Fcf = andE1 (andE1 facts)
      val Fdom = andE2 (andE1 facts)
      val law = fwd (unf def_recursion_law_cert [F,graph,on]) (andE2 facts)
      val goal = unf def_ordinal_iteration_solution_cert [S,a,F]
      val (bv,_) = dest_fora (#2 (dest_and (rhsOf goal)))
      val equation = generalize bv (fn q =>
        let
          val gq = In q on :: g
          val mq = hyp gq (In q on)
          val Rq = eRestrict (F,q)
          val step1 = use (allE (lift gq law) [q,Rq]) (andI mq (eqRefl gq Rq))
          val Rset = use (use (allE (Mktd1Reader.theorem "thm_set_restriction") [F,q]) (lift gq Fcf)) (in_set mq)
          val step2 = value (setInV Rset)
          val qDom = rw (eqSym Fdom) (Sub q (dom F)) (onSub mq)
          val domR = use (allE (Mktd1Reader.theorem "lem_restriction_domain") [F,q]) (both Fcf qDom)
          val lawR = lift gq (stepLaw Rq)
          val Kr = familyOf lawR
          val Kq = familyWith (vy,vc) (S,F,q)
          val step3 = stepCong a (Kr,S,Rq) (Kq,F) domR (fn m =>
            use (allE (Mktd1Reader.theorem "lem_restriction_value") [F,q,#1 (dest_in (concl m))])
                (both Fcf (andI m (into qDom m))))
        in impI (eqTrans step1 (eqTrans step2 (eqTrans lawR step3))) end)
    in exI target F (bwd goal (andI (andI Fcf Fdom) equation)) end)
in
  val lem_ordinal_iteration_solution_exists =
    DefGen.verify "lem_ordinal_iteration_solution_exists"
      (renamed [vS,va] (allI sv (allI av (impI built))))
end;

(* Two solutions agree on ON, so every solution is contained in every other one. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  val sv = DefGen.fresh_var () and av = DefGen.fresh_var ()
  val hv = DefGen.fresh_var () and fv = DefGen.fresh_var ()
  val S = EVar sv and a = EVar av and H = EVar hv and F = EVar fv
  val g = [isSolution (S,a,F),isSolution (S,a,H)]
  val coreH = solutionFacts (hyp g (isSolution (S,a,H)))
  val coreF = solutionFacts (hyp g (isSolution (S,a,F)))
  val tv = DefGen.fresh_var ()
  fun step onB earlier =
    let val g' = gl_of onB
        val (b,_) = dest_in (concl onB)
        val eqH = equationAt coreH onB and eqF = equationAt coreF onB
        val mid = stepCong a (familyOf eqH,S,H) (familyOf eqF,F) (eqRefl g' b) earlier
    in eqTrans eqH (eqTrans mid (eqSym eqF)) end
  val agree = ordinalInduction g tv (fn t => Eq (app H t) (app F t)) step
  fun same m = use (allE agree [#1 (dest_in (concl m))]) m
  val sub = classFnSub H F (andE1 (andE1 coreH)) (andE1 (andE1 coreF)) on (andE2 (andE1 coreH)) same
in
  val lem_ordinal_iteration_solution_unique =
    DefGen.verify "lem_ordinal_iteration_solution_unique"
      (renamed [vS,va,vH,vF] (allI sv (allI av (allI hv (allI fv (impI (impI sub)))))))
end;

(* The canonical class OrdIteration(S,a) is the solution. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  val sv = DefGen.fresh_var () and av = DefGen.fresh_var ()
  val S = EVar sv and a = EVar av
  val base = [Set a]
  val hv = DefGen.fresh_var ()
  val existsH = use (allE lem_ordinal_iteration_solution_exists [S,a]) (hyp base (Set a))
  val J = iteration (S,a)
  val core = exE_as hv existsH (fn h =>
    let
      val H = EVar hv
      val g = h :: base
      val solH = hyp g h
      val coreH = solutionFacts solH
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val rule = elem def_ordinal_iteration_cert [S,a] z
      val below = subI J H zv
        (use (allE (andE2 (fwd rule (hyp (In z J :: g) (In z J)))) [H]) (lift (In z J :: g) solH))
      val gz = In z H :: g
      val mz = hyp gz (In z H)
      val (Vv,_) = dest_fora (#2 (dest_and (rhsOf rule)))
      val inEvery = generalize Vv (fn V =>
        let val p = isSolution (S,a,V)
            val gp = p :: gz
            val sub = use (use (allE lem_ordinal_iteration_solution_unique [S,a,H,V]) (lift gp solH))
                          (hyp gp p)
        in impI (into sub (lift gp mz)) end)
      val above = subI H J zv (bwd rule (andI (in_set mz) inEvery))
    in rw (eqI above below) (isSolution (S,a,J)) solH end)
in
  val thm_ordinal_iteration_solution = DefGen.verify "thm_ordinal_iteration_solution"
    (renamed [vS,va] (allI sv (allI av (impI core))))
end;
