(* Ordinal products.  a * b = OrdIteration(x |-> x + a, 0)(b), so
     a * b = U{(a * c) + a | c in b},
   and the members of a * b are the ordinals (a * c) + r with c in b and r in a. *)
use "mktd1/library/ordinal_arithmetic_sum_laws.ML";
use "mktd1/theories/ordinal_iteration.mktd1";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  open OrdinalArithmeticKit OrdinalSumKit
  val sv = DefGen.fresh_var () and av = DefGen.fresh_var () and bv = DefGen.fresh_var ()
  val S = EVar sv and a = EVar av and b = EVar bv
  val closedS = Fa vx (Impl (In (EVar vx) on) (In (app S (EVar vx)) on))
  val g = [In b on,closedS,In a on]
  val onA = hyp g (In a on) and onB = hyp g (In b on) and closed = hyp g closedS
  val J = iteration (S,a)
  val inOnJ = use (use (allE thm_ordinal_iteration_in_on [S,a]) onA) closed
  val eq = equationAt (solutionFacts (use (allE (Mktd1Reader.theorem "thm_ordinal_iteration_solution") [S,a]) (in_set onA))) onB
  val K = familyOf eq
  val members = generalize vz (fn z =>
    let
      val ex = Ex vc (And (In (EVar vc) b) (In z (app S (app J (EVar vc)))))
      val goal = Or (In z a) ex
      val g1 = In z (app J b) :: g and g2 = goal :: g
      val there = binCases (a,cup K) (rw (lift g1 eq) (In z (binCup (a,cup K))) (hyp g1 (In z (app J b))))
        (fn l => orI1 ex l)
        (fn r => famElim K (S,J) r (fn c => fn cIn => fn zIn => fn _ =>
           orI2 (In z a) (exI ex c (andI (lift (gl_of zIn) cIn) zIn))))
      val back = orE (hyp g2 goal) (inLeft (cup K) (hyp (In z a :: g2) (In z a)))
        (choose (hyp (ex :: g2) ex) (fn c => fn info =>
          let val gi = gl_of info
              val cOn = inOn (andE1 info) (lift gi onB)
              val valueOn = use (allE inOnJ [c]) cOn
              val stepOn = use (allE closed [app J c]) valueOn
          in inRight a (famIntro K (S,J) (andE1 info) (andE2 info) (in_set stepOn)) end))
    in DefGen.iff_intro (impI there) (impI (rw (lift g2 (eqSym eq)) (In z (app J b)) back)) end)
in
  (* z in OrdIteration(S,a)(b) <-> z in a \/ exists c. c in b /\ z in S(OrdIteration(S,a)(c)) *)
  val thm_ordinal_iteration_members = DefGen.verify "thm_ordinal_iteration_members"
    (renamed [vS,va] (allI sv (allI av (impI (impI (renamed [vb] (allI bv (impI members))))))) )
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
in
  fun ordProductMap a = classSymbol ("OrdProductMap",[a])
  fun ordProd (a,b) = classSymbol ("OrdProd",[a,b])
  val def_ordinal_product_map_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_product_map", params = [va], extra_bound = [vx,vp],
    lhs = fn [a] => ordProductMap a | _ => raise (excErr "OrdProductMap arity"),
    rhs = fn [a] => (fn [x,p] => CKappa (ClassBound p (Ex x (And (In (EVar x) on)
        (Eq (EVar p) (pr (EVar x,ordSum (EVar x,a)))))))
      | _ => raise (excErr "OrdProductMap binders"))
      | _ => raise (excErr "OrdProductMap arguments") }
  val def_ordinal_product_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_product", params = [va,vb], extra_bound = [],
    lhs = fn [a,b] => ordProd (a,b) | _ => raise (excErr "OrdProd arity"),
    rhs = fn [a,b] => (fn [] => app (iteration (ordProductMap a,emp)) b
      | _ => raise (excErr "OrdProd binders")) | _ => raise (excErr "OrdProd arguments") }
end;

(* An operation T(a,b) = OrdIteration(M(a),start)(b), where M(a)(x) = f x a on ON:
   closure in ON and the one-step membership rule, shared by products and powers. *)
fun iteratedOperation {mapCert,mapOf,operation,opCert,start,startOn,step,stepOn,label} =
  let
    open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit
    val av = DefGen.fresh_var ()
    val a = EVar av
    val base = [In a on]
    val ma = hyp base (In a on)
    val value = DefGen.verify ("lem_ordinal_" ^ label ^ "_map_value")
      (renamed [va] (allI av (impI (renamed [vx] (mapValue base mapCert [a] (fn x => step (x,a))
         (fn m => in_set (stepOn m (lift (gl_of m) ma))))))))
    fun valueAt ma mx = let val g = longest [ma,mx]
      in use (allE (use (allE value [subject ma]) (lift g ma)) [subject mx]) (lift g mx) end
    fun closedMap ma =
      let val a = subject ma val g0 = gl_of ma val xv = DefGen.fresh_var () val x = EVar xv
          val g = In x on :: g0 val mx = hyp g (In x on)
      in renamed' vx (allI xv (impI (rw (eqSym (valueAt ma mx)) (In (app (mapOf a) x) on) (stepOn mx (lift g ma))))) end
    and renamed' v th = allI v (allE th [EVar v])
    fun defAt a b = unf opCert [a,b]
    val closed = DefGen.verify ("thm_ordinal_" ^ label ^ "_in_on") (law2 (va,vb) (fn (a,b) => fn (ma,mb) =>
      let val th = use (use (allE thm_ordinal_iteration_in_on [mapOf a,start]) (lift (gl_of ma) startOn)) (closedMap ma)
      in rw (lift (gl_of ma) (eqSym (defAt a b))) (In (operation (a,b)) on) (use (allE th [b]) mb) end))
    fun opIn ma mb = by closed [ma,mb] []
    val members = DefGen.verify ("thm_ordinal_" ^ label ^ "_one_step") (law2 (va,vb) (fn (a,b) => fn (ma,mb) =>
      let val g = gl_of ma
          val rule = use (allE (use (use (allE thm_ordinal_iteration_members [mapOf a,start])
                        (lift g startOn)) (closedMap ma)) [b]) mb
      in generalize vz (fn z =>
        let
          val r = allE rule [z]
          val ex = Ex vc (And (In (EVar vc) b) (In z (step (operation (a,EVar vc),a))))
          val goal = Or (In z start) ex
          val g1 = In z (operation (a,b)) :: g and g2 = goal :: g
          val (_,exJ) = dest_or (rhsOf r)
          val S = mapOf a val J = iteration (S,start)
          fun def1 gi c = lift gi (defAt a c)
          val h = fwd r (rw (lift g1 (defAt a b)) (In z (app J b)) (hyp g1 (In z (operation (a,b)))))
          val there = orE h (orI1 ex (hyp (In z start :: g1) (In z start)))
            (choose (hyp (exJ :: g1) exJ) (fn c => fn info =>
              let val gi = gl_of info val cOn = inOn (andE1 info) (lift gi mb)
                  val t = operation (a,c)
                  val m1 = rw (eqSym (def1 gi c)) (In z (app S t)) (andE2 info)
                  val m2 = rw (valueAt ma (opIn (lift gi ma) cOn)) (In z (step (t,a))) m1
              in orI2 (In z start) (exI ex c (andI (andE1 info) m2)) end))
          val back = orE (hyp g2 goal) (orI1 exJ (hyp (In z start :: g2) (In z start)))
            (choose (hyp (ex :: g2) ex) (fn c => fn info =>
              let val gi = gl_of info val cOn = inOn (andE1 info) (lift gi mb)
                  val t = operation (a,c)
                  val m1 = rw (eqSym (valueAt ma (opIn (lift gi ma) cOn))) (In z (app S t)) (andE2 info)
                  val m2 = rw (def1 gi c) (In z (app S (app J c))) m1
              in orI2 (In z start) (exI exJ c (andI (andE1 info) m2)) end))
        in DefGen.iff_intro (impI there)
             (impI (rw (lift g2 (eqSym (defAt a b))) (In z (operation (a,b))) (bwd r back))) end) end))
  in (value,closed,members) end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit
  val (value,closed,oneStep) = iteratedOperation {mapCert=def_ordinal_product_map_cert,
    mapOf=ordProductMap,operation=ordProd,opCert=def_ordinal_product_cert,start=emp,startOn=zeroOn,
    step=ordSum,stepOn=sumIn,label="product"}
  fun prodIn ma mb = by closed [ma,mb] []
  (* z in a * b <-> exists c. c in b /\ exists r. r in a /\ z = (a * c) + r *)
  val members = law2 (va,vb) (fn (a,b) => fn (ma,mb) =>
    let
      val g0 = gl_of ma
      fun inner c z = Ex vr (And (In (EVar vr) a) (Eq z (ordSum (ordProd (a,c),EVar vr))))
      fun wanted t z = Ex vc (And (In (EVar vc) t) (inner (EVar vc) z))
      fun rule g mt z = allE (by oneStep [lift g ma,lift g mt] []) [z]
      val tv = DefGen.fresh_var ()
      val there = ordinalInduction g0 tv
        (fn t => Fa vz (Impl (In (EVar vz) (ordProd (a,t))) (wanted t (EVar vz)))) (fn onB => fn earlier =>
        let val t = subject onB val gb = gl_of onB
        in generalize vz (fn z =>
          let val h = In z (ordProd (a,t)) val gz = h :: gb
              val either = fwd (rule gz onB z) (hyp gz h)
              val (ze,ex) = dest_or (concl either)
              val goal = wanted t z
          in impI (orE either (emptyMember (hyp (ze::gz) ze) goal)
               (choose (hyp (ex::gz) ex) (fn c => fn info =>
                 let val gi = gl_of info val cIn = andE1 info val tOn = lift gi onB
                     val cOn = inOn cIn tOn val aOn = lift gi ma
                 in sumElim (prodIn aOn cOn) aOn (andE2 info)
                      (fn old => choose (use (allE (earlier (lift (gl_of old) cIn)) [z]) old) (fn d => fn dInfo =>
                         let val gd = gl_of dInfo
                         in exI goal d (andI (transIn (andE1 dInfo) (lift gd cIn) (lift gd onB)) (andE2 dInfo)) end))
                      (fn r => fn rIn => fn eq =>
                         exI goal c (andI (lift (gl_of eq) cIn)
                           (exI (inner c z) r (andI rIn eq)))) end))) end) end)
    in generalize vz (fn z =>
      let val goal = wanted b z val gg = goal :: g0
          val r = rule gg mb z
          val (ze,ex) = dest_or (rhsOf r)
          val back = choose (hyp gg goal) (fn c => fn info => choose (andE2 info) (fn rem => fn rInfo =>
            let val gi = gl_of rInfo val cIn = lift gi (andE1 info)
                val aOn = lift gi ma val cOn = inOn cIn (lift gi mb)
                val m = replaceBy (andE2 rInfo) (sumRight (prodIn aOn cOn) aOn (andE1 rInfo))
            in bwd r (orI2 ze (exI ex c (andI cIn m))) end))
      in DefGen.iff_intro (allE (use (allE there [b]) mb) [z]) (impI back) end) end)
in
  val lem_ordinal_product_map_value = value
  val thm_ordinal_product_in_on = closed
  val thm_ordinal_product_one_step = oneStep
  val thm_ordinal_product_members = DefGen.verify "thm_ordinal_product_members" members
end;
