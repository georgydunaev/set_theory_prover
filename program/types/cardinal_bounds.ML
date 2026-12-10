(* Downward size bounds for #8162. Use the intersection in def_cardinality
   directly, including its value when there is no ordinal injection target. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun le a b = EInject (HPLessEq (a,b))
  fun right th = case concl th of EInject (HP (TpIff (_,r))) => r
                               | _ => err "expected an equivalence"

  (* An injection into B also witnesses an injection into a superclass of B. *)
  fun widen source old target inclusion injects =
    let
      val gl = gl_of injects
      val result = unf def_card_lesseq_cert [source,target]
      val witness = DefGen.fresh_var ()
      val qv = DefGen.fresh_var ()
      val q = EVar qv
      val existsFn = fwd (unf def_card_lesseq_cert [source,old]) injects
    in exE_as witness existsFn (fn h =>
         let
           val g = h :: gl
           val contract = hyp g h
           val mapFacts = fwd (unf def_class_map_cert [EVar witness,source,old]) (andE1 contract)
           val rangeInOld = andE2 mapFacts
           val (range,_) = dest_sub (concl rangeInOld)
           val gq = In q range :: g
           val qInTarget = subE (lift gq inclusion)
             (subE (lift gq rangeInOld) (hyp gq (In q range)))
           val widerMap = bwd (unf def_class_map_cert [EVar witness,source,target])
                              (andI (andE1 mapFacts) (subI range target qv qInTarget))
           val wider = andI widerMap (andE2 contract)
         in bwd result (exI (right result) (EVar witness) wider) end) end

  val X = EVar vX and D = EVar vD
  val a = EVar va
  val bounds = Fa va (Impl (In a on) (Impl (le D a) (le X a)))

  (* All ordinals admitting D also admit X, so the intersection for X is
     contained in the intersection for D. No minimum or well-ordering is needed. *)
  fun cardParts T =
    let val eq = unf def_cardinality_cert [T]
        val (_,rhs) = dest_eq (concl eq)
        val inter = case rhs of EInject h => #2 (valOf (destCHBinInter h))
                              | _ => err "expected cardinal bound"
        val family = case inter of EInject h => valOf (destCHInter h)
                                 | _ => err "expected intersection"
    in (eq,rhs,inter,family) end
  val (eqX,rhsX,interX,ordX) = cardParts X
  val (eqI_,_,interI,ordI) = cardParts D
  val z = EVar vz
  val start = In z (CCard X)
  val gl = [start,bounds]
  val inX = hyp gl start
  val interMembers = EqSubst.freshen thm_in_bininter_iff
  val parts = fwd (allE interMembers [on,interX,z]) (rw (lift gl eqX) (In z rhsX) inX)
  val allOld = andE2 (fwd (elem def_unary_intersection_cert [ordX] z) (andE2 parts))
  val interRule = elem def_unary_intersection_cert [ordI] z
  val (index,_) = dest_fora (#2 (case right interRule of EInject (HP (TpAnd pair)) => pair
                                                       | _ => err "intersection guard"))
  val y = EVar index
  val gy = In y ordI :: gl
  val eligibleI = fwd (kappa_iff ordI y) (hyp gy (In y ordI))
  val yOn = andE1 (andE2 eligibleI)
  val xFits = use (use (allE (hyp gy bounds) [y]) yOn) (andE2 (andE2 eligibleI))
  val eligibleX = bwd (kappa_iff ordX y) (andI (andE1 eligibleI) (andI yOn xFits))
  val zInY = use (allE (lift gy allOld) [y]) eligibleX
  val zInInter = bwd interRule (andI (in_set inX) (allI index (impI zInY)))
  val zInRhs = bwd (allE interMembers [on,interI,z]) (andI (andE1 parts) zInInter)
  val zInCardI = rw (eqSym (lift gl eqI_)) (In z (CCard D)) zInRhs
  val cardInclusion = subI (CCard X) (CCard D) vz zInCardI

  val fromBounds = DefGen.verify "thm_cardinality_inclusion_from_ordinal_bounds"
    (allI vX (allI vD (impI cardInclusion)))
  val context = [bounds,Set D]
  val lim = Thm.SizeLimAx (DefGen.fresh_lvar ())
  val iInV = bwd (elem def_universal_class_cert [] D)
                 (andI (hyp context (Set D)) (lift context (A13 (cx []))))
  val smallI = fwd (allE lim [D]) iInV
  val noInjection = fwd (unf def_card_less_cert [CCard D, CCard eSets]) smallI
  val bad = le (CCard eSets) (CCard X)
  val gBad = bad :: context
  val inclusion = use (allE (EqSubst.freshen fromBounds) [X,D]) (hyp gBad bounds)
  val impossible = widen (CCard eSets) (CCard X) (CCard D) inclusion (hyp gBad bad)
  val smallX = bwd (unf def_card_less_cert [CCard X, CCard eSets])
                   (negI (negE (lift gBad noInjection) impossible))
  val xSet = in_set (bwd (allE lim [X]) smallX)
in
  val thm_cardinality_inclusion_from_ordinal_bounds = fromBounds
  val thm_set_by_ordinal_injection_bounds = DefGen.verify "thm_set_by_ordinal_injection_bounds"
    (allI vX (allI vD (impI (impI xSet))))
end;
