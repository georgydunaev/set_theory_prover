(* The laws of the stages V(A). *)
use "mktd1/library/power_and_union_members.ML";
use "mktd1/library/union_from_tarski.ML";
use "mktd1/library/limit_ordinals.ML";
use "mktd1/theories/empty_set.mktd1";
use "mktd1/theories/class_of_ordinals.mktd1";
use "mktd1/theories/ordinal_successor.mktd1";
use "mktd1/theories/mktd1_reader.ML";

(* [WHY] One law, V(A) = U {P(V(B)) | B in A} for every ordinal A, instead
   of three recursion equations plus the zero/successor/limit split of ordinals. The three
   equations are theorems below (thm_von_neumann_stage_zero, _successor, _limit). *)
fun v_stage_family (V_op: Class.Expression) (A: Variable) (B: Variable) (Y: Variable) : Class.Expression =
  EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
    (And (In (EVar B) (EVar A)) (Eq (EVar Y) (EInject (CHPower (EInject (CHValOf (V_op, EVar B)))))))))));

val def_v_stage_laws_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_von_neumann_stage_laws",
      params = [vV],
      extra_bound = [vA, vb, vy],
      lhs = fn [V_op] =>
              EInject (HP (TpSymbol ("isVStageSequence", false, [EInject (HLO (VClass V_op))])))
             | _ => raise (excErr "def_von_neumann_stage_laws: arity mismatch"),
      rhs = fn [V_op] => (fn [A, B, Y] =>
          Fora (TyVariable_id (A, TClass))
            (Impl (EInject (HPOrd (EVar A)))
              (Eq (EInject (CHValOf (V_op, EVar A))) (EInject (CHUnion (v_stage_family V_op A B Y)))))
       | _ => raise (excErr "def_von_neumann_stage_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_stage_laws: params mismatch")
    }
  end;

local
  open GlobVar ThmWithPrf SeqKitBase SeqKitBase.Steps
  val V = EVar vV
  val laws = EInject (HP (TpSymbol ("isVStageSequence", false, [lo V])))
  fun app t = EInject (CHValOf (V, t))
  fun pow t = EInject (CHPower t)
  fun sng t = EInject (CHSingleton t)
  fun succ t = EInject (CHBinUnion (t, sng t))
  val emp = eEmptySet
  fun useAt lemma args th = use (allE (lift (gl_of th) lemma) args) th
  fun inSet th = let val (t, c) = dest_in (concl th) in useAt thm_in_imp_set [t, c] th end
  fun eqSym th = let val (x, y) = dest_eq (concl th) in useAt thm_eq_sym [x, y] th end
  fun eqRefl g t = lift g (allE thm_eq_refl [t])
  fun rw thEq q th = fwd (EqSubst.eq_subst_fm [thEq] (concl th) q) th
  fun kappaIff K t = case K of
      EInject (HC (CpKappa (b as Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), _))))) =>
        allE (allI w (ComprIff b)) [t]
    | _ => err "stage: kappa"
  (* b in a --> x in P(V(b)) --> P(V(b)) set --> x in U {P(V(b)) | b in a}, with the binders of def_v_stage_laws *)
  val lem_member_of_stage_family =
    let
      (* proved for a variable b that is not the binder of the family, then renamed *)
      val w = DefGen.fresh_var ()
      val a = EVar vA and b = EVar w and x = EVar vx
      val P = pow (app b)
      val K = CKappa (ClassBound vy (Exis (TyVariable_id (vb, TClass)) (And (In (EVar vb) a) (Eq (EVar vy) (pow (app (EVar vb)))))))
      val g = [EInject (HPSet P), In x P, In b a]
      val memberRule = kappaIff K P
      val pK = bwd memberRule (andI (hyp g (EInject (HPSet P)))
                 (exI (#2 (dest_and (rhsOf memberRule))) b (andI (hyp g (In b a)) (eqRefl g P))))
      val xP = hyp g (In x P)
      val unionRule = elem def_unary_union_cert [K] x
      val xU = bwd unionRule (andI (inSet xP) (exI (#2 (dest_and (rhsOf unionRule))) P (andI pK xP)))
    in DefGen.verify "lem_member_of_stage_family"
         (allI vV (allI vA (allI vb (allE (allI w (allI vx (impI (impI (impI xU))))) [EVar vb])))) end
  (* gl |- isVStageSequence(V), gl |- a ordinal  ==>  gl |- V(a) = U K_a *)
  fun lawAt thLaws ordA =
    let val a = case concl ordA of EInject h => valOf (destHPOrd h) | _ => err "stage: ordinal"
    in use (allE (fwd (unf def_v_stage_laws_cert [V]) thLaws) [a]) ordA end
  fun family law = case #2 (dest_eq (concl law)) of
      EInject h => (case destCHUnion h of SOME k => k | NONE => err "stage: union")
    | _ => err "stage: union"
  (* gl |- x in V(a) ==> k b (b in a) (x in P(V(b))) (P(V(b)) set) *)
  fun stageElim law xIn k =
    let
      val (x, _) = dest_in (concl xIn)
      val K = family law
      val xU = rw law (In x (EInject (CHUnion K))) xIn
      val parts = fwd (elem def_unary_union_cert [K] x) xU
    in choose (andE2 parts) (fn y => fn info =>
         let val yParts = fwd (kappaIff K y) (andE1 info)
         in choose (andE2 yParts) (fn b => fn bInfo =>
              let val toPow = andE2 bInfo
                  val inner = gl_of bInfo
              in k b (andE1 bInfo) (rw toPow (In x (pow (app b))) (lift inner (andE2 info)))
                   (rw toPow (EInject (HPSet (pow (app b)))) (lift inner (andE1 yParts))) end) end) end
  (* gl |- b in a, gl |- x in P(V(b)), gl |- P(V(b)) set  ==>  gl |- x in V(a) *)
  fun stageIntro law bIn xIn pSet =
    let
      val (x, _) = dest_in (concl xIn)
      val (b, a) = dest_in (concl bIn)
      val inFamily = allE lem_member_of_stage_family [V, a, b, x]
      val g = gl_of xIn
    in rw (eqSym law) (In x (#1 (dest_eq (concl law)))) (use (use (use inFamily (lift g bIn)) xIn) (lift g pSet)) end
  (* V(b) c= V(c) for ordinals b c= c *)
  fun mono thLaws ordB ordC sub =
    let
      val lawB = lawAt thLaws ordB and lawC = lawAt thLaws ordC
      val b = #1 (dest_eq (concl lawB)) and c = #1 (dest_eq (concl lawC))
      val xv = DefGen.fresh_var ()
      val h = In (EVar xv) b
      val xIn = hyp (h :: gl_of sub) h
    in subI b c xv (stageElim (lift (gl_of xIn) lawB) xIn (fn _ => fn dIn => fn xP => fn pSet =>
         stageIntro (lift (gl_of dIn) lawC) (subE (lift (gl_of dIn) sub) dIn) xP pSet)) end
  (* gl |- x in P(a)  ==>  gl |- x c= a *)
  fun powerSub thIn =
    let val (x, p) = dest_in (concl thIn)
        val a = case p of EInject h => valOf (destCHPower h) | _ => err "stage: power"
    in use (allE thm_power_member_subclass [a, x]) thIn end

  val zero =
    let
      val g = [laws]
      val law = lawAt (hyp g laws) (lift g (Mktd1Reader.theorem "lem_empty_set_is_ordinal"))
      val xv = DefGen.fresh_var ()
      val h = In (EVar xv) (app emp)
      val gx = h :: g
      val empty = stageElim (lift gx law) (hyp gx h) (fn _ => fn bIn => fn _ => fn _ =>
        let val (b, _) = dest_in (concl bIn)
        in botE (negE (lift (gl_of bIn) (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [b])) bIn)
                (In (EVar xv) emp) end)
      val down = subI (app emp) emp xv empty
      val up = lift g (allE (Mktd1Reader.theorem "thm_empty_set_is_subclass") [app emp])
    in allI vV (impI (eqI down up)) end

  val successor =
    let
      val A = EVar vA
      val hA = And (In A (EInject CHOn)) (EInject (HPSet (app A)))
      val g = [hA, laws]
      val args = hyp g hA
      val aOn = andE1 args
      val ordA = useAt (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [A] aOn
      val aSet = useAt (Mktd1Reader.theorem "lem_member_of_ordinals_is_set") [A] aOn
      val ordS = useAt (Mktd1Reader.theorem "lem_successor_of_ordinal_is_ordinal") [A] ordA
      val thLaws = hyp g laws
      val lawS = lawAt thLaws ordS
      val S = succ A
      val trans = andE1 (fwd (unf def_ordinal_class_cert [A]) ordA)
      val sSubPow = useAt (Mktd1Reader.theorem "thm_transitive_successor_sub_power") [A] trans
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      val h1 = In x (app S)
      val g1 = h1 :: g
      val forward = stageElim (lift g1 lawS) (hyp g1 h1) (fn b => fn bIn => fn xP => fn _ =>
        let
          val gb = gl_of bIn
          val ordB = use (allE (lift gb (Mktd1Reader.theorem "lem_member_of_ordinal_is_ordinal")) [S, b])
                         (andI (lift gb ordS) bIn)
          val bSubA = powerSub (subE (lift gb sSubPow) bIn)
          val vb = mono (lift gb thLaws) ordB (lift gb ordA) bSubA
          val xSub = powerSub xP
          val zv = DefGen.fresh_var ()
          val hz = In (EVar zv) x
          val gz = hz :: gl_of xP
          val zIn = subE (lift gz vb) (subE (lift gz xSub) (hyp gz hz))
        in bwd (elem def_power_class_cert [app A] x) (andI (inSet xP) (subI x (app A) zv zIn)) end)
      val h2 = In x (pow (app A))
      val g2 = h2 :: g
      val aInSng = bwd (elem def_singleton_cert [A] A) (andI (lift g2 aSet) (eqRefl g2 A))
      val aInS = bwd (elem def_binunion_cert [A, sng A] A) (andI (lift g2 aSet) (orI2 (In A A) aInSng))
      val pSet = useAt lem_power_set_from_tarski [app A] (lift g2 (andE2 args))
      val backward = stageIntro (lift g2 lawS) aInS (hyp g2 h2) pSet
    in allI vV (impI (allI vA (impI (eqI (subI (app S) (pow (app A)) xv forward)
                                        (subI (pow (app A)) (app S) xv backward))))) end

  val limit =
    let
      val A = EVar vA and B = EVar vB and Y = EVar vY
      val lim = EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [lo A])))
      val sets = Fora (TyVariable_id (vB, TClass)) (Impl (In B A) (EInject (HPSet (app B))))
      val hA = And lim sets
      val g = [hA, laws]
      val args = hyp g hA
      val limitParts = fwd (unf def_nonempty_limit_ord_cert [A]) (andE1 args)
      val limUnf = fwd (unf def_limit_ord_cert [A]) (andE1 limitParts)
      val ordA = andE1 limUnf
      val succClosed = andE2 limUnf
      val thLaws = hyp g laws
      val lawA = lawAt thLaws ordA
      val fam = EInject (HC (CpKappa (ClassBound vY (Exis (TyVariable_id (vB, TClass))
                  (And (In B A) (Eq Y (app B)))))))
      val target = EInject (CHUnion fam)
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      fun ordOf gb cIn = let val (c, _) = dest_in (concl cIn)
        in use (allE (lift gb (Mktd1Reader.theorem "lem_member_of_ordinal_is_ordinal")) [A, c]) (andI (lift gb ordA) cIn) end
      (* x in V(c) with c in A  ==>  x in U fam *)
      fun intoFamily cIn xIn =
        let
          val gb = gl_of xIn
          val (c, _) = dest_in (concl cIn)
          val memberRule = kappaIff fam (app c)
          val (_, ex) = dest_and (rhsOf memberRule)
          val vcSet = use (allE (lift gb (andE2 args)) [c]) cIn
          val inFam = bwd memberRule (andI vcSet (exI ex c (andI cIn (eqRefl gb (app c)))))
          val unionRule = elem def_unary_union_cert [fam] x
          val (_, exU) = dest_and (rhsOf unionRule)
        in bwd unionRule (andI (inSet xIn) (exI exU (app c) (andI inFam xIn))) end
      val h1 = In x (app A)
      val g1 = h1 :: g
      val forward = stageElim (lift g1 lawA) (hyp g1 h1) (fn b => fn bIn => fn xP => fn pSet =>
        let
          val gb = gl_of bIn
          val sIn = use (allE (lift gb succClosed) [b]) bIn
          val lawS = lawAt (lift gb thLaws) (ordOf gb sIn)
          val bInS = bwd (elem def_binunion_cert [b, sng b] b)
                       (andI (inSet bIn) (orI2 (In b b) (bwd (elem def_singleton_cert [b] b)
                                                    (andI (inSet bIn) (eqRefl gb b)))))
        in intoFamily sIn (stageIntro lawS bInS xP pSet) end)
      val h2 = In x target
      val g2 = h2 :: g
      val parts = fwd (elem def_unary_union_cert [fam] x) (hyp g2 h2)
      val backward = choose (andE2 parts) (fn y => fn info =>
        let val yParts = fwd (kappaIff fam y) (andE1 info)
        in choose (andE2 yParts) (fn c => fn cInfo =>
             let
               val gc = gl_of cInfo
               val cIn = andE1 cInfo
               val xVc = rw (andE2 cInfo) (In x (app c)) (lift gc (andE2 info))
               val sub = andE1 (fwd (unf def_ordinal_class_cert [A]) (lift gc ordA))
               val cSubA = use (allE (fwd (unf def_transitive_class_cert [A]) sub) [c]) cIn
             in subE (mono (lift gc thLaws) (ordOf gc cIn) (lift gc ordA) cSubA) xVc end) end)
    in allI vV (impI (allI vA (impI (eqI (subI (app A) target xv forward)
                                        (subI target (app A) xv backward))))) end
in
  val thm_von_neumann_stage_zero = DefGen.verify "thm_von_neumann_stage_zero" zero
  val thm_von_neumann_stage_successor = DefGen.verify "thm_von_neumann_stage_successor" successor
  val thm_von_neumann_stage_limit = DefGen.verify "thm_von_neumann_stage_limit" limit
end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_v_laws = EqSubst.expanded_cached def_v_stage_laws_cert [vV, vA, vB, vY]
in
val def_v_stage_laws_instance = th_def_v_laws;
end;
