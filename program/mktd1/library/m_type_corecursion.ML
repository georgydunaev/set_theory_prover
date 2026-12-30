(**
  program/mktd1/library/m_type_corecursion.ML

  Corecursion into the MKTD1A M-type (GitLab #8201, step 3), by reachability in a coalgebra.
  Untrusted library code; every step goes through ThmWithPrf. Uniqueness of the map is
  thm_m_corecursion_unique (m_type_coinduction.ML).

  A state x goes to its unfolded tree T(x). In parts: the states that a word reaches (m_type_reachability.ML), the tree
  (m_type_unfolded_tree.ML), and that it is a set when the fibres of B are sets (m_type_tree_sets.ML). Proved here:
  given that every T(x) is a set (hypothesis `small`), T(x) is in MType(B), and H = {(x, T(x)) : x in X}
  satisfies the root and tail laws.
**)
use "mktd1/library/m_type_tree_sets.ML";
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open SeqKit.Steps
  open TypeFormerModels
  open DunaevPairRules
  open MTypeReachability MTypeUnfoldedTree MTypeTreeSets
  val gS = small :: g0
  val hSmall = hyp gS small
  fun setT thX = use (allE (lift (gl_of thX) hSmall) [#1 (dest_in (concl thX))]) thX
  val xuv = fresh () and xwv = fresh ()
  val Xt = kap xuv (Ex xwv (And (In (EVar xwv) X) (Eq (EVar xuv) (Tat (EVar xwv)))))
  fun inXt thX =
    let val (x, _) = dest_in (concl thX)
        val iff = kappa_iff Xt (Tat x)
        val (_, rhs) = dest_iff (concl iff)
        val (_, exFm) = dest_and rhs
    in bwd iff (andI (setT thX) (exI exFm x (andI thX (eqRefl (gl_of thX) (Tat x))))) end
  val invariantXt =
    let
      val iffI = unf def_m_invariant [B, Xt]
      val (_, rhs) = dest_iff (concl iffI)
      val (tv, body) = dest_fora rhs
      val (hIn, _) = dest_impl body
      val g = hIn :: gS
      val ex = andE2 (fwd (kappa_iff Xt (EVar tv)) (hyp g hIn))
      fun goalAt t =
        case Truth_Expression_subst (lo t) Nat.zero tv body of
            SOME f => #2 (dest_impl f)
          | NONE => err "goalAt"
      val step = exEn 1 ex (fn [w] => fn wb =>
        let
          val g2 = gl_of wb
          val thW = andE1 wb
          val eqT = andE2 wb
          val Tw = Tat w
          val Cw = tmplAt thW
          val rootEq = conj 2 Cw
          val goal = goalAt Tw
          val (rootFm, rest) = dest_and goal
          val (branchFm, _) = dest_and rest
          val p1 = rw (eqSym rootEq) rootFm (andE1 (coalgAt thW))
          val p2 =
            let
              val (bv, bbody) = dest_fora branchFm
              val (hb, concl2) = dest_impl bbody
              val gb = hb :: g2
              val Lb = lift gb
              val thB = rw (Lb rootEq) (In (EVar bv) (enabled w)) (hyp gb hb)
              val mem = inXt (nextIn (Lb thW) thB)
              val m1 = rw (eqSym (tailEq (Lb thW) thB)) (In (mTail Tw (pr (lab w, EVar bv))) Xt) mem
            in allI bv (impI (rw (eqSym (Lb rootEq)) concl2 m1)) end
          val funcT = bwd (unf def_function_cert [Tw]) (andI (conj 3 Cw) (setT thW))
          val p4 =
            let
              val keysIff = unf def_m_keys_enabled [B, Tw]
              val (pv, pbody) = dest_fora (#2 (dest_iff (concl keysIff)))
              val (hp, kconcl) = dest_impl pbody
              val gp = hp :: g2
              val Lp = lift gp
              val k7 = use (allE (Lp (last 6 Cw)) [EVar pv]) (hyp gp hp)
              val (_, validKey) = dest_and kconcl
              val (leftFm, rightFm) = dest_or validKey
              val (hl, hr) = dest_or (#2 (dest_and (concl k7)))
              val gl' = hl :: gp and gr = hr :: gp
              val key =
                orE (andE2 k7)
                  (orI1 rightFm (hyp gl' hl))
                  (exEn 2 (hyp gr hr) (fn [b, q] => fn body =>
                     let
                       val Lq = lift (gl_of body)
                       val fm = witnessed (witnessed rightFm b) q
                       val (memFm, eqFm) = dest_and fm
                       val m = rw (eqSym (Lq rootEq)) memFm (andE1 body)
                       val e = rw (eqSym (Lq rootEq)) eqFm (andE2 body)
                     in orI2 leftFm (exIn rightFm [b, q] (andI m e)) end
                     | _ => err "invariant keys"))
            in bwd keysIff (allI pv (impI (andI (andE1 k7) key))) end
          val p3 = andI funcT (andI (conj 4 Cw) (andI (conj 5 Cw) p4))
          val atW = andI p1 (andI p2 p3)
        in rw (eqSym eqT) (goalAt (EVar tv)) atW end
        | _ => err "invariantXt")
    in bwd iffI (allI tv (impI step)) end
  (* gS |- x in X  ==>  T(x) in MType(B) *)
  fun inMType thX =
    let val Tx = Tat (#1 (dest_in (concl thX)))
        val iff = elem def_m_type [B] Tx
        val (_, rhs) = dest_iff (concl iff)
        val (_, exFm) = dest_and rhs
    in bwd iff (andI (setT thX) (exI exFm Xt (andI (inXt thX) (lift (gl_of thX) invariantXt)))) end

  (* the corecursion map h = {(x, T(x)) : x in X} *)
  val HG = classFunctionGraph gS X Tat setT
  val H = #graph HG

  (* The map H = {(x, T(x)) : x in X} is a homomorphism into the M-type. *)
  val uv' = fresh ()
  val domH = eqI (subI (dom H) X uv' ((#fromDomain HG) (hyp (In (EVar uv') (dom H) :: gS) (In (EVar uv') (dom H)))))
                 (subI X (dom H) uv' ((#inDomain HG) (hyp (In (EVar uv') X :: gS) (In (EVar uv') X))))
  (* the body of a universal formula at t *)
  fun forAt fm t =
    let val (v, body) = dest_fora fm
    in case Truth_Expression_subst (lo t) Nat.zero v body of SOME f => f | NONE => err "forAt" end
  val homH =
    let
      val iff = unf MTypeCoinduction.def_m_coalgebra_hom_cert [B, X, aF, sF, H]
      val (_, rhs) = dest_iff (concl iff)
      val (xv, _) = dest_fora rhs
    in bwd iff (V.generalize xv (fn x =>
         let
           val h = In x X
           val g = h :: gS
           val thX = hyp g h
           val Cx = tmplAt thX
           val vx = (#value HG) thX
           val goal = #2 (dest_impl (forAt rhs x))
           val (memFm, rest) = dest_and goal
           val (rootFm, branchFm) = dest_and rest
           val m = rw (eqSym vx) memFm (inMType thX)
           val r = rw (eqSym vx) rootFm (conj 2 Cx)
           val (bv, _) = dest_fora branchFm
         in impI (andI m (andI r (V.generalize bv (fn b =>
              let
                val hb = In b (enabled x)
                val gb = hb :: g
                val Lb = lift gb
                val thB = hyp gb hb
                val thY = nextIn (Lb thX) thB
                val y = nxt x b
                val vy = (#value HG) thY
                val t1 = rw (eqSym (Lb vx)) (Eq (mTail (app (H, x)) (pr (lab x, b))) (Tat y)) (tailEq (Lb thX) thB)
                val t2 = rw (eqSym vy) (Eq (mTail (app (H, x)) (pr (lab x, b))) (app (H, y))) t1
              in impI (andI thY t2) end)))) end))
    end
  (* |- forall F X a s. (F set-valued /\ coalgebra)  -->
          exists H. (H class-function /\ Dom(H) = X) /\ MCoalgHom(F, X, a, s, H) *)
  val corecursion =
    let
      val hom = And (And (EInject (HPClassFunc (EVar vH))) (Eq (dom (EVar vH)) X))
                    (MTypeCoinduction.fmMCoalgHom (B, X, aF, sF, EVar vH))
      val given = impI (impI (exI (Ex vH hom) H (andI (andI (#cf HG) domH) homH)))   (* coalg --> small --> exists H *)
      val both = And fibres coalg
      val g = [both]
      val h = hyp g both
      val smallTh = use (use (impI (impI thSmall)) (andE2 h)) (andE1 h)
      val th = use (use given (andE2 h)) smallTh
      val closed = allI Bf (allI Xf (allI af (allI sf (impI th))))
    in List.foldr (fn (v, t) => allI v t) (allE closed (map EVar [vF, vX, va, vs])) [vF, vX, va, vs] end
in
  val thm_m_corecursion = DefGen.verify "thm_m_corecursion" corecursion
end;
