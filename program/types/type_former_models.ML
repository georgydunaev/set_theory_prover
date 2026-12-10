(**
  program/types/type_former_models.ML

  Class models of the dependent type formers Sigma, Pi and W in MKTD1 (core: MK + Tarski).
  Foundations book: foundations/130_classes_as_types.tex (subsections "Implementing Sigma-types",
  "Implementing Pi-types", "Implementing W-types") and 131_class_polynomial_trees.tex.

  [WHY] Before this file the library had only 3.40 thm_sigma_model (the membership law of an unnamed comprehension
  class). It did not name the carrier class of a type former,
  and neither states introduction, elimination, beta or eta.  Here every carrier is a conservative
  kernel definition and every rule is a theorem whose proof term the MKTD1 kernel checks
  (DefGen.verify = Thm.checkPipeline + Thm.slow_check), and whose statement is compared with its
  index entry formula at load time.

  Definitions (all conservative, KernelDefinitions; no axiom, no allowlist entry):
    pr1(L)   = { a | {{{{a}}}, {0}}    in L }   first projection of a Dunaev pair (3.82 thm_dunaev_first_projection form)
    pr2(L)   = { b | {{{{b}}}, {0,{0}}} in L }  second projection (3.83 thm_dunaev_second_projection form)
               [WHY] the symbols pr1/pr2 were used (3.97 def_domain_restriction Restrict) but had no definition;
               this gives them the meaning the display and 3.82 thm_dunaev_first_projection/3.78 already describe.
    Sigma(B) = { s | exists a b. s = (a, b) /\ a in Dom(B) /\ b in B(a) }
    Pi(B)    = { f | f function /\ Dom(f) = Dom(B) /\ every element of f is a pair
                     /\ forall x. x in Dom(B) -> f(x) in B(x) }
    WClosed(B, X) <-> forall a f. (a in Dom(B) /\ f function /\ Dom(f) = B(a)
                                    /\ forall b. b in B(a) -> f(b) in X) -> (a, f) in X
    WType(B)     = { w | forall X. WClosed(B, X) -> w in X }     (least WClosed class; like 3.61 def_omega omega)

  Set-image bounds, dependent sum/product sethood and abstraction for a set domain are in
  set_images.ML. W recursion with its computation rule still needs founded class recursion.
**)

structure TypeFormerModels =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit

  exception TypeFormerModelsError of string
  fun err s = raise TypeFormerModelsError s

  fun kap v body = EInject (HC (CpKappa (ClassBound v body)))
  fun dom t = EInject (CHDom t)
  fun app (f, x) = EInject (CHValOf (f, x))
  fun Sub a b = EInject (HPSub (a, b))
  fun funcP t = EInject (HPFunc t)

  fun substv w v phi =
    case Truth_Expression_subst (mk_tyvar_large_obj TClass w) Nat.zero v phi of
        SOME h => h
      | NONE => err "substv"
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "dest_and"
  fun dest_pair t = case t of EInject h__ => (case destCHOPair h__ of SOME (p, q) => (p, q) | NONE => err "dest_pair") | _ => err "dest_pair"

  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  val pair_set_l = EqSubst.freshen thm_dunaev_pair_set
in

  (* ================= projections ================= *)
  val def_pr1_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_first_projection",
      params = [LVariable_id vL],
      extra_bound = [LVariable_id va],
      lhs = fn [L] => CPr1 L | _ => err "def_first_projection: arity",
      rhs = fn [L] => (fn [LVariable_id a] => kap a (In (up (sng (sng (sng (EVar a))), set_numeral 1)) L)
                        | _ => err "def_first_projection: bound")
             | _ => err "def_first_projection: params"
    }
  val def_pr2_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_second_projection",
      params = [LVariable_id vL],
      extra_bound = [LVariable_id vb],
      lhs = fn [L] => CPr2 L | _ => err "def_second_projection: arity",
      rhs = fn [L] => (fn [LVariable_id b] => kap b (In (up (sng (sng (sng (EVar b))), set_numeral 2)) L)
                        | _ => err "def_second_projection: bound")
             | _ => err "def_second_projection: params"
    }
  (* [WHY] the definitions say set1 / set2; proofs unfold them to {0} / {0, {0}} (types/numerals.ML) *)
  val _ = List.app EqSubst.expand_on_unfold [def_pr1_cert, def_pr2_cert]

  (* MKTD1 families include PureGraph as an explicit conjunct. *)
  fun pureGraphP t = EInject (HP (TpSymbol ("PureGraph", false, [EInject (HLO (VClass t))])))

  (* #8158 graph extensionality under purity:
     |- forall G H. PureGraph(G) -> PureGraph(H) -> (forall a b. (a,b) in G <-> (a,b) in H) -> G = H
     A member z of G is a pair (w1, w2) of sets by purity; the hypothesis moves (w1, w2) to H;
     rewriting back gives z in H. The argument also applies to pure graphs with no functionality assumption. *)
  val thm_pure_graph_ext : Thm =
    let
      val G = EVar vG
      val H = EVar vH
      val z = EVar vz
      fun pairIn (x, y) X = In (pr (x, y)) X
      val same = Fa va (Fa vb (Iff (pairIn (EVar va, EVar vb) G) (pairIn (EVar va, EVar vb) H)))
      val gl = [same, pureGraphP H, pureGraphP G]
      (* X, Y in {G, H}; dir moves a pair from X to Y through the instantiated hypothesis *)
      fun inclusion X Y pX dir =
        let
          val gz = In z X :: gl
          val pureX = fwd (unf def_pure_graph_cert [X]) (hyp gz pX)
          val thEx = use (allE pureX [z]) (hyp gz (In z X))
          val w1 = DefGen.fresh_var ()
          val w2 = DefGen.fresh_var ()
          val th =
            exE_as w1 thEx (fn h1 =>
              let val g1 = h1 :: gz
              in
                exE_as w2 (hyp g1 h1) (fn h2 =>
                  let
                    val g2 = h2 :: g1
                    val eqZ = andE2 (andE2 (hyp g2 h2))
                    val p = (EVar w1, EVar w2)
                    val inX = rw eqZ (pairIn p X) (hyp g2 (In z X))
                    val sameAt = allE (hyp g2 same) [EVar w1, EVar w2]
                    val inY = dir sameAt inX
                  in
                    rw (eqSym eqZ) (In z Y) inY
                  end)
              end)
        in
          subI X Y vz th
        end
      val sub1 = inclusion G H (pureGraphP G) fwd
      val sub2 = inclusion H G (pureGraphP H) bwd
    in
      allI vG (allI vH (impI (impI (impI (eqI sub1 sub2)))))
    end
  val thm_pure_graph_ext = DefGen.verify "lem_pure_graph_ext" thm_pure_graph_ext  (* #8221: named where defined, so later uses cite it *)

  (* #8158 normalization: the pure part of a graph,
       PurePart(G) = { z | z in G /\ exists a b. Set a /\ Set b /\ z = (a, b) }.
     It is a pure graph and has the same pairs of sets as G. *)
  fun purePartBody G z a b =
    And (In z G) (Ex a (Ex b (And (EInject (HPSet (EVar a)))
                                  (And (EInject (HPSet (EVar b))) (Eq z (pr (EVar a, EVar b)))))))
  val def_pure_part_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_pure_part",
      params = [LVariable_id vG],
      extra_bound = [LVariable_id vz, LVariable_id va, LVariable_id vb],
      lhs = fn [G] => EInject (HC (CpSymbol ("PurePart", false, [EInject (HLO (VClass G))])))
             | _ => err "def_pure_part: arity",
      rhs = fn [G] => (fn [LVariable_id z, LVariable_id a, LVariable_id b] =>
                         kap z (purePartBody G (EVar z) a b)
                        | _ => err "def_pure_part: bound")
             | _ => err "def_pure_part: params"
    }
  fun purePart G = EInject (HC (CpSymbol ("PurePart", false, [EInject (HLO (VClass G))])))

  (* gl |- t in PurePart(G)  ==>  gl |- Set t /\ (t in G /\ exists a b. ...) *)
  fun pure_part_elim thIn =
    let
      val (t, P) = dest_in (concl thIn)
      val G = case P of EInject (HC (CpSymbol ("PurePart", _, [EInject (HLO (VClass g))]))) => g
                      | _ => err "pure_part_elim"
      val thEq = unf def_pure_part_cert [G]
      val (_, K) = dest_eq (concl thEq)
    in
      fwd (kappa_iff K t) (rw thEq (In t K) thIn)
    end

  (* |- forall G. PureGraph(PurePart(G)) *)
  val thm_pure_part_pure : Thm =
    let
      val G = EVar vG
      val P = purePart G
      val z = EVar vz
      val gz = [In z P]
      val th = andE2 (andE2 (pure_part_elim (hyp gz (In z P))))
    in
      allI vG (bwd (unf def_pure_graph_cert [P]) (allI vz (impI th)))
    end
  val thm_pure_part_pure = DefGen.verify "lem_pure_part_pure" thm_pure_part_pure  (* #8221: named where defined, so later uses cite it *)

  (* |- forall G x y. Set x -> Set y -> ((x, y) in PurePart(G) <-> (x, y) in G) *)
  val thm_pure_part_pairs : Thm =
    let
      val G = EVar vG
      val P = purePart G
      val x = EVar vx
      val y = EVar vy
      val pxy = pr (x, y)
      val gl = [EInject (HPSet y), EInject (HPSet x)]
      val hx = hyp gl (EInject (HPSet x))
      val hy = hyp gl (EInject (HPSet y))
      (* -> *)
      val gl1 = In pxy P :: gl
      val toG = impI (andE1 (andE2 (pure_part_elim (hyp gl1 (In pxy P)))))
      (* <- *)
      val gl2 = In pxy G :: gl
      val thEq = unf def_pure_part_cert [G]
      val (_, K) = dest_eq (concl thEq)
      val fmA = Ex va (Ex vb (And (EInject (HPSet (EVar va)))
                               (And (EInject (HPSet (EVar vb))) (Eq pxy (pr (EVar va, EVar vb))))))
      val fmB = Ex vb (And (EInject (HPSet x)) (And (EInject (HPSet (EVar vb))) (Eq pxy (pr (x, EVar vb)))))
      val witness =
        exI fmA x (exI fmB y (andI (lift gl2 hx) (andI (lift gl2 hy) (eqRefl gl2 pxy))))
      val setP = use (allE pair_set_l [x, y]) (andI (lift gl2 hx) (lift gl2 hy))
      val inK = bwd (kappa_iff K pxy) (andI setP (andI (hyp gl2 (In pxy G)) witness))
      val toP = impI (rw (eqSym thEq) (In pxy P) inK)
    in
      allI vG (allI vx (allI vy (impI (impI (DefGen.iff_intro toG toP)))))
    end
  val thm_pure_part_pairs = DefGen.verify "lem_pure_part_pairs" thm_pure_part_pairs  (* #8221: named where defined, so later uses cite it *)

  (* Normalization fixes a pure graph, hence it preserves every domain and
     evaluation expression formed from an MKTD1 class function. *)
  val thm_pure_part_fixed =
    let
      val G = EVar vG and z = EVar vz
      val P = purePart G
      val gl = [pureGraphP G]
      val gz = In z G :: gl
      val inG = hyp gz (In z G)
      val represented = use (allE (fwd (unf def_pure_graph_cert [G])
                                (hyp gz (pureGraphP G))) [z]) inG
      val equation = unf def_pure_part_cert [G]
      val (_, K) = dest_eq (concl equation)
      val inK = bwd (kappa_iff K z) (andI (in_set inG) (andI inG represented))
      val inP = rw (eqSym (lift gz equation)) (In z P) inK
      val gp = In z P :: gl
      val original = andE1 (andE2 (pure_part_elim (hyp gp (In z P))))
    in allI vG (impI (eqI (subI P G vz original) (subI G P vz inP))) end
  val thm_pure_part_fixed = DefGen.verify "lem_pure_part_fixed" thm_pure_part_fixed  (* #8221: named where defined, so later uses cite it *)

  (* #8158 regression: purity rejects a graph with a member that is no pair of sets
     (e.g. G with a non-pair object adjoined), so purity is never obtained for free:
     |- forall G t. t in G -> (forall a b. Set a -> Set b -> ~(t = (a, b))) -> ~PureGraph(G) *)
  val thm_pure_graph_rejects_nonpair : Thm =
    let
      val G = EVar vG
      val t = EVar vt
      fun neg f = EInject (HP (TpNeg f))
      val notPair = Fa va (Fa vb (Impl (EInject (HPSet (EVar va)))
                                (Impl (EInject (HPSet (EVar vb))) (neg (Eq t (pr (EVar va, EVar vb)))))))
      val gl = [pureGraphP G, notPair, In t G]
      val thEx = use (allE (fwd (unf def_pure_graph_cert [G]) (hyp gl (pureGraphP G))) [t])
                     (hyp gl (In t G))
      val w1 = DefGen.fresh_var ()
      val w2 = DefGen.fresh_var ()
      val bot =
        exE_as w1 thEx (fn h1 =>
          let val g1 = h1 :: gl
          in
            exE_as w2 (hyp g1 h1) (fn h2 =>
              let
                val g2 = h2 :: g1
                val hh = hyp g2 h2
                val n = use (use (allE (hyp g2 notPair) [EVar w1, EVar w2]) (andE1 hh))
                            (andE1 (andE2 hh))
              in
                negE n (andE2 (andE2 hh))
              end)
          end)
    in
      allI vG (allI vt (impI (impI (negI bot))))
    end
  val thm_pure_graph_rejects_nonpair = DefGen.verify "lem_pure_graph_rejects_nonpair" thm_pure_graph_rejects_nonpair  (* #8221: named where defined, so later uses cite it *)

  (* |- forall A B. pr1((A, B)) = A  /\  pr2((A, B)) = B      (from 3.82 thm_dunaev_first_projection, 3.83 thm_dunaev_second_projection) *)
  val thm_projections_of_pair : Thm =
    let
      val A = EVar vA
      val B = EVar vB
      val p = pr (A, B)
      val e1 = eqTrans (unf def_pr1_cert [p]) (allE thm_3_77_dunaev_pr1_sub [A, B])
      val e2 = eqTrans (unf def_pr2_cert [p]) (allE thm_3_78_dunaev_pr2_sub [A, B])
    in
      allI vA (allI vB (andI e1 e2))
    end
  val thm_projections_of_pair = DefGen.verify "lem_projections_of_pair" thm_projections_of_pair  (* #8221: named where defined, so later uses cite it *)
  val pr_pair_l = EqSubst.freshen thm_projections_of_pair
  fun pr1_pair a b = andE1 (allE pr_pair_l [a, b])
  fun pr2_pair a b = andE2 (allE pr_pair_l [a, b])

  (* ================= Sigma ================= *)
  fun sigma_body B s a b =
    Ex a (Ex b (And (Eq (EVar s) (pr (EVar a, EVar b)))
                    (And (In (EVar a) (dom B)) (In (EVar b) (app (B, EVar a))))))
  val def_sigma_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_dependent_sum",
      params = [LVariable_id vB],
      extra_bound = [LVariable_id vs, LVariable_id va, LVariable_id vb],
      lhs = fn [B] => CSigma B | _ => err "def_dependent_sum: arity",
      rhs = fn [B] => (fn [LVariable_id s, LVariable_id a, LVariable_id b] => kap s (sigma_body B s a b)
                        | _ => err "def_dependent_sum: bound")
             | _ => err "def_dependent_sum: params"
    }

  (* gl |- p in Sigma(B)   ==>   for fresh a b:  k (p = (a,b) /\ a in Dom B /\ b in B(a)) *)
  fun sigma_elim thIn k =
    let
      val (p, S) = dest_in (concl thIn)
      val B = case S of EInject (HC (CpSymbol ("Sigma", _, [EInject (HLO (VClass b))]))) => b
                      | _ => err "sigma_elim"
      val thEq = unf def_sigma_cert [B]
      val (_, K) = dest_eq (concl thEq)
      val thInK = rw thEq (In p K) thIn
      val thEx = andE2 (fwd (kappa_iff K p) thInK)
      val w1 = DefGen.fresh_var ()
      val w2 = DefGen.fresh_var ()
    in
      exE_as w1 thEx (fn h1 =>
        let val g1 = h1 :: gl_of thIn
        in exE_as w2 (hyp g1 h1) (fn h2 => k (hyp (h2 :: g1) h2)) end)
    end

  (* |- forall B x y. ((x in Dom(B)) /\ (y in B(x))) <-> ((x, y) in Sigma(B))   (3.40 thm_sigma_model orientation) *)
  val thm_sigma_pair : Thm =
    let
      val B = EVar vB
      val x = EVar vx
      val y = EVar vy
      val pxy = pr (x, y)
      val S = CSigma B
      val L = And (In x (dom B)) (In y (app (B, x)))
      val R = In pxy S
      val thEq = unf def_sigma_cert [B]
      val (_, K) = dest_eq (concl thEq)
      val th_fwd =
        let
          val g1 = [L]
          val th_L = hyp g1 L
          val th_pset = use (allE pair_set_l [x, y]) (andI (in_set (andE1 th_L)) (in_set (andE2 th_L)))
          val th_k = kappa_iff K pxy
          val (_, rk) = dest_iff (concl th_k)
          val (_, phi_s) = dest_and rk
          val (va', phi_a) = dest_ex phi_s
          val phi_x = substv vx va' phi_a
          val th_body = andI (eqRefl g1 pxy) th_L
          val th_ex = exI phi_s x (exI phi_x y th_body)
          val th_inK = bwd th_k (andI th_pset th_ex)
        in
          impI (rw (eqSym thEq) R th_inK)
        end
      val th_bwd =
        impI (sigma_elim (hyp [R] R) (fn th_h =>
          let
            val th_eq = andE1 th_h
            val th_a = andE1 (andE2 th_h)
            val th_b = andE2 (andE2 th_h)
            val (_, pab) = dest_eq (concl th_eq)
            val (ta, tb) = dest_pair pab
            val th_inj = use (allE opair_inj_l [x, y, ta, tb]) th_eq
            val th_xa = andE1 th_inj
            val th_yb = andE2 th_inj
            val th_x = rw (eqSym th_xa) (In x (dom B)) th_a
            val th_y1 = rw (eqSym th_yb) (In y (app (B, ta))) th_b
            val th_y = rw (eqSym th_xa) (In y (app (B, x))) th_y1
          in
            andI th_x th_y
          end))
    in
      allI vB (allI vx (allI vy (DefGen.iff_intro th_fwd th_bwd)))
    end
  val thm_sigma_pair = DefGen.verify "lem_sigma_pair" thm_sigma_pair  (* #8221: named where defined, so later uses cite it *)

  (* |- forall B p. p in Sigma(B) ->
               ((pr1(p) in Dom(B)) /\ (pr2(p) in B(pr1(p)))) /\ (p = (pr1(p), pr2(p))) *)
  val thm_sigma_proj : Thm =
    let
      val B = EVar vB
      val p = EVar vp
      val H = In p (CSigma B)
      val P1 = CPr1 p
      val P2 = CPr2 p
      val goal = And (And (In P1 (dom B)) (In P2 (app (B, P1)))) (Eq p (pr (P1, P2)))
      val th =
        sigma_elim (hyp [H] H) (fn th_h =>
          let
            val th_eq = andE1 th_h                       (* p = (a, b) *)
            val (_, pab) = dest_eq (concl th_eq)
            val (ta, tb) = dest_pair pab
            val gl = gl_of th_h
            val th_p1 = eqTrans (rw th_eq (Eq P1 (CPr1 pab)) (eqRefl gl P1)) (lift gl (pr1_pair ta tb))
            val th_p2 = eqTrans (rw th_eq (Eq P2 (CPr2 pab)) (eqRefl gl P2)) (lift gl (pr2_pair ta tb))
            val th_a = rw (eqSym th_p1) (In P1 (dom B)) (andE1 (andE2 th_h))
            val th_b0 = rw (eqSym th_p2) (In P2 (app (B, ta))) (andE2 (andE2 th_h))
            val th_b = rw (eqSym th_p1) (In P2 (app (B, P1))) th_b0
            val th_pp0 = rw (eqSym th_p1) (Eq p (pr (P1, tb))) th_eq
            val th_pp = rw (eqSym th_p2) (Eq p (pr (P1, P2))) th_pp0
          in
            andI (andI th_a th_b) th_pp
          end)
      val _ = if concl th = goal then () else err "sigma_proj: statement shape"
    in
      allI vB (allI vp (impI th))
    end
  val thm_sigma_proj = DefGen.verify "lem_sigma_proj" thm_sigma_proj  (* #8221: named where defined, so later uses cite it *)

  (* ================= evaluation at a unique pair ================= *)
  (* |- forall f x y. (((x, y) in f) /\ ((y set) /\ forall z. ((x, z) in f) -> (z = y))) -> (f(x) = y) *)
  val thm_eval_unique_pair : Thm =
    let
      val f = EVar vf
      val x = EVar vx
      val y = EVar vy
      val H = And (In (pr (x, y)) f)
                  (And (EInject (HPSet y)) (Fa vz (Impl (In (pr (x, EVar vz)) f) (Eq (EVar vz) y))))
      val gl = [H]
      val thH = hyp gl H
      val th_xy = andE1 thH
      val th_ys = andE1 (andE2 thH)
      val th_u = andE2 (andE2 thH)
      val th_val = lift gl (unf def_value_at_arg_cert [f, x])
      val (c, eThen, eElse) =
        case #2 (dest_eq (concl th_val)) of EIf (p, a, b) => (p, a, b) | _ => err "eval: not IF"
      val th_if = use (CondFromCompr.if_true c eThen eElse) (exI c y th_xy)
      val K = case eThen of EInject h__ => (case destCHUnion h__ of SOME k => k | NONE => err "eval: not a union") | _ => err "eval: not a union"
      val th_un = unf def_unary_union_cert [K]
      val (_, UK) = dest_eq (concl th_un)
      val u = DefGen.fresh_var ()
      val eu = EVar u
      val sub1 =
        let
          val g1 = In eu eThen :: gl
          val th1 = rw th_un (In eu UK) (hyp g1 (In eu eThen))
          val th_ex = andE2 (fwd (kappa_iff UK eu) th1)
          val w = DefGen.fresh_var ()
          val th =
            exE_as w th_ex (fn h =>
              let
                val g2 = h :: g1
                val th_h = hyp g2 h
                val th_wK = andE1 th_h
                val th_uw = andE2 th_h
                val (tw, _) = dest_in (concl th_wK)
                val th_xw = andE2 (fwd (kappa_iff K tw) th_wK)
                val th_wy = use (allE th_u [tw]) th_xw
              in
                rw th_wy (In eu y) th_uw
              end)
        in
          subI eThen y u th
        end
      val sub2 =
        let
          val g1 = In eu y :: gl
          val th_uy = hyp g1 (In eu y)
          val th_yK = bwd (kappa_iff K y) (andI (lift g1 th_ys) (lift g1 th_xy))
          val th_k = kappa_iff UK eu
          val (_, rk) = dest_iff (concl th_k)
          val (_, exf) = dest_and rk
          val th_inUK = bwd th_k (andI (in_set th_uy) (exI exf y (andI th_yK th_uy)))
        in
          subI y eThen u (rw (eqSym th_un) (In eu eThen) th_inUK)
        end
      val th_fin = eqTrans th_val (eqTrans th_if (eqI sub1 sub2))
    in
      allI vf (allI vx (allI vy (impI th_fin)))
    end
  val thm_eval_unique_pair = DefGen.verify "lem_eval_unique_pair" thm_eval_unique_pair  (* #8221: named where defined, so later uses cite it *)
  val eval_l = EqSubst.freshen thm_eval_unique_pair
  val sigma_pair_l = EqSubst.freshen thm_sigma_pair
  val hered_l = EqSubst.freshen (Thm.HeredityAx (LVariable_id vA) (LVariable_id vB))

  (* ================= Pi ================= *)
  fun total_on A f x y = Fa x (Impl (In (EVar x) A) (Ex y (In (pr (EVar x, EVar y)) f)))
  fun single_valued f x y z =
    Fa x (Fa y (Fa z (Impl (And (In (pr (EVar x, EVar y)) f) (In (pr (EVar x, EVar z)) f))
                           (Eq (EVar y) (EVar z)))))
  (* [WHY] Operator 2026-12-10: "f has a value at every x in A" and "f has at most one value at
     each x" were written out in Pi(B) and Arrow(A, X); they are defined once here. Proofs read
     the expanded bodies (EqSubst.expand_on_unfold), with the bound names x, y, z used below. *)
  fun totalOnP (f, A) = EInject (HP (TpSymbol ("TotalOn", false, [lo f, lo A])))
  fun singleValuedP f = EInject (HP (TpSymbol ("SingleValued", false, [lo f])))
  val def_total_on_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_pred_definition {
      name = "def_total_on",
      params = [LVariable_id vf, LVariable_id vA],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [f, A] => totalOnP (f, A) | _ => err "def_total_on: arity",
      rhs = fn [f, A] => (fn [LVariable_id x, LVariable_id y] => total_on A f x y
                           | _ => err "def_total_on: bound")
             | _ => err "def_total_on: params"
    }
  val def_single_valued_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_pred_definition {
      name = "def_single_valued",
      params = [LVariable_id vf],
      extra_bound = [LVariable_id vx, LVariable_id vy, LVariable_id vz],
      lhs = fn [f] => singleValuedP f | _ => err "def_single_valued: arity",
      rhs = fn [f] => (fn [LVariable_id x, LVariable_id y, LVariable_id z] => single_valued f x y z
                        | _ => err "def_single_valued: bound")
             | _ => err "def_single_valued: params"
    }
  val _ = List.app EqSubst.register_abbreviation [def_total_on_cert, def_single_valued_cert]

  val def_pi_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_dependent_product",
      params = [LVariable_id vB],
      extra_bound = [LVariable_id vf],
      lhs = fn [B] => CPi B | _ => err "def_dependent_product: arity",
      rhs = fn [B] => (fn [LVariable_id f] =>
                         kap f (And (Sub (EVar f) (CSigma B))
                                    (And (totalOnP (EVar f, dom B)) (singleValuedP (EVar f))))
                        | _ => err "def_dependent_product: bound")
             | _ => err "def_dependent_product: params"
    }
  val _ = EqSubst.expand_on_unfold def_pi_cert

  (* gl |- (x, b) in f,  gl |- b set,  gl |- single_valued f  ==>  gl |- f(x) = b *)
  fun eval_by_sv th_xb th_bset th_sv =
    let
      val (pxb, f) = dest_in (concl th_xb)
      val (x, b) = dest_pair pxb
      val gl = gl_of th_xb
      val thE = allE eval_l [f, x, b]
      (* [WHY] formula equality is syntactic: generalise over the target's own binder name *)
      val (z, _) = dest_fora (#2 (dest_and (#2 (dest_and (#1 (dest_impl (concl thE)))))))
      val hz = In (pr (x, EVar z)) f
      val g3 = hz :: gl
      val th_zb = eqSym (use (allE th_sv [x, b, EVar z]) (andI (lift g3 th_xb) (hyp g3 hz)))
      val th_u = allI z (impI th_zb)
    in
      use thE (andI th_xb (andI th_bset th_u))
    end

  (* ================= family extensionality (#8158) =================
     |- forall F G. Family(F) -> Family(G) -> Dom(F) = Dom(G)
                    -> (forall x. x in Dom(F) -> F(x) = G(x)) -> F = G
     At a point a of the domain the value is a set or a proper class.  Set: concentration gives
     exactly one pair (a, y) in F and F(a) = y.  Proper: flatness makes every second component a
     singleton {c}, and F(a) = U{ s | (a, s) in F } gives (a, {c}) in F iff c in F(a).  Either way
     the pairs at a are determined by F(a); purity (a conjunct of def_family since 2026-12-05)
     removes members that are no pairs.
     [WHY] Dom(F) = Dom(G) is a hypothesis: outside the domain F(x) is V, and a flat family may
     have the value V inside it ({(0, {c}) | c set} against the empty family).  Function and
     class-function extensionality are instances. *)
  fun eu_parts thEU =
    let
      val (yv, phi) =
        case concl thEU of
            EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (yv, _), ph))))) => (yv, ph)
          | _ => err "eu_parts"
      val th = fwd (Thm.BinderDef "def_exists_unique" yv phi []) thEU
      val zv = DefGen.fresh_var ()
      val amoU = fwd (Thm.BinderDef "def_at_most_one" yv phi [zv]) (andE2 th)
      fun amo t1 t2 th1 th2 = use (allE amoU [t1, t2]) (andI th1 th2)
    in
      (andE1 th, amo)
    end

  (* gl |- (x, b) in F,  gl |- b set,  amo (at most one y with (x, y) in F)  ==>  gl |- F(x) = b *)
  fun eval_at th_xb amo th_bset =
    let
      val (pxb, f) = dest_in (concl th_xb)
      val (x, b) = dest_pair pxb
      val gl = gl_of th_xb
      val thE = allE eval_l [f, x, b]
      val (z, _) = dest_fora (#2 (dest_and (#2 (dest_and (#1 (dest_impl (concl thE)))))))
      val hz = In (pr (x, EVar z)) f
      val g3 = hz :: gl
      val th_zb = eqSym (amo b (EVar z) (lift g3 th_xb) (hyp g3 hz))
    in
      use thE (andI th_xb (andI th_bset (allI z (impI th_zb))))
    end

  (* gl |- (x, s) in F  ==>  (gl |- F(x) = U K, U K, K, |- U K = UK', UK')  with K = { s | (x, s) in F } *)
  fun val_union th_pair =
    let
      val (pxs, F) = dest_in (concl th_pair)
      val (x, s) = dest_pair pxs
      val gl = gl_of th_pair
      val th_val = lift gl (unf def_value_at_arg_cert [F, x])
      val (c, eThen, eElse) =
        case #2 (dest_eq (concl th_val)) of EIf (p, a, b) => (p, a, b) | _ => err "val_union: not IF"
      val th_if = use (CondFromCompr.if_true c eThen eElse) (exI c s th_pair)
      val K = case eThen of EInject h__ => (case destCHUnion h__ of SOME k => k | NONE => err "val_union") | _ => err "val_union"
      val th_un = unf def_unary_union_cert [K]
      val (_, UK) = dest_eq (concl th_un)
    in
      (eqTrans th_val th_if, eThen, K, th_un, UK)
    end

  (* c in s, s set, (x, s) in F  ==>  c in F(x) *)
  fun into_val (thV, eThen, K, th_un, UK) th_pair th_sset th_cs =
    let
      val (c, s) = dest_in (concl th_cs)
      val (_, F) = dest_in (concl th_pair)
      val (x, _) = dest_pair (#1 (dest_in (concl th_pair)))
      val th_sK = bwd (kappa_iff K s) (andI th_sset th_pair)
      val th_k = kappa_iff UK c
      val (_, rk) = dest_iff (concl th_k)
      val (_, exf) = dest_and rk
      val th_inUK = bwd th_k (andI (in_set th_cs) (exI exf s (andI th_sK th_cs)))
      val th_then = rw (eqSym th_un) (In c eThen) th_inUK
    in
      rw (eqSym thV) (In c (app (F, x))) th_then
    end

  (* gl |- c in F(x)  ==>  k g s (s set) ((x, s) in F) (c in s)  for a fresh s *)
  fun out_of_val (thV, eThen, K, th_un, UK) th_c k =
    let
      val (c, _) = dest_in (concl th_c)
      val gl = gl_of th_c
      val th1 = rw (lift gl thV) (In c eThen) th_c
      val th2 = rw th_un (In c UK) th1
      val th_ex = andE2 (fwd (kappa_iff UK c) th2)
      val w = DefGen.fresh_var ()
    in
      exE_as w th_ex (fn h =>
        let
          val g = h :: gl
          val th_h = hyp g h
          val th_wK = andE1 th_h
          val (tw, _) = dest_in (concl th_wK)
          val th_m = fwd (kappa_iff K tw) th_wK
        in
          k g tw (andE1 th_m) (andE2 th_m) (andE2 th_h)
        end)
    end

  (* gl |- PureGraph(X),  gl |- (p, q) in X  ==>  k g (p set) (q set) *)
  fun pure_comps thPure thPair k =
    let
      val (pq, X) = dest_in (concl thPair)
      val (p, q) = dest_pair pq
      val gl = gl_of thPair
      val thEx = use (allE (fwd (unf def_pure_graph_cert [X]) thPure) [pq]) thPair
      val w1 = DefGen.fresh_var ()
      val w2 = DefGen.fresh_var ()
    in
      exE_as w1 thEx (fn h1 =>
        let val g1 = h1 :: gl
        in
          exE_as w2 (hyp g1 h1) (fn h2 =>
            let
              val g2 = h2 :: g1
              val hh = hyp g2 h2
              val inj = use (allE opair_inj_l [p, q, EVar w1, EVar w2]) (andE2 (andE2 hh))
              val setP = rw (eqSym (andE1 inj)) (EInject (HPSet p)) (andE1 hh)
              val setQ = rw (eqSym (andE2 inj)) (EInject (HPSet q)) (andE1 (andE2 hh))
            in
              k g2 setP setQ
            end)
        end)
    end

  fun properIff t = allE (Thm.ProperClassDef (LVariable_id vK)) [t]

  (* gl |- (a, b) in X  ==>  gl |- (a, b) in Y, from the family, purity, domain and value hypotheses *)
  fun family_dir X Y famX famY pureX pureY domXY valXY thPair =
    pure_comps pureX thPair (fn g => fn setA => fn setB =>
      let
        val L = lift g
        val thP = L thPair
        val (a, b) = dest_pair (#1 (dest_in (concl thPair)))
        val thDomIff = elem def_big_domain_cert [X] a
        val (_, drhs) = dest_iff (concl thDomIff)
        val (_, exfm) = dest_and drhs
        val aDomX = bwd thDomIff (andI setA (exI exfm b thP))
        val thV = use (allE (L valXY) [a]) aDomX
        val aDomY = rw (L domXY) (In a (dom Y)) aDomX
        val famXp = fwd (unf def_family_cert [X]) (L famX)
        val famYp = fwd (unf def_family_cert [Y]) (L famY)
        val Xa = app (X, a)
        val Ya = app (Y, a)
        val setXa = EInject (HPSet Xa)
        (* the value is a set *)
        val g1 = setXa :: g
        val L1 = lift g1
        val hS = hyp g1 setXa
        val (_, amoX) = eu_parts (use (use (allE (fwd (unf def_has_concentrated_cert [X]) (L1 (andE1 famXp))) [a]) (L1 aDomX)) hS)
        val Xa_b = eval_at (L1 thP) amoX (L1 setB)
        val setYa = rw (L1 thV) (EInject (HPSet Ya)) hS
        val (exY, amoY) = eu_parts (use (use (allE (fwd (unf def_has_concentrated_cert [Y]) (L1 (andE1 famYp))) [a]) (L1 aDomY)) setYa)
        val wv = DefGen.fresh_var ()
        val setCase =
          exE_as wv exY (fn h =>
            let
              val g2 = h :: g1
              val pw = hyp g2 h
            in
              pure_comps (lift g2 (L pureY)) pw (fn g3 => fn _ => fn setW =>
                let
                  val pw3 = lift g3 pw
                  val Ya_w = eval_at pw3 amoY setW
                  val b_w = eqTrans (eqSym (lift g3 Xa_b)) (eqTrans (lift g3 thV) Ya_w)
                in
                  rw (eqSym b_w) (In (pr (a, b)) Y) pw3
                end)
            end)
        (* the value is a proper class *)
        fun neg f = EInject (HP (TpNeg f))
        val n1 = neg setXa :: g
        val hN = hyp n1 (neg setXa)
        val propX = bwd (properIff Xa) hN
        val sgB = use (allE (use (use (allE (fwd (unf def_flat_cert [X]) (lift n1 (andE1 (andE2 famXp)))) [a]) (lift n1 aDomX)) propX) [b])
                      (lift n1 thP)
        val (exB, amoB) = eu_parts (fwd (unf def_is_singleton_cert [b]) sgB)
        val cv = DefGen.fresh_var ()
        val propCase =
          exE_as cv exB (fn h =>
            let
              val g2 = h :: n1
              val cb = hyp g2 h
              val (c, _) = dest_in h
              val vuX = val_union (lift g2 thP)
              val cX = into_val vuX (lift g2 thP) (lift g2 setB) cb
              val cY = rw (lift g2 thV) (In c Ya) cX
              val domYw = andE2 (fwd (elem def_big_domain_cert [Y] a) (lift g2 aDomY))
              val vv = DefGen.fresh_var ()
            in
              exE_as vv domYw (fn hv =>
                let
                  val g3 = hv :: g2
                  val vuY = val_union (hyp g3 hv)
                in
                  out_of_val vuY (lift g3 cY) (fn g4 => fn s => fn _ => fn thPairS => fn thCinS =>
                    let
                      val nY = rw (lift g4 thV) (neg (EInject (HPSet Ya))) (lift g4 hN)
                      val propY = bwd (properIff Ya) nY
                      val sgS = use (allE (use (use (allE (fwd (unf def_flat_cert [Y]) (lift g4 (andE1 (andE2 famYp)))) [a])
                                                    (lift g4 aDomY)) propY) [s]) thPairS
                      val (_, amoS) = eu_parts (fwd (unf def_is_singleton_cert [s]) sgS)
                      val u = DefGen.fresh_var ()
                      val eu = EVar u
                      val gs = In eu s :: g4
                      val e1 = amoS eu c (hyp gs (In eu s)) (lift gs thCinS)
                      val sub1 = subI s b u (rw (eqSym e1) (In eu b) (lift gs cb))
                      val gb = In eu b :: g4
                      val e2 = amoB eu c (hyp gb (In eu b)) (lift gb cb)
                      val sub2 = subI b s u (rw (eqSym e2) (In eu s) (lift gb thCinS))
                    in
                      rw (eqI sub1 sub2) (In (pr (a, b)) Y) thPairS
                    end)
                end)
            end)
      in
        cases g setXa setCase propCase
      end)

  (* A set-valued result can only arise on the domain. Outside the represented
     fibre evaluation returns V, which is proper. This recovers the domain
     premise for a second graph without assuming equal domains. *)
  fun fibre_from_set_value Y a setYa =
    let
      val gl = gl_of setYa
      val unfolding = unf def_value_at_arg_cert [Y,a]
      val (condition, yes, no) = case #2 (dest_eq (concl unfolding)) of
        EIf args => args | _ => err "value conditional"
      val noFibre = EInject (HP (TpNeg condition))
      val g = noFibre :: gl
      val eqV = eqTrans (lift g unfolding)
        (use (CondFromCompr.if_false condition yes no) (hyp g noFibre))
      val setV = rw eqV (EInject (HPSet eSets)) (lift g setYa)
      val notSetV = fwd (properIff eSets) thm_v_is_proper_class
    in cases gl condition (hyp (condition :: gl) condition)
         (botE (negE (lift g notSetV) setV) condition)
    end

  val thm_class_function_agreement =
    let
      val G = EVar vg and H = EVar vh
      val point = DefGen.fresh_var ()
      val z = EVar point
      fun function X = EInject (HPClassFunc X)
      val values = Eq (app (G,CPr1 z)) (app (H,CPr1 z))
      val gl = [values, function H, function G]
      fun direction X Y equal =
        let
          val gz = In z X :: gl
          val xf = fwd (unf def_class_function_cert [X]) (hyp gz (function X))
          val yf = fwd (unf def_class_function_cert [Y]) (hyp gz (function Y))
          fun pure X fam = andE2 (andE2 (fwd (unf def_family_cert [X]) fam))
          val pairs = use (allE (fwd (unf def_pure_graph_cert [X]) (pure X (andE1 xf))) [z])
                          (hyp gz (In z X))
          val av = DefGen.fresh_var () and bv = DefGen.fresh_var ()
          val a = EVar av and b = EVar bv
        in impI (exE_as av pairs (fn h1 =>
          let val g1 = h1 :: gz in exE_as bv (hyp g1 h1) (fn h2 =>
            let
              val g = h2 :: g1
              val hh = hyp g h2
              val samePair = andE2 (andE2 hh)
              val zIn = rw samePair (In (pr (a,b)) X) (hyp g (In z X))
              val setA = andE1 hh and setB = andE1 (andE2 hh)
              fun domain T fibre = bwd (elem def_big_domain_cert [T] a) (andI setA fibre)
              val domIff = elem def_big_domain_cert [X] a
              val (_, body) = dest_iff (concl domIff)
              val aX = domain X (exI (#2 (dest_and body)) b zIn)
              val setXa = use (allE (fwd (unf def_set_valued_cert [X]) (lift g (andE2 xf))) [a]) aX
              val p1 = eqTrans (rw samePair (Eq (CPr1 z) (CPr1 (pr (a,b)))) (eqRefl g (CPr1 z)))
                               (lift g (pr1_pair a b))
              val xy = rw p1 (Eq (app (X,a)) (app (Y,a))) (lift g equal)
              val setYa = rw xy (EInject (HPSet (app (Y,a)))) setXa
              fun unique T fam aT setVal = eu_parts (use (use (allE
                (fwd (unf def_has_concentrated_cert [T]) (andE1
                  (fwd (unf def_family_cert [T]) (lift g fam)))) [a]) aT) setVal)
              val (_, ux) = unique X (andE1 xf) aX setXa
              val xa_b = eval_at zIn ux setB
              val fibre = fibre_from_set_value Y a setYa
              val (_, yDomainBody) = dest_iff (concl (elem def_big_domain_cert [Y] a))
              val witness = DefGen.fresh_var ()
              val yFibre = exE_as witness fibre (fn member =>
                exI (#2 (dest_and yDomainBody)) (EVar witness) (hyp (member :: g) member))
              val (ey, uy) = unique Y (andE1 yf) (domain Y yFibre) setYa
              val w = DefGen.fresh_var ()
            in exE_as w ey (fn hw =>
              let val gw = hw :: g
                  val pairY = hyp gw hw
              in pure_comps (lift gw (pure Y (andE1 yf))) pairY (fn gw2 => fn _ => fn setW =>
                let val ya_w = eval_at (lift gw2 pairY) uy setW
                    val b_w = eqTrans (eqSym (lift gw2 xa_b)) (eqTrans (lift gw2 xy) ya_w)
                    val pairB = rw (eqSym b_w) (In (pr (a,b)) Y) (lift gw2 pairY)
                in rw (eqSym (lift gw2 samePair)) (In z Y) pairB end)
              end)
            end) end))
        end
      val eq = hyp gl values
      val atPoint = allI point (impI (DefGen.iff_intro
        (direction G H eq) (direction H G (eqSym eq))))
    in allI vg (allI vh (impI (impI (allI vz (allE atPoint [EVar vz])))))
    end
  val lem_class_function_agreement = DefGen.verify "lem_class_function_agreement" thm_class_function_agreement  (* #8221: named where defined, so later uses cite it *)
  val thm_class_function_agreement =
    DefGen.verify "thm_class_function_agreement"
      (EqSubst.fold_with fold_graph_agree lem_class_function_agreement)

  val lem_approx_coherence_on_overlap =
    let
      val G = EVar vG and g = EVar vg and h = EVar vh and A = EVar vA
      val old = allE thm_transfinite_approx_coherence [G,g,h,A]
      val (ag, rest) = dest_and (#1 (dest_impl (concl old)))
      val (ah, tail) = dest_and rest
      val (_, overlap) = dest_and tail
      val gl = [overlap, ah, ag]
      fun cf t ap = andE1 (fwd (unf def_function_cert [t])
        (andE1 (fwd (unf def_transfinite_approx_cert [G,t]) (hyp gl ap))))
      val agr = use (use (allE thm_class_function_agreement [g, h]) (cf g ag)) (cf h ah)
      val result = use old (andI (hyp gl ag) (andI (hyp gl ah) (andI agr (hyp gl overlap))))
    in allI vG (allI vg (allI vh (allI vA (impI (impI (impI result)))))) end
  val lem_approx_coherence_on_overlap = DefGen.verify "lem_approx_coherence_on_overlap" lem_approx_coherence_on_overlap  (* #8221: named where defined, so later uses cite it *)

  (* Clean overlap theorem: FamEq on Dom(g) n Dom(h), plus restriction equality at every common ordinal. *)
  fun mk_fam_eq (a, b, d) v thImp =
    let
      val u = unf def_family_equality_cert [a, b, d]
      val (uv, _) = dest_fora (#2 (dest_iff (concl u)))
    in
      bwd u (allI uv (allE (allI v thImp) [EVar uv]))
    end

  val thm_approx_coherence_on_overlap =
    let
      val G = EVar vG and g = EVar vg and h = EVar vh and A = EVar vA and x = EVar vx
      val both = And (fmTransfiniteApprox (G, g)) (fmTransfiniteApprox (G, h))
      val inter = EInject (CHBinInter (dom g, dom h))
      val gl = [both]
      val hboth = hyp gl both
      val ag = andE1 hboth and ah = andE2 hboth
      val gx = In x inter :: gl
      val cx = use (use (use (allE lem_approx_coherence_on_overlap [G, g, h, x])
                           (lift gx ag)) (lift gx ah)) (hyp gx (In x inter))
      val fam_eq = mk_fam_eq (g, h, inter) vx (impI (andE2 (andE2 cx)))
      val ga = In A inter :: gl
      val ca = use (use (use (allE lem_approx_coherence_on_overlap [G, g, h, A])
                           (lift ga ag)) (lift ga ah)) (hyp ga (In A inter))
      val restr_eq = allI vA (impI (andE1 ca))
    in
      allI vG (allI vg (allI vh (impI (andI fam_eq restr_eq))))
    end
  val thm_approx_coherence_on_overlap = DefGen.verify "thm_approx_coherence_on_overlap" thm_approx_coherence_on_overlap

  (* Two class functions satisfying the same recursion law agree at every ordinal. *)
  val thm_recursion_values_unique =
    let
      val G = EVar vG and F = EVar vF and H = EVar vH and A = EVar vA
      val old = allE thm_transfinite_recursion_uniqueness [G,F,H,A]
      val (laws, tail) = dest_and (#1 (dest_impl (concl old)))
      val (_, on) = dest_and tail
      val cfF = EInject (HPClassFunc F) and cfH = EInject (HPClassFunc H)
      val gl = [on, laws, cfH, cfF]
      val agr = use (use (allE thm_class_function_agreement [F, H]) (hyp gl cfF)) (hyp gl cfH)
      val result = use old (andI (hyp gl laws) (andI agr (hyp gl on)))
    in allI vG (allI vF (allI vH (allI vA (impI (impI (impI (impI result))))))) end
  val thm_recursion_values_unique = DefGen.verify "lem_recursion_values_unique" thm_recursion_values_unique  (* #8221: named where defined, so later uses cite it *)

  val thm_family_ext : Thm =
    let
      val F = EVar vF
      val G = EVar vG
      fun famP t = EInject (HPFamily t)
      val x = EVar vx
      val valFG = Fa vx (Impl (In x (dom F)) (Eq (app (F, x)) (app (G, x))))
      val domFG = Eq (dom F) (dom G)
      val gl = [valFG, domFG, famP G, famP F]
      fun h f = hyp gl f
      fun pureOf t = andE2 (andE2 (fwd (unf def_family_cert [t]) (h (famP t))))
      val domGF = eqSym (h domFG)
      val valGF =
        let
          val gx = In x (dom G) :: gl
          val xF = rw (eqSym (lift gx domGF)) (In x (dom F)) (hyp gx (In x (dom G)))
        in
          allI vx (impI (eqSym (use (allE (lift gx (h valFG)) [x]) xF)))
        end
      (* [WHY] the unfolded definitions bind a and b: the two directions are proved for fresh
         p, q and renamed to a, b at the end, so no instance captures a variable. *)
      val pv = DefGen.fresh_var ()
      val qv = DefGen.fresh_var ()
      val pab = pr (EVar pv, EVar qv)
      val gF = In pab F :: gl
      val toG = impI (family_dir F G (lift gF (h (famP F))) (lift gF (h (famP G)))
                        (lift gF (pureOf F)) (lift gF (pureOf G))
                        (lift gF (h domFG)) (lift gF (h valFG)) (hyp gF (In pab F)))
      val gG = In pab G :: gl
      val toF = impI (family_dir G F (lift gG (h (famP G))) (lift gG (h (famP F)))
                        (lift gG (pureOf G)) (lift gG (pureOf F))
                        (lift gG domGF) (lift gG valGF) (hyp gG (In pab G)))
      val samePQ = allI pv (allI qv (DefGen.iff_intro toG toF))
      val same = allI va (allI vb (allE samePQ [EVar va, EVar vb]))
      val th = use (use (use (allE thm_pure_graph_ext [F, G]) (pureOf F)) (pureOf G)) same
    in
      allI vF (allI vG (impI (impI (impI (impI th)))))
    end
  (* [WHY] Operator 2026-12-10: stated with FamEq(F, G, Dom(F)) (def_family_equality) *)
  val thm_family_ext =
    let val F = EVar vF and G = EVar vG and x = EVar vx
    in EqSubst.fold_into (Fa vx (Impl (In x (dom F)) (Eq (app (F, x)) (app (G, x)))),
                          fmFamEq (F, G, dom F)) thm_family_ext end
  val thm_family_ext = DefGen.verify "lem_family_ext" thm_family_ext  (* #8221: named where defined, so later uses cite it *)

  (* At most one G-approximation exists on any given domain A (arbitrary G, A). *)
  val thm_approximation_unique =
    let
      val G = EVar vG and A = EVar vA and f = EVar vf and g = EVar vg and x = EVar vx
      val phi = fmApproxOn (G, f, A)
      val bdef = Thm.BinderDef "def_at_most_one" vf phi [vg]
      val hboth = And phi (fmApproxOn (G, g, A))
      val gl = [hboth]
      val hh = hyp gl hboth
      val stF = fwd (unf def_approximation_on_cert [G, f, A]) (andE1 hh)
      val stG = fwd (unf def_approximation_on_cert [G, g, A]) (andE2 hh)
      val taF = andE1 stF and dmF = andE2 stF
      val taG = andE1 stG and dmG = andE2 stG
      fun famOf t ta =
        andE1 (fwd (unf def_class_function_cert [t])
          (andE1 (fwd (unf def_function_cert [t])
            (andE1 (fwd (unf def_transfinite_approx_cert [G, t]) ta)))))
      val sameDom = eqTrans dmF (eqSym dmG)
      val gx = In x (dom f) :: gl
      val xDomF = hyp gx (In x (dom f))
      val xDomG = rw (lift gx sameDom) (In x (dom g)) xDomF
      val xInter = bwd (elem def_bininter_cert [dom f, dom g] x)
                     (andI (in_set xDomF) (andI xDomF xDomG))
      val coh = use (use (use (allE lem_approx_coherence_on_overlap [G, f, g, x])
                            (lift gx taF)) (lift gx taG)) xInter
      val famEq = mk_fam_eq (f, g, dom f) vx (impI (andE2 (andE2 coh)))
      val eqFG = use (use (use (use (allE thm_family_ext [f, g]) (famOf f taF)) (famOf g taG))
                        sameDom) famEq
    in
      allI vG (allI vA (bwd bdef (allI vf (allI vg (impI eqFG)))))
    end
  val thm_approximation_unique = DefGen.verify "thm_approximation_unique" thm_approximation_unique

  (* Family extensionality turns pointwise uniqueness into equality of the two
     graph classes once both domains are exactly On; stated with at-most-one and RecSolution. *)
  val lem_recursion_graph_unique =
    let
      val G = EVar vG and F = EVar vF and H = EVar vH and x = EVar vx
      val on = EInject CHOn
      val atX = allE thm_recursion_values_unique [G,F,H,x]
      val (cfF, afterF) = dest_impl (concl atX)
      val (cfH, afterH) = dest_impl afterF
      val (laws, _) = dest_impl afterH
      val domF = Eq (dom F) on and domH = Eq (dom H) on
      val gl = [laws, domH, domF, cfH, cfF]
      val g = In x (dom F) :: gl
      val xOn = rw (hyp g domF) (In x on) (hyp g (In x (dom F)))
      val equalAt = andE2 (use (use (use (use atX (hyp g cfF)) (hyp g cfH))
                                          (hyp g laws)) xOn)
      fun family T cf = andE1 (fwd (unf def_class_function_cert [T]) (hyp gl cf))
      val ext = use (use (allE thm_family_ext [F,H]) (family F cfF)) (family H cfH)
      val sameDom = eqTrans (hyp gl domF) (eqSym (hyp gl domH))
      val same = use (use ext sameDom)
                     (bwd (unf def_family_equality_cert [F, H, dom F]) (allI vx (impI equalAt)))
    in allI vG (allI vF (allI vH (impI (impI (impI (impI (impI same))))))) end
  val lem_recursion_graph_unique = DefGen.verify "lem_recursion_graph_unique" lem_recursion_graph_unique

  val thm_recursion_graph_unique =
    let
      val G = EVar vG and F = EVar vF and H = EVar vH
      val phi = fmRecSolution (G, F)
      val bdef = Thm.BinderDef "def_at_most_one" vF phi [vH]
      val hboth = And phi (fmRecSolution (G, H))
      val gl = [hboth]
      val hh = hyp gl hboth
      val sF = fwd (unf def_recursion_solution_cert [G, F]) (andE1 hh)
      val sH = fwd (unf def_recursion_solution_cert [G, H]) (andE2 hh)
      val eqFH =
        use (use (use (use (use (allE lem_recursion_graph_unique [G, F, H])
          (andE1 (andE1 sF))) (andE1 (andE1 sH)))
          (andE2 (andE1 sF))) (andE2 (andE1 sH)))
          (andI (andE2 sF) (andE2 sH))
    in
      allI vG (bwd bdef (allI vF (allI vH (impI eqFH))))
    end
  val thm_recursion_graph_unique = DefGen.verify "thm_recursion_graph_unique" thm_recursion_graph_unique

  (* gl |- f in Pi(B)  ==>  (f set, f c= Sigma(B), total, single-valued) *)
  fun pi_parts th_fPi =
    let
      val (f, P) = dest_in (concl th_fPi)
      val B = case P of EInject (HC (CpSymbol ("Pi", _, [EInject (HLO (VClass b))]))) => b | _ => err "pi_parts"
      val th_m = fwd (elem def_pi_cert [B] f) th_fPi
    in
      (andE1 th_m, andE1 (andE2 th_m), andE1 (andE2 (andE2 th_m)), andE2 (andE2 (andE2 th_m)))
    end

  (* |- forall B f x. ((f in Pi(B)) /\ (x in Dom(B))) -> (((x, f(x)) in f) /\ (f(x) in B(x))) *)
  val thm_pi_app : Thm =
    let
      val B = EVar vB
      val f = EVar vf
      val x = EVar vx
      val H = And (In f (CPi B)) (In x (dom B))
      val gl = [H]
      val (_, th_sub, th_tot, th_sv) = pi_parts (andE1 (hyp gl H))
      val th_ex = use (allE th_tot [x]) (andE2 (hyp gl H))
      val y' = DefGen.fresh_var ()
      val th =
        exE_as y' th_ex (fn h =>
          let
            val g2 = h :: gl
            val th_xy = hyp g2 h
            val (_, yt) = dest_pair (#1 (dest_in h))
            val th_sp = bwd (allE sigma_pair_l [B, x, yt]) (subE (lift g2 th_sub) th_xy)
            val th_yB = andE2 th_sp
            val th_eval = eval_by_sv th_xy (in_set th_yB) (lift g2 th_sv)
            val fx = app (f, x)
          in
            andI (rw (eqSym th_eval) (In (pr (x, fx)) f) th_xy)
                 (rw (eqSym th_eval) (In fx (app (B, x))) th_yB)
          end)
    in
      allI vB (allI vf (allI vx (impI th)))
    end
  val thm_pi_app = DefGen.verify "lem_pi_app" thm_pi_app  (* #8221: named where defined, so later uses cite it *)
  val pi_app_l = EqSubst.freshen thm_pi_app

  (* lambda and beta.  For a set t that assigns to each x in Dom(B) exactly one value,
     and that value lies in B(x), the cut-down graph t n Sigma(B) is in Pi(B), and it has the
     same values as t on Dom(B):
     |- forall B t. ((t set) /\ ((forall x. (x in Dom(B)) -> exists y. (((x, y) in t) /\ (y in B(x))))
                                 /\ single_valued t))
                    -> (((t n Sigma(B)) in Pi(B)) /\ forall x. (x in Dom(B)) -> ((t n Sigma(B))(x) = t(x))) *)
  val thm_pi_lambda : Thm =
    let
      val B = EVar vB
      val t = EVar vt
      val x = EVar vx
      val S = CSigma B
      val L = EInject (CHBinInter (t, S))
      val totB = Fa vx (Impl (In x (dom B)) (Ex vy (And (In (pr (x, EVar vy)) t) (In (EVar vy) (app (B, x))))))
      val H = And (EInject (HPSet t)) (And totB (single_valued t vx vy vz))
      val gl = [H]
      val thH = hyp gl H
      val th_ts = andE1 thH
      val th_tot = andE1 (andE2 thH)
      val th_sv = andE2 (andE2 thH)
      fun inter_parts th_uL =
        let val (uu, _) = dest_in (concl th_uL)
        in andE2 (fwd (elem def_bininter_cert [t, S] uu) th_uL) end
      fun subL_part sel Y =
        let
          val u = DefGen.fresh_var ()
          val g1 = In (EVar u) L :: gl
        in
          subI L Y u (sel (inter_parts (hyp g1 (In (EVar u) L))))
        end
      val th_Lt = subL_part andE1 t
      val th_LS = subL_part andE2 S
      val th_Lset = use (allE hered_l [L, t]) (andI th_Lt th_ts)
      (* for x in Dom(B): a witness y with (x, y) in L, y in B(x), and (x, y) in t *)
      fun with_witness gx th_xdom k =
        let
          val th_ex = use (allE th_tot [#1 (dest_in (concl th_xdom))]) th_xdom
          val y' = DefGen.fresh_var ()
        in
          exE_as y' th_ex (fn h =>
            let
              val g2 = h :: gx
              val th_h = hyp g2 h
              val th_xyt = andE1 th_h
              val th_yB = andE2 th_h
              val (pxy, _) = dest_in (concl th_xyt)
              val (xx, yy) = dest_pair pxy
              val th_xyS = fwd (allE sigma_pair_l [B, xx, yy]) (andI (lift g2 th_xdom) th_yB)
              val th_xyL = bwd (elem def_bininter_cert [t, S] pxy) (andI (in_set th_xyt) (andI th_xyt th_xyS))
            in
              k g2 (th_xyt, th_yB, th_xyL)
            end)
        end
      val th_totL =
        let
          val g1 = In x (dom B) :: gl
          val th = with_witness g1 (hyp g1 (In x (dom B))) (fn _ => fn (_, _, th_xyL) =>
                     let val (pxy, _) = dest_in (concl th_xyL)
                         val (_, yy) = dest_pair pxy
                     in exI (Ex vy (In (pr (x, EVar vy)) L)) yy th_xyL end)
        in
          allI vx (impI th)
        end
      val th_svL =
        let
          val y = EVar vy
          val z = EVar vz
          val hh = And (In (pr (x, y)) L) (In (pr (x, z)) L)
          val g1 = hh :: gl
          val th_hh = hyp g1 hh
          fun toT th = andE1 (inter_parts th)
        in
          allI vx (allI vy (allI vz (impI
            (use (allE th_sv [x, y, z]) (andI (toT (andE1 th_hh)) (toT (andE2 th_hh)))))))
        end
      val th_LPi = bwd (elem def_pi_cert [B] L) (andI th_Lset (andI th_LS (andI th_totL th_svL)))
      val th_beta =
        let
          val g1 = In x (dom B) :: gl
          val th = with_witness g1 (hyp g1 (In x (dom B))) (fn g2 => fn (th_xyt, th_yB, th_xyL) =>
                     let
                       val th_ys = in_set th_yB
                       val th_Lx = eval_by_sv th_xyL th_ys (lift g2 th_svL)
                       val th_tx = eval_by_sv th_xyt th_ys (lift g2 th_sv)
                     in
                       eqTrans th_Lx (eqSym th_tx)
                     end)
        in
          allI vx (impI th)
        end
    in
      allI vB (allI vt (impI (andI th_LPi th_beta)))
    end
  (* [WHY] Operator 2026-12-10: SingleValued and FamEq folded into statement *)
  val thm_pi_lambda =
    let val B = EVar vB and t = EVar vt and x = EVar vx
        val L = EInject (CHBinInter (t, CSigma B))
    in EqSubst.fold_into (single_valued t vx vy vz, singleValuedP t)
         (EqSubst.fold_into (Fa vx (Impl (In x (dom B)) (Eq (app (L, x)) (app (t, x)))),
                             fmFamEq (L, t, dom B)) thm_pi_lambda) end
  val thm_pi_lambda = DefGen.verify "lem_pi_lambda" thm_pi_lambda  (* #8221: named where defined, so later uses cite it *)

  (* eta / extensionality:
     |- forall B f g. (((f in Pi(B)) /\ (g in Pi(B))) /\ forall x. (x in Dom(B)) -> (f(x) = g(x))) -> (f = g) *)
  val thm_pi_ext : Thm =
    let
      val B = EVar vB
      val f = EVar vf
      val g = EVar vg
      val x = EVar vx
      val Ext = Fa vx (Impl (In x (dom B)) (Eq (app (f, x)) (app (g, x))))
      val H = And (And (In f (CPi B)) (In g (CPi B))) Ext
      val gl = [H]
      val thH = hyp gl H
      val th_f = andE1 (andE1 thH)
      val th_g = andE2 (andE1 thH)
      val th_ext = andE2 thH
      (* f1 c= f2, given f1 f2 in Pi(B) and pointwise f1(x) = f2(x) (oriented by eqo) *)
      fun incl th_f1 th_f2 orient =
        let
          val (f1, _) = dest_in (concl th_f1)
          val (f2, _) = dest_in (concl th_f2)
          val (_, th_sub1, _, th_sv1) = pi_parts th_f1
          val u = DefGen.fresh_var ()
          val eu = EVar u
          val g1 = In eu f1 :: gl
          val th_uf = hyp g1 (In eu f1)
          val th_uS = subE (lift g1 th_sub1) th_uf
          val th =
            sigma_elim th_uS (fn th_h =>
              let
                val g2 = gl_of th_h
                val th_eq = andE1 th_h                         (* u = (a, b) *)
                val th_a = andE1 (andE2 th_h)
                val th_b = andE2 (andE2 th_h)
                val (_, pab) = dest_eq (concl th_eq)
                val (ta, _) = dest_pair pab
                val th_abf = rw th_eq (In pab f1) (lift g2 th_uf)
                val th_f1a = eval_by_sv th_abf (in_set th_b) (lift g2 th_sv1)   (* f1(a) = b *)
                val th_pt = use (allE (lift g2 th_ext) [ta]) th_a               (* f(a) = g(a) *)
                val th_f1f2 = orient th_pt                                      (* f1(a) = f2(a) *)
                val th_app2 = andE1 (use (allE pi_app_l [B, f2, ta]) (andI (lift g2 th_f2) th_a))
                val th_b_f2a = eqTrans (eqSym th_f1a) th_f1f2                   (* b = f2(a) *)
                val (_, tb) = dest_pair pab
                val th_abf2 = rw (eqSym th_b_f2a) (In pab f2) th_app2
              in
                rw (eqSym th_eq) (In eu f2) th_abf2
              end)
        in
          subI f1 f2 u th
        end
      val th_fg = incl th_f th_g (fn th => th)
      val th_gf = incl th_g th_f eqSym
    in
      allI vB (allI vf (allI vg (impI (eqI th_fg th_gf))))
    end
  (* [WHY] Operator 2026-12-10: pointwise agreement stated with FamEq (def_family_equality) *)
  val thm_pi_ext =
    let val B = EVar vB and f = EVar vf and g = EVar vg and x = EVar vx
    in EqSubst.fold_into (Fa vx (Impl (In x (dom B)) (Eq (app (f, x)) (app (g, x)))),
                          fmFamEq (f, g, dom B)) thm_pi_ext end
  val thm_pi_ext = DefGen.verify "lem_pi_ext" thm_pi_ext  (* #8221: named where defined, so later uses cite it *)

  (* ================= Arrow (set functions A -> X) ================= *)
  fun arrowT (A, X) = EInject (HC (CpSymbol ("Arrow", false, [lo A, lo X])))
  val def_arrow_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_function_space",
      params = [LVariable_id vA, LVariable_id vX],
      extra_bound = [LVariable_id vf, LVariable_id vz, LVariable_id vu, LVariable_id vv],
      lhs = fn [A, X] => arrowT (A, X) | _ => err "def_function_space: arity",
      rhs = fn [A, X] => (fn [LVariable_id f, LVariable_id z, LVariable_id u, LVariable_id v] =>
                kap f (And (Fa z (Impl (In (EVar z) (EVar f))
                                       (Ex u (Ex v (And (Eq (EVar z) (pr (EVar u, EVar v)))
                                                        (And (In (EVar u) A) (In (EVar v) X)))))))
                           (And (totalOnP (EVar f, A)) (singleValuedP (EVar f))))
              | _ => err "def_function_space: bound")
             | _ => err "def_function_space: params"
    }
  val _ = EqSubst.expand_on_unfold def_arrow_cert

  (* gl |- X c= Y,  gl |- f in Arrow(A, X)  ==>  gl |- f in Arrow(A, Y) *)
  fun arrow_mono th_XY th_f =
    let
      val (X, Y) = dest_sub (concl th_XY)
      val (f, AX) = dest_in (concl th_f)
      val A = case AX of EInject (HC (CpSymbol ("Arrow", _, [EInject (HLO (VClass a)), _]))) => a
                       | _ => err "arrow_mono"
      val gl = gl_of th_f
      val th_m = fwd (elem def_arrow_cert [A, X] f) th_f
      val th_PX = andE1 (andE2 th_m)
      val th_rest = andE2 (andE2 th_m)
      val iffY = elem def_arrow_cert [A, Y] f
      val (_, rY) = dest_iff (concl iffY)
      val PY = #1 (dest_and (#2 (dest_and rY)))
      val (zv, implY) = dest_fora PY
      val (_, exY) = dest_impl implY
      val z = EVar zv
      val g1 = In z f :: gl
      val th_ex = use (allE (lift g1 th_PX) [z]) (hyp g1 (In z f))
      val w1 = DefGen.fresh_var ()
      val w2 = DefGen.fresh_var ()
      val th =
        exE_as w1 th_ex (fn h1 =>
          let val g2 = h1 :: g1 in
            exE_as w2 (hyp g2 h1) (fn h2 =>
              let
                val g3 = h2 :: g2
                val th_h = hyp g3 h2
                val th_eq = andE1 th_h
                val th_u = andE1 (andE2 th_h)
                val th_vY = subE (lift g3 th_XY) (andE2 (andE2 th_h))
                val (_, puv) = dest_eq (concl th_eq)
                val (tu, tv) = dest_pair puv
                val (uv, ex2) = dest_ex exY
                val ex2u = substv w1 uv ex2
              in
                exI exY (EVar w1) (exI ex2u (EVar w2) (andI th_eq (andI th_u th_vY)))
              end)
          end)
      val th_PY = allI zv (impI th)
    in
      bwd iffY (andI (andE1 th_m) (andI th_PY th_rest))
    end

  (* ================= W ================= *)
  fun wT B = EInject (HC (CpSymbol ("WType", false, [lo B])))
  fun wclosedP (B, X) = EInject (HP (TpSymbol ("WClosed", false, [lo B, lo X])))
  val def_wclosed_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_pred_definition {
      name = "def_w_closed",
      params = [LVariable_id vB, LVariable_id vX],
      extra_bound = [LVariable_id vr, LVariable_id vs],
      lhs = fn [B, X] => wclosedP (B, X) | _ => err "def_w_closed: arity",
      rhs = fn [B, X] => (fn [LVariable_id r, LVariable_id s] =>
                Fa r (Fa s (Impl (And (In (EVar r) (dom B)) (In (EVar s) (arrowT (app (B, EVar r), X))))
                                 (In (pr (EVar r, EVar s)) X)))
              | _ => err "def_w_closed: bound")
             | _ => err "def_w_closed: params"
    }
  val def_w_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_class_definition {
      name = "def_w_type",
      params = [LVariable_id vB],
      extra_bound = [LVariable_id vw, LVariable_id vX],
      lhs = fn [B] => wT B | _ => err "def_w_type: arity",
      rhs = fn [B] => (fn [LVariable_id w, LVariable_id X] =>
                kap w (Fa X (Impl (wclosedP (B, EVar X)) (In (EVar w) (EVar X))))
              | _ => err "def_w_type: bound")
             | _ => err "def_w_type: params"
    }

  (* gl |- WClosed(B, X)  ==>  gl |- WType(B) c= X *)
  fun w_below th_cl =
    let
      val (B, X) = case concl th_cl of
                       EInject (HP (TpSymbol ("WClosed", _, [EInject (HLO (VClass b)), EInject (HLO (VClass x))]))) => (b, x)
                     | _ => err "w_below"
      val gl = gl_of th_cl
      val u = DefGen.fresh_var ()
      val eu = EVar u
      val WB = wT B
      val g1 = In eu WB :: gl
      val th_all = andE2 (fwd (elem def_w_cert [B] eu) (hyp g1 (In eu WB)))
    in
      subI WB X u (use (allE th_all [X]) (lift g1 th_cl))
    end

  (* |- forall B a f. ((a in Dom(B)) /\ (f in Arrow(B(a), WType(B)))) -> ((a, f) in WType(B)) *)
  val thm_w_intro : Thm =
    let
      val B = EVar vB
      val a = EVar va
      val f = EVar vf
      val WB = wT B
      val H = And (In a (dom B)) (In f (arrowT (app (B, a), WB)))
      val gl = [H]
      val th_a = andE1 (hyp gl H)
      val th_f = andE2 (hyp gl H)
      val paf = pr (a, f)
      val th_set = use (allE pair_set_l [a, f]) (andI (in_set th_a) (in_set th_f))
      val iffW = elem def_w_cert [B] paf
      val (_, rW) = dest_iff (concl iffW)
      val phi = #2 (dest_and rW)
      val (Xv, _) = dest_fora phi
      val eX = EVar Xv
      val hc = wclosedP (B, eX)
      val g2 = hc :: gl
      val th_cl = hyp g2 hc
      val th_fX = arrow_mono (w_below th_cl) (lift g2 th_f)
      val th_clu = fwd (unf def_wclosed_cert [B, eX]) th_cl
      val th_in = use (allE th_clu [a, f]) (andI (lift g2 th_a) th_fX)
    in
      allI vB (allI va (allI vf (impI (bwd iffW (andI th_set (allI Xv (impI th_in)))))))
    end
  val thm_w_intro = DefGen.verify "lem_w_intro" thm_w_intro  (* #8221: named where defined, so later uses cite it *)
  val w_intro_l = EqSubst.freshen thm_w_intro

  (* |- forall B P. WClosed(B, P) -> (WType(B) c= P) *)
  val thm_w_induction : Thm =
    let
      val B = EVar vB
      val P = EVar vP
      val hc = wclosedP (B, P)
    in
      allI vB (allI vP (impI (w_below (hyp [hc] hc))))
    end
  val thm_w_induction = DefGen.verify "lem_w_induction" thm_w_induction  (* #8221: named where defined, so later uses cite it *)

  (* |- forall B w. (w in WType(B)) ->
               exists a f. ((w = (a, f)) /\ ((a in Dom(B)) /\ (f in Arrow(B(a), WType(B))))) *)
  val thm_w_inversion : Thm =
    let
      val B = EVar vB
      val WB = wT B
      fun G t = Ex va (Ex vf (And (Eq t (pr (EVar va, EVar vf)))
                                  (And (In (EVar va) (dom B)) (In (EVar vf) (arrowT (app (B, EVar va), WB))))))
      val w = EVar vw
      val Q = kap vw (And (In w WB) (G w))
      (* Q c= WType(B) *)
      val th_QW =
        let
          val u = DefGen.fresh_var ()
          val g1 = [In (EVar u) Q]
        in
          subI Q WB u (andE1 (andE2 (fwd (kappa_iff Q (EVar u)) (hyp g1 (In (EVar u) Q)))))
        end
      (* WClosed(B, Q) *)
      val th_clQ =
        let
          val unfQ = unf def_wclosed_cert [B, Q]
          val (_, rQ) = dest_iff (concl unfQ)
          val (rv, r1) = dest_fora rQ
          val (sv, r2) = dest_fora r1
          val (hyp2, _) = dest_impl r2
          val r = EVar rv
          val s = EVar sv
          val g1 = [hyp2]
          val th_h = hyp g1 hyp2
          val th_r = andE1 th_h
          val th_sW = arrow_mono (lift g1 th_QW) (andE2 th_h)
          val th_rsW = use (allE w_intro_l [B, r, s]) (andI th_r th_sW)
          val prs = pr (r, s)
          val Grs = G prs
          val (_, gf) = dest_ex Grs
          val gfr = substv rv va gf
          val th_G = exI Grs r (exI gfr s (andI (eqRefl g1 prs) (andI th_r th_sW)))
          val th_inQ = bwd (kappa_iff Q prs) (andI (in_set th_rsW) (andI th_rsW th_G))
        in
          bwd unfQ (allI rv (allI sv (impI th_inQ)))
        end
      val th_WQ = w_below th_clQ
      val hw = In w WB
      val g1 = [hw]
      val th_wQ = subE (lift g1 th_WQ) (hyp g1 hw)
      val th = andE2 (andE2 (fwd (kappa_iff Q w) th_wQ))
    in
      allI vB (allI vw (impI th))
    end
  val thm_w_inversion = DefGen.verify "lem_w_inversion" thm_w_inversion  (* #8221: named where defined, so later uses cite it *)

  (* A word is nil (the empty set) or a Dunaev pair (letter, suffix).
     Quantification over closed classes excludes infinite or malformed keys. *)
  fun mSymbol name args = EInject (HC (CpSymbol (name, false, map lo args)))
  val def_m_paths = KernelDefinitions.new_class_definition {
    name="def_m_paths", params=[], extra_bound=map LVariable_id [vp,vX,vc,vq],
    lhs=fn [] => mSymbol "MPaths" [] | _ => err "MPaths arity",
    rhs=fn [] => (fn [LVariable_id p,LVariable_id X,LVariable_id c,LVariable_id q] =>
      kap p (Fa X (Impl (And (In emp (EVar X))
        (Fa c (Fa q (Impl (And (Set (EVar c)) (In (EVar q) (EVar X)))
                          (In (pr (EVar c,EVar q)) (EVar X)))))) (In (EVar p) (EVar X))))
      | _ => err "MPaths binders") | _ => err "MPaths parameters"}

  fun mTail t c = mSymbol "MTail" [t,c]
  val def_m_tail = KernelDefinitions.new_class_definition {
    name="def_m_tail", params=map LVariable_id [vt,vc], extra_bound=map LVariable_id [vz,vq,va],
    lhs=fn [t,c] => mTail t c | _ => err "MTail arity",
    rhs=fn [t,c] => (fn [LVariable_id z,LVariable_id q,LVariable_id a] =>
      kap z (Ex q (Ex a (And (Eq (EVar z) (pr (EVar q,EVar a)))
        (In (pr (pr (c,EVar q),EVar a)) t))))
      | _ => err "MTail binders") | _ => err "MTail parameters"}

  (* An invariant is a collection of observation graphs closed under every
     enabled child. The nonempty-key condition rules out disabled children. *)
  fun invariant B X = EInject (HP (TpSymbol ("MInvariant",false,[lo B,lo X])))
  val def_m_invariant = KernelDefinitions.new_pred_definition {
    name="def_m_invariant", params=map LVariable_id [vB,vX],
    extra_bound=map LVariable_id [vt,vb,vp,vq,vi],
    lhs=fn [B,X] => invariant B X | _ => err "MInvariant arity",
    rhs=fn [B,X] => (fn [LVariable_id t,LVariable_id b,LVariable_id p,LVariable_id q,LVariable_id i] =>
      let val tree = EVar t
          val root = app(tree,emp)
          val enabled = app(B,root)
          val branches = Fa b (Impl (In (EVar b) enabled)
             (In (mTail tree (pr(root,EVar b))) X))
          val validKey = Or (Eq (EVar p) emp)
            (Ex i (Ex q (And (In (EVar i) enabled)
                     (Eq (EVar p) (pr(pr(root,EVar i),EVar q))))))
          val graph = And (funcP tree) (And (pureGraphP tree)
            (And (In emp (dom tree)) (Fa p (Impl (In (EVar p) (dom tree))
              (And (In (EVar p) (mSymbol "MPaths" [])) validKey)))))
      in Fa t (Impl (In tree X) (And (In root (dom B)) (And branches graph))) end
      | _ => err "MInvariant binders") | _ => err "MInvariant parameters"}

  val def_m_type = KernelDefinitions.new_class_definition {
    name="def_m_type", params=[LVariable_id vB], extra_bound=map LVariable_id [vt,vX],
    lhs=fn [B] => mSymbol "MType" [B] | _ => err "MType arity",
    rhs=fn [B] => (fn [LVariable_id t,LVariable_id X] =>
      kap t (Ex X (And (In (EVar t) (EVar X)) (invariant B (EVar X))))
      | _ => err "MType binders") | _ => err "MType parameters"}

  fun mObservation child =
    let val B = EVar vB and t = EVar vt and b = EVar vb
        val root = app(t,emp)
        val mem = In t (mSymbol "MType" [B])
        val enabled = In b (app(B,root))
        val gl = if child then [enabled,mem] else [mem]
        val witness = andE2 (fwd (elem def_m_type [B] t) (hyp gl mem))
        val w = DefGen.fresh_var ()
        val result = exE_as w witness (fn H =>
          let val inner = H::gl
              val facts = hyp inner H
              val X = EVar w
              val inv = andE2 facts
              val step = use (allE (fwd (unf def_m_invariant [B,X]) inv) [t]) (andE1 facts)
          in if not child then andE1 step else
            let val tail = mTail t (pr(root,b))
                val hasTail = use (allE (andE1 (andE2 step)) [b]) (hyp inner enabled)
                val law = elem def_m_type [B] tail
                val existsInv = #2 (dest_and (#2 (dest_iff (concl law))))
            in bwd law (andI (in_set hasTail) (exI existsInv X (andI hasTail inv))) end
          end)
    in allI vB (allI vt (if child then allI vb (impI (impI result)) else impI result)) end

end
end;

val thm_projections_of_pair = TypeFormerModels.thm_projections_of_pair;  (* named in the structure (lem_projections_of_pair) *)
val thm_sigma_pair = TypeFormerModels.thm_sigma_pair;  (* named in the structure (lem_sigma_pair) *)
val thm_sigma_proj = TypeFormerModels.thm_sigma_proj;  (* named in the structure (lem_sigma_proj) *)
val thm_pure_graph_ext = TypeFormerModels.thm_pure_graph_ext;  (* named in the structure (lem_pure_graph_ext) *)
val thm_pure_part_pure = TypeFormerModels.thm_pure_part_pure;  (* named in the structure (lem_pure_part_pure) *)
val thm_pure_part_pairs = TypeFormerModels.thm_pure_part_pairs;  (* named in the structure (lem_pure_part_pairs) *)
val thm_pure_part_fixed = TypeFormerModels.thm_pure_part_fixed;  (* named in the structure (lem_pure_part_fixed) *)
val lem_class_function_agreement = TypeFormerModels.lem_class_function_agreement;
val thm_class_function_agreement = TypeFormerModels.thm_class_function_agreement;
val lem_approx_coherence_on_overlap = TypeFormerModels.lem_approx_coherence_on_overlap;
val thm_approx_coherence_on_overlap = TypeFormerModels.thm_approx_coherence_on_overlap;
val thm_approximation_unique = TypeFormerModels.thm_approximation_unique;
val thm_recursion_values_unique = TypeFormerModels.thm_recursion_values_unique;  (* named in the structure (lem_recursion_values_unique) *)
val lem_recursion_graph_unique = TypeFormerModels.lem_recursion_graph_unique;
val thm_recursion_graph_unique = TypeFormerModels.thm_recursion_graph_unique;
val thm_family_ext = TypeFormerModels.thm_family_ext;  (* named in the structure (lem_family_ext) *)
val thm_pure_graph_rejects_nonpair = TypeFormerModels.thm_pure_graph_rejects_nonpair;  (* named in the structure (lem_pure_graph_rejects_nonpair) *)
val thm_eval_unique_pair = TypeFormerModels.thm_eval_unique_pair;  (* named in the structure (lem_eval_unique_pair) *)
val thm_pi_app = TypeFormerModels.thm_pi_app;  (* named in the structure (lem_pi_app) *)
val thm_pi_lambda = TypeFormerModels.thm_pi_lambda;  (* named in the structure (lem_pi_lambda) *)
val thm_pi_ext = TypeFormerModels.thm_pi_ext;  (* named in the structure (lem_pi_ext) *)
val thm_w_intro = TypeFormerModels.thm_w_intro;  (* named in the structure (lem_w_intro) *)
val thm_w_induction = TypeFormerModels.thm_w_induction;  (* named in the structure (lem_w_induction) *)
val thm_w_inversion = TypeFormerModels.thm_w_inversion;  (* named in the structure (lem_w_inversion) *)
val _ = print "TypeFormerModels: all blocks checked.\n";

(* Entry formulas (types/entries.ML).  Definitions: the certificate's own formula.  Theorems: the
   statement read off the kernel theorem, so the index shows exactly what was proved. *)
fun first_projection_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_pr1_cert;
fun second_projection_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_pr2_cert;
val projections_of_pair_thm_entry_fm = thm_to_entry_fm thm_projections_of_pair;
fun dependent_sum_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_sigma_cert;
val dependent_sum_pairs_thm_entry_fm = thm_to_entry_fm thm_sigma_pair;
val dependent_sum_projections_thm_entry_fm = thm_to_entry_fm thm_sigma_proj;
val evaluation_at_unique_pair_thm_entry_fm = thm_to_entry_fm thm_eval_unique_pair;
fun total_on_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_total_on_cert;
fun single_valued_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_single_valued_cert;
fun dependent_product_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_pi_cert;
val dependent_product_application_thm_entry_fm = thm_to_entry_fm thm_pi_app;
val dependent_product_lambda_thm_entry_fm = thm_to_entry_fm thm_pi_lambda;
val dependent_product_extensionality_thm_entry_fm = thm_to_entry_fm thm_pi_ext;
fun function_space_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_arrow_cert;
fun w_closed_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_wclosed_cert;
fun w_type_def_entry_fm () = KernelDefinitions.def_formula TypeFormerModels.def_w_cert;
val w_type_introduction_thm_entry_fm = thm_to_entry_fm thm_w_intro;
val w_type_induction_thm_entry_fm = thm_to_entry_fm thm_w_induction;
val w_type_inversion_thm_entry_fm = thm_to_entry_fm thm_w_inversion;

val thm_m_root = DefGen.verify "lem_m_root" (TypeFormerModels.mObservation false);
val thm_m_branch = DefGen.verify "lem_m_branch" (TypeFormerModels.mObservation true);
