(**
  program/types/omega_cardinal.ML

  3.65 ThmOmegaCardinal: Card(omega), proved in MKTD1 (ticket TKT-8103).

  [WHY] Card(omega) <-> exists K. |K| = omega (3.64 DefIsCardinal), so it suffices to prove
  |omega| = omega, where |K| = On n Inter{a | a in On /\ K <= a} (3.41 DefCardinality).
  The proof uses only kernel rules and earlier library lemmas:

    L1  thm_omega_finite_sub      forall n in omega, forall y in On, y c= n --> (y = n \/ y in n)
    L2  thm_on_omega_compare      forall a in On, forall n in omega, n in a \/ a c= n
                                  (EpsIndAx on K = {a | a in On --> ...}, using L1)
    L3  thm_omega_pigeonhole      forall n in omega, ~(omega <= n)
    L4  thm_omega_lesseq_self     omega <= omega (the identity {p | exists k in omega. p = (k, k)})
    L5  thm_omega_card_eq         |omega| = omega
    3.65 thm_3_65_omega_cardinal  Card(omega)

  L3 avoids building new functions.  It proves by induction on n:
    P(n) = forall f X. ~(f injective /\ X c= Dom(f) /\ f[X] c= n /\ Inf(X)),
    Inf(X) = (exists x. x in X) /\ X c= On /\ forall x in X. exists y in X. x in y.
  In the step, X' = {x | x in X /\ ~(f(x) = n)} keeps Inf, because at most one element of X has
  the value n (f is injective) and members of On are transitive.  omega satisfies Inf
  (x in x u {x}), so omega <= n would contradict P(n).

  Contexts are hypothesis lists with the newest hypothesis first (ImplR discharges the head).
  Bound-variable names matter: the kernel compares formulas syntactically, not up to renaming.
**)

structure OmegaCardinal =
struct
local
  open GlobVar
  open ThmWithPrf

  exception OmegaCardError of string
  fun err s = raise OmegaCardError s

  (* ---------------- toolkit ---------------- *)
  fun lo c = EInject (HLO (VClass c))
  fun cx gl = Ctx_EQuote (XCtx gl)
  fun gl_of th =
    case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, EInject (Ctx_t2Expre_tmp (XCtx l)), _))) => l
      | _ => err "gl_of"
  val concl = DefGen.concl

  fun is_suffix (l, g) =
    let val n = length g - length l in n >= 0 andalso List.drop (g, n) = l end
  (* th : l |- p with l a suffix of gl  ==>  gl |- p *)
  fun lift gl th =
    let val l = gl_of th in
      if l = gl then th
      else if is_suffix (l, gl) then Weak (cx (List.take (gl, length gl - length l))) th
      else err "lift: context is not a suffix"
    end
  (* gl |- h  for a member h of gl *)
  fun hyp gl h =
    let
      fun split (_, []) = err "hyp: formula not in context"
        | split (pre, x :: post) = if x = h then (rev pre, post) else split (x :: pre, post)
      val (pre, post) = split ([], gl)
      val t0 = Ident Fau h
      val t1 = if null post then t0 else InCtx (cx post) t0
    in
      if null pre then t1 else Weak (cx pre) t1
    end

  fun dest_or f = case f of EInject (HP (TpOr (a, b))) => (a, b) | _ => err "dest_or"
  fun dest_neg f = case f of EInject (HP (TpNeg a)) => a | _ => err "dest_neg"
  fun dest_eq f = case f of EInject (HP (TpEq (a, b))) => (a, b) | _ => err "dest_eq"
  fun dest_in f = case f of EInject (HP (TpIn (a, b))) => (a, b) | _ => err "dest_in"
  fun dest_sub f = case f of EInject (HP (TpSub (a, b))) => (a, b) | _ => err "dest_sub"
  fun dest_impl f = case f of EInject (HP (TpImpl (a, b))) => (a, b) | _ => err "dest_impl"
  fun dest_fora f =
    case f of
        EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), b))))) => (v, b)
      | _ => err "dest_fora"
  fun dest_ex f =
    case f of
        EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), b))))) => (v, b)
      | _ => err "dest_ex"

  fun mp thAB thA = MP thA thAB
  fun allE th ts = List.foldl (fn (t, th) => inst (lo t) th) th ts
  fun allI v th = DefGen.close_forall_direct v th
  fun impI th = ImplR th
  (* closed or outer-context iff / implication applied in the context of the argument *)
  fun fwd thIff thA = mp (lift (gl_of thA) (iff_elim_right_I thIff)) thA
  fun bwd thIff thB = mp (lift (gl_of thB) (iff_elim_left_I thIff)) thB
  fun use thImp thA = mp (lift (gl_of thA) thImp) thA
  fun andI a b = AndR a b
  val andE1 = and_elim1_I
  val andE2 = and_elim2_I
  fun orI1 b th = Or1R (Fm_EQuote b) th
  fun orI2 a th = Or2R (Fm_EQuote a) th
  (* gl |- A \/ B,  A :: gl |- C,  B :: gl |- C  ==>  gl |- C *)
  fun orE thOr thA thB =
    let
      val gl = gl_of thOr
      val (a, b) = dest_or (concl thOr)
      val c = concl thA
    in
      mp (mp (mp (A8 (cx gl) a b c) (impI thA)) (impI thB)) thOr
    end
  (* gl |- exists v. phi,  phi :: gl |- C  (v not free in gl, C)  ==>  gl |- C *)
  fun exE thEx thC =
    let val (v, phi) = dest_ex (concl thEx)
    in mp (impI (ExisL (Fm_EQuote phi) v v TClass thC)) thEx end
  (* fm = exists v. phi,  gl |- phi[t/v]  ==>  gl |- fm *)
  fun exI fm t th = let val (v, phi) = dest_ex fm in ExisR (Fm_EQuote phi) (lo t) v th end
  (* gl |- exists v. phi,  k (phi[w/v]) : phi[w/v] :: gl |- C  (w fresh)  ==>  gl |- C.
     [WHY] choosing the eigenvariable w avoids capture when the witness must later instantiate
     a formula whose inner binder is spelled like v. *)
  fun exE_as w thEx k =
    let
      val (v, phi) = dest_ex (concl thEx)
      val h =
        case Truth_Expression_subst (mk_tyvar_large_obj TClass w) Nat.zero v phi of
            SOME h => h
          | NONE => err "exE_as: substitution failed"
    in
      mp (impI (ExisL (Fm_EQuote phi) w v TClass (k h))) thEx
    end
  fun botE th c = mp (A11 (cx (gl_of th)) c) th
  (* gl |- ~A,  gl |- A  ==>  gl |- Bot *)
  fun negE thN thA = mp (mp (A9 (cx (gl_of thN)) (dest_neg (concl thN))) thN) thA
  fun negI th = NegR th
  (* A :: gl |- C,  ~A :: gl |- C  ==>  gl |- C *)
  fun cases gl a thA thNA = orE (A12 (cx gl) a) thA thNA

  val eq_sym_l = EqSubst.freshen thm_eq_sym
  val eq_trans_l = EqSubst.freshen thm_eq_trans
  fun eqSym th = let val (a, b) = dest_eq (concl th) in use (allE eq_sym_l [a, b]) th end
  fun eqTrans th1 th2 =
    let val (a, b) = dest_eq (concl th1) val (_, c) = dest_eq (concl th2)
    in use (allE eq_trans_l [a, b, c]) (andI th1 th2) end
  fun eqRefl gl t = lift gl (allE thm_eq_refl [t])
  (* gl |- a = b,  gl |- p  ==>  gl |- q   (q is p with some occurrences of a replaced by b) *)
  fun rw thEq q th = fwd (EqSubst.eq_subst_fm [thEq] (concl th) q) th

  fun unf cert args = DefGen.unfold cert args
  fun elem cert args z = DefGen.elem_iff cert args z
  fun sub_iff X Y v = allE (Thm.SubDef (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ()) (LVariable_id v)) [X, Y]
  (* (v in X) :: gl |- v in Y  ==>  gl |- X c= Y *)
  fun subI X Y v th = bwd (sub_iff X Y v) (allI v (impI th))
  fun subE thSub thIn =
    let
      val (X, Y) = dest_sub (concl thSub)
      val (t, _) = dest_in (concl thIn)
    in
      mp (allE (fwd (sub_iff X Y (DefGen.fresh_var ())) thSub) [t]) thIn
    end
  fun eq_iff A B = allE (Thm.EqDef (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A, B]
  fun eqI thAB thBA = let val (A, B) = dest_sub (concl thAB) in bwd (eq_iff A B) (andI thAB thBA) end
  fun eq_sub1 thEq = let val (A, B) = dest_eq (concl thEq) in andE1 (fwd (eq_iff A B) thEq) end
  fun eq_sub2 thEq = let val (A, B) = dest_eq (concl thEq) in andE2 (fwd (eq_iff A B) thEq) end
  val in_imp_set_l = EqSubst.freshen thm_in_imp_set
  fun in_set thIn = let val (t, X) = dest_in (concl thIn) in use (allE in_imp_set_l [t, X]) thIn end

  (* ---------------- terms ---------------- *)
  val om = eOmega
  val on = EInject (HC CpOn)
  val emp = EInject (HC CpEmptySet)
  fun sng t = EInject (HC (CpSingleton t))
  fun succ t = EInject (HC (CpBinUnion (t, sng t)))
  fun ordP t = EInject (HP (TpOrd t))
  fun Fa v f = Fora (TyVariable_id (v, TClass)) f
  fun Ex v f = Exis (TyVariable_id (v, TClass)) f

  (* ---------------- omega and On basics ---------------- *)
  val th_ind_omega_unf = fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive
  val th_emp_in_omega = andE1 th_ind_omega_unf
  fun succ_in_omega thIn =
    let val (n, _) = dest_in (concl thIn)
    in mp (allE (lift (gl_of thIn) (andE2 th_ind_omega_unf)) [n]) thIn end

  fun on_ord thIn = let val (t, _) = dest_in (concl thIn) in use (allE thm_in_on_to_ordinal [t]) thIn end
  fun ord_tr thOrd = andE1 (fwd (unf def_ordinal_class_cert [concl_arg thOrd]) thOrd)
  and concl_arg th = case concl th of EInject (HP (TpOrd t)) => t | _ => err "concl_arg"
  (* gl |- y in On  ==>  gl |- forall B. (B in y --> B c= y) *)
  fun on_tr_unf thIn =
    let val (t, _) = dest_in (concl thIn)
    in fwd (unf def_transitive_class_cert [t]) (ord_tr (on_ord thIn)) end
  (* gl |- x in On,  gl |- y in x  ==>  gl |- y in On *)
  fun on_elem thXon thYx =
    let
      val (y, _) = dest_in (concl thYx)
      val (x, _) = dest_in (concl thXon)
      val th_ord_y = use (allE (EqSubst.freshen thm_elem_of_ordinal_is_ordinal) [x, y]) (andI (on_ord thXon) thYx)
    in
      use (allE thm_set_ord_to_in_on [y]) (andI (in_set thYx) th_ord_y)
    end

  (* successor membership *)
  fun succ_cases thIn =
    let
      val (z, s) = dest_in (concl thIn)
      val n = case s of EInject (HC (CpBinUnion (n, _))) => n | _ => err "succ_cases"
      val e1 = fwd (elem def_binunion_cert [n, sng n] z) thIn
      val gl = gl_of thIn
      val h1 = In z n
      val h2 = In z (sng n)
    in
      orE (andE2 e1)
        (orI1 (Eq z n) (hyp (h1 :: gl) h1))
        (orI2 h1 (andE2 (fwd (elem def_singleton_cert [n] z) (hyp (h2 :: gl) h2))))
    end
  fun succ_in1 thIn =
    let val (z, n) = dest_in (concl thIn)
    in bwd (elem def_binunion_cert [n, sng n] z) (andI (in_set thIn) (orI1 (In z (sng n)) thIn)) end
  fun succ_in2 thEq thSet =
    let val (z, n) = dest_eq (concl thEq)
    in
      bwd (elem def_binunion_cert [n, sng n] z)
        (andI thSet (orI2 (In z n) (bwd (elem def_singleton_cert [n] z) (andI thSet thEq))))
    end

  (* induction on omega.
     phi : Class.Expression -> Truth.Expression;  base : |- phi(0);
     step : [phi(m), m in omega] |- phi(m u {m})  with m = EVar sv;
     result : |- forall v. (v in omega --> phi(v))                                   *)
  val th_omega_def = Thm.KernelDef def_omega_cert [LVariable_id vx, LVariable_id vQ]
  fun omega_ind v phi th_base sv th_step =
    let
      val a = EVar va
      val b = LBound_id (LVariable_id va, And (In a om) (phi a))
      val Q = CKappa (Fm_LBound_id b)
      val q_iff = allI va (ComprAx b)
      fun q_at t = allE q_iff [t]
      val th_e = bwd (q_at emp) (andI (in_set th_emp_in_omega) (andI th_emp_in_omega th_base))
      val h = In a Q
      val gl1 = [h]
      val th_body = andE2 (fwd (q_at a) (hyp gl1 h))
      val th_a_om = andE1 th_body
      val th_step_imp = lift gl1 (allE (allI sv (impI (impI th_step))) [a])
      val th_phi_s = mp (mp th_step_imp th_a_om) (andE2 th_body)
      val th_s_om = succ_in_omega th_a_om
      val th_s_q = bwd (q_at (succ a)) (andI (in_set th_s_om) (andI th_s_om th_phi_s))
      val th_ind_Q = bwd (unf def_inductive_class_cert [Q]) (andI th_e (allI va (impI th_s_q)))
      val m = EVar v
      val gl2 = [In m om]
      val th_all_Q = fwd (allE th_omega_def [m]) (hyp gl2 (In m om))
      val th_m_Q = mp (allE th_all_Q [Q]) (lift gl2 th_ind_Q)
    in
      allI v (impI (andE2 (andE2 (fwd (q_at m) th_m_Q))))
    end

  (* ---------------- L1: finite comparability ---------------- *)
  (* phi1(n) = forall y. (y in On --> (y c= n --> (y = n \/ y in n))) *)
  val y = EVar vy
  val z = EVar vz
  fun phi1 n = Fa vy (Impl (In y on) (Impl (Sub y n) (Or (Eq y n) (In y n))))

  val l1_base =
    let
      val gl = [Sub y emp, In y on]
      val th = use (allE (EqSubst.freshen thm_subclass_emptyset_to_eq_emptyset) [y]) (hyp gl (Sub y emp))
    in
      allI vy (impI (impI (orI1 (In y emp) th)))
    end

  val l1_step =
    let
      val n = EVar va
      val s = succ n
      val gl = [Sub y s, In y on, phi1 n, In n om]
      val th_tr_y = on_tr_unf (hyp gl (In y on))
      (* case n in y: then y = s *)
      val glA = In n y :: gl
      val th_n_sub_y = mp (allE (lift glA th_tr_y) [n]) (hyp glA (In n y))
      val glZ = In z s :: glA
      val th_z_or = succ_cases (hyp glZ (In z s))
      val th_zy =
        orE th_z_or
          (subE (lift (In z n :: glZ) th_n_sub_y) (hyp (In z n :: glZ) (In z n)))
          (let val g = Eq z n :: glZ
           in rw (eqSym (hyp g (Eq z n))) (In z y) (hyp g (In n y)) end)
      val th_s_sub_y = subI s y vz th_zy
      val th_A = orI1 (In y s) (eqI (hyp glA (Sub y s)) th_s_sub_y)
      (* case ~(n in y): then y c= n, and the hypothesis phi1(n) applies *)
      val glB = Neg (In n y) :: gl
      val glZB = In z y :: glB
      val th_z_s = subE (hyp glZB (Sub y s)) (hyp glZB (In z y))
      val th_z_n =
        orE (succ_cases th_z_s)
          (hyp (In z n :: glZB) (In z n))
          (let val g = Eq z n :: glZB
           in botE (negE (hyp g (Neg (In n y))) (rw (hyp g (Eq z n)) (In n y) (hyp g (In z y)))) (In z n) end)
      val th_y_sub_n = subI y n vz th_z_n
      val th_ih = mp (mp (allE (hyp glB (phi1 n)) [y]) (hyp glB (In y on))) th_y_sub_n
      val th_y_set = in_set (hyp glB (In y on))
      val th_y_in_s =
        orE th_ih
          (let val g = Eq y n :: glB in succ_in2 (hyp g (Eq y n)) (lift g th_y_set) end)
          (let val g = In y n :: glB in succ_in1 (hyp g (In y n)) end)
      val th_B = orI2 (Eq y s) th_y_in_s
    in
      allI vy (impI (impI (cases gl (In n y) th_A th_B)))
    end
  val th_l1 = omega_ind vn phi1 l1_base va l1_step

  (* ---------------- L2: every ordinal contains n or is below n ---------------- *)
  val a = EVar va
  val n = EVar vn
  val x = EVar vx
  fun cmp t = Fa vn (Impl (In n om) (Or (In n t) (Sub t n)))
  val bK = LBound_id (LVariable_id va, Impl (In a on) (cmp a))
  val eK = CKappa (Fm_LBound_id bK)
  val k_iff = allI va (ComprAx bK)
  fun k_at t = allE k_iff [t]

  val th_l2 =
    let
      val glP = [In x (Power eK)]
      val th_pk = fwd (allE (EqSubst.freshen thm_in_power_iff) [eK, x]) (hyp glP (In x (Power eK)))
      val glR = [In n om, In x on, In x (Power eK)]
      val glB = Neg (In n x) :: glR
      val glY = In y x :: glB
      val th_ky = fwd (k_at y) (subE (lift glY (andE2 th_pk)) (hyp glY (In y x)))
      val th_y_on = on_elem (hyp glY (In x on)) (hyp glY (In y x))
      val th_iy = mp (allE (mp (andE2 th_ky) th_y_on) [n]) (hyp glY (In n om))
      val th_yn =
        orE th_iy
          (let
             val g = In n y :: glY
             val th_y_sub_x = mp (allE (on_tr_unf (hyp g (In x on))) [y]) (hyp g (In y x))
           in
             botE (negE (hyp g (Neg (In n x))) (subE th_y_sub_x (hyp g (In n y)))) (In y n)
           end)
          (let
             val g = Sub y n :: glY
             val th_l1_n = mp (allE (lift g th_l1) [n]) (hyp g (In n om))
             val th_or = mp (mp (allE th_l1_n [y]) (lift g th_y_on)) (hyp g (Sub y n))
           in
             orE th_or
               (let val g2 = Eq y n :: g
                in botE (negE (hyp g2 (Neg (In n x))) (rw (hyp g2 (Eq y n)) (In n x) (hyp g2 (In y x)))) (In y n) end)
               (hyp (In y n :: g) (In y n))
           end)
      val th_x_sub_n = subI x n vy th_yn
      val th_R =
        cases glR (In n x)
          (orI1 (Sub x n) (hyp (In n x :: glR) (In n x)))
          (orI2 (In n x) th_x_sub_n)
      val th_x_in_K = bwd (k_at x) (andI (andE1 th_pk) (impI (allI vn (impI th_R))))
      val th_pk_sub_k = subI (Power eK) eK vx th_x_in_K
      val th_v_sub_k = mp (Thm.EpsIndAx eK) th_pk_sub_k
      val gl = [In a on]
      val th_a_set = in_set (hyp gl (In a on))
      val th_a_v = bwd (elem def_universal_class_cert [] a) (andI th_a_set (A13 (cx gl)))
      val th_a_k = fwd (k_at a) (subE (lift gl th_v_sub_k) th_a_v)
    in
      allI va (impI (mp (andE2 th_a_k) (hyp gl (In a on))))
    end
  (* ---------------- L3: pigeonhole ---------------- *)
  val f = EVar vf
  val X = EVar vX
  val u = EVar vu
  val w = EVar vw
  val p = EVar vp
  val q = EVar vq
  fun injP t = EInject (HP (TpInjective t))
  fun dom t = EInject (HC (CpDom t))
  fun img t A = EInject (HC (CpImage (t, A)))
  fun vof t c = EInject (HC (CpValOf (t, c)))
  fun infP S =
    And (Ex vu (In u S))
        (And (Sub S on) (Fa vu (Impl (In u S) (Ex vw (And (In w S) (In u w))))))
  fun hP g S m = And (And (And (injP g) (Sub S (dom g))) (Sub (img g S) m)) (infP S)
  fun phi3 m = Fa vf (Fa vX (Neg (hP f X m)))

  (* |- forall F P R. (F injective) --> ((((P in Dom F) /\ (R in Dom F)) /\ (F(P) = F(R))) --> (P = R)),
     with fresh bound names, so any terms can be substituted *)
  val th_inj_l =
    let
      val vF' = DefGen.fresh_var () val vP' = DefGen.fresh_var () val vR' = DefGen.fresh_var ()
      val F' = EVar vF' val P' = EVar vP' val R' = EVar vR'
      val gl = [injP F']
      val th_all = andE2 (fwd (unf def_injective_cert [F']) (hyp gl (injP F')))
    in
      allI vF' (allI vP' (allI vR' (impI (allE th_all [P', R']))))
    end
  (* gl |- f injective, gl |- s in Dom f, gl |- t in Dom f, gl |- f(s) = f(t)  ==>  gl |- s = t *)
  fun inj_apply thInj thS thT thEq =
    let
      val g = case concl thInj of EInject (HP (TpInjective g)) => g | _ => err "inj_apply"
      val (s, _) = dest_in (concl thS)
      val (t, _) = dest_in (concl thT)
    in
      mp (use (allE th_inj_l [g, s, t]) thInj) (andI (andI thS thT) thEq)
    end
  (* gl |- f injective  ==>  gl |- forall x. (x in Dom f --> f(x) set) *)
  fun inj_sv thInj =
    let
      val g = case concl thInj of EInject (HP (TpInjective g)) => g | _ => err "inj_sv"
      val th_cf = andE1 (fwd (unf def_injective_cert [g]) thInj)
      val th_sv = andE2 (fwd (unf def_class_function_cert [g]) th_cf)
    in
      fwd (unf def_set_valued_cert [g]) th_sv
    end
  fun inj_val_set thInj thDom =
    let val (s, _) = dest_in (concl thDom) in mp (allE (inj_sv thInj) [s]) thDom end
  (* gl |- s in A,  gl |- g(s) set  ==>  gl |- g(s) in g[A] *)
  fun img_intro g thSA thSet =
    let
      val (s, A) = dest_in (concl thSA)
      val e = elem def_relational_image_cert [g, A] (vof g s)
      val exf = case concl e of
                    EInject (HP (TpIff (_, EInject (HP (TpAnd (_, r)))))) => r
                  | _ => err "img_intro"
    in
      bwd e (andI thSet (exI exf s (andI thSA (eqRefl (gl_of thSA) (vof g s)))))
    end
  fun img_elim g thB =
    let
      val (b, gA) = dest_in (concl thB)
      val A = case gA of EInject (HC (CpImage (_, A))) => A | _ => err "img_elim"
    in andE2 (fwd (elem def_relational_image_cert [g, A] b) thB) end
  val not_in_self_l = EqSubst.freshen thm_not_in_self
  val not_in_emp_l = EqSubst.freshen thm_not_in_emptyset

  val l3_base =
    let
      val gl = [hP f X emp]
      val hH = hyp gl (hP f X emp)
      val th_inj = andE1 (andE1 (andE1 hH))
      val th_dom = andE2 (andE1 (andE1 hH))
      val th_img = andE2 (andE1 hH)
      val th_ne = andE1 (andE2 hH)
      val th_bot =
        exE_as vp th_ne (fn h =>
          let
            val g = h :: gl
            val th_pX = hyp g h
            val th_pd = subE (lift g th_dom) th_pX
            val th_set = inj_val_set (lift g th_inj) th_pd
            val th_in_img = img_intro f th_pX th_set
          in
            negE (lift g (allE not_in_emp_l [vof f p])) (subE (lift g th_img) th_in_img)
          end)
    in
      allI vf (allI vX (negI th_bot))
    end

  val l3_step =
    let
      val m = EVar vm
      val s = succ m
      val glS = [phi3 m, In m om]
      val gl = hP f X s :: glS
      val hH = hyp gl (hP f X s)
      val th_inj = andE1 (andE1 (andE1 hH))
      val th_dom = andE2 (andE1 (andE1 hH))
      val th_img = andE2 (andE1 hH)
      val th_inf = andE2 hH
      val th_ne = andE1 th_inf
      val th_X_on = andE1 (andE2 th_inf)
      val th_nomax = andE2 (andE2 th_inf)
      (* X' = {x | x in X /\ ~(f(x) = m)} *)
      val bX' = LBound_id (LVariable_id vx, And (In x X) (Neg (Eq (vof f x) m)))
      val X' = CKappa (Fm_LBound_id bX')
      val x'_iff = allI vx (ComprAx bX')
      fun x'_at t = allE x'_iff [t]
      fun x'_intro thTX thNeq = let val (t, _) = dest_in (concl thTX) in bwd (x'_at t) (andI (in_set thTX) (andI thTX thNeq)) end
      fun x'_in thT = let val (t, _) = dest_in (concl thT) in andE1 (andE2 (fwd (x'_at t) thT)) end
      fun x'_neq thT = let val (t, _) = dest_in (concl thT) in andE2 (andE2 (fwd (x'_at t) thT)) end
      fun dom_of g thTX = subE (lift g th_dom) thTX
      (* (b) X' c= Dom f *)
      val th_b = subI X' (dom f) vp (let val g = In p X' :: gl in dom_of g (x'_in (hyp g (In p X'))) end)
      (* (c) f[X'] c= m *)
      val th_c =
        subI (img f X') m vq
          (let
             val g = In q (img f X') :: gl
           in
             exE_as vr (img_elim f (hyp g (In q (img f X')))) (fn h =>
               let
                 val g2 = h :: g
                 val th_h = hyp g2 h
                 val th_rX' = andE1 th_h
                 val th_fr_q = andE2 th_h
                 val th_rX = x'_in th_rX'
                 val th_fr_img = img_intro f th_rX (inj_val_set (lift g2 th_inj) (dom_of g2 th_rX))
                 val th_q_img = rw th_fr_q (In q (img f X)) th_fr_img
                 val th_q_s = subE (lift g2 th_img) th_q_img
               in
                 orE (succ_cases th_q_s)
                   (hyp (In q m :: g2) (In q m))
                   (let
                      val g3 = Eq q m :: g2
                      val th_fr_m = eqTrans (lift g3 th_fr_q) (hyp g3 (Eq q m))
                    in
                      botE (negE (lift g3 (x'_neq th_rX')) th_fr_m) (In q m)
                    end)
               end)
           end)
      (* (d) Inf(X') *)
      val th_d_on = subI X' on vp (let val g = In p X' :: gl in subE (lift g th_X_on) (x'_in (hyp g (In p X'))) end)
      val r = EVar vr
      val t = EVar vt
      (* two elements r in t of X with f(r) = m = f(t) are impossible *)
      fun clash g thR thT thRT thFr thFt c =
        let
          val th_eq = inj_apply (lift g th_inj) (dom_of g thR) (dom_of g thT) (eqTrans thFr (eqSym thFt))
          val (rr, _) = dest_in (concl thR)
          val (tt, _) = dest_in (concl thT)
          val th_tt = rw th_eq (In tt tt) thRT
        in
          botE (negE (allE (lift g not_in_self_l) [tt]) th_tt) c
        end
      val c_ne = Ex vu (In u X')
      val th_d_ne =
        exE_as vr th_ne (fn h =>
          let
            val g = h :: gl
            val th_rX = hyp g h
          in
            exE_as vt (mp (allE (lift g th_nomax) [r]) th_rX) (fn h2 =>
              let
                val g2 = h2 :: g
                val th_tX = andE1 (hyp g2 h2)
                val th_rt = andE2 (hyp g2 h2)
                val e_r = Eq (vof f r) m
                val e_t = Eq (vof f t) m
              in
                cases g2 e_r
                  (let val g3 = e_r :: g2 in
                     cases g3 e_t
                       (let val g4 = e_t :: g3 in
                          clash g4 (lift g4 th_rX) (lift g4 th_tX) (lift g4 th_rt) (hyp g4 e_r) (hyp g4 e_t) c_ne end)
                       (let val g4 = Neg e_t :: g3 in
                          exI c_ne t (x'_intro (lift g4 th_tX) (hyp g4 (Neg e_t))) end)
                   end)
                  (let val g3 = Neg e_r :: g2 in
                     exI c_ne r (x'_intro (lift g3 th_rX) (hyp g3 (Neg e_r))) end)
              end)
          end)
      val c_nm = Ex vw (And (In w X') (In u w))
      val th_d_nm =
        let
          val g = In u X' :: gl
          val th_uX = x'_in (hyp g (In u X'))
        in
          allI vu (impI
            (exE_as vr (mp (allE (lift g th_nomax) [u]) th_uX) (fn h =>
              let
                val g2 = h :: g
                val th_rX = andE1 (hyp g2 h)
                val th_ur = andE2 (hyp g2 h)
                val e_r = Eq (vof f r) m
              in
                cases g2 e_r
                  (let val g3 = e_r :: g2 in
                     exE_as vt (mp (allE (lift g3 th_nomax) [r]) (lift g3 th_rX)) (fn h2 =>
                       let
                         val g4 = h2 :: g3
                         val th_tX = andE1 (hyp g4 h2)
                         val th_rt = andE2 (hyp g4 h2)
                         val e_t = Eq (vof f t) m
                       in
                         cases g4 e_t
                           (let val g5 = e_t :: g4 in
                              clash g5 (lift g5 th_rX) (lift g5 th_tX) (lift g5 th_rt) (hyp g5 e_r) (hyp g5 e_t) c_nm end)
                           (let
                              val g5 = Neg e_t :: g4
                              val th_t_on = subE (lift g5 th_X_on) (lift g5 th_tX)
                              val th_r_sub_t = mp (allE (on_tr_unf th_t_on) [r]) (lift g5 th_rt)
                              val th_ut = subE th_r_sub_t (lift g5 th_ur)
                            in
                              exI c_nm t (andI (x'_intro (lift g5 th_tX) (hyp g5 (Neg e_t))) th_ut)
                            end)
                       end)
                   end)
                  (let val g3 = Neg e_r :: g2 in
                     exI c_nm r (andI (x'_intro (lift g3 th_rX) (hyp g3 (Neg e_r))) (lift g3 th_ur)) end)
              end)))
        end
      val th_H' = andI (andI (andI th_inj th_b) th_c) (andI th_d_ne (andI th_d_on th_d_nm))
      val th_bot = negE (allE (hyp gl (phi3 m)) [f, X']) th_H'
    in
      allI vf (allI vX (negI th_bot))
    end
  val th_l3_ind = omega_ind vn phi3 l3_base vm l3_step

  fun le A B = EInject (HP (TpLessEq (A, B)))
  val th_l3 =
    let
      val gl = [le om n, In n om]
      val th_le = fwd (unf def_card_lesseq_cert [om, n]) (hyp gl (le om n))
      val th_bot =
        exE_as vf th_le (fn h =>
          let
            val g = h :: gl
            val hh = hyp g h
            val th_inj = andE2 hh
            val th_dom = andE2 (andE1 (andE1 hh))
            val th_img = andE2 (andE1 hh)
            val th_ne = exI (Ex vu (In u om)) emp (lift g th_emp_in_omega)
            val th_on = subI om on vp (let val g2 = In p om :: g in on_elem (lift g2 thm_3_63_omega_in_on) (hyp g2 (In p om)) end)
            val th_nm =
              allI vu (impI
                (let
                   val g2 = In u om :: g
                   val th_u = hyp g2 (In u om)
                 in
                   exI (Ex vw (And (In w om) (In u w))) (succ u)
                     (andI (succ_in_omega th_u) (succ_in2 (eqRefl g2 u) (in_set th_u)))
                 end))
            val th_H = andI (andI (andI th_inj th_dom) th_img) (andI th_ne (andI th_on th_nm))
            val th_P = mp (allE (lift g th_l3_ind) [n]) (hyp g (In n om))
          in
            negE (allE th_P [f, om]) th_H
          end)
    in
      allI vn (impI (negI th_bot))
    end
  (* ---------------- L4a: (k, k) is a set when k is a set ---------------- *)
  (* [WHY] (k, k) = mark(k, 1) u mark(k, 2) (3.76), and every member of mark(k, n) is
     {0, n} or {{{{a}}}, n} with a in k; all of them lie in P(P(P(P(k)))) =: S4, so
     (k, k) c= S4 and heredity applies. *)
  val k = EVar vk
  fun up (t1, t2) = EInject (HC (CpUPair (t1, t2)))
  fun pr (t1, t2) = EInject (HC (CpOPair (t1, t2)))
  val power_iff_l = EqSubst.freshen thm_in_power_iff
  val upair_diag_l = EqSubst.freshen thm_upair_diag_eq_singleton
  val emp_sub_l = EqSubst.freshen thm_emptyset_subclass_all
  val th_emp_set = in_set th_emp_in_omega
  fun pow_in thSet thSub =
    let val (t, S) = dest_sub (concl thSub) in bwd (allE power_iff_l [S, t]) (andI thSet thSub) end
  fun pair_set thA thB =
    let
      val ta = case concl thA of EInject (HP (TpSet t)) => t | _ => err "pair_set"
      val tb = case concl thB of EInject (HP (TpSet t)) => t | _ => err "pair_set"
    in
      use (allE (EqSubst.freshen (Thm.PairSetAx (LVariable_id vA) (LVariable_id vB))) [ta, tb]) (andI thA thB)
    end
  fun sng_set thA =
    let val ta = case concl thA of EInject (HP (TpSet t)) => t | _ => err "sng_set"
    in rw (lift (gl_of thA) (allE upair_diag_l [ta])) (Set (sng ta)) (pair_set thA thA) end
  (* gl |- a in S  ==>  gl |- {a} c= S *)
  fun sng_sub thA =
    let
      val (ta, S) = dest_in (concl thA)
      val v = DefGen.fresh_var ()
      val g = In (EVar v) (sng ta) :: gl_of thA
      val th_eq = andE2 (fwd (elem def_singleton_cert [ta] (EVar v)) (hyp g (In (EVar v) (sng ta))))
    in
      subI (sng ta) S v (rw (eqSym th_eq) (In (EVar v) S) (lift g thA))
    end
  fun pair_sub thA thB =
    let
      val (ta, S) = dest_in (concl thA)
      val (tb, _) = dest_in (concl thB)
      val v = DefGen.fresh_var ()
      val zv = EVar v
      val g = In zv (up (ta, tb)) :: gl_of thA
      val th_or = andE2 (fwd (elem def_upair_cert [ta, tb] zv) (hyp g (In zv (up (ta, tb)))))
    in
      subI (up (ta, tb)) S v
        (orE th_or
           (let val g2 = Eq zv ta :: g in rw (eqSym (hyp g2 (Eq zv ta))) (In zv S) (lift g2 thA) end)
           (let val g2 = Eq zv tb :: g in rw (eqSym (hyp g2 (Eq zv tb))) (In zv S) (lift g2 thB) end))
    end
  fun in_pow_sng thA = pow_in (sng_set (in_set thA)) (sng_sub thA)
  fun in_pow_pair thA thB = pow_in (pair_set (in_set thA) (in_set thB)) (pair_sub thA thB)
  fun emp_in_pow gl S = pow_in (lift gl th_emp_set) (lift gl (allE emp_sub_l [S]))
  fun union_sub thA thB =
    let
      val (A, S) = dest_sub (concl thA)
      val (B, _) = dest_sub (concl thB)
      val v = DefGen.fresh_var ()
      val zv = EVar v
      val g = In zv (EInject (HC (CpBinUnion (A, B)))) :: gl_of thA
      val th_or = andE2 (fwd (elem def_binunion_cert [A, B] zv) (hyp g (In zv (EInject (HC (CpBinUnion (A, B)))))))
    in
      subI (EInject (HC (CpBinUnion (A, B)))) S v
        (orE th_or
           (subE (lift (In zv A :: g) thA) (hyp (In zv A :: g) (In zv A)))
           (subE (lift (In zv B :: g) thB) (hyp (In zv B :: g) (In zv B))))
    end
  (* gl |- t in {w | phi}  <->  ((t set) /\ phi[t/w]) for a literal comprehension term *)
  fun kappa_iff K t =
    case K of
        EInject (HC (CpKappa (Fm_LBound_id (b as LBound_id (LVariable_id wv, _))))) =>
          allE (allI wv (ComprAx b)) [t]
      | _ => err "kappa_iff"
  val c0 = emp
  val c1 = sng c0
  val c2 = up (c0, c1)

  val th_pair_set =
    let
      val gl = [Set k]
      val th_opair = unf def_dunaev_opair_cert [k, k]
      val (_, rhs) = dest_eq (concl th_opair)
      val S1 = Power k
      val S2 = Power S1
      val S3 = Power S2
      val S4 = Power S3
      val th_S4_set =
        List.foldl (fn (S, th) => use (Thm.PowSetAx S) th) (hyp gl (Set k)) [k, S1, S2, S3]
      val e1 = emp_in_pow gl k
      val e2 = emp_in_pow gl S1
      val e3 = emp_in_pow gl S2
      val c1_2 = in_pow_sng e1
      val c1_3 = in_pow_sng e2
      val c2_3 = in_pow_pair e2 c1_2
      fun mark_sub (M, thN3) =
        let
          val (hdr, K) = case M of EInject (HC (CpBinUnion (h, K))) => (h, K) | _ => err "mark_sub"
          val th_hdr = sng_sub (in_pow_pair e3 thN3)
          val v = DefGen.fresh_var ()
          val zv = EVar v
          val g = In zv K :: gl
          val th_ex = andE2 (fwd (kappa_iff K zv) (hyp g (In zv K)))
          val th_K =
            exE_as (DefGen.fresh_var ()) th_ex (fn h =>
              let
                val g2 = h :: g
                val th_aK = andE1 (hyp g2 h)
                val th_z_eq = andE2 (hyp g2 h)
                val s1 = in_pow_sng th_aK
                val s2 = in_pow_sng s1
                val s3 = in_pow_sng s2
                val th_tag = in_pow_pair s3 (lift g2 thN3)
              in
                rw (eqSym th_z_eq) (In zv S4) th_tag
              end)
        in
          union_sub th_hdr (subI K S4 v th_K)
        end
      val (M1, M2) = case rhs of EInject (HC (CpBinUnion (m1, m2))) => (m1, m2) | _ => err "opair rhs"
      val th_rhs_sub = union_sub (mark_sub (M1, c1_3)) (mark_sub (M2, c2_3))
      val th_rhs_set = use (allE (EqSubst.freshen (Thm.HeredityAx (LVariable_id vA) (LVariable_id vB))) [rhs, S4]) (andI th_rhs_sub th_S4_set)
    in
      allI vk (impI (rw (eqSym (lift gl th_opair)) (Set (pr (k, k))) th_rhs_set))
    end

  (* ---------------- L4b: the identity on omega ---------------- *)
  val bI = LBound_id (LVariable_id vp, Ex vk (And (In k om) (Eq p (pr (k, k)))))
  val eI = CKappa (Fm_LBound_id bI)
  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  (* gl |- c in omega  ==>  gl |- (c, c) in I *)
  fun pair_in_I thC =
    let
      val (c, _) = dest_in (concl thC)
      val gl = gl_of thC
      val th_set = use (allE th_pair_set [c]) (in_set thC)
      val e = kappa_iff eI (pr (c, c))
      val exf = case concl e of EInject (HP (TpIff (_, EInject (HP (TpAnd (_, r)))))) => r | _ => err "pair_in_I"
    in
      bwd e (andI th_set (exI exf c (andI thC (eqRefl gl (pr (c, c))))))
    end
  (* gl |- (c, d) in I  ==>  gl |- (c in omega) /\ (d = c) *)
  fun pair_of_I thP =
    let
      val (cd, _) = dest_in (concl thP)
      val (c, d) = case cd of EInject (HC (CpOPair (c, d))) => (c, d) | _ => err "pair_of_I"
      val th_ex = andE2 (fwd (kappa_iff eI cd) thP)
      val ev = DefGen.fresh_var ()
    in
      exE_as ev th_ex (fn h =>
        let
          val g = h :: gl_of thP
          val e = EVar ev
          val th_e_om = andE1 (hyp g h)
          val th_cd = andE2 (hyp g h)
          val th_ce_de = use (allE opair_inj_l [c, d, e, e]) th_cd
          val th_ce = andE1 th_ce_de
          val th_de = andE2 th_ce_de
        in
          andI (rw (eqSym th_ce) (In c om) th_e_om) (eqTrans th_de (eqSym th_ce))
        end)
    end
  fun dom_I_intro thC =
    let
      val (c, _) = dest_in (concl thC)
      val e = elem def_big_domain_cert [eI] c
      val exf = case concl e of EInject (HP (TpIff (_, EInject (HP (TpAnd (_, r)))))) => r | _ => err "dom_I_intro"
    in
      bwd e (andI (in_set thC) (exI exf c (pair_in_I thC)))
    end
  fun dom_I_elim thD =
    let
      val (c, _) = dest_in (concl thD)
      val th_ex = andE2 (fwd (elem def_big_domain_cert [eI] c) thD)
    in
      exE_as (DefGen.fresh_var ()) th_ex (fn h => andE1 (pair_of_I (hyp (h :: gl_of thD) h)))
    end
  (* gl |- c in omega  ==>  gl |- I(c) = c *)
  fun val_I thC =
    let
      val (c, _) = dest_in (concl thC)
      val gl = gl_of thC
      val th_def = lift gl (unf def_value_at_arg_cert [eI, c])
      val (cond, tt, ee) = case #2 (dest_eq (concl th_def)) of EIf (p, t1, t2) => (p, t1, t2) | _ => err "val_I"
      val th_cond = exI cond c (pair_in_I thC)
      val th_if = mp (lift gl (Thm.IfTrueAx cond tt ee)) th_cond
      val Ks = case tt of EInject (HC (CpUnion K)) => K | _ => err "val_I union"
      val zv = DefGen.fresh_var ()
      val zz = EVar zv
      (* U Ks c= c *)
      val g1 = In zz tt :: gl
      val e_uu = elem def_unary_union_cert [Ks] zz
      val th_ex = andE2 (fwd e_uu (hyp g1 (In zz tt)))
      val th_1 =
        exE_as (DefGen.fresh_var ()) th_ex (fn h =>
          let
            val g2 = h :: g1
            val th_yK = andE1 (hyp g2 h)
            val th_zy = andE2 (hyp g2 h)
            val (yy, _) = dest_in (concl th_yK)
            val th_cy_I = andE2 (fwd (kappa_iff Ks yy) th_yK)
            val th_y_c = andE2 (pair_of_I th_cy_I)
          in
            rw th_y_c (In zz c) th_zy
          end)
      val th_sub1 = subI tt c zv th_1
      (* c c= U Ks *)
      val g3 = In zz c :: gl
      val th_cK = bwd (kappa_iff Ks c) (andI (lift g3 (in_set thC)) (lift g3 (pair_in_I thC)))
      val exf = case concl e_uu of EInject (HP (TpIff (_, EInject (HP (TpAnd (_, r)))))) => r | _ => err "val_I exf"
      val th_2 = bwd e_uu (andI (in_set (hyp g3 (In zz c))) (exI exf c (andI th_cK (hyp g3 (In zz c)))))
      val th_sub2 = subI c tt zv th_2
    in
      eqTrans (eqTrans th_def th_if) (eqI th_sub1 th_sub2)
    end

  val th_I_cf =
    let
      (* set-valued *)
      val g = [In x (dom eI)]
      val th_x_om = dom_I_elim (hyp g (In x (dom eI)))
      val th_val = val_I th_x_om
      val th_sv = bwd (unf def_set_valued_cert [eI])
                    (allI vx (impI (rw (eqSym th_val) (Set (vof eI x)) (in_set th_x_om))))
      (* concentrated *)
      val conc_rhs = case concl (unf def_has_concentrated_cert [eI]) of EInject (HP (TpIff (_, r))) => r | _ => err "conc"
      val eu = #2 (dest_impl (#2 (dest_impl (#2 (dest_fora conc_rhs)))))
      val (yv, phi_y) = case eu of
                            EInject (HP (TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (yv, _), ph))))) => (yv, ph)
                          | _ => err "exuniq shape"
      val g2 = Set (vof eI x) :: g
      val th_eu_def = lift g2 (Thm.ExisUniqDef phi_y yv)
      val th_uq_def_gen = Thm.UniqDef phi_y yv vz
      val th_exy = exI (Ex yv phi_y) x (pair_in_I (lift g2 th_x_om))
      val uq_rhs = case concl th_uq_def_gen of EInject (HP (TpIff (_, r))) => r | _ => err "uq"
      val th_uq =
        let
          val yy = EVar yv
          val (_, body) = case uq_rhs of
                              EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v1, _), b1))))) => (v1, b1)
                            | _ => err "uq fora"
          val (_, body2) = case body of
                               EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v2, _), b2))))) => (v2, b2)
                             | _ => err "uq fora2"
          val hyp_f = case body2 of EInject (HP (TpImpl (h, _))) => h | _ => err "uq impl"
          val g3 = hyp_f :: g2
          val th_h = hyp g3 hyp_f
          val th_y = andE2 (pair_of_I (andE1 th_h))
          val th_z = andE2 (pair_of_I (andE2 th_h))
        in
          bwd (lift g2 th_uq_def_gen) (allI yv (allI vz (impI (eqTrans th_y (eqSym th_z)))))
        end
      val th_eu = bwd th_eu_def (andI th_exy th_uq)
      val th_conc = bwd (unf def_has_concentrated_cert [eI]) (allI vx (impI (impI th_eu)))
      (* flat proper values: I(x) is a set, so "I(x) proper" is contradictory *)
      val flat_rhs = case concl (unf def_flat_cert [eI]) of EInject (HP (TpIff (_, r))) => r | _ => err "flat"
      val flat_concl = #2 (dest_impl (#2 (dest_impl (#2 (dest_fora flat_rhs)))))
      val g4 = EInject (HP (TpProper (vof eI x))) :: g
      val th_np = fwd (lift g4 (allE (Thm.ProperClassDef (LVariable_id vK)) [vof eI x])) (hyp g4 (EInject (HP (TpProper (vof eI x)))))
      val th_vset = rw (eqSym (lift g4 th_val)) (Set (vof eI x)) (in_set (lift g4 th_x_om))
      val th_flat = bwd (unf def_flat_cert [eI]) (allI vx (impI (impI (botE (negE th_np th_vset) flat_concl))))
      val th_fam = bwd (unf def_family_cert [eI]) (andI th_conc th_flat)
    in
      bwd (unf def_class_function_cert [eI]) (andI th_fam th_sv)
    end

  val th_I_inj =
    let
      val hf = And (And (In x (dom eI)) (In y (dom eI))) (Eq (vof eI x) (vof eI y))
      val g = [hf]
      val th_h = hyp g hf
      val th_x = dom_I_elim (andE1 (andE1 th_h))
      val th_y = dom_I_elim (andE2 (andE1 th_h))
      val vx_ = val_I th_x
      val vy_ = val_I th_y
      val th_xy = eqTrans (eqSym vx_) (eqTrans (andE2 th_h) vy_)
    in
      bwd (unf def_injective_cert [eI]) (andI th_I_cf (allI vx (allI vy (impI th_xy))))
    end
  val th_om_sub_dom = subI om (dom eI) vx (dom_I_intro (hyp [In x om] (In x om)))
  val th_img_sub =
    let
      val g = [In q (img eI om)]
      val th_ex = img_elim eI (hyp g (In q (img eI om)))
    in
      subI (img eI om) om vq
        (exE_as (DefGen.fresh_var ()) th_ex (fn h =>
           let
             val g2 = h :: g
             val th_aom = andE1 (hyp g2 h)
             val th_aq = andE2 (hyp g2 h)
             val th_a_q = eqTrans (eqSym (val_I th_aom)) th_aq
           in
             rw th_a_q (In q om) th_aom
           end))
    end
  val th_l4 =
    let
      val e = unf def_card_lesseq_cert [om, om]
      val exf = case concl e of EInject (HP (TpIff (_, r))) => r | _ => err "l4"
    in
      bwd e (exI exf eI (andI (andI (andI th_I_cf th_om_sub_dom) th_img_sub) th_I_inj))
    end

  (* ---------------- L5: |omega| = omega ---------------- *)
  val th_l5 =
    let
      val th_cdef = unf def_cardinality_cert [om]
      val (_, rhs) = dest_eq (concl th_cdef)
      val eInter = case rhs of EInject (HC (CpBinInter (_, i))) => i | _ => err "card rhs"
      val eS = case eInter of EInject (HC (CpInter s)) => s | _ => err "card inter"
      val bininter_l = EqSubst.freshen thm_in_bininter_iff
      val inter_iff = elem def_unary_intersection_cert [eS] z
      val card_om = EInject (HC (CpCard om))
      (* |omega| c= omega *)
      val g1 = [In z card_om]
      val th_z_rhs = rw (lift g1 th_cdef) (In z rhs) (hyp g1 (In z card_om))
      val th_z_inter = andE2 (fwd (allE bininter_l [on, eInter, z]) th_z_rhs)
      val th_all = andE2 (fwd inter_iff th_z_inter)
      val th_om_S = bwd (kappa_iff eS om) (andI (lift g1 (Thm.OmegaSetAx ())) (andI (lift g1 thm_3_63_omega_in_on) (lift g1 th_l4)))
      val th_sub1 = subI card_om om vz (mp (allE th_all [om]) th_om_S)
      (* omega c= |omega| *)
      val g2 = [In z om]
      val th_zom = hyp g2 (In z om)
      val th_z_on = on_elem (lift g2 thm_3_63_omega_in_on) th_zom
      val g3 = In y eS :: g2
      val th_yS = andE2 (fwd (kappa_iff eS y) (hyp g3 (In y eS)))
      val th_y_on = andE1 th_yS
      val th_le_y = andE2 th_yS
      val th_cmp = mp (allE (mp (allE (lift g3 th_l2) [y]) th_y_on) [z]) (lift g3 th_zom)
      val th_zy =
        orE th_cmp
          (hyp (In z y :: g3) (In z y))
          (let
             val g4 = Sub y z :: g3
             val th_le_unf = fwd (unf def_card_lesseq_cert [om, y]) (lift g4 th_le_y)
             val th_bot =
               exE_as vf th_le_unf (fn h =>
                 let
                   val g5 = h :: g4
                   val hh = hyp g5 h
                   val th_fimg_y = andE2 (andE1 hh)
                   val th_fimg_z =
                     subI (img f om) z vq
                       (let val g6 = In q (img f om) :: g5
                        in subE (hyp g6 (Sub y z)) (subE (lift g6 th_fimg_y) (hyp g6 (In q (img f om)))) end)
                   val e = unf def_card_lesseq_cert [om, z]
                   val exf = case concl e of EInject (HP (TpIff (_, r))) => r | _ => err "l5 le"
                   val th_le_z = bwd e (exI exf f (andI (andI (andE1 (andE1 hh)) th_fimg_z) (andE2 hh)))
                   val th_not = mp (allE (lift g5 th_l3) [z]) (lift g5 th_zom)
                 in
                   negE th_not th_le_z
                 end)
           in
             botE th_bot (In z y)
           end)
      val th_z_inter2 = bwd inter_iff (andI (in_set th_zom) (allI vy (impI th_zy)))
      val th_z_rhs2 = bwd (allE bininter_l [on, eInter, z]) (andI th_z_on th_z_inter2)
      val th_z_card = rw (eqSym (lift g2 th_cdef)) (In z card_om) th_z_rhs2
      val th_sub2 = subI om card_om vz th_z_card
    in
      eqI th_sub1 th_sub2
    end

  val th_3_65 =
    let
      val e = allE (Thm.IsCardinalDef (LVariable_id vC) (LVariable_id vK)) [om]
      val exf = case concl e of EInject (HP (TpIff (_, r))) => r | _ => err "3.65"
    in
      bwd e (exI exf om th_l5)
    end
in
  val thm_dunaev_pair_diag_set : Thm = th_pair_set
  val thm_omega_lesseq_self : Thm = th_l4
  val thm_omega_card_eq : Thm = th_l5
  val thm_3_65_omega_cardinal : Thm = th_3_65
  val thm_omega_pigeonhole : Thm = th_l3
  val thm_omega_finite_sub : Thm = th_l1
  val thm_on_omega_compare : Thm = th_l2
end
end;

(* [WHY] like the rest of the library, every theorem is re-derived at load time by the
   3-pass pipeline and the slow checker (DefGen.verify raises on any mismatch). *)
val thm_omega_finite_sub = DefGen.verify "thm_omega_finite_sub" OmegaCardinal.thm_omega_finite_sub;
val thm_on_omega_compare = DefGen.verify "thm_on_omega_compare" OmegaCardinal.thm_on_omega_compare;
val thm_omega_pigeonhole = DefGen.verify "thm_omega_pigeonhole" OmegaCardinal.thm_omega_pigeonhole;
val thm_dunaev_pair_diag_set = DefGen.verify "thm_dunaev_pair_diag_set" OmegaCardinal.thm_dunaev_pair_diag_set;
val thm_omega_lesseq_self = DefGen.verify "thm_omega_lesseq_self" OmegaCardinal.thm_omega_lesseq_self;
val thm_omega_card_eq = DefGen.verify "thm_omega_card_eq" OmegaCardinal.thm_omega_card_eq;
val thm_3_65_omega_cardinal = DefGen.verify "thm_3_65_omega_cardinal" OmegaCardinal.thm_3_65_omega_cardinal;
val _ = print "OmegaCardinal: 7 theorems verified (checkPipeline + slow_check), 3.65 Card(omega) among them.\n";
