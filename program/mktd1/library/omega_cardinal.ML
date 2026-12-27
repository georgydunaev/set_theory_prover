(**
  program/mktd1/library/omega_cardinal.ML

  thm_omega_cardinal: isCard(omega), proved in MKTD1A (ticket TKT-8103).

  [WHY] isCard(omega) <-> exists K. |K| = omega (def_is_cardinal), so it suffices to prove
  |omega| = omega, where |K| = ON n Inter{a | a in ON /\ K <= a} (def_cardinality).
  The proof uses only pedestal rules and earlier library lemmas:

    L1  thm_omega_finite_sub      forall n in omega, forall y in ON, y c= n --> (y = n \/ y in n)
    L2  thm_on_omega_compare      forall a in ON, forall n in omega, n in a \/ a c= n
                                  (EpsIndAx on K = {a | a in ON --> ...}, using L1)
    L3  thm_omega_pigeonhole      forall n in omega, ~(omega <= n)
    L4  thm_omega_lesseq_self     omega <= omega (the identity {p | exists k in omega. p = (k, k)})
    L5  thm_omega_card_eq         |omega| = omega
    thm_omega_cardinal thm_3_65_omega_cardinal  isCard(omega)

  L3 avoids building new functions.  It proves by induction on n:
    P(n) = forall f X. ~(f class-injection /\ X c= Dom(f) /\ f[X] c= n /\ Inf(X)),
    Inf(X) = (exists x. x in X) /\ X c= ON /\ forall x in X. exists y in X. x in y.
  In the step, X' = {x | x in X /\ ~(f(x) = n)} keeps Inf, because at most one element of X has
  the value n (f is injective) and members of ON are transitive.  omega satisfies Inf
  (x in x u {x}), so omega <= n would contradict P(n).

  Contexts are hypothesis lists with the newest hypothesis first (ImplR discharges the head).
  Bound-variable names matter: the pedestal compares formulas syntactically, not up to renaming.
**)

structure OmegaCardinal =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit

  exception OmegaCardError of string
  fun err s = raise OmegaCardError s


  (* ---------------- omega and ON basics ---------------- *)
  val th_ind_omega_unf = fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive
  val th_emp_in_omega = andE1 th_ind_omega_unf
  fun succ_in_omega thIn =
    let val (n, _) = dest_in (concl thIn)
    in mp (allE (lift (gl_of thIn) (andE2 th_ind_omega_unf)) [n]) thIn end

  fun on_ord thIn = let val (t, _) = dest_in (concl thIn) in use (allE thm_in_on_to_ordinal [t]) thIn end
  fun ord_tr thOrd = andE1 (fwd (unf def_ordinal_class_cert [concl_arg thOrd]) thOrd)
  and concl_arg th = case concl th of EInject f => (case destHPOrd f of SOME t => t | NONE => err "concl_arg") | _ => err "concl_arg"
  (* gl |- y in ON  ==>  gl |- forall B. (B in y --> B c= y) *)
  fun on_tr_unf thIn =
    let val (t, _) = dest_in (concl thIn)
    in fwd (unf def_transitive_class_cert [t]) (ord_tr (on_ord thIn)) end
  (* gl |- x in ON,  gl |- y in x  ==>  gl |- y in ON *)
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
      val n = case s of EInject h__ => (case destCHBinUnion h__ of SOME (n, _) => n | NONE => err "succ_cases") | _ => err "succ_cases"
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
  val th_omega_def = Thm.PedestalDef def_omega_cert [vx, vQ]
  fun omega_ind v phi th_base sv th_step =
    let
      val a = EVar va
      val b = (ClassBound va (And (In a om) (phi a)))
      val Q = CKappa (b)
      val q_iff = allI va (ComprIff b)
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
  (* phi1(n) = forall y. (y in ON --> (y c= n --> (y = n \/ y in n))) *)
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

  val th_l1 = DefGen.verify "lem_omega_finite_sub" th_l1  (* #8221: named where defined, so later uses cite it *)
  (* ---------------- L2: every ordinal contains n or is below n ---------------- *)
  val a = EVar va
  val n = EVar vn
  val x = EVar vx
  fun cmp t = Fa vn (Impl (In n om) (Or (In n t) (Sub t n)))
  val bK = (ClassBound va (Impl (In a on) (cmp a)))
  val eK = CKappa (bK)
  val k_iff = allI va (ComprIff bK)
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
      val th_v_sub_k = mp (EpsIndAx eK) th_pk_sub_k
      val gl = [In a on]
      val th_a_set = in_set (hyp gl (In a on))
      val th_a_v = use (allE (EqSubst.freshen thm_set_in_universal_class) [a]) th_a_set
      val th_a_k = fwd (k_at a) (subE (lift gl th_v_sub_k) th_a_v)
    in
      allI va (impI (mp (andE2 th_a_k) (hyp gl (In a on))))
    end
  val th_l2 = DefGen.verify "lem_on_omega_compare" th_l2  (* #8221: named where defined, so later uses cite it *)
  (* ---------------- L3: pigeonhole ---------------- *)
  val f = EVar vf
  val X = EVar vX
  val u = EVar vu
  val w = EVar vw
  val p = EVar vp
  val q = EVar vq
  fun injP t = EInject (HPClassInjection t)
  fun dom t = EInject (CHDom t)
  fun img t A = EInject (CHImage (t, A))
  fun vof t c = EInject (CHValOf (t, c))
  fun infP S =
    And (Ex vu (In u S))
        (And (Sub S on) (Fa vu (Impl (In u S) (Ex vw (And (In w S) (In u w))))))
  fun hP g S m = And (And (And (injP g) (Sub S (dom g))) (Sub (img g S) m)) (infP S)
  fun phi3 m = Fa vf (Fa vX (Neg (hP f X m)))

  (* |- forall F P R. (F class-injection) --> ((((P in Dom F) /\ (R in Dom F)) /\ (F(P) = F(R))) --> (P = R)),
     with fresh bound names, so any terms can be substituted *)
  val th_inj_l =
    let
      val vF' = DefGen.fresh_var () val vP' = DefGen.fresh_var () val vR' = DefGen.fresh_var ()
      val F' = EVar vF' val P' = EVar vP' val R' = EVar vR'
      val gl = [injP F']
      val th_all = class_injection_values F' (hyp gl (injP F'))
    in
      allI vF' (allI vP' (allI vR' (impI (allE th_all [P', R']))))
    end
  (* gl |- f class-injection, gl |- s in Dom f, gl |- t in Dom f, gl |- f(s) = f(t)  ==>  gl |- s = t *)
  fun inj_apply thInj thS thT thEq =
    let
      val g = case concl thInj of EInject f => (case destHPClassInjection f of SOME g => g | NONE => err "inj_apply") | _ => err "inj_apply"
      val (s, _) = dest_in (concl thS)
      val (t, _) = dest_in (concl thT)
    in
      mp (use (allE th_inj_l [g, s, t]) thInj) (andI (andI thS thT) thEq)
    end
  (* gl |- f class-injection  ==>  gl |- forall x. (x in Dom f --> f(x) set) *)
  fun inj_sv thInj =
    let
      val g = case concl thInj of EInject f => (case destHPClassInjection f of SOME g => g | NONE => err "inj_sv") | _ => err "inj_sv"
      val th_cf = class_injection_function g thInj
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
                    EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r
                  | _ => err "img_intro"
    in
      bwd e (andI thSet (exI exf s (andI thSA (eqRefl (gl_of thSA) (vof g s)))))
    end
  fun img_elim g thB =
    let
      val (b, gA) = dest_in (concl thB)
      val A = case gA of EInject h__ => (case destCHImage h__ of SOME (_, A) => A | NONE => err "img_elim") | _ => err "img_elim"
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
      val bX' = (ClassBound vx (And (In x X) (Neg (Eq (vof f x) m))))
      val X' = CKappa (bX')
      val x'_iff = allI vx (ComprIff bX')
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

  fun le A B = EInject (HPLessEq (A, B))
  val th_l3 =
    let
      val gl = [le om n, In n om]
      val th_le = fwd (unf def_card_lesseq_cert [om, n]) (hyp gl (le om n))
      val th_bot =
        exE_as vf th_le (fn h =>
          let
            val g = h :: gl
            val hh = hyp g h
            val mapping = fwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [f,om,n]) (andE1 hh)
            (* def_card_less_eq gives a class-map (so a class-function) and injectivity;
               the local invariant hP uses their conjunction, a class-injection *)
            val th_inj = bwd (unf def_class_injection_cert [f]) (andI (andE1 (andE1 mapping)) (andE2 hh))
            val th_dom = eq_sub2 (andE2 (andE1 mapping))
            val th_img = andE2 mapping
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
  val th_l3 = DefGen.verify "lem_omega_pigeonhole" th_l3  (* #8221: named where defined, so later uses cite it *)
  (* ---------------- L4a: (d, e) lies in four powers of a class that contains d and e ---------------- *)
  (* [WHY] (d, e) = mark(d, 1) u mark(e, 2) (def_dunaev_ordered_pair), and every member of mark(d, n) is
     {0, n} or {{{{a}}}, n} with a in d; all of them lie in P(P(P(P(w)))).  With heredity this gives that (d, e) is
     a set; at a finite stage it gives that V_omega is closed under pairs (thm_hf_pair_closed). *)
  val power_iff_l = EqSubst.freshen thm_in_power_iff
  val emp_sub_l = EqSubst.freshen thm_emptyset_subclass_all
  val th_emp_set = in_set th_emp_in_omega
  fun pow_in thSet thSub =
    let val (t, S) = dest_sub (concl thSub) in bwd (allE power_iff_l [S, t]) (andI thSet thSub) end
  fun pair_set thA thB =
    let
      val ta = case setPart (concl thA) of SOME t => t | NONE => err "pair_set"
      val tb = case setPart (concl thB) of SOME t => t | NONE => err "pair_set"
    in
      use (allE (EqSubst.freshen (PairSetAx (vA) (vB))) [ta, tb]) (andI thA thB)
    end
  fun sng_set thA =
    let val ta = case setPart (concl thA) of SOME t => t | NONE => err "sng_set"
    in use (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_singleton_is_set")) [ta]) thA end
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
      val g = In zv (EInject (CHBinUnion (A, B))) :: gl_of thA
      val th_or = andE2 (fwd (elem def_binunion_cert [A, B] zv) (hyp g (In zv (EInject (CHBinUnion (A, B))))))
    in
      subI (EInject (CHBinUnion (A, B))) S v
        (orE th_or
           (subE (lift (In zv A :: g) thA) (hyp (In zv A :: g) (In zv A)))
           (subE (lift (In zv B :: g) thB) (hyp (In zv B :: g) (In zv B))))
    end
  val c0 = emp
  val c1 = sng c0
  val c2 = up (c0, c1)

  val th_pair_in_powers =
    let
      val d = EVar vd
      val e = EVar ve
      val w = EVar vk
      val parts = And (Sub d w) (Sub e w)
      val gl = [parts]
      val th_opair = unf def_dunaev_opair_cert [d, e]
      val (_, rhs) = dest_eq (concl th_opair)
      val S1 = Power w
      val S2 = Power S1
      val S3 = Power S2
      val S4 = Power S3
      val e2 = emp_in_pow gl S1
      val e3 = emp_in_pow gl S2
      val c1_2 = in_pow_sng (emp_in_pow gl w)
      val c1_3 = in_pow_sng e2
      val c2_3 = in_pow_pair e2 c1_2
      fun mark_sub (M, thN3, thCw) =
        let
          val K = case M of EInject h => (case destCHBinUnion h of SOME (_, K) => K | NONE => err "mark_sub") | _ => err "mark_sub"
          val v = DefGen.fresh_var ()
          val zv = EVar v
          val g = In zv K :: gl
          val th_ex = andE2 (fwd (kappa_iff K zv) (hyp g (In zv K)))
          val th_K =
            exE_as (DefGen.fresh_var ()) th_ex (fn h =>
              let
                val g2 = h :: g
                val th_a = subE (lift g2 thCw) (andE1 (hyp g2 h))
                val th_tag = in_pow_pair (in_pow_sng (in_pow_sng (in_pow_sng th_a))) (lift g2 thN3)
              in
                rw (eqSym (andE2 (hyp g2 h))) (In zv S4) th_tag
              end)
        in
          union_sub (sng_sub (in_pow_pair e3 thN3)) (subI K S4 v th_K)
        end
      val (M1, M2) = case rhs of EInject h => (case destCHBinUnion h of SOME ms => ms | NONE => err "opair rhs") | _ => err "opair rhs"
      val both_marks = union_sub (mark_sub (M1, c1_3, andE1 (hyp gl parts))) (mark_sub (M2, c2_3, andE2 (hyp gl parts)))
    in
      DefGen.verify "lem_dunaev_pair_in_powers"
        (allI vd (allI ve (allI vk (impI (rw (eqSym (lift gl th_opair)) (Sub (pr (d, e)) S4) both_marks)))))
    end
  (* |- forall d e. ~((d, e) = EmptySet):  {set0, set1} is a member of (d, e) *)
  val th_pair_not_empty =
    let
      val d = EVar vd
      val e = EVar ve
      val th_opair = unf def_dunaev_opair_cert [d, e]
      fun parts u = case u of EInject h => (case destCHBinUnion h of SOME ms => ms | NONE => err "opair rhs") | _ => err "opair rhs"
      val (M1, M2) = parts (#2 (dest_eq (concl th_opair)))
      val (header, tagged) = parts M1
      val x = c2
      val th_x = pair_set th_emp_set (sng_set th_emp_set)
      fun left (A, B) th = bwd (elem def_binunion_cert [A, B] x) (andI th_x (orI1 (In x B) th))
      val th_in = left (M1, M2) (left (header, tagged) (bwd (elem def_singleton_cert [x] x) (andI th_x (eqRefl [] x))))
      val th_in = rw (eqSym th_opair) (In x (pr (d, e))) th_in
      val h = Eq (pr (d, e)) emp
    in
      DefGen.verify "lem_dunaev_pair_not_empty" (allI vd (allI ve
        (negI (negE (lift [h] (allE thm_not_in_emptyset [x])) (rw (hyp [h] h) (In x emp) (lift [h] th_in))))))
    end
  (* |- forall d e. ~(EmptySet in (d, e)):  each member of mark(A, n) is {set0, n} or {{{{a}}}, n}, so n is in it.
     [WHY] Every numeral after set0 has the member EmptySet, so a pair is no numeral. *)
  val th_pair_no_empty_member =
    let
      val d = EVar vd
      val e = EVar ve
      val th_opair = unf def_dunaev_opair_cert [d, e]
      fun parts u = case u of EInject h => (case destCHBinUnion h of SOME ms => ms | NONE => err "opair rhs") | _ => err "opair rhs"
      val rhs = #2 (dest_eq (concl th_opair))
      val h = In emp (pr (d, e))
      fun split th = andE2 (fwd (elem def_binunion_cert (let val (A, B) = parts (#2 (dest_in (concl th))) in [A, B] end) emp) th)
      fun sides th = let val (a, b) = dest_or (concl th) val g = gl_of th in (hyp (a :: g) a, hyp (b :: g) b) end
      (* same : EmptySet = {p, n},  setN : n set  ==>  Bot *)
      fun absurd (n, setN) same =
        let
          val g = gl_of same
          val t = #2 (dest_eq (concl same))
          val p = case t of EInject h => (case destCHUPair h of SOME (p, _) => p | NONE => err "tagged element") | _ => err "tagged element"
          val th_n = bwd (elem def_upair_cert [p, n] n) (andI setN (orI2 (Eq n p) (eqRefl [] n)))
        in negE (lift g (allE thm_not_in_emptyset [n])) (rw (eqSym same) (In n emp) (lift g th_n)) end
      fun mark tag th =
        let
          val or = split th
          val (header, tagged) = sides or
          val A = case #2 (dest_in (concl header)) of EInject h => (case destCHSingleton h of SOME A => A | NONE => err "header") | _ => err "header"
          val K = #2 (dest_in (concl tagged))
        in
          orE or (absurd tag (andE2 (fwd (elem def_singleton_cert [A] emp) header)))
            (exE_as (DefGen.fresh_var ()) (andE2 (fwd (kappa_iff K emp) tagged)) (fn a =>
              absurd tag (andE2 (hyp (a :: gl_of tagged) a))))
        end
      val th_c1 = sng_set th_emp_set
      val or = split (rw (lift [h] th_opair) (In emp rhs) (hyp [h] h))
      val (first, second) = sides or
    in
      DefGen.verify "lem_dunaev_pair_no_empty_member" (allI vd (allI ve
        (negI (orE or (mark (c1, th_c1) first) (mark (c2, pair_set th_emp_set th_c1) second)))))
    end
  (* ---------------- L4a': (d, e) is a set when d and e are sets ---------------- *)
  (* [WHY] L4a with w = U{d, e}, a set by PairSetAx and thm_union_set_from_tarski. *)
  val th_pair_set_gen =
    let
      val d = EVar vd
      val e = EVar ve
      val gl = [And (Set d) (Set e)]
      val th_de = hyp gl (And (Set d) (Set e))
      val th_d = andE1 th_de
      val th_e = andE2 th_de
      val P = up (d, e)
      val W = EInject (CHUnion P)
      val th_W_set = use (allE (EqSubst.freshen thm_union_set_from_tarski) [P]) (pair_set th_d th_e)
      (* gl |- C c= W for C one of d, e (thC : gl |- C set, thCP : C in {d, e} under any g) *)
      fun comp_sub C thC orC =
        let
          val zv = DefGen.fresh_var ()
          val zz = EVar zv
          val g1 = In zz C :: gl
          val e_uu = elem def_unary_union_cert [P] zz
          val exf = case concl e_uu of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "comp_sub exf"
          val th_CP = bwd (elem def_upair_cert [d, e] C) (andI (lift g1 thC) (orC (eqRefl g1 C)))
          val th_z = hyp g1 (In zz C)
        in
          subI C W zv (bwd e_uu (andI (in_set th_z) (exI exf C (andI th_CP th_z))))
        end
      val th_dW = comp_sub d th_d (orI1 (Eq d e))
      val th_eW = comp_sub e th_e (orI2 (Eq e d))
      val powers = List.foldl (fn (_, S) => Power S) W [1, 2, 3, 4]
      val th_powers_set = #1 (List.foldl (fn (_, (th, S)) => (use (PowSetAx S) th, Power S)) (th_W_set, W) [1, 2, 3, 4])
      val th_sub = use (allE (EqSubst.freshen th_pair_in_powers) [d, e, W]) (andI th_dW th_eW)
    in
      allI vd (allI ve (impI (use (allE (EqSubst.freshen (HeredityAx (vA) (vB))) [pr (d, e), powers]) (andI th_sub th_powers_set))))
    end

  val th_pair_set_gen = DefGen.verify "lem_dunaev_pair_set" th_pair_set_gen  (* #8221: named where defined, so later uses cite it *)
  (* ---------------- L4b: the identity on omega ---------------- *)
  val k = EVar vk
  val bI = (ClassBound vp (Ex vk (And (In k om) (Eq p (pr (k, k))))))
  val eI = CKappa (bI)
  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  (* gl |- c in omega  ==>  gl |- (c, c) in I *)
  fun pair_in_I thC =
    let
      val (c, _) = dest_in (concl thC)
      val gl = gl_of thC
      val th_set = use (allE th_pair_set_gen [c, c]) (andI (in_set thC) (in_set thC))
      val e = kappa_iff eI (pr (c, c))
      val exf = case concl e of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "pair_in_I"
    in
      bwd e (andI th_set (exI exf c (andI thC (eqRefl gl (pr (c, c))))))
    end
  (* gl |- (c, d) in I  ==>  gl |- (c in omega) /\ (d = c) *)
  fun pair_of_I thP =
    let
      val (cd, _) = dest_in (concl thP)
      val (c, d) = case cd of EInject h__ => (case destCHOPair h__ of SOME (c, d) => (c, d) | NONE => err "pair_of_I") | _ => err "pair_of_I"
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
      val exf = case concl e of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "dom_I_intro"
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
      val th_if = mp (lift gl (CondFromCompr.if_true cond tt ee)) th_cond
      val Ks = case tt of EInject h__ => (case destCHUnion h__ of SOME K => K | NONE => err "val_I union") | _ => err "val_I union"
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
      val exf = case concl e_uu of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "val_I exf"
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
      
      val conc_rhs = case concl (unf def_has_concentrated_cert [eI]) of EInject (HP (TpIff (_, r))) => r | _ => err "conc"
      val eu = #2 (dest_impl (#2 (dest_impl (#2 (dest_fora conc_rhs)))))
      val (yv, phi_y) = case eu of
                            EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (yv, _), ph))))) => (yv, ph)
                          | _ => err "exuniq shape"
      val g2 = Set (vof eI x) :: g
      val th_eu_def = lift g2 (Thm.BinderDef "def_exists_unique" yv phi_y [])
      val th_uq_def_gen = Thm.BinderDef "def_at_most_one" yv phi_y [vz]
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
      val g4 = EInject (HPProper (vof eI x)) :: g
      val th_np = fwd (lift g4 (allE (Thm.ProperClassDef (vK)) [vof eI x])) (hyp g4 (EInject (HPProper (vof eI x))))
      val th_vset = rw (eqSym (lift g4 th_val)) (Set (vof eI x)) (in_set (lift g4 th_x_om))
      val th_flat = bwd (unf def_flat_cert [eI]) (allI vx (impI (impI (botE (negE th_np th_vset) flat_concl))))
      (* pure: a member of I is (k, k) for some k in omega, a pair of two sets (def_family, #8158) *)
      val th_pure =
        let
          val pure_rhs = case concl (unf def_pure_graph_cert [eI]) of EInject (HP (TpIff (_, r))) => r | _ => err "pure"
          val (zv, zbody) = dest_fora pure_rhs
          val (_, fmA) = dest_impl zbody
          val (av, bodyA) = dest_ex fmA
          val z = EVar zv
          val gz = [In z eI]
          val th_ex = andE2 (fwd (kappa_iff eI z) (hyp gz (In z eI)))
          val kv = DefGen.fresh_var ()
          val th =
            exE_as kv th_ex (fn h =>
              let
                val g5 = h :: gz
                val kk = EVar kv
                val th_k = andE1 (hyp g5 h)
                val th_eq = andE2 (hyp g5 h)
                val th_ks = in_set th_k
                val fmB = case Truth_Expression_subst (mk_tyvar_large_obj TClass kv) Nat.zero av bodyA of
                              SOME f => f | NONE => err "pure: subst"
              in
                exI fmA kk (exI fmB kk (andI th_ks (andI th_ks th_eq)))
              end)
        in
          bwd (unf def_pure_graph_cert [eI]) (allI zv (impI th))
        end
      val th_fam = bwd (unf def_family_cert [eI]) (andI th_conc (andI th_flat th_pure))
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
      injective_from_values eI (allI vx (allI vy (impI th_xy)))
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
      let val exact = eqI (subI (dom eI) om vx (dom_I_elim (hyp [In x (dom eI)] (In x (dom eI))))) th_om_sub_dom
          val mapping = bwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [eI,om,om]) (andI (andI th_I_cf exact) th_img_sub)
      in bwd e (exI exf eI (andI mapping th_I_inj)) end
    end

  val th_l4 = DefGen.verify "lem_omega_lesseq_self" th_l4  (* #8221: named where defined, so later uses cite it *)
  (* ---------------- L5: |omega| = omega ---------------- *)
  val th_l5 =
    let
      val th_cdef = unf def_cardinality_cert [om]
      val (_, rhs) = dest_eq (concl th_cdef)
      val eInter = case rhs of EInject h__ => (case destCHBinInter h__ of SOME (_, i) => i | NONE => err "card rhs") | _ => err "card rhs"
      val eS = case eInter of EInject h__ => (case destCHInter h__ of SOME s => s | NONE => err "card inter") | _ => err "card inter"
      val bininter_l = EqSubst.freshen thm_in_bininter_iff
      val inter_iff = elem def_unary_intersection_cert [eS] z
      val card_om = EInject (CHCard om)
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
                   val mapping = fwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [f,om,y]) (andE1 hh)
                   val th_fimg_y = andE2 mapping
                   val th_fimg_z =
                     subI (img f om) z vq
                       (let val g6 = In q (img f om) :: g5
                        in subE (hyp g6 (Sub y z)) (subE (lift g6 th_fimg_y) (hyp g6 (In q (img f om)))) end)
                   val e = unf def_card_lesseq_cert [om, z]
                   val exf = case concl e of EInject (HP (TpIff (_, r))) => r | _ => err "l5 le"
                   val newMap = bwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [f,om,z]) (andI (andE1 mapping) th_fimg_z)
                   val th_le_z = bwd e (exI exf f (andI newMap (andE2 hh)))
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

  val th_l5 = DefGen.verify "lem_omega_card_eq" th_l5  (* #8221: named where defined, so later uses cite it *)
  val th_3_65 =
    let
      val e = allE (Thm.IsCardinalDef (vC) (vK)) [om]
      val exf = case concl e of EInject (HP (TpIff (_, r))) => r | _ => err "thm_omega_cardinal"
    in
      bwd e (exI exf om th_l5)
    end
  val th_3_65 = DefGen.verify "lem_omega_cardinal" th_3_65  (* #8221: named where defined, so later uses cite it *)
in
  val lem_dunaev_pair_in_powers : Thm = th_pair_in_powers
  val lem_dunaev_pair_not_empty : Thm = th_pair_not_empty
  val lem_dunaev_pair_no_empty_member : Thm = th_pair_no_empty_member
  val thm_dunaev_pair_set : Thm = th_pair_set_gen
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
val thm_omega_finite_sub = OmegaCardinal.thm_omega_finite_sub;  (* named in the structure (lem_omega_finite_sub) *)
val thm_on_omega_compare = OmegaCardinal.thm_on_omega_compare;  (* named in the structure (lem_on_omega_compare) *)
val thm_omega_pigeonhole = OmegaCardinal.thm_omega_pigeonhole;  (* named in the structure (lem_omega_pigeonhole) *)
val lem_dunaev_pair_in_powers = OmegaCardinal.lem_dunaev_pair_in_powers;
val lem_dunaev_pair_not_empty = OmegaCardinal.lem_dunaev_pair_not_empty;
val lem_dunaev_pair_no_empty_member = OmegaCardinal.lem_dunaev_pair_no_empty_member;
val thm_dunaev_pair_set = OmegaCardinal.thm_dunaev_pair_set;  (* named in the structure (lem_dunaev_pair_set) *)
val thm_omega_lesseq_self = OmegaCardinal.thm_omega_lesseq_self;  (* named in the structure (lem_omega_lesseq_self) *)
val thm_omega_card_eq = OmegaCardinal.thm_omega_card_eq;  (* named in the structure (lem_omega_card_eq) *)
val thm_3_65_omega_cardinal = OmegaCardinal.thm_3_65_omega_cardinal;  (* named in the structure (lem_omega_cardinal) *)
val _ = print "OmegaCardinal: 8 theorems verified (checkPipeline + slow_check) where defined, thm_omega_cardinal isCard(omega) among them.\n";
