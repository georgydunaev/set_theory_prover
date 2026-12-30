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
use "mktd1/library/class_injections.ML";
use "mktd1/theories/binary_intersection.mktd1";
use "mktd1/library/omega_ordinal.ML";
use "mktd1/theories/class_maps.mktd1";
use "mktd1/library/ordered_pairs.ML";
structure OmegaCardinal =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open DunaevPairRules

  exception OmegaCardError of string
  fun err s = raise OmegaCardError s


  (* ---------------- omega and ON basics ---------------- *)
  val th_ind_omega_unf = fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")
  val th_emp_in_omega = andE1 th_ind_omega_unf
  fun succ_in_omega thIn =
    let val (n, _) = dest_in (concl thIn)
    in mp (allE (lift (gl_of thIn) (andE2 th_ind_omega_unf)) [n]) thIn end

  fun on_ord thIn = let val (t, _) = dest_in (concl thIn) in use (allE (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [t]) thIn end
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
      val th_ord_y = use (allE (Mktd1Reader.theorem "lem_member_of_ordinal_is_ordinal") [x, y]) (andI (on_ord thXon) thYx)
    in
      use (allE (Mktd1Reader.theorem "lem_set_ordinal_in_ordinals") [y]) (andI (in_set thYx) th_ord_y)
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
      val th = use (allE (Mktd1Reader.theorem "lem_subclass_of_empty_set_is_empty") [y]) (hyp gl (Sub y emp))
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
      val th_pk = fwd (allE thm_in_power_iff [eK, x]) (hyp glP (In x (Power eK)))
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
      val th_a_v = use (allE thm_set_in_universal_class [a]) th_a_set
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
  val lem_class_injection_value_is_set = lawUnder "lem_class_injection_value_is_set" [vF,vx]
    (fn [g,s] => [injP g,In s (dom g)] | _ => err "injection")
    (fn [g,s] => (fn [inj,m] =>
        let val function = fwd (unf def_class_function_cert [g]) (class_injection_function g inj)
        in use (allE (fwd (unf def_set_valued_cert [g]) (andE2 function)) [s]) m end
      | _ => err "injection") | _ => err "injection")
  (* gl |- f class-injection,  gl |- s in Dom f  ==>  gl |- f(s) set *)
  fun inj_val_set thInj thDom =
    let val (s, _) = dest_in (concl thDom)
        val g = case concl thInj of EInject f => (case destHPClassInjection f of SOME g => g | NONE => err "inj_val_set") | _ => err "inj_val_set"
    in citeLaw lem_class_injection_value_is_set [g, s] [thInj, thDom] end
  val lem_value_in_image = lawUnder "lem_value_in_image" [vF,vA,vx]
    (fn [g,A,s] => [In s A,Set (vof g s)] | _ => err "image")
    (fn [g,A,s] => (fn [m,isSet] =>
        let val e = elem def_relational_image_cert [g, A] (vof g s)
            val ex = case concl e of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "image"
        in bwd e (andI isSet (exI ex s (andI m (eqRefl (gl_of m) (vof g s))))) end
      | _ => err "image") | _ => err "image")
  (* gl |- s in A,  gl |- g(s) set  ==>  gl |- g(s) in g[A] *)
  fun img_intro g thSA thSet =
    let val (s, A) = dest_in (concl thSA) in citeLaw lem_value_in_image [g, A, s] [thSA, thSet] end
  fun img_elim g thB =
    let
      val (b, gA) = dest_in (concl thB)
      val A = case gA of EInject h__ => (case destCHImage h__ of SOME (_, A) => A | NONE => err "img_elim") | _ => err "img_elim"
    in andE2 (fwd (elem def_relational_image_cert [g, A] b) thB) end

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
            negE (lift g (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [vof f p])) (subE (lift g th_img) th_in_img)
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
          botE (negE (allE (lift g (Mktd1Reader.theorem "thm_not_in_self")) [tt]) th_tt) c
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
            val mapping = fwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [f,om,n]) (andE1 hh)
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
  (* ---------------- L4: the identity on omega ---------------- *)
  val k = EVar vk
  val bI = (ClassBound vp (Ex vk (And (In k om) (Eq p (pr (k, k))))))
  val eI = CKappa (bI)
  (* The proofs of three facts on I; each is proved once below, at a variable (#8448). *)
  (* gl |- c in omega  ==>  gl |- (c, c) in I *)
  fun prove_pair_in_I thC =
    let
      val (c, _) = dest_in (concl thC)
      val gl = gl_of thC
      val th_set = pairIsSet (in_set thC) (in_set thC)
      val e = kappa_iff eI (pr (c, c))
      val exf = case concl e of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "pair_in_I"
    in
      bwd e (andI th_set (exI exf c (andI thC (eqRefl gl (pr (c, c))))))
    end
  val lem_omega_identity_member = lawUnder "lem_omega_identity_member" [vx] (fn [c] => [In c om] | _ => err "identity")
    (fn _ => (fn [m] => prove_pair_in_I m | _ => err "identity"))
  fun pair_in_I thC = citeLaw lem_omega_identity_member [#1 (dest_in (concl thC))] [thC]
  (* gl |- (c, d) in I  ==>  gl |- (c in omega) /\ (d = c) *)
  fun prove_pair_of_I thP =
    let
      val (cd, _) = dest_in (concl thP)
      val (c, d) = pairParts cd
      val th_ex = andE2 (fwd (kappa_iff eI cd) thP)
      val ev = DefGen.fresh_var ()
    in
      exE_as ev th_ex (fn h =>
        let
          val g = h :: gl_of thP
          val e = EVar ev
          val th_e_om = andE1 (hyp g h)
          val th_cd = andE2 (hyp g h)
          val th_ce_de = equalParts th_cd
          val th_ce = andE1 th_ce_de
          val th_de = andE2 th_ce_de
        in
          andI (rw (eqSym th_ce) (In c om) th_e_om) (eqTrans th_de (eqSym th_ce))
        end)
    end
  val lem_omega_identity_pair = lawUnder "lem_omega_identity_pair" [vx,vy] (fn [c,d] => [In (pr (c, d)) eI] | _ => err "identity")
    (fn _ => (fn [m] => prove_pair_of_I m | _ => err "identity"))
  fun pair_of_I thP =
    let val (c, d) = pairParts (#1 (dest_in (concl thP))) in citeLaw lem_omega_identity_pair [c, d] [thP] end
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
  fun prove_val_I thC =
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

  val lem_omega_identity_value = lawUnder "lem_omega_identity_value" [vx] (fn [c] => [In c om] | _ => err "identity")
    (fn _ => (fn [m] => prove_val_I m | _ => err "identity"))
  fun val_I thC = citeLaw lem_omega_identity_value [#1 (dest_in (concl thC))] [thC]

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
      val th_eu_def = lift g2 (Thm.BinderDef "def_exists_unique_binder" yv phi_y [])
      val th_uq_def_gen = Thm.BinderDef "def_at_most_one_binder" yv phi_y [vz]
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
          val mapping = bwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [eI,om,om]) (andI (andI th_I_cf exact) th_img_sub)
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
      val inter_iff = elem def_unary_intersection_cert [eS] z
      val card_om = EInject (CHCard om)
      (* |omega| c= omega *)
      val g1 = [In z card_om]
      val th_z_rhs = rw (lift g1 th_cdef) (In z rhs) (hyp g1 (In z card_om))
      val th_z_inter = andE2 (fwd (allE (Mktd1Reader.theorem "lem_member_of_intersection") [on, eInter, z]) th_z_rhs)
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
                   val mapping = fwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [f,om,y]) (andE1 hh)
                   val th_fimg_y = andE2 mapping
                   val th_fimg_z =
                     subI (img f om) z vq
                       (let val g6 = In q (img f om) :: g5
                        in subE (hyp g6 (Sub y z)) (subE (lift g6 th_fimg_y) (hyp g6 (In q (img f om)))) end)
                   val e = unf def_card_lesseq_cert [om, z]
                   val exf = case concl e of EInject (HP (TpIff (_, r))) => r | _ => err "l5 le"
                   val newMap = bwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [f,om,z]) (andI (andE1 mapping) th_fimg_z)
                   val th_le_z = bwd e (exI exf f (andI newMap (andE2 hh)))
                   val th_not = mp (allE (lift g5 th_l3) [z]) (lift g5 th_zom)
                 in
                   negE th_not th_le_z
                 end)
           in
             botE th_bot (In z y)
           end)
      val th_z_inter2 = bwd inter_iff (andI (in_set th_zom) (allI vy (impI th_zy)))
      val th_z_rhs2 = bwd (allE (Mktd1Reader.theorem "lem_member_of_intersection") [on, eInter, z]) (andI th_z_on th_z_inter2)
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
val thm_omega_lesseq_self = OmegaCardinal.thm_omega_lesseq_self;  (* named in the structure (lem_omega_lesseq_self) *)
val thm_omega_card_eq = OmegaCardinal.thm_omega_card_eq;  (* named in the structure (lem_omega_card_eq) *)
val thm_3_65_omega_cardinal = OmegaCardinal.thm_3_65_omega_cardinal;  (* named in the structure (lem_omega_cardinal) *)
val _ = print "OmegaCardinal: 6 theorems verified (checkPipeline + slow_check) where defined, thm_omega_cardinal isCard(omega) among them.\n";
