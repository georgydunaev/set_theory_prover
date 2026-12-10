(* The quantifiers through Hilbert's epsilon (epsilon calculus):
     exists x. A(x)  <->  A(eps x. A)          forall x. A(x)  <->  A(eps x. ~A)
   In MKTD1, eps is global choice on sets (EpsChoiceAx, axm_global_choice): when some set
   satisfies A, eps x. A is such a set; otherwise nothing is said. The laws therefore hold for
   quantifiers over sets, with the set guard on both sides:
     (exists x. (x set) /\ A(x))   <->  ((eps x. A) set) /\ A(eps x. A)
     (forall x. (x set) --> A(x))  <->  (((eps x. ~A) set) --> A(eps x. ~A))
   eps_exists_iff and eps_forall_iff prove them for any object-level A (the axiom's own
   restriction). The index entries state them for A(x) = (x in P); by comprehension a class
   parameter P covers every object-level A over sets.
   The right-hand sides are B[t/x] for t the eps-term and B the guarded body ((x set) /\ A or
   (x set) --> A). eps_*_iff_esubst and eps_*_iff_let state them as B(|t/x|) and let x = t in B
   (types/let_subst.ML): B then occurs once beside t instead of once per occurrence of x.
   For the class epsilon epsC (axm_class_epsilon, no sethood anywhere) the laws hold for
   quantifiers over all classes, unguarded:
     (exists x. A)  <->  A(|epsC x. A / x|)        (forall x. A)  <->  A(|epsC x. ~A / x|)
   (eps_class_exists_iff, eps_class_forall_iff; *_let give let x = epsC x. ... in A).
   [WHY] Operator 2026-12-10. The quantifiers stay primitive: these are theorems, not
   definitions to unfold, since eliminating nested quantifiers into eps-terms copies the
   matrix at each level and grows formulas exponentially. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun setP t = EInject (HPSet t)
  fun iffRight th = case concl th of EInject (HP (TpIff (_, q))) => q | _ => err "epsilon: iff"
  fun bound x phi = Fm_TyBound_id (TyBound_id (TyVariable_id (x, TClass), phi))
  fun parts bphi = case bphi of
      Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), phi)) => (x, phi)
in
  (* |- (exists x. (x set) /\ A) <-> ((eps x. A) set /\ A[eps x. A / x]) *)
  fun eps_exists_iff bphi =
    let
      val (x, phi) = parts bphi
      val e = CEps bphi
      val memb = kappa_iff (CKappa bphi) e
      val lhs = Ex x (And (setP (EVar x)) phi)
      val rhs = iffRight memb
      val forward = fwd (lift [lhs] memb) (use (lift [lhs] (Thm.EpsChoiceAx bphi)) (hyp [lhs] lhs))
      val backward = exI lhs e (hyp [rhs] rhs)
    in DefGen.iff_intro (impI forward) (impI backward) end

  (* |- (forall x. (x set) --> A) <-> ((eps x. ~A) set --> A[eps x. ~A / x]) *)
  fun eps_forall_iff bphi =
    let
      val (x, phi) = parts bphi
      val nb = bound x (Neg phi)
      val e = CEps nb
      val lhs = Fa x (Impl (setP (EVar x)) phi)
      val forward = allE (hyp [lhs] lhs) [e]
      val rhs = concl forward
      val xSet = setP (EVar x)
      val g = [xSet, rhs]
      fun counter notPhi =
        let
          val gn = gl_of notPhi
          val witness = exI (Ex x (And xSet (Neg phi))) (EVar x) (andI (lift gn (hyp g xSet)) notPhi)
          val chosen = fwd (lift gn (kappa_iff (CKappa nb) e)) (use (lift gn (Thm.EpsChoiceAx nb)) witness)
          val atE = use (lift gn (hyp g rhs)) (andE1 chosen)
        in botE (negE (andE2 chosen) atE) phi end
      val gp = phi :: g and gnp = Neg phi :: g
      val byCases = cases g phi (hyp gp phi) (counter (hyp gnp (Neg phi)))
      val backward = allI x (impI byCases)
    in DefGen.iff_intro (impI forward) (impI backward) end

  (* gl |- P <-> Q,  gl |- Q <-> R  ==>  gl |- P <-> R   (closed theorems here) *)
  fun iffTrans pq qr =
    let
      val (p, _) = case concl pq of EInject (HP (TpIff pair)) => pair | _ => err "epsilon: iff"
      val r = iffRight qr
      val forward = fwd (lift [p] qr) (fwd (lift [p] pq) (hyp [p] p))
      val backward = bwd (lift [r] pq) (bwd (lift [r] qr) (hyp [r] r))
    in DefGen.iff_intro (impI forward) (impI backward) end
  fun iffSym th =
    let val (p, q) = case concl th of EInject (HP (TpIff pair)) => pair | _ => err "epsilon: iff"
    in DefGen.iff_intro (impI (bwd (lift [q] th) (hyp [q] q))) (impI (fwd (lift [p] th) (hyp [p] p))) end

  (* lhs <-> B[t/x]  ==>  lhs <-> B(|t/x|)  and  lhs <-> let x = t in B   (SigmaAx, let_iff_subst) *)
  fun as_esubst body t x th = iffTrans th (iffSym (Thm.SigmaAx body t x))
  fun as_let body t x th = iffTrans (as_esubst body t x th) (iffSym (LetSubst.let_iff_subst body t x))
  fun guarded_exists bphi = let val (x, phi) = parts bphi in (And (setP (EVar x)) phi, CEps bphi, x) end
  fun guarded_forall bphi = let val (x, phi) = parts bphi
    in (Impl (setP (EVar x)) phi, CEps (bound x (Neg phi)), x) end

  (* |- (exists x. (x set) /\ A) <-> ((x set) /\ A)(|eps x. A / x|), and with let *)
  fun eps_exists_iff_esubst bphi = let val (b, t, x) = guarded_exists bphi
    in as_esubst b t x (eps_exists_iff bphi) end
  fun eps_exists_iff_let bphi = let val (b, t, x) = guarded_exists bphi
    in as_let b t x (eps_exists_iff bphi) end
  (* |- (forall x. (x set) --> A) <-> ((x set) --> A)(|eps x. ~A / x|), and with let *)
  fun eps_forall_iff_esubst bphi = let val (b, t, x) = guarded_forall bphi
    in as_esubst b t x (eps_forall_iff bphi) end
  fun eps_forall_iff_let bphi = let val (b, t, x) = guarded_forall bphi
    in as_let b t x (eps_forall_iff bphi) end

  (* |- (exists x. A) <-> A(|epsC x. A / x|) *)
  fun eps_class_exists_iff bphi =
    let
      val (x, phi) = parts bphi
      val t = CEpsClass bphi
      val lhs = Ex x phi
      val sigma = Thm.SigmaAx phi t x
      val rhs = case concl sigma of EInject (HP (TpIff (l, _))) => l | _ => err "epsilon: sigma"
      val forward = use (lift [lhs] (Thm.EpsClassAx bphi)) (hyp [lhs] lhs)
      val backward = exI lhs t (fwd (lift [rhs] sigma) (hyp [rhs] rhs))
    in DefGen.iff_intro (impI forward) (impI backward) end

  (* |- (forall x. A) <-> A(|epsC x. ~A / x|) *)
  fun eps_class_forall_iff bphi =
    let
      val (x, phi) = parts bphi
      val nb = bound x (Neg phi)
      val t = CEpsClass nb
      val lhs = Fa x phi
      val sigma = Thm.SigmaAx phi t x
      val rhs = case concl sigma of EInject (HP (TpIff (l, _))) => l | _ => err "epsilon: sigma"
      val forward = bwd (lift [lhs] sigma) (allE (hyp [lhs] lhs) [t])
      val g = [rhs]
      val atT = fwd (lift g sigma) (hyp g rhs)
      fun counter notPhi =
        let
          val gn = gl_of notPhi
          val witness = exI (Ex x (Neg phi)) (EVar x) notPhi
          val chosen = use (lift gn (Thm.EpsClassAx nb)) witness
          val notAtT = fwd (lift gn (Thm.SigmaAx (Neg phi) t x)) chosen
        in botE (negE notAtT (lift gn atT)) phi end
      val byCases = cases g phi (hyp (phi :: g) phi) (counter (hyp (Neg phi :: g) (Neg phi)))
    in DefGen.iff_intro (impI forward) (impI (allI x byCases)) end

  (* the same with let x = epsC x. ... in A on the right (let_iff_subst) *)
  fun eps_class_exists_iff_let bphi = let val (x, phi) = parts bphi
    in iffTrans (eps_class_exists_iff bphi) (iffSym (LetSubst.let_iff_subst phi (CEpsClass bphi) x)) end
  fun eps_class_forall_iff_let bphi = let val (x, phi) = parts bphi
    in iffTrans (eps_class_forall_iff bphi)
                (iffSym (LetSubst.let_iff_subst phi (CEpsClass (bound x (Neg phi))) x)) end

  local
    val P = EVar vP
    fun inP x = bound x (In (EVar x) P)
  in
    val thm_exists_via_epsilon = DefGen.verify "thm_exists_via_epsilon" (allI vP (eps_exists_iff (inP vx)))
    val thm_forall_via_epsilon = DefGen.verify "thm_forall_via_epsilon" (allI vP (eps_forall_iff (inP vx)))
    (* the generators on a formula that is not a membership: A(x) = (x c= P) *)
    val lem_epsilon_generators_on_subclass =
      DefGen.verify "lem_epsilon_generators_on_subclass"
        (allI vP (andI (eps_exists_iff (bound vx (Sub (EVar vx) P)))
                       (eps_forall_iff (bound vx (Sub (EVar vx) P)))))
    val lem_epsilon_quantifiers_by_explicit_substitution =
      DefGen.verify "lem_epsilon_quantifiers_by_explicit_substitution"
        (allI vP (andI (eps_exists_iff_esubst (inP vx)) (eps_forall_iff_esubst (inP vx))))
    (* over classes: A(x) = (x c= P), a property that proper classes can have *)
    fun subP x = bound x (Sub (EVar x) P)
    val thm_exists_via_class_epsilon =
      DefGen.verify "thm_exists_via_class_epsilon" (allI vP (eps_class_exists_iff (subP vx)))
    val thm_forall_via_class_epsilon =
      DefGen.verify "thm_forall_via_class_epsilon" (allI vP (eps_class_forall_iff (subP vx)))
    val lem_class_epsilon_quantifiers_by_let =
      DefGen.verify "lem_class_epsilon_quantifiers_by_let"
        (allI vP (andI (eps_class_exists_iff_let (subP vx)) (eps_class_forall_iff_let (subP vx))))
    val lem_epsilon_quantifiers_by_let =
      DefGen.verify "lem_epsilon_quantifiers_by_let"
        (allI vP (andI (eps_exists_iff_let (inP vx)) (eps_forall_iff_let (inP vx))))
  end
end;
