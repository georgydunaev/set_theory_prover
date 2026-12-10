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
  end
end;
