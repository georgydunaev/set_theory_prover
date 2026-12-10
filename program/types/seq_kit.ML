(**
  program/types/seq_kit.ML

  SeqKit: small derived-rule toolkit for MKTD1 sequent proofs in the library (natural-deduction
  style wrappers around the kernel rules of newchecker/05_rules.ML).  Untrusted convenience code:
  every function returns a Thm built only through ThmWithPrf, so the kernel checks each step.
  Used by types/omega_cardinal.ML (3.67 thm_omega_cardinal) and types/family_models.ML (3.40 thm_sigma_model, 3.41 thm_pi_predicate_model).

  Conventions (kernel facts the helpers rely on):
  - contexts are hypothesis lists with the newest hypothesis first; ImplR (impI), NegR (negI)
    and ExisL (exE) discharge the head;
  - MP needs identical contexts, so binary helpers lift the shorter context with Weak/InCtx;
  - formula equality is syntactic (no alpha-equivalence): bound-variable names must match.
**)

local
  open GlobVar
  open ThmWithPrf
in
structure SeqKit =
struct

  open SeqKitBase

  val eq_sym_l = EqSubst.freshen thm_eq_sym
  val eq_trans_l = EqSubst.freshen thm_eq_trans
  fun eqSym th = let val (a, b) = dest_eq (concl th) in use (allE eq_sym_l [a, b]) th end
  fun eqTrans th1 th2 =
    let val (a, b) = dest_eq (concl th1) val (_, c) = dest_eq (concl th2)
    in use (allE eq_trans_l [a, b, c]) (andI th1 th2) end
  fun eqRefl gl t = lift gl (allE thm_eq_refl [t])
  (* gl |- a = b,  gl |- p  ==>  gl |- q   (q is p with some occurrences of a replaced by b) *)
  fun rw thEq q th = fwd (EqSubst.eq_subst_fm [thEq] (concl th) q) th

  val in_imp_set_l = EqSubst.freshen thm_in_imp_set
  fun in_set thIn = let val (t, X) = dest_in (concl thIn) in use (allE in_imp_set_l [t, X]) thIn end

  (* ---------------- terms ---------------- *)
  val om = eOmega
  val on = EInject (CHOn)
  val emp = EInject (CHEmptySet)
  fun sng t = EInject (CHSingleton t)
  fun succ t = EInject (CHBinUnion (t, sng t))
  fun ordP t = EInject (HPOrd t)
  fun Fa v f = Fora (TyVariable_id (v, TClass)) f
  fun Ex v f = Exis (TyVariable_id (v, TClass)) f
  fun up (t1, t2) = EInject (CHUPair (t1, t2))
  fun pr (t1, t2) = EInject (CHOPair (t1, t2))

  (* gl |- t in {w | phi}  <->  ((t set) /\ phi[t/w]) for a literal comprehension term *)
  fun kappa_iff K t =
    case K of
        EInject (HC (CpKappa (b as Fm_TyBound_id (TyBound_id (TyVariable_id (wv, _), _))))) =>
          allE (allI wv (ComprAx b)) [t]
      | _ => err "kappa_iff"
end
end;
