(**
  program/types/seq_kit.ML

  SeqKit: small derived-rule toolkit for MKTD1 sequent proofs in the library (natural-deduction
  style wrappers around the kernel rules of newchecker/05_rules.ML).  Untrusted convenience code:
  every function returns a Thm built only through ThmWithPrf, so the kernel checks each step.
  Used by types/omega_cardinal.ML (3.65) and types/family_models.ML (3.38, 3.39).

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
  exception SeqKitError of string
  fun err s = raise SeqKitError s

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
  fun dest_sub f = case f of EInject g => (case destHPSub g of SOME ab => ab | NONE => err "dest_sub") | _ => err "dest_sub"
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
  fun ordP t = EInject (HPOrd t)
  fun Fa v f = Fora (TyVariable_id (v, TClass)) f
  fun Ex v f = Exis (TyVariable_id (v, TClass)) f
  fun up (t1, t2) = EInject (HC (CpUPair (t1, t2)))
  fun pr (t1, t2) = EInject (HC (CpOPair (t1, t2)))

  (* gl |- t in {w | phi}  <->  ((t set) /\ phi[t/w]) for a literal comprehension term *)
  fun kappa_iff K t =
    case K of
        EInject (HC (CpKappa (Fm_LBound_id (b as LBound_id (LVariable_id wv, _))))) =>
          allE (allI wv (ComprAx b)) [t]
      | _ => err "kappa_iff"
end
end;
