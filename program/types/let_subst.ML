(**
  program/types/let_subst.ML

  The four let/substitution constructs of MKTD1 (operator decision 2026-11-26, FACTBOOK section 4):

    construct                notation             kind                     meaning
    explicit substitution    e(|t/x|)             node ESubst              SigmaAx:  phi(|t/x|) <-> phi[t/x]
    implicit substitution    e[t/x]               computed (no node)       04_subst.ML simSubst
    explicit let-binder      let x = t in e       node ELet (binder)       ZetaAx:   (let x = t in phi) <-> exists x (x = t /\ phi)
    implicit let-binder      e where x = t        computed (no node)       the right-hand side of ZetaAx, built at once

  (In the .ML sources (| |) stands for the white parentheses U+2987/U+2988.)

  [WHY] "Explicit" constructs stay in the term until a kernel rule (SigmaAx, ZetaAx and their
  class versions) removes them; "implicit" ones are carried out when the term is built, so no
  rule is needed. Substitution puts t into the syntax; let binds x to the value of t. The two
  agree on object-level formulas (let_iff_subst below); inside quotations implicit
  substitution is refused by the kernel, while the let form remains meaningful.

  Trust: no new rules here. Everything is built with ThmWithPrf rules; the examples and the
  derived theorem are checked when this file is loaded.
**)

structure LetSubst =
struct
  local
    open GlobVar
    fun lo (t: Class.Expression) : Large.Obj.Expression = EInject (HLO (VClass t))
    fun hp p = EInject (HP p)
    fun ctx1 f = Ctx_EQuote (XCtx [f])
    fun fm_of (th: Thm) : Truth.Expression =
      case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f
      | _ => raise Fail "LetSubst: unexpected statement shape"
    fun free_in_class (v: Variable) (t: Class.Expression) : bool =
      Class.Expression.isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) t
    (* [a] |- c  from  |- a --> b  and  |- b --> c, discharged to |- a --> c *)
    fun imp_trans (a: Truth.Expression) (ab: Thm) (bc: Thm) : Thm =
      let
        val c = ctx1 a
      in
        ImplR (MP (MP (Ident Fau a) (Weak c ab)) (Weak c bc))
      end
    fun iff_parts (th: Thm) : Thm * Thm = (iff_elim_right_I th, iff_elim_left_I th)
    fun iff_lhs_rhs (th: Thm) : Truth.Expression * Truth.Expression =
      case fm_of th of
        EInject (HP (TpIff (p, q))) => (p, q)
      | _ => raise Fail "LetSubst: expected an equivalence"
  in
    exception LetSubstError of string

    (* ---------- implicit substitution: e[t/x], computed now ---------- *)
    fun subst_fm (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Truth.Expression =
      case Truth_Expression_subst (lo t) Nat.zero x phi of
        SOME p => p
      | NONE => raise LetSubstError "subst_fm: substitution would capture or enter a quotation"

    fun subst_class (a: Class.Expression) (t: Class.Expression) (x: Variable) : Class.Expression =
      case Class.Expression.simSubst (ssz_cons [] [RSubst (x, lo t)] Nat.zero) a of
        SOME b => b
      | NONE => raise LetSubstError "subst_class: substitution would capture or enter a quotation"

    (* ---------- explicit substitution: e(|t/x|), a node ---------- *)
    fun esubst_fm (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Truth.Expression =
      ESubst (phi, lo t, x)
    fun esubst_class (a: Class.Expression) (t: Class.Expression) (x: Variable) : Class.Expression =
      ESubst (a, lo t, x)

    (* ---------- explicit let-binder: let x = t in e, a node ---------- *)
    fun elet_fm (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Truth.Expression =
      ELet (phi, lo t, x)
    fun elet_class (a: Class.Expression) (t: Class.Expression) (x: Variable) : Class.Expression =
      ELet (a, lo t, x)

    (* ---------- implicit let-binder: e where x = t, built at once ---------- *)
    fun where_fm (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Truth.Expression =
      if free_in_class x t then raise LetSubstError "where_fm: x occurs free in t"
      else Exis (TyVariable_id (x, TClass)) (hp (TpAnd (hp (TpEq (EVar x, t)), phi)))

    fun where_class (a: Class.Expression) (t: Class.Expression) (x: Variable) (z: Variable) : Class.Expression =
      if free_in_class x t then raise LetSubstError "where_class: x occurs free in t"
      else
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (LVariable_id z,
          Exis (TyVariable_id (x, TClass))
            (hp (TpAnd (hp (TpEq (EVar x, t)), hp (TpIn (EVar z, a))))))))))

    (* ---------- where they meet ----------
       |- (exists x, ((x = t) /\ phi)) <-> phi[t/x]     (x not free in t; phi object-level)
       By Leibniz congruence (EqSubst) in one direction and the witness t in the other. *)
    fun where_iff_subst (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Thm =
      let
        val phi' = subst_fm phi t x
        val fm_eq = hp (TpEq (EVar x, t))
        val fm_body = hp (TpAnd (fm_eq, phi))
        val fm_ex = where_fm phi t x
        (* -> : [x = t /\ phi] |- phi[t/x], then ExisL *)
        val h = Ident Fau fm_body
        val th_eq = and_elim1_I h
        val th_phi = and_elim2_I h
        val th_iff = EqSubst.eq_subst_fm [th_eq] phi phi'
        val th_phi' = MP th_phi (iff_elim_right_I th_iff)
        val th_fwd = ImplR (ExisL (Fm_EQuote fm_body) x x TClass th_phi')
        (* <- : [phi[t/x]] |- exists x, (x = t /\ phi) with witness t *)
        val th_refl = Weak (ctx1 phi') (inst (lo t) thm_eq_refl)
        val th_bwd =
          ImplR (ExisR (Fm_EQuote fm_body) (lo t) x (AndR th_refl (Ident Fau phi')))
        val _ = if fm_of th_fwd = hp (TpImpl (fm_ex, phi')) then ()
                else raise LetSubstError "where_iff_subst: unexpected forward statement"
      in
        DefGen.iff_intro th_fwd th_bwd
      end

    (* |- (let x = t in phi) <-> phi(|t/x|): the explicit let and the explicit substitution agree
       on object-level formulas (ZetaAx, where_iff_subst, SigmaAx). *)
    fun let_iff_subst (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Thm =
      let
        val (z_f, z_b) = iff_parts (Thm.ZetaAx phi t x)          (* let <-> where *)
        val (w_f, w_b) = iff_parts (where_iff_subst phi t x)     (* where <-> phi[t/x] *)
        val (s_f, s_b) = iff_parts (Thm.SigmaAx phi t x)         (* phi(|t/x|) <-> phi[t/x] *)
        val (e_let, _) = iff_lhs_rhs (Thm.ZetaAx phi t x)
        val (e_sub, e_impl) = iff_lhs_rhs (Thm.SigmaAx phi t x)
        val e_where = where_fm phi t x
        val fwd = imp_trans e_let z_f (imp_trans e_where w_f s_b)
        val bwd = imp_trans e_sub s_f (imp_trans e_impl w_b z_b)
      in
        DefGen.iff_intro fwd bwd
      end

    (* ---------- examples, checked at load time ---------- *)
    val e_x_in_omega = In ctx eOmega
    (* (x in omega)(|emptyset/x|) <-> (emptyset in omega) *)
    val thm_sigma_example = Thm.SigmaAx e_x_in_omega eEmptySet vx
    (* {x}(|emptyset/x|) = {emptyset} *)
    val thm_sigma_class_example = Thm.SigmaClassAx (EInject (HC (CpSingleton ctx))) eEmptySet vx
    (* (let x = emptyset in x in omega) <-> exists x, ((x = emptyset) /\ (x in omega)) *)
    val thm_zeta_example = Thm.ZetaAx e_x_in_omega eEmptySet vx
    (* (let x = emptyset in {x}) = {z | exists x, ((x = emptyset) /\ (z in {x}))} *)
    val thm_zeta_class_example = Thm.ZetaClassAx (EInject (HC (CpSingleton ctx))) eEmptySet vx vz
    (* (let x = emptyset in x in omega) <-> (x in omega)(|emptyset/x|) *)
    val thm_let_iff_subst_example = let_iff_subst e_x_in_omega eEmptySet vx

    val all_examples =
      [thm_sigma_example, thm_sigma_class_example, thm_zeta_example, thm_zeta_class_example,
       thm_let_iff_subst_example]
  end
end;

(* Re-check every example with Thm.checkPipeline and Thm.slow_check. *)
val _ = List.app (fn th => verify_meta_or_incompleteness_opt_prf (SOME th)) LetSubst.all_examples;
