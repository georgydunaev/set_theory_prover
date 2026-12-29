(**
  program/mktd1/library/class_equality.ML

  Reflexivity, symmetry and transitivity of class equality:
    thm_eq_refl   forall X. X = X
    thm_eq_sym    forall X Z. (X = Z) -> (Z = X)
    thm_eq_trans  forall X Y Z. ((X = Y) /\ (Y = Z)) -> (X = Z)
  from def_class_eq, def_subclass (with LeftInSound) and axm_equal_elements (with RightInSound).

  [WHY] Definitions such as Succ occur inside other definitions: the derived
  equality substitution mktd1/library/eq_subst.ML needs these three lemmas, and definitions in
  mktd1/library/universe_definitions.ML (isLimitOrd, isVStageSequence, SetRankLaws) now need equality
  substitution to give their proofs the expanded form of a definiens. The proofs were in the
  hierarchy block of universe_definitions.ML (steps 1, 2 and 7); they moved here unchanged so
  that eq_subst.ML can be loaded before universe_definitions.ML.
**)
use "mktd1/library/def_generators.ML";
val (thm_eq_refl, thm_eq_sym, thm_eq_trans) =
  let
    open GlobVar
    open ThmWithPrf
    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm = impl_to_infer (iff_elim_right_I th_iff)
    fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) v v TClass th_impl
      end
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      let
        val fm_body =
          case Thm.Stmt_Expression th_body of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_direct: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_body) v v TClass th_body
      end

    (* Symmetry *)
    val fm_X_eq_Z_sym = Eq ctX ctZ
    val c_X_eq_Z_sym = ctx1 fm_X_eq_Z_sym
    val th_xz_unf =
      def_to_elim
        (Weak c_X_eq_Z_sym (inst (lo_class ctZ) (inst (lo_class ctX) (Thm.EqDef vA vB))))
        (Ident Fau fm_X_eq_Z_sym)
    val th_zx_eq =
      def_to_intro
        (Weak c_X_eq_Z_sym (inst (lo_class ctX) (inst (lo_class ctZ) (Thm.EqDef vA vB))))
        (AndR (and_elim2_I th_xz_unf) (and_elim1_I th_xz_unf))
    val th_eq_sym = close_forall_direct vX (close_forall vZ th_zx_eq)

    (* Transitivity *)
    val fm_X_eq_Y = Eq ctX ctY
    val fm_Y_eq_Z = Eq ctY ctZ
    val fm_eq_tr_hyp = And fm_X_eq_Y fm_Y_eq_Z
    val c_eq_tr = ctx1 fm_eq_tr_hyp
    val th_eqtr_id = Ident Fau fm_eq_tr_hyp
    val th_eqtr_xy = and_elim1_I th_eqtr_id
    val th_eqtr_yz = and_elim2_I th_eqtr_id
    val th_lis_yz = inst (lo_class ctZ) (inst (lo_class ctY) (LeftInSound vA vB vx))
    val th_eqtr_fa_x = MP th_eqtr_yz (Weak c_eq_tr th_lis_yz)
    val th_lis_xy = inst (lo_class ctY) (inst (lo_class ctX) (LeftInSound vA vB vx))
    val th_eqtr_fa_xy = MP th_eqtr_xy (Weak c_eq_tr th_lis_xy)
    val fm_a_in_X = In cta ctX
    val th_aX_in_X = InCtx c_eq_tr (Ident Fau fm_a_in_X)
    val th_aX_in_Y =
      def_to_elim (inst (lo_class cta) (Weak (ctx1 fm_a_in_X) th_eqtr_fa_xy)) th_aX_in_X
    val th_aX_in_Z =
      def_to_elim (inst (lo_class cta) (Weak (ctx1 fm_a_in_X) th_eqtr_fa_x)) th_aX_in_Y
    val th_eqtr_X_sub_Z =
      def_to_intro
        (Weak c_eq_tr (inst (lo_class ctZ) (inst (lo_class ctX) (Thm.SubDef vA vB va))))
        (close_forall va th_aX_in_Z)
    val fm_a_in_Z = In cta ctZ
    val th_aZ_in_Z = InCtx c_eq_tr (Ident Fau fm_a_in_Z)
    val th_aZ_in_Y =
      def_to_intro (inst (lo_class cta) (Weak (ctx1 fm_a_in_Z) th_eqtr_fa_x)) th_aZ_in_Z
    val th_aZ_in_X =
      def_to_intro (inst (lo_class cta) (Weak (ctx1 fm_a_in_Z) th_eqtr_fa_xy)) th_aZ_in_Y
    val th_eqtr_Z_sub_X =
      def_to_intro
        (Weak c_eq_tr (inst (lo_class ctX) (inst (lo_class ctZ) (Thm.SubDef vA vB va))))
        (close_forall va th_aZ_in_X)
    val th_eqtr_X_eq_Z =
      def_to_intro
        (Weak c_eq_tr (inst (lo_class ctZ) (inst (lo_class ctX) (Thm.EqDef vA vB))))
        (AndR th_eqtr_X_sub_Z th_eqtr_Z_sub_X)
    val th_eq_trans =
      close_forall_direct vX (close_forall_direct vY (close_forall vZ th_eqtr_X_eq_Z))

    (* Reflexivity *)
    val th_X_sub_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.SubDef vX vY va)))
        (close_forall va (Ident Fau (In cta ctX)))
    val th_X_eq_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.EqDef vA vB)))
        (AndR th_X_sub_X th_X_sub_X)
    val th_eq_refl = close_forall_direct vX th_X_eq_X
  in
    (th_eq_refl, th_eq_sym, th_eq_trans)
  end;

(* named, so that later proofs cite them instead of holding a copy of the proof (#8448) *)
val thm_eq_refl = DefGen.verify "lem_class_equality_reflexive" thm_eq_refl;
val thm_eq_sym = DefGen.verify "lem_class_equality_symmetric" thm_eq_sym;
val thm_eq_trans = DefGen.verify "lem_class_equality_transitive" thm_eq_trans;
