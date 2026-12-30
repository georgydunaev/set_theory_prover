(* Members of ON and of ordinals; ON is an ordinal. *)
use "mktd1/library/members_are_sets.ML";

local
    open GlobVar
    open DefGen.SequentSteps
    val b_ord = (ClassBound vx (EInject (HPOrd ctx)))
    val kappa_ord = CKappa (b_ord)
    val th_on_def = Thm.ClassOfOrdinalsDef vx
    val th_lis_on =
      inst (lo_class kappa_ord)
        (inst (lo_class (EInject (CHOn))) (LeftInSound vX vY vz))
    val th_forall_z_on_iff = MP th_on_def th_lis_on
    val th_x_in_on_iff_kappa = inst (lo_class ctx) th_forall_z_on_iff
    val th_x_in_kappa_ord_iff = ComprIff b_ord
    val eOn = EInject (CHOn)
    val fm_x_in_on = In ctx eOn
    val fm_x_set = Set ctx
    val fm_x_ord = EInject (HPOrd ctx)
    val fm_x_set_and_ord = And fm_x_set fm_x_ord
    val c_x_in_on = ctx1 fm_x_in_on
    val c_x_set_and_ord = ctx1 fm_x_set_and_ord
    val on_s1 = def_to_elim (Weak c_x_in_on th_x_in_on_iff_kappa) (Ident Fau fm_x_in_on)
    val th_ctx_in_on_to_set_ord = def_to_elim (Weak c_x_in_on th_x_in_kappa_ord_iff) on_s1
    val th_ctx_in_on_to_set = and_elim1_I th_ctx_in_on_to_set_ord
    val th_ctx_in_on_to_ord = and_elim2_I th_ctx_in_on_to_set_ord
    val on_s2 = def_to_intro (Weak c_x_set_and_ord th_x_in_kappa_ord_iff) (Ident Fau fm_x_set_and_ord)
    val th_ctx_set_ord_to_in_on = def_to_intro (Weak c_x_set_and_ord th_x_in_on_iff_kappa) on_s2
    val th_x_in_on_iff =
      DefGen.iff_intro
        (ImplR th_ctx_in_on_to_set_ord)
        (ImplR th_ctx_set_ord_to_in_on)
    val th_fa_in_on_iff = close_forall_direct vx th_x_in_on_iff
    val th_fa_in_on_to_set = close_forall vx th_ctx_in_on_to_set
    val th_fa_in_on_to_ord = close_forall vx th_ctx_in_on_to_ord
    val th_fa_set_ord_to_in_on = close_forall vx th_ctx_set_ord_to_in_on
    (* Element of an ordinal is an ordinal:
       forall (B:Class) (a:Class), (((B ordinal) /\ (a in B)) -> (a ordinal)) *)
    val fm_B_ord = EInject (HPOrd ctB)
    val fm_a_in_B = In cta ctB
    val fm_B_ord_and_a_in_B = And fm_B_ord fm_a_in_B
    val c_Ba = ctx1 fm_B_ord_and_a_in_B
    val th_hyp_Ba = Ident Fau fm_B_ord_and_a_in_B
    val th_ctx_B_ord = and_elim1_I th_hyp_Ba
    val th_ctx_a_in_B = and_elim2_I th_hyp_Ba
    val th_B_ord_unf =
      def_to_elim (Weak c_Ba (inst (lo_class ctB) (Thm.OrdDef vA vX))) th_ctx_B_ord
    val th_ctx_B_tr = and_elim1_I th_B_ord_unf
    val th_ctx_B_el_tr = and_elim2_I th_B_ord_unf
    val th_ctx_a_tr = MP th_ctx_a_in_B (inst (lo_class cta) th_ctx_B_el_tr)
    val th_B_tr_unf =
      def_to_elim (Weak c_Ba (inst (lo_class ctB) (Thm.TransDef vA vX))) th_ctx_B_tr
    val th_ctx_a_sub_B = MP th_ctx_a_in_B (inst (lo_class cta) th_B_tr_unf)
    val th_a_sub_B_unf =
      def_to_elim
        (Weak c_Ba (inst (lo_class ctB) (inst (lo_class cta) (Thm.SubDef vX vY vz))))
        th_ctx_a_sub_B
    val fm_z_in_a = In ctz cta
    val th_z_in_a = InCtx c_Ba (Ident Fau fm_z_in_a)
    val th_z_in_B = MP th_z_in_a (Weak (ctx1 fm_z_in_a) (inst (lo_class ctz) th_a_sub_B_unf))
    val th_z_tr = MP th_z_in_B (Weak (ctx1 fm_z_in_a) (inst (lo_class ctz) th_ctx_B_el_tr))
    val th_fa_z_in_a_to_tr = close_forall vz th_z_tr
    val th_ctx_a_ord =
      def_to_intro
        (Weak c_Ba (inst (lo_class cta) (Thm.OrdDef vA vz)))
        (AndR th_ctx_a_tr th_fa_z_in_a_to_tr)
    val th_fa_elem_of_ord_is_ord =
      close_forall_direct vB (close_forall va th_ctx_a_ord)
    (* thm_ordinals_is_ordinal: (ON transitive) and (ON ordinal) *)
    val fm_B_in_On = In ctB eOn
    val c_aB_On = Ctx_EQuote (XCtx_of_formulas [fm_a_in_B, fm_B_in_On])
    val th_aB_a_in_B = InCtx (ctx1 fm_B_in_On) (Ident Fau fm_a_in_B)
    val th_aB_B_in_On = Weak (ctx1 fm_a_in_B) (Ident Fau fm_B_in_On)
    val th_aB_B_ord =
      MP th_aB_B_in_On (Weak c_aB_On (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_aB_a_ord =
      MP (AndR th_aB_B_ord th_aB_a_in_B)
         (Weak c_aB_On (inst (lo_class cta) (inst (lo_class ctB) th_fa_elem_of_ord_is_ord)))
    val th_aB_a_set = in_to_set cta ctB th_aB_a_in_B
    val th_aB_a_in_On =
      MP (AndR th_aB_a_set th_aB_a_ord)
         (Weak c_aB_On (inst (lo_class cta) th_fa_set_ord_to_in_on))
    val th_B_in_On_to_fa_a = close_forall va th_aB_a_in_On
    val th_B_in_On_to_sub =
      def_to_intro
        (Weak (ctx1 fm_B_in_On) (inst (lo_class eOn) (inst (lo_class ctB) (Thm.SubDef vX vY va))))
        th_B_in_On_to_fa_a
    val th_fa_B_in_On_to_sub = close_forall vB th_B_in_On_to_sub
    val th_on_trans =
      def_to_intro (inst (lo_class eOn) (Thm.TransDef vA vB)) th_fa_B_in_On_to_sub
    val th_B_in_On_ord =
      MP (Ident Fau fm_B_in_On)
         (Weak (ctx1 fm_B_in_On) (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_B_in_On_tr =
      and_elim1_I
        (def_to_elim
          (Weak (ctx1 fm_B_in_On) (inst (lo_class ctB) (Thm.OrdDef vA vX)))
          th_B_in_On_ord)
    val th_fa_B_in_On_tr = close_forall vB th_B_in_On_tr
    val th_on_ord =
      def_to_intro
        (inst (lo_class eOn) (Thm.OrdDef vA vB))
        (AndR th_on_trans th_fa_B_in_On_tr)
in
val thm_in_on_iff = th_fa_in_on_iff;
val thm_in_on_to_set = th_fa_in_on_to_set;
val thm_in_on_to_ordinal = th_fa_in_on_to_ord;
val thm_set_ord_to_in_on = th_fa_set_ord_to_in_on;
val thm_elem_of_ordinal_is_ordinal = th_fa_elem_of_ord_is_ord;
val thm_on_is_transitive = th_on_trans;
val thm_on_is_ordinal = th_on_ord;
end;

val thm_in_on_to_set = DefGen.verify "lem_member_of_ordinals_is_set" thm_in_on_to_set;
val thm_in_on_to_ordinal = DefGen.verify "lem_member_of_ordinals_is_ordinal" thm_in_on_to_ordinal;
val thm_set_ord_to_in_on = DefGen.verify "lem_set_ordinal_in_ordinals" thm_set_ord_to_in_on;
val thm_elem_of_ordinal_is_ordinal = DefGen.verify "lem_member_of_ordinal_is_ordinal" thm_elem_of_ordinal_is_ordinal;
val thm_on_is_transitive = DefGen.verify "lem_ordinals_transitive" thm_on_is_transitive;
val thm_on_is_ordinal = Thm.name_theorem "thm_ordinals_is_ordinal" thm_on_is_ordinal;  (* #8220: cited by name *)

val () = List.app (fn (name, th) => DefGen.cite_as name th)
  [("thm_elem_of_ordinal_is_ordinal", thm_elem_of_ordinal_is_ordinal),
   ("thm_set_ord_to_in_on", thm_set_ord_to_in_on),
   ("thm_in_on_to_ordinal", thm_in_on_to_ordinal)];
