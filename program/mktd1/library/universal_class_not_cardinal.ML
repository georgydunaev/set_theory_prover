(* V is no cardinal. *)
use "mktd1/library/universal_class_closure.ML";
use "mktd1/library/universe_ordinals.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_bininter_iff_PQ =
      let
        val th1 = inst (lo_class ctP) thm_in_bininter_iff
        val th2 = inst (lo_class ctQ) th1
        val th3 = inst (lo_class ctz) th2
      in
        close_forall_direct vP (close_forall_direct vQ (close_forall_direct vz th3))
      end
    fun bininter_iff_at (t1: Class.Expression) (t2: Class.Expression) (tx: Class.Expression) : Thm =
      inst (lo_class tx) (inst (lo_class t2) (inst (lo_class t1) th_bininter_iff_PQ))
    val e_sng_a = EInject (CHSingleton cta)
    val th_emp_sub_omega = inst (lo_class eOmega) thm_emptyset_subclass_all
    val th_emp_set =
      MP (AndR th_emp_sub_omega (OmegaSetAx ()))
         (inst (lo_class eOmega) (inst (lo_class eEmptySet) (HeredityAx vA vB)))
    val fm_x_in_sng_a = In ctx e_sng_a
    val b_sng_a = (ClassBound vx (Eq ctx cta))
    val eK_sng_a = CKappa (b_sng_a)
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef va vx)
    val th_lis_sng_a =
      inst (lo_class eK_sng_a) (inst (lo_class e_sng_a) (LeftInSound vX vY vz))
    val th_x_in_sng_a_iff_k = inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_k_sng_a_iff = ComprIff b_sng_a
    (* ---------------------------------------------------------------------- *)
    (* 5. thm_universal_class_not_cardinal: ~(V cardinal)                    *)
    (*    Proved from first principles via c1 = {0}, c2 = {{0}}:              *)
    (*    c2 in V, ~isTransClass(c2), hence ~(c2 in ON), whereas |K| c= ON for all K.   *)
    (* ---------------------------------------------------------------------- *)
    val th_sng_intro_ax =
      let
        val fm_set_and_eq = And (Set ctx) (Eq ctx cta)
        val c_se = ctx1 fm_set_and_eq
        val th_in_k = def_to_intro (Weak c_se th_x_in_k_sng_a_iff) (Ident Fau fm_set_and_eq)
        val th_in_sng = def_to_intro (Weak c_se th_x_in_sng_a_iff_k) th_in_k
      in
        close_forall_direct va (close_forall vx th_in_sng)
      end
    val th_sng_elim_ax =
      let
        val c_in = ctx1 fm_x_in_sng_a
        val th_in_k = def_to_elim (Weak c_in th_x_in_sng_a_iff_k) (Ident Fau fm_x_in_sng_a)
        val th_eq = and_elim2_I (def_to_elim (Weak c_in th_x_in_k_sng_a_iff) th_in_k)
      in
        close_forall_direct va (close_forall vx th_eq)
      end
    val e_c1 = EInject (CHSingleton eEmptySet)
    val e_c2 = EInject (CHSingleton e_c1)
    val th_emp_in_V =
      MP th_emp_set (inst (lo_class eEmptySet) thm_set_in_universal_class)
    val th_c1_in_V =
      and_elim1_I
        (MP (AndR (v_universe_lemma_6_pairful ()) th_emp_in_V)
            (inst (lo_class eEmptySet) (inst (lo_class eSets) thm_step1b_singleton_and_step_pair_in_u)))
    val th_c1_set = in_to_set e_c1 eSets th_c1_in_V
    val th_c2_in_V =
      and_elim1_I
        (MP (AndR (v_universe_lemma_6_pairful ()) th_c1_in_V)
            (inst (lo_class e_c1) (inst (lo_class eSets) thm_step1b_singleton_and_step_pair_in_u)))
    val th_emp_in_c1 =
      MP (AndR th_emp_set (inst (lo_class eEmptySet) thm_eq_refl))
         (inst (lo_class eEmptySet) (inst (lo_class eEmptySet) th_sng_intro_ax))
    val th_c1_in_c2 =
      MP (AndR th_c1_set (inst (lo_class e_c1) thm_eq_refl))
         (inst (lo_class e_c1) (inst (lo_class e_c1) th_sng_intro_ax))
    (* Show [c2 in ON] |- Bot *)
    val fm_c2_in_On = In e_c2 eOn
    val c_c2_On = ctx1 fm_c2_in_On
    val th_c2On_ord =
      MP (Ident Fau fm_c2_in_On)
         (Weak c_c2_On (inst (lo_class e_c2) thm_in_on_to_ordinal))
    val th_c2On_tr =
      and_elim1_I
        (def_to_elim (Weak c_c2_On (inst (lo_class e_c2) (Thm.OrdDef vA vb))) th_c2On_ord)
    val th_c2On_tr_unf =
      def_to_elim (Weak c_c2_On (inst (lo_class e_c2) (Thm.TransDef vA vb))) th_c2On_tr
    val th_c2On_c1_sub_c2 =
      MP (Weak c_c2_On th_c1_in_c2) (inst (lo_class e_c1) th_c2On_tr_unf)
    val th_c2On_c1_sub_c2_unf =
      def_to_elim
        (Weak c_c2_On (inst (lo_class e_c2) (inst (lo_class e_c1) (Thm.SubDef vP vQ vx))))
        th_c2On_c1_sub_c2
    val th_c2On_emp_in_c2 =
      MP (Weak c_c2_On th_emp_in_c1) (inst (lo_class eEmptySet) th_c2On_c1_sub_c2_unf)
    val th_c2On_emp_eq_c1 =
      MP th_c2On_emp_in_c2
         (Weak c_c2_On (inst (lo_class eEmptySet) (inst (lo_class e_c1) th_sng_elim_ax)))
    val th_c2On_c1_eq_emp =
      MP th_c2On_emp_eq_c1
         (Weak c_c2_On (inst (lo_class e_c1) (inst (lo_class eEmptySet) thm_eq_sym)))
    val th_c2On_lis =
      MP th_c2On_c1_eq_emp
         (Weak c_c2_On (inst (lo_class eEmptySet) (inst (lo_class e_c1) (LeftInSound vP vQ vz))))
    val th_c2On_emp_in_emp =
      def_to_elim (inst (lo_class eEmptySet) th_c2On_lis) (Weak c_c2_On th_emp_in_c1)
    val th_c2On_not_emp =
      Weak c_c2_On (inst (lo_class eEmptySet) thm_not_in_emptyset)
    val th_c2On_bot =
      MP th_c2On_emp_in_emp (MP th_c2On_not_emp (A9 c_c2_On (In eEmptySet eEmptySet)))
    val th_c2_in_On_to_bot = ImplR th_c2On_bot
    (* Show [|K| = V] |- Bot *)
    val eCardK = EInject (CHCard ctK)
    val fm_cardK_eq_V = Eq eCardK eSets
    val c_cardK_V = ctx1 fm_cardK_eq_V
    val th_cKV_V_eq_cardK =
      MP (Ident Fau fm_cardK_eq_V)
         (Weak c_cardK_V (inst (lo_class eSets) (inst (lo_class eCardK) thm_eq_sym)))
    val th_cKV_lis_V =
      MP th_cKV_V_eq_cardK
         (Weak c_cardK_V (inst (lo_class eCardK) (inst (lo_class eSets) (LeftInSound vP vQ vz))))
    val th_cKV_c2_in_cardK =
      def_to_elim (inst (lo_class e_c2) th_cKV_lis_V) (Weak c_cardK_V th_c2_in_V)
    val th_card_def_K = inst (lo_class ctK) (Thm.CardinalityDef vK va)
    val eCardRhsK =
      case Thm.Stmt_Expression th_card_def_K of
        EInject (HA (ApStmt (_, _, f))) =>
          (case eqParts (Fm_Unquote f) of
               SOME (_, rhs) => rhs
             | NONE => raise Fail "thm_3_67_v_not_cardinal: unexpected CardinalityDef shape")
      | _ => raise Fail "thm_3_67_v_not_cardinal: unexpected CardinalityDef shape"
    val eCardInterPart =
      case eCardRhsK of
        EInject h => (case destCHBinInter h of
                          SOME (_, r) => r
                        | NONE => raise Fail "thm_3_67_v_not_cardinal: unexpected BinInter shape")
      | _ => raise Fail "thm_3_67_v_not_cardinal: unexpected BinInter shape"
    val th_cKV_lis_rhs =
      MP (Weak c_cardK_V th_card_def_K)
         (Weak c_cardK_V (inst (lo_class eCardRhsK) (inst (lo_class eCardK) (LeftInSound vP vQ vz))))
    val th_cKV_c2_in_rhs =
      def_to_elim (inst (lo_class e_c2) th_cKV_lis_rhs) th_cKV_c2_in_cardK
    val th_cKV_c2_in_On =
      and_elim1_I
        (def_to_elim
          (Weak c_cardK_V (bininter_iff_at eOn eCardInterPart e_c2))
          th_cKV_c2_in_rhs)
    val th_cKV_bot = MP th_cKV_c2_in_On (Weak c_cardK_V th_c2_in_On_to_bot)
    val th_ex_cardK_V_to_bot =
      ImplR (ExisL (Fm_EQuote fm_cardK_eq_V) vK vK TClass th_cKV_bot)
    val fm_V_card = EInject (HPCard eSets)
    val c_V_card = ctx1 fm_V_card
    val th_Vc_ex =
      def_to_elim
        (Weak c_V_card (inst (lo_class eSets) (Thm.IsCardinalDef vC vK)))
        (Ident Fau fm_V_card)
    val th_Vc_bot = MP th_Vc_ex (Weak c_V_card th_ex_cardK_V_to_bot)
    val th_3_67_v_not_card = NegR th_Vc_bot
in
val thm_3_67_v_not_cardinal = th_3_67_v_not_card;
end;

val thm_3_67_v_not_cardinal = Thm.name_theorem "thm_universal_class_not_cardinal" thm_3_67_v_not_cardinal;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of universal_class_not_cardinal.ML is not proved again")
  [thm_3_67_v_not_cardinal];
