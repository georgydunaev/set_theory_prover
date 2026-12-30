(* Induction on a transitive class. *)
use "mktd1/library/checked_twice.ML";
use "mktd1/library/binary_intersection.ML";
use "mktd1/library/power_and_union_members.ML";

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
    val th_in_power_iff_PX =
      close_forall_direct vP
        (close_forall_direct vx
          (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))
    (* ---------------------------------------------------------------------- *)
    (* 6. thm_transitive_class_induction:                                   *)
    (*    forall K A, ((isTransClass(K) /\ ((K n Pow(A)) c= A)) -> (K c= A))            *)
    (*    Proved via EpsIndAx on W = { x : Class | (x in K) -> (x in A) }!    *)
    (* ---------------------------------------------------------------------- *)
    val ePowA = EInject (CHPower ctA)
    val eKnPowA = EInject (CHBinInter (ctK, ePowA))
    val fm_K_tr = EInject (HPTrans ctK)
    val fm_ind_step = Sub eKnPowA ctA
    val fm_tci_hyp = And fm_K_tr fm_ind_step
    val c_tci = ctx1 fm_tci_hyp
    val th_tci_id = Ident Fau fm_tci_hyp
    val th_tci_K_tr = and_elim1_I th_tci_id
    val th_tci_step = and_elim2_I th_tci_id
    val fm_x_in_K = In ctx ctK
    val fm_u_K_imp_A = Impl (In ctu ctK) (In ctu ctA)
    val b_W = (ClassBound vu fm_u_K_imp_A)
    val eW = CKappa (b_W)
    val ePowW = EInject (CHPower eW)
    val th_u_in_W_iff = close_forall_direct vu (ComprIff b_W)
    (* Show Pow(W) c= W in context c_tci *)
    val fm_x_in_PowW = In ctx ePowW
    val c_xK_PowW_tci = Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_x_in_PowW, fm_tci_hyp])
    val th_tci1_x_in_K =
      InCtx (Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowW, fm_tci_hyp])) (Ident Fau fm_x_in_K)
    val th_tci1_x_in_PowW =
      Weak (ctx1 fm_x_in_K) (InCtx c_tci (Ident Fau fm_x_in_PowW))
    val th_tci1_x_set_sub_W =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctx) (inst (lo_class eW) th_in_power_iff_PX)))
        th_tci1_x_in_PowW
    val th_tci1_x_set = and_elim1_I th_tci1_x_set_sub_W
    val th_tci1_x_sub_W = and_elim2_I th_tci1_x_set_sub_W
    val th_tci1_x_sub_W_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class eW) (inst (lo_class ctx) (Thm.SubDef vP vQ vy))))
        th_tci1_x_sub_W
    val th_tci1_K_tr_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctK) (Thm.TransDef vP vQ)))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_x_in_PowW])) th_tci_K_tr)
    val th_tci1_x_sub_K = MP th_tci1_x_in_K (inst (lo_class ctx) th_tci1_K_tr_unf)
    val th_tci1_x_sub_K_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctK) (inst (lo_class ctx) (Thm.SubDef vP vQ vy))))
        th_tci1_x_sub_K
    (* Show x c= A: for any y in x, y in K and y in W, so y in A *)
    val fm_y_in_x = In cty ctx
    val c_y_xK_PowW_tci = Ctx_EQuote (XCtx_of_formulas [fm_y_in_x, fm_x_in_K, fm_x_in_PowW, fm_tci_hyp])
    val th_tciy_in_x = InCtx c_xK_PowW_tci (Ident Fau fm_y_in_x)
    val th_tciy_in_K =
      MP th_tciy_in_x (Weak (ctx1 fm_y_in_x) (inst (lo_class cty) th_tci1_x_sub_K_unf))
    val th_tciy_in_W =
      MP th_tciy_in_x (Weak (ctx1 fm_y_in_x) (inst (lo_class cty) th_tci1_x_sub_W_unf))
    val th_tciy_K_imp_A =
      and_elim2_I
        (def_to_elim (Weak c_y_xK_PowW_tci (inst (lo_class cty) th_u_in_W_iff)) th_tciy_in_W)
    val th_tciy_in_A = MP th_tciy_in_K th_tciy_K_imp_A
    val th_tci1_x_sub_A =
      def_to_intro
        (Weak c_xK_PowW_tci (inst (lo_class ctA) (inst (lo_class ctx) (Thm.SubDef vP vQ vy))))
        (close_forall vy th_tciy_in_A)
    val th_tci1_x_in_PowA =
      def_to_intro
        (Weak c_xK_PowW_tci (inst (lo_class ctx) (inst (lo_class ctA) th_in_power_iff_PX)))
        (AndR th_tci1_x_set th_tci1_x_sub_A)
    val th_tci1_x_in_KnPowA =
      def_to_intro
        (Weak c_xK_PowW_tci (bininter_iff_at ctK ePowA ctx))
        (AndR th_tci1_x_in_K th_tci1_x_in_PowA)
    val th_tci1_step_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctA) (inst (lo_class eKnPowA) (Thm.SubDef vP vQ vx))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_x_in_PowW])) th_tci_step)
    val th_tci1_x_in_A =
      MP th_tci1_x_in_KnPowA (inst (lo_class ctx) th_tci1_step_unf)
    val th_tci_PowW_imp_K_imp_A = ImplR th_tci1_x_in_A
    val c_PowW_tci = Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowW, fm_tci_hyp])
    val th_tci_PowW_x_set =
      in_to_set ctx ePowW (InCtx c_tci (Ident Fau fm_x_in_PowW))
    val th_tci_PowW_x_in_W =
      def_to_intro
        (Weak c_PowW_tci (inst (lo_class ctx) th_u_in_W_iff))
        (AndR th_tci_PowW_x_set th_tci_PowW_imp_K_imp_A)
    val th_tci_PowW_sub_W =
      def_to_intro
        (Weak c_tci (inst (lo_class eW) (inst (lo_class ePowW) (Thm.SubDef vP vQ vx))))
        (close_forall vx th_tci_PowW_x_in_W)
    (* Apply EpsIndAx(W): (Pow(W) c= W) -> (V c= W) *)
    val th_tci_V_sub_W =
      MP th_tci_PowW_sub_W (Weak c_tci (EpsIndAx eW))
    val th_tci_V_sub_W_unf =
      def_to_elim
        (Weak c_tci (inst (lo_class eW) (inst (lo_class eSets) (Thm.SubDef vP vQ vx))))
        th_tci_V_sub_W
    (* Conclude K c= A: for any x in K, x is a set, so x in V, hence x in W, hence x in A *)
    val c_xK_tci = Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_tci_hyp])
    val th_tcik_in_K = InCtx c_tci (Ident Fau fm_x_in_K)
    val th_tcik_x_set = in_to_set ctx ctK th_tcik_in_K
    val th_tcik_x_in_V =
      MP th_tcik_x_set
         (Weak c_xK_tci (inst (lo_class ctx) thm_set_in_universal_class))
    val th_tcik_x_in_W =
      MP th_tcik_x_in_V (Weak (ctx1 fm_x_in_K) (inst (lo_class ctx) th_tci_V_sub_W_unf))
    val th_tcik_K_imp_A =
      and_elim2_I
        (def_to_elim (Weak c_xK_tci (inst (lo_class ctx) th_u_in_W_iff)) th_tcik_x_in_W)
    val th_tcik_x_in_A = MP th_tcik_in_K th_tcik_K_imp_A
    val th_tci_K_sub_A =
      def_to_intro
        (Weak c_tci (inst (lo_class ctA) (inst (lo_class ctK) (Thm.SubDef vP vQ vx))))
        (close_forall vx th_tcik_x_in_A)
    val th_3_71_tci =
      close_forall_direct vK (close_forall vA th_tci_K_sub_A)
in
val thm_3_71_transitive_class_induction = th_3_71_tci;
end;

val thm_3_71_transitive_class_induction = Thm.name_theorem "thm_transitive_class_induction" thm_3_71_transitive_class_induction;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of class_induction.ML is not proved again")
  [thm_3_71_transitive_class_induction];
