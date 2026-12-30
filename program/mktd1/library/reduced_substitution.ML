(* Substitution inside the theory: SubstVar(t, x, v) is t if v = x, and v otherwise.
    It is defined by comprehension: SubstVar(t, x, v) = {u | (v = x and u in t) or (v not = x and u in v)}. *)
use "mktd1/library/class_equality.ML";
use "mktd1/library/checked_twice.ML";
use "mktd1/theories/binary_intersection.mktd1";
use "mktd1/theories/mktd1_reader.ML";

fun eSubstVar (t: Class.Expression, x: Class.Expression, v: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ("SubstVar", false, [
    EInject (HLO (VClass t)),
    EInject (HLO (VClass x)),
    EInject (HLO (VClass v))
  ])));

val def_reduced_var_subst_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_reduced_var_subst",
      params = [vt, vx, vv],
      extra_bound = [vu],
      lhs = fn [t, x, v] => eSubstVar (t, x, v)
             | _ => raise (excErr "def_reduced_var_subst: arity mismatch"),
      rhs = fn [t, x, v] => (fn [u] =>
        CKappa (ClassBound u (Or (And (Eq v x) (In (EVar u) t))
             (And (Neg (Eq v x)) (In (EVar u) v))))
       | _ => raise (excErr "def_reduced_var_subst: extra_bound mismatch"))
       | _ => raise (excErr "def_reduced_var_subst: params mismatch")
    }
  end;

val (
  thm_def_reduced_var_subst,
  thm_reduced_var_subst_hit,
  thm_reduced_var_subst_miss,
  thm_reduced_var_subst_laws,
  thm_reduced_var_subst_idempotent_self,
  thm_reduced_var_subst_chain_same_var,
  thm_unary_inter_subclass_bininter
) =
  let
    open GlobVar
    open ThmWithPrf

    open DefGen.SequentSteps

    val th_def_sv = Thm.PedestalDef def_reduced_var_subst_cert [vt, vx, vv, vu]
    val eSV = eSubstVar (ctt, ctx, ctv)
    val fm_v_eq_x = Eq ctv ctx
    val fm_v_neq_x = Neg fm_v_eq_x
    val fm_u_in_t = In ctu ctt
    val fm_u_in_v = In ctu ctv
    val fm_sv_br1 = And fm_v_eq_x fm_u_in_t
    val fm_sv_br2 = And fm_v_neq_x fm_u_in_v
    val fm_sv_body = Or fm_sv_br1 fm_sv_br2
    val b_sv = (ClassBound vu fm_sv_body)
    val eKappaSV = CKappa (b_sv)

    val th_sv_inst =
      inst (lo_class ctv) (inst (lo_class ctx) (inst (lo_class ctt) th_def_sv))
    val th_lis_sv =
      inst (lo_class eKappaSV) (inst (lo_class eSV) (LeftInSound vP vQ vz))
    val th_u_in_sv_iff_k = inst (lo_class ctu) (MP th_sv_inst th_lis_sv)
    val th_u_in_k_iff = ComprIff b_sv
    val fm_u_in_sv = In ctu eSV

    (* Hit law: [v = x] |- SubstVar(t, x, v) = t *)
    val c_hit = ctx1 fm_v_eq_x
    val c_u_sv_hit = Ctx_EQuote (XCtx_of_formulas [fm_u_in_sv, fm_v_eq_x])
    val th_uh1_in_sv = InCtx c_hit (Ident Fau fm_u_in_sv)
    val th_uh1_in_k = def_to_elim (Weak c_u_sv_hit th_u_in_sv_iff_k) th_uh1_in_sv
    val th_uh1_or =
      and_elim2_I (def_to_elim (Weak c_u_sv_hit th_u_in_k_iff) th_uh1_in_k)

    val th_br1_hit_u_t = and_elim2_I (InCtx c_u_sv_hit (Ident Fau fm_sv_br1))

    val c_br2_hit = Ctx_EQuote (XCtx_of_formulas [fm_sv_br2, fm_u_in_sv, fm_v_eq_x])
    val th_br2_hit_neq = and_elim1_I (InCtx c_u_sv_hit (Ident Fau fm_sv_br2))
    val th_br2_hit_eq =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_sv_br2, fm_u_in_sv])) (Ident Fau fm_v_eq_x)
    val th_br2_hit_bot =
      MP th_br2_hit_eq (MP th_br2_hit_neq (A9 c_br2_hit fm_v_eq_x))
    val th_br2_hit_u_t = MP th_br2_hit_bot (A11 c_br2_hit fm_u_in_t)

    val th_uh1_u_in_t =
      MP th_uh1_or (ImplR (OrL th_br1_hit_u_t th_br2_hit_u_t))
    val th_hit_sv_sub_t =
      def_to_intro
        (Weak c_hit (inst (lo_class ctt) (inst (lo_class eSV) (Thm.SubDef vP vQ vu))))
        (close_forall vu th_uh1_u_in_t)

    val c_u_t_hit = Ctx_EQuote (XCtx_of_formulas [fm_u_in_t, fm_v_eq_x])
    val th_uh2_in_t = InCtx c_hit (Ident Fau fm_u_in_t)
    val th_uh2_u_set = in_to_set ctu ctt th_uh2_in_t
    val th_uh2_eq = Weak (ctx1 fm_u_in_t) (Ident Fau fm_v_eq_x)
    val th_uh2_or =
      Or1R (Fm_EQuote fm_sv_br2) (AndR th_uh2_eq th_uh2_in_t)
    val th_uh2_in_k =
      def_to_intro (Weak c_u_t_hit th_u_in_k_iff) (AndR th_uh2_u_set th_uh2_or)
    val th_uh2_in_sv =
      def_to_intro (Weak c_u_t_hit th_u_in_sv_iff_k) th_uh2_in_k
    val th_hit_t_sub_sv =
      def_to_intro
        (Weak c_hit (inst (lo_class eSV) (inst (lo_class ctt) (Thm.SubDef vP vQ vu))))
        (close_forall vu th_uh2_in_sv)

    val th_hit_sv_eq_t =
      def_to_intro
        (Weak c_hit (inst (lo_class ctt) (inst (lo_class eSV) (Thm.EqDef vP vQ))))
        (AndR th_hit_sv_sub_t th_hit_t_sub_sv)
    val th_hit_impl = ImplR th_hit_sv_eq_t
    val th_sv_hit =
      close_forall_direct vt (close_forall_direct vx (close_forall_direct vv th_hit_impl))

    (* Miss law: [~(v = x)] |- SubstVar(t, x, v) = v *)
    val c_miss = ctx1 fm_v_neq_x
    val c_u_sv_miss = Ctx_EQuote (XCtx_of_formulas [fm_u_in_sv, fm_v_neq_x])
    val th_um1_in_sv = InCtx c_miss (Ident Fau fm_u_in_sv)
    val th_um1_in_k = def_to_elim (Weak c_u_sv_miss th_u_in_sv_iff_k) th_um1_in_sv
    val th_um1_or =
      and_elim2_I (def_to_elim (Weak c_u_sv_miss th_u_in_k_iff) th_um1_in_k)

    val c_br1_miss = Ctx_EQuote (XCtx_of_formulas [fm_sv_br1, fm_u_in_sv, fm_v_neq_x])
    val th_br1_miss_eq = and_elim1_I (InCtx c_u_sv_miss (Ident Fau fm_sv_br1))
    val th_br1_miss_neq =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_sv_br1, fm_u_in_sv])) (Ident Fau fm_v_neq_x)
    val th_br1_miss_bot =
      MP th_br1_miss_eq (MP th_br1_miss_neq (A9 c_br1_miss fm_v_eq_x))
    val th_br1_miss_u_v = MP th_br1_miss_bot (A11 c_br1_miss fm_u_in_v)

    val th_br2_miss_u_v = and_elim2_I (InCtx c_u_sv_miss (Ident Fau fm_sv_br2))

    val th_um1_u_in_v =
      MP th_um1_or (ImplR (OrL th_br1_miss_u_v th_br2_miss_u_v))
    val th_miss_sv_sub_v =
      def_to_intro
        (Weak c_miss (inst (lo_class ctv) (inst (lo_class eSV) (Thm.SubDef vP vQ vu))))
        (close_forall vu th_um1_u_in_v)

    val c_u_v_miss = Ctx_EQuote (XCtx_of_formulas [fm_u_in_v, fm_v_neq_x])
    val th_um2_in_v = InCtx c_miss (Ident Fau fm_u_in_v)
    val th_um2_u_set = in_to_set ctu ctv th_um2_in_v
    val th_um2_neq = Weak (ctx1 fm_u_in_v) (Ident Fau fm_v_neq_x)
    val th_um2_or =
      Or2R (Fm_EQuote fm_sv_br1) (AndR th_um2_neq th_um2_in_v)
    val th_um2_in_k =
      def_to_intro (Weak c_u_v_miss th_u_in_k_iff) (AndR th_um2_u_set th_um2_or)
    val th_um2_in_sv =
      def_to_intro (Weak c_u_v_miss th_u_in_sv_iff_k) th_um2_in_k
    val th_miss_v_sub_sv =
      def_to_intro
        (Weak c_miss (inst (lo_class eSV) (inst (lo_class ctv) (Thm.SubDef vP vQ vu))))
        (close_forall vu th_um2_in_sv)

    val th_miss_sv_eq_v =
      def_to_intro
        (Weak c_miss (inst (lo_class ctv) (inst (lo_class eSV) (Thm.EqDef vP vQ))))
        (AndR th_miss_sv_sub_v th_miss_v_sub_sv)
    val th_miss_impl = ImplR th_miss_sv_eq_v
    val th_sv_miss =
      close_forall_direct vt (close_forall_direct vx (close_forall_direct vv th_miss_impl))

    val th_sv_laws =
      close_forall_direct vt
        (close_forall_direct vx
          (close_forall_direct vv (AndR th_hit_impl th_miss_impl)))

    (* Idempotent self-substitution law:
       forall x v, SubstVar(x, x, v) = v
       Proved constructively from A12 (excluded middle on v = x \/ ~(v = x))
       combining th_sv_hit (instantiated over fresh P, Q, R) with EqDef symmetry
       and th_sv_miss (instantiated over fresh P, Q, R). *)
    val eSV_xx = eSubstVar (ctx, ctx, ctv)
    val th_sv_hit_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) th_sv_hit)))))
    val th_sv_miss_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) th_sv_miss)))))
    val th_hit_xx =
      MP (Ident Fau fm_v_eq_x)
         (Weak c_hit (inst (lo_class ctv) (inst (lo_class ctx) (inst (lo_class ctx) th_sv_hit_PQR))))
    (* [v = x] |- SubstVar(x, x, v) = x; since v = x, x = v, hence SubstVar(x, x, v) = v *)
    val th_eq_sym_PQ =
      close_forall_direct vP
        (close_forall_direct vQ
          (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_sym)))
    val th_v_eq_x_sym =
      MP (Ident Fau fm_v_eq_x)
         (Weak c_hit (inst (lo_class ctx) (inst (lo_class ctv) th_eq_sym_PQ)))
    val th_eq_trans_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_trans)))))
    val th_hit_xx_eq_v =
      MP (AndR th_hit_xx th_v_eq_x_sym)
         (Weak c_hit
           (inst (lo_class ctv)
             (inst (lo_class ctx)
               (inst (lo_class eSV_xx) th_eq_trans_PQR))))
    val th_miss_xx_eq_v =
      MP (Ident Fau fm_v_neq_x)
         (Weak c_miss (inst (lo_class ctv) (inst (lo_class ctx) (inst (lo_class ctx) th_sv_miss_PQR))))
    val th_or_xx_eq_v = OrL th_hit_xx_eq_v th_miss_xx_eq_v
    val th_sv_xx_eq_v =
      MP (A12 ectx fm_v_eq_x) (ImplR th_or_xx_eq_v)
    val th_sv_idemp_self =
      close_forall_direct vx (close_forall_direct vv th_sv_xx_eq_v)

    (* Diagonal substitution law:
       forall a x, SubstVar(a, x, x) = a *)
    val th_x_eq_x = inst (lo_class ctx) thm_eq_refl
    val th_sv_axx_eq_a =
      MP th_x_eq_x
         (inst (lo_class ctx) (inst (lo_class ctx) (inst (lo_class cta) th_sv_hit_PQR)))
    val th_sv_chain_same =
      close_forall_direct va (close_forall_direct vx th_sv_axx_eq_a)
    val th_sv_laws_full =
      AndR th_sv_laws (AndR th_sv_idemp_self th_sv_chain_same)

    (* Unary vs. Binary Intersection Inclusion Lemma:
       forall K A B, ((A in K) /\ (B in K)) -> (Inter(K) c= (A n B))
       Proves in MKTD1A-system that the unary intersection Inter(K) of a class K
       containing A and B is a subclass of the binary intersection (A n B). *)
    val eInterK = EInject (CHInter ctK)
    val eAnB = EInject (CHBinInter (ctA, ctB))
    val fm_AB_in_K = And (In ctA ctK) (In ctB ctK)
    val c_AB_in_K = ctx1 fm_AB_in_K
    val th_AB_id = Ident Fau fm_AB_in_K
    val th_A_in_K = and_elim1_I th_AB_id
    val th_B_in_K = and_elim2_I th_AB_id

    val fm_y_in_K_imp_u = Impl (In cty ctK) (In ctu cty)
    val fm_all_y_in_K = Fora (TyVariable_id (vy, TClass)) fm_y_in_K_imp_u
    val b_inter_K = (ClassBound vu fm_all_y_in_K)
    val eKappaInterK = CKappa (b_inter_K)
    val th_uinter_def = inst (lo_class ctK) (Thm.UnaryInterDef vK vu vy)
    val th_lis_uinter =
      inst (lo_class eKappaInterK) (inst (lo_class eInterK) (LeftInSound vP vQ vz))
    val th_u_in_inter_iff_k = inst (lo_class ctu) (MP th_uinter_def th_lis_uinter)
    val th_u_in_k_inter_iff = ComprIff b_inter_K

    val fm_u_in_InterK = In ctu eInterK
    val c_u_InterK = Ctx_EQuote (XCtx_of_formulas [fm_u_in_InterK, fm_AB_in_K])
    val th_ui_in = InCtx c_AB_in_K (Ident Fau fm_u_in_InterK)
    val th_ui_in_k = def_to_elim (Weak c_u_InterK th_u_in_inter_iff_k) th_ui_in
    val th_ui_all_y =
      and_elim2_I (def_to_elim (Weak c_u_InterK th_u_in_k_inter_iff) th_ui_in_k)
    val th_ui_u_in_A =
      MP (Weak (ctx1 fm_u_in_InterK) th_A_in_K)
         (inst (lo_class ctA) th_ui_all_y)
    val th_ui_u_in_B =
      MP (Weak (ctx1 fm_u_in_InterK) th_B_in_K)
         (inst (lo_class ctB) th_ui_all_y)
    val th_ui_u_in_AnB =
      def_to_intro
        (Weak c_u_InterK
          (inst (lo_class ctu) (inst (lo_class ctB) (inst (lo_class ctA) (Mktd1Reader.theorem "lem_member_of_intersection")))))
        (AndR th_ui_u_in_A th_ui_u_in_B)
    val th_InterK_sub_AnB =
      def_to_intro
        (Weak c_AB_in_K (inst (lo_class eAnB) (inst (lo_class eInterK) (Thm.SubDef vP vQ vu))))
        (close_forall vu th_ui_u_in_AnB)
    val th_uinter_sub_bininter =
      close_forall_direct vK
        (close_forall_direct vA (close_forall vB th_InterK_sub_AnB))
  in
    (th_def_sv,
     th_sv_hit,
     th_sv_miss,
     th_sv_laws_full,
     th_sv_idemp_self,
     th_sv_chain_same,
     th_uinter_sub_bininter)
  end;

val thm_reduced_var_subst_laws = Thm.name_theorem "thm_reduced_var_subst_laws" thm_reduced_var_subst_laws;  (* #8220: cited by name *)

val _ =
  List.app
    (fn th => verify_meta_or_incompleteness_opt_prf (SOME th))
    [thm_def_reduced_var_subst,
     thm_reduced_var_subst_hit,
     thm_reduced_var_subst_miss,
     thm_reduced_var_subst_laws,
     thm_reduced_var_subst_idempotent_self,
     thm_reduced_var_subst_chain_same_var,
     thm_unary_inter_subclass_bininter];
