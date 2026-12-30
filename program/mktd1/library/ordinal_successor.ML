(* The successor of an ordinal is an ordinal; it is a union of a pair. *)
use "mktd1/library/seq_kit_base.ML";
use "mktd1/library/members_are_sets.ML";

(* Transitivity puts every member of a in P(a), and a itself is a subset
   of a. This also applies when a is a proper class. *)
val thm_transitive_successor_sub_power = let
  open GlobVar ThmWithPrf SeqKitBase
  val a = EVar va
  val x = EVar vx
  val trans = EInject (HPTrans a)
  val singleton = EInject (CHSingleton a)
  val successor = EInject (CHBinUnion (a,singleton))
  val power = EInject (CHPower a)
  val member = In x successor
  val context = [member, trans]
  val parts = fwd (elem def_binunion_cert [a,singleton] x) (hyp context member)
  val inA = In x a
  val inSingleton = In x singleton
  val left = inA :: context
  val right = inSingleton :: context
  val subsets = fwd (unf def_transitive_class_cert [a]) (hyp left trans)
  val subsetLeft = use (allE subsets [x]) (hyp left inA)
  val singletonParts = fwd (elem def_singleton_cert [a] x) (hyp right inSingleton)
  val subsetRight = eq_sub1 (andE2 singletonParts)
  val subset = orE (andE2 parts) subsetLeft subsetRight
  val inPower = bwd (elem def_power_class_cert [a] x) (andI (andE1 parts) subset)
in DefGen.verify "thm_transitive_successor_sub_power"
     (allI va (impI (subI successor power vx inPower))) end;

local
    open GlobVar
    open DefGen.SequentSteps
    (* ---------------------------------------------------------------------- *)
    (* 5. Step 1b: {a, a} = {a}, ({a} in U /\ {a, {a}} in U),                 *)
    (*    (B ordinal -> (B u {B}) ordinal), and (a set -> a u {a} = U{a,{a}}) *)
    (* ---------------------------------------------------------------------- *)
    val e_upair_aa = EInject (CHUPair (cta, cta))
    val e_sng_a = EInject (CHSingleton cta)
    val fm_x_eq_a = Eq ctx cta
    val fm_x_eq_a_or = Or fm_x_eq_a fm_x_eq_a
    val b_upair_aa = (ClassBound vx fm_x_eq_a_or)
    val kappa_upair_aa = CKappa (b_upair_aa)
    val b_sng_a = (ClassBound vx fm_x_eq_a)
    val kappa_sng_a = CKappa (b_sng_a)
    val th_upair_aa_def = inst (lo_class cta) (inst (lo_class cta) (Thm.UPairDef va vb vx))
    val th_lis_upair_aa =
      inst (lo_class kappa_upair_aa)
        (inst (lo_class e_upair_aa) (LeftInSound vX vY vz))
    val th_x_in_upair_aa_iff_kappa =
      inst (lo_class ctx) (MP th_upair_aa_def th_lis_upair_aa)
    val th_x_in_kappa_upair_aa_iff = ComprIff b_upair_aa
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef va vx)
    val th_lis_sng_a =
      inst (lo_class kappa_sng_a)
        (inst (lo_class e_sng_a) (LeftInSound vX vY vz))
    val th_x_in_sng_a_iff_kappa =
      inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_kappa_sng_a_iff = ComprIff b_sng_a
    val fm_x_in_upair_aa = In ctx e_upair_aa
    val fm_x_in_sng_a = In ctx e_sng_a
    val c_in_up = ctx1 fm_x_in_upair_aa
    val c_in_sng = ctx1 fm_x_in_sng_a
    val up_s1 = def_to_elim (Weak c_in_up th_x_in_upair_aa_iff_kappa) (Ident Fau fm_x_in_upair_aa)
    val up_s2 = def_to_elim (Weak c_in_up th_x_in_kappa_upair_aa_iff) up_s1
    val th_up_x_set = and_elim1_I up_s2
    val th_up_or = and_elim2_I up_s2
    val th_or_to_eq = ImplR (OrL (Ident Fau fm_x_eq_a) (Ident Fau fm_x_eq_a))
    val th_up_eq = MP th_up_or (Weak c_in_up th_or_to_eq)
    val up_s3 = def_to_intro (Weak c_in_up th_x_in_kappa_sng_a_iff) (AndR th_up_x_set th_up_eq)
    val th_ctx_up_to_sng = def_to_intro (Weak c_in_up th_x_in_sng_a_iff_kappa) up_s3
    val th_up_sub_sng =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_up_to_sng)
    val sng_s1 = def_to_elim (Weak c_in_sng th_x_in_sng_a_iff_kappa) (Ident Fau fm_x_in_sng_a)
    val sng_s2 = def_to_elim (Weak c_in_sng th_x_in_kappa_sng_a_iff) sng_s1
    val th_sng_x_set = and_elim1_I sng_s2
    val th_sng_eq = and_elim2_I sng_s2
    val th_sng_or = Or1R (Fm_EQuote fm_x_eq_a) th_sng_eq
    val sng_s3 = def_to_intro (Weak c_in_sng th_x_in_kappa_upair_aa_iff) (AndR th_sng_x_set th_sng_or)
    val th_ctx_sng_to_up = def_to_intro (Weak c_in_sng th_x_in_upair_aa_iff_kappa) sng_s3
    val th_sng_sub_up =
      def_to_intro
        (inst (lo_class e_upair_aa) (inst (lo_class e_sng_a) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_sng_to_up)
    val th_upair_aa_eq_sng_a =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.EqDef vA vB)))
        (AndR th_up_sub_sng th_sng_sub_up)
    val th_fa_upair_diag_eq_sng = close_forall_direct va th_upair_aa_eq_sng_a
in
val thm_upair_diag_eq_singleton = th_fa_upair_diag_eq_sng;
end;

local
    open GlobVar
    open DefGen.SequentSteps
    val fm_B_ord = EInject (HPOrd ctB)
    val fm_x_in_B = In ctx ctB
    val e_upair_aa = EInject (CHUPair (cta, cta))
    val e_sng_a = EInject (CHSingleton cta)
    val fm_x_eq_a = Eq ctx cta
    val fm_x_eq_a_or = Or fm_x_eq_a fm_x_eq_a
    val b_upair_aa = (ClassBound vx fm_x_eq_a_or)
    val kappa_upair_aa = CKappa (b_upair_aa)
    val b_sng_a = (ClassBound vx fm_x_eq_a)
    val kappa_sng_a = CKappa (b_sng_a)
    val th_upair_aa_def = inst (lo_class cta) (inst (lo_class cta) (Thm.UPairDef va vb vx))
    val th_lis_upair_aa =
      inst (lo_class kappa_upair_aa)
        (inst (lo_class e_upair_aa) (LeftInSound vX vY vz))
    val th_x_in_upair_aa_iff_kappa =
      inst (lo_class ctx) (MP th_upair_aa_def th_lis_upair_aa)
    val th_x_in_kappa_upair_aa_iff = ComprIff b_upair_aa
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef va vx)
    val th_lis_sng_a =
      inst (lo_class kappa_sng_a)
        (inst (lo_class e_sng_a) (LeftInSound vX vY vz))
    val th_x_in_sng_a_iff_kappa =
      inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_kappa_sng_a_iff = ComprIff b_sng_a
    val fm_x_in_upair_aa = In ctx e_upair_aa
    val fm_x_in_sng_a = In ctx e_sng_a
    val c_in_up = ctx1 fm_x_in_upair_aa
    val c_in_sng = ctx1 fm_x_in_sng_a
    val up_s1 = def_to_elim (Weak c_in_up th_x_in_upair_aa_iff_kappa) (Ident Fau fm_x_in_upair_aa)
    val up_s2 = def_to_elim (Weak c_in_up th_x_in_kappa_upair_aa_iff) up_s1
    val th_up_x_set = and_elim1_I up_s2
    val th_up_or = and_elim2_I up_s2
    val th_or_to_eq = ImplR (OrL (Ident Fau fm_x_eq_a) (Ident Fau fm_x_eq_a))
    val th_up_eq = MP th_up_or (Weak c_in_up th_or_to_eq)
    val up_s3 = def_to_intro (Weak c_in_up th_x_in_kappa_sng_a_iff) (AndR th_up_x_set th_up_eq)
    val th_ctx_up_to_sng = def_to_intro (Weak c_in_up th_x_in_sng_a_iff_kappa) up_s3
    val th_up_sub_sng =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_up_to_sng)
    val sng_s1 = def_to_elim (Weak c_in_sng th_x_in_sng_a_iff_kappa) (Ident Fau fm_x_in_sng_a)
    val sng_s2 = def_to_elim (Weak c_in_sng th_x_in_kappa_sng_a_iff) sng_s1
    val th_sng_x_set = and_elim1_I sng_s2
    val th_sng_eq = and_elim2_I sng_s2
    val th_sng_or = Or1R (Fm_EQuote fm_x_eq_a) th_sng_eq
    val sng_s3 = def_to_intro (Weak c_in_sng th_x_in_kappa_upair_aa_iff) (AndR th_sng_x_set th_sng_or)
    val th_ctx_sng_to_up = def_to_intro (Weak c_in_sng th_x_in_upair_aa_iff_kappa) sng_s3
    val th_sng_sub_up =
      def_to_intro
        (inst (lo_class e_upair_aa) (inst (lo_class e_sng_a) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_sng_to_up)
    val th_upair_aa_eq_sng_a =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.EqDef vA vB)))
        (AndR th_up_sub_sng th_sng_sub_up)
    val th_ris_up_sng =
      inst (lo_class e_sng_a)
        (inst (lo_class e_upair_aa) (RightInSound vX vY vW))
    (* Ordinal successor is an ordinal: forall (B:Class), ((B ordinal) -> ((B u {B}) ordinal)) *)
    val e_sng_B = EInject (CHSingleton ctB)
    val e_succ_B = EInject (CHBinUnion (ctB, e_sng_B))
    val fm_x_in_sng_B = In ctx e_sng_B
    val fm_x_in_B_or_sng = Or fm_x_in_B fm_x_in_sng_B
    val b_bunion_B = (ClassBound vx fm_x_in_B_or_sng)
    val kappa_bunion_B = CKappa (b_bunion_B)
    val th_bunion_B_def =
      inst (lo_class e_sng_B) (inst (lo_class ctB) (Thm.BinUnionDef vX vY vx))
    val th_lis_bunion_B =
      inst (lo_class kappa_bunion_B)
        (inst (lo_class e_succ_B) (LeftInSound vX vY vz))
    val th_x_in_succ_B_iff_kappa =
      inst (lo_class ctx) (MP th_bunion_B_def th_lis_bunion_B)
    val th_x_in_kappa_bunion_B_iff = ComprIff b_bunion_B
    val fm_x_in_succ_B = In ctx e_succ_B
    val c_x_in_succ_B = ctx1 fm_x_in_succ_B
    val su_s1 = def_to_elim (Weak c_x_in_succ_B th_x_in_succ_B_iff_kappa) (Ident Fau fm_x_in_succ_B)
    val su_s2 = def_to_elim (Weak c_x_in_succ_B th_x_in_kappa_bunion_B_iff) su_s1
    val th_ctx_in_succ_to_or = and_elim2_I su_s2
    val th_fa_in_succ_to_or = close_forall vx th_ctx_in_succ_to_or
    (* Also B c= (B u {B}) *)
    val c_x_in_B = ctx1 fm_x_in_B
    val th_x_in_B_set = in_to_set ctx ctB (Ident Fau fm_x_in_B)
    val th_x_in_B_or = Or1R (Fm_EQuote fm_x_in_sng_B) (Ident Fau fm_x_in_B)
    val su_s3 =
      def_to_intro (Weak c_x_in_B th_x_in_kappa_bunion_B_iff) (AndR th_x_in_B_set th_x_in_B_or)
    val th_ctx_in_B_to_in_succ =
      def_to_intro (Weak c_x_in_B th_x_in_succ_B_iff_kappa) su_s3
    val th_fa_in_B_to_in_succ = close_forall vx th_ctx_in_B_to_in_succ
    val th_B_sub_succ_B =
      def_to_intro
        (inst (lo_class e_succ_B) (inst (lo_class ctB) (Thm.SubDef vX vY vx)))
        th_fa_in_B_to_in_succ
    (* Also x in {B} -> x = B *)
    val b_sng_B = (ClassBound vx (Eq ctx ctB))
    val kappa_sng_B = CKappa (b_sng_B)
    val th_sng_B_def = inst (lo_class ctB) (Thm.SingletonSetDef va vx)
    val th_lis_sng_B =
      inst (lo_class kappa_sng_B)
        (inst (lo_class e_sng_B) (LeftInSound vX vY vz))
    val th_x_in_sng_B_iff_kappa =
      inst (lo_class ctx) (MP th_sng_B_def th_lis_sng_B)
    val th_x_in_kappa_sng_B_iff = ComprIff b_sng_B
    val c_x_in_sng_B = ctx1 fm_x_in_sng_B
    val sb_s1 = def_to_elim (Weak c_x_in_sng_B th_x_in_sng_B_iff_kappa) (Ident Fau fm_x_in_sng_B)
    val sb_s2 = def_to_elim (Weak c_x_in_sng_B th_x_in_kappa_sng_B_iff) sb_s1
    val th_ctx_in_sng_B_to_eq = and_elim2_I sb_s2
    val th_fa_in_sng_B_to_eq = close_forall vx th_ctx_in_sng_B_to_eq
    (* Transitivity of Sub: [X c= Y, Y c= Z] |- X c= Z *)
    val fm_X_sub_Y = Sub ctX ctY
    val fm_Y_sub_Z = Sub ctY ctZ
    val fm_sub_trans_hyp = And fm_X_sub_Y fm_Y_sub_Z
    val fm_a_in_X = In cta ctX
    val c_st = Ctx_EQuote (XCtx_of_formulas [fm_a_in_X, fm_sub_trans_hyp])
    val th_st_a_in_X = InCtx (ctx1 fm_sub_trans_hyp) (Ident Fau fm_a_in_X)
    val th_st_hyp = Weak (ctx1 fm_a_in_X) (Ident Fau fm_sub_trans_hyp)
    val th_st_XY_unf =
      def_to_elim
        (Weak c_st (inst (lo_class ctY) (inst (lo_class ctX) (Thm.SubDef vA vB va))))
        (and_elim1_I th_st_hyp)
    val th_st_YZ_unf =
      def_to_elim
        (Weak c_st (inst (lo_class ctZ) (inst (lo_class ctY) (Thm.SubDef vA vB va))))
        (and_elim2_I th_st_hyp)
    val th_st_a_in_Y = MP th_st_a_in_X (inst (lo_class cta) th_st_XY_unf)
    val th_st_a_in_Z = MP th_st_a_in_Y (inst (lo_class cta) th_st_YZ_unf)
    val th_st_fa_a = close_forall va th_st_a_in_Z
    val th_st_XZ =
      def_to_intro
        (Weak (ctx1 fm_sub_trans_hyp) (inst (lo_class ctZ) (inst (lo_class ctX) (Thm.SubDef vA vB va))))
        th_st_fa_a
    val th_fa_sub_trans =
      close_forall_direct vX (close_forall_direct vY (close_forall vZ th_st_XZ))
    (* Equality implies Sub: [X = Y] |- X c= Y *)
    val fm_x_eq_B = Eq ctx ctB
    val c_x_eq_B = ctx1 fm_x_eq_B
    val th_x_eq_B_unf =
      def_to_elim
        (Weak c_x_eq_B (inst (lo_class ctB) (inst (lo_class ctx) (Thm.EqDef vA vB))))
        (Ident Fau fm_x_eq_B)
    val th_ctx_x_eq_B_to_sub = and_elim1_I th_x_eq_B_unf
    (* Branch 1 of (B u {B}) transitive: [x in B, B ordinal] |- x c= (B u {B}) *)
    val c_xB_Bord = Ctx_EQuote (XCtx_of_formulas [fm_x_in_B, fm_B_ord])
    val th_b1_x_in_B = InCtx (ctx1 fm_B_ord) (Ident Fau fm_x_in_B)
    val th_b1_B_ord = Weak (ctx1 fm_x_in_B) (Ident Fau fm_B_ord)
    val th_b1_B_tr =
      and_elim1_I
        (def_to_elim (Weak c_xB_Bord (inst (lo_class ctB) (Thm.OrdDef vA vX))) th_b1_B_ord)
    val th_b1_B_tr_unf =
      def_to_elim (Weak c_xB_Bord (inst (lo_class ctB) (Thm.TransDef vA vX))) th_b1_B_tr
    val th_b1_x_sub_B = MP th_b1_x_in_B (inst (lo_class ctx) th_b1_B_tr_unf)
    val th_b1_x_sub_succ =
      MP (AndR th_b1_x_sub_B (Weak c_xB_Bord th_B_sub_succ_B))
         (Weak c_xB_Bord (inst (lo_class e_succ_B) (inst (lo_class ctB) (inst (lo_class ctx) th_fa_sub_trans))))
    (* Branch 2 of (B u {B}) transitive: [x in {B}, B ordinal] |- x c= (B u {B}) *)
    val c_xsB_Bord = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_B, fm_B_ord])
    val th_b2_x_in_sng = InCtx (ctx1 fm_B_ord) (Ident Fau fm_x_in_sng_B)
    val th_b2_x_eq_B =
      MP th_b2_x_in_sng (Weak c_xsB_Bord (inst (lo_class ctx) th_fa_in_sng_B_to_eq))
    val th_b2_x_sub_B =
      MP th_b2_x_eq_B (Weak c_xsB_Bord (ImplR th_ctx_x_eq_B_to_sub))
    val th_b2_x_sub_succ =
      MP (AndR th_b2_x_sub_B (Weak c_xsB_Bord th_B_sub_succ_B))
         (Weak c_xsB_Bord (inst (lo_class e_succ_B) (inst (lo_class ctB) (inst (lo_class ctx) th_fa_sub_trans))))
    val th_or_x_sub_succ = OrL th_b1_x_sub_succ th_b2_x_sub_succ
    val c_xsucc_Bord = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_B, fm_B_ord])
    val th_xs_in_succ = InCtx (ctx1 fm_B_ord) (Ident Fau fm_x_in_succ_B)
    val th_xs_or =
      MP th_xs_in_succ (Weak c_xsucc_Bord (inst (lo_class ctx) th_fa_in_succ_to_or))
    val th_xs_sub_succ =
      MP th_xs_or (Weak (ctx1 fm_x_in_succ_B) (ImplR th_or_x_sub_succ))
    val th_Bord_fa_x_sub = close_forall vx th_xs_sub_succ
    val th_Bord_succ_tr =
      def_to_intro
        (Weak (ctx1 fm_B_ord) (inst (lo_class e_succ_B) (Thm.TransDef vA vx)))
        th_Bord_fa_x_sub
    (* Branch 1 of element transitivity: [x in B, B ordinal] |- x transitive *)
    val th_b1_B_el_tr =
      and_elim2_I
        (def_to_elim (Weak c_xB_Bord (inst (lo_class ctB) (Thm.OrdDef vA vX))) th_b1_B_ord)
    val th_b1_x_tr = MP th_b1_x_in_B (inst (lo_class ctx) th_b1_B_el_tr)
    (* Branch 2 of element transitivity: [x in {B}, B ordinal] |- x transitive *)
    (* Transport B transitive along x = B: if z in x then z in B, so z c= B, and since B c= x, z c= x *)
    val th_x_eq_B_sub_rev = and_elim2_I th_x_eq_B_unf (* [x = B] |- B c= x *)
    val th_b2_B_sub_x =
      MP th_b2_x_eq_B (Weak c_xsB_Bord (ImplR th_x_eq_B_sub_rev))
    val th_b2_B_ord = Weak (ctx1 fm_x_in_sng_B) (Ident Fau fm_B_ord)
    val th_b2_B_tr =
      and_elim1_I
        (def_to_elim (Weak c_xsB_Bord (inst (lo_class ctB) (Thm.OrdDef vA vX))) th_b2_B_ord)
    val th_b2_B_tr_unf =
      def_to_elim (Weak c_xsB_Bord (inst (lo_class ctB) (Thm.TransDef vA vX))) th_b2_B_tr
    val fm_z_in_x = In ctz ctx
    val c_z_xsB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_x, fm_x_in_sng_B, fm_B_ord])
    val th_zx_z_in_x = InCtx c_xsB_Bord (Ident Fau fm_z_in_x)
    val th_zx_x_sub_B_unf =
      def_to_elim
        (Weak c_z_xsB (inst (lo_class ctB) (inst (lo_class ctx) (Thm.SubDef vX vY vz))))
        (Weak (ctx1 fm_z_in_x) th_b2_x_sub_B)
    val th_zx_z_in_B = MP th_zx_z_in_x (inst (lo_class ctz) th_zx_x_sub_B_unf)
    val th_zx_z_sub_B =
      MP th_zx_z_in_B (Weak (ctx1 fm_z_in_x) (inst (lo_class ctz) th_b2_B_tr_unf))
    val th_zx_z_sub_x =
      MP (AndR th_zx_z_sub_B (Weak (ctx1 fm_z_in_x) th_b2_B_sub_x))
         (Weak c_z_xsB (inst (lo_class ctx) (inst (lo_class ctB) (inst (lo_class ctz) th_fa_sub_trans))))
    val th_b2_fa_z = close_forall vz th_zx_z_sub_x
    val th_b2_x_tr =
      def_to_intro
        (Weak c_xsB_Bord (inst (lo_class ctx) (Thm.TransDef vA vz)))
        th_b2_fa_z
    val th_or_x_tr = OrL th_b1_x_tr th_b2_x_tr
    val th_xs_x_tr =
      MP th_xs_or (Weak (ctx1 fm_x_in_succ_B) (ImplR th_or_x_tr))
    val th_Bord_fa_x_tr = close_forall vx th_xs_x_tr
    val th_Bord_succ_ord =
      def_to_intro
        (Weak (ctx1 fm_B_ord) (inst (lo_class e_succ_B) (Thm.OrdDef vA vx)))
        (AndR th_Bord_succ_tr th_Bord_fa_x_tr)
    val th_fa_ord_succ_is_ord = close_forall vB th_Bord_succ_ord
    (* Step 1b union identity: forall (a:Class), ((a set) -> ((a u {a}) = U({a, {a}}))) *)
    val e_succ_a = EInject (CHBinUnion (cta, e_sng_a))
    val e_pair_a_sng = EInject (CHUPair (cta, e_sng_a))
    val e_union_pair = EInject (CHUnion e_pair_a_sng)
    val fm_a_set = Set cta
    val c_a_set = ctx1 fm_a_set
    (* From (a set), derive ({a} set) via PairSetAx and {a, a} = {a} *)
    val th_pair_set_aa =
      MP (AndR (Ident Fau fm_a_set) (Ident Fau fm_a_set))
         (Weak c_a_set (inst (lo_class cta) (inst (lo_class cta) (PairSetAx vA vB))))
    val th_upair_aa_set_unf =
      def_to_elim (Weak c_a_set (inst (lo_class e_upair_aa) (Thm.SetDef vX vY))) th_pair_set_aa
    val c_Y_aset = Ctx_EQuote (XCtx_of_formulas [In e_upair_aa ctY, fm_a_set])
    val th_Y_up_in_Y = InCtx c_a_set (Ident Fau (In e_upair_aa ctY))
    val th_Y_forall_W =
      MP (Weak (ctx1 (In e_upair_aa ctY)) (Weak c_a_set th_upair_aa_eq_sng_a))
         (Weak c_Y_aset th_ris_up_sng)
    val th_Y_sng_in_Y = def_to_elim (inst (lo_class ctY) th_Y_forall_W) th_Y_up_in_Y
    val th_Y_ex_sng = ExisR (Fm_EQuote (In e_sng_a ctY)) (lo_class ctY) vY th_Y_sng_in_Y
    val th_exL_sng = ExisL (Fm_EQuote (In e_upair_aa ctY)) vY vY TClass th_Y_ex_sng
    val th_aset_ex_sng = MP th_upair_aa_set_unf (ImplR th_exL_sng)
    val th_aset_sng_set =
      def_to_intro (Weak c_a_set (inst (lo_class e_sng_a) (Thm.SetDef vX vY))) th_aset_ex_sng
    (* Characterize y in {a, {a}}: y in {a, {a}} <-> (y set /\ (y = a \/ y = {a})) *)
    val fm_y_eq_a = Eq cty cta
    val fm_y_eq_sng = Eq cty e_sng_a
    val fm_y_or = Or fm_y_eq_a fm_y_eq_sng
    val b_pair_as = (ClassBound vy fm_y_or)
    val kappa_pair_as = CKappa (b_pair_as)
    val th_pair_as_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.UPairDef va vb vy))
    val th_lis_pair_as =
      inst (lo_class kappa_pair_as)
        (inst (lo_class e_pair_a_sng) (LeftInSound vX vY vz))
    val th_y_in_pair_as_iff_kappa =
      inst (lo_class cty) (MP th_pair_as_def th_lis_pair_as)
    val th_y_in_kappa_pair_as_iff = ComprIff b_pair_as
    (* Reflexivity of class equality: forall (X:Class), (X = X) *)
    val th_id_x_in_X = Ident Fau (In ctx ctX)
    val th_X_sub_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.SubDef vA vB vx)))
        (close_forall vx th_id_x_in_X)
    val th_X_eq_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.EqDef vA vB)))
        (AndR th_X_sub_X th_X_sub_X)
    val th_fa_eq_refl = close_forall_direct vX th_X_eq_X
    (* Eliminate kappa_pair_as while y is free, then quantify over y:
       forall (y:Class), (((y set) /\ ((y = a) \/ (y = {a}))) -> (y in {a, {a}})) *)
    val fm_y_set_and_or = And (Set cty) fm_y_or
    val c_y_set_and_or = ctx1 fm_y_set_and_or
    val th_y_to_k_pair =
      def_to_intro (Weak c_y_set_and_or th_y_in_kappa_pair_as_iff) (Ident Fau fm_y_set_and_or)
    val th_y_to_in_pair =
      def_to_intro (Weak c_y_set_and_or th_y_in_pair_as_iff_kappa) th_y_to_k_pair
    val th_fa_y_intro_pair = close_forall vy th_y_to_in_pair
    (* In context [a set]: a in {a, {a}} and {a} in {a, {a}} *)
    val th_a_eq_a = Weak c_a_set (inst (lo_class cta) th_fa_eq_refl)
    val th_a_or_in_pair = Or1R (Fm_EQuote (Eq cta e_sng_a)) th_a_eq_a
    val th_aset_a_in_pair =
      MP (AndR (Ident Fau fm_a_set) th_a_or_in_pair)
         (Weak c_a_set (inst (lo_class cta) th_fa_y_intro_pair))
    val th_sng_eq_sng = Weak c_a_set (inst (lo_class e_sng_a) th_fa_eq_refl)
    val th_sng_or_in_pair = Or2R (Fm_EQuote (Eq e_sng_a cta)) th_sng_eq_sng
    val th_aset_sng_in_pair =
      MP (AndR th_aset_sng_set th_sng_or_in_pair)
         (Weak c_a_set (inst (lo_class e_sng_a) th_fa_y_intro_pair))
    (* Characterize x in U({a, {a}}): x in U(K) <-> (x set /\ exists y, (y in K /\ x in y)) *)
    val fm_y_in_pair = In cty e_pair_a_sng
    val fm_x_in_y = In ctx cty
    val fm_ex_y_pair = Exis (TyVariable_id (vy, TClass)) (And fm_y_in_pair fm_x_in_y)
    val b_uunion = (ClassBound vx fm_ex_y_pair)
    val kappa_uunion = CKappa (b_uunion)
    val th_uunion_def =
      inst (lo_class e_pair_a_sng) (Thm.UnaryUnionDef vK vx vy)
    val th_lis_uunion =
      inst (lo_class kappa_uunion)
        (inst (lo_class e_union_pair) (LeftInSound vX vY vz))
    val th_x_in_uunion_iff_kappa =
      inst (lo_class ctx) (MP th_uunion_def th_lis_uunion)
    val th_x_in_kappa_uunion_iff = ComprIff b_uunion
    (* Inclusion 1: [a set] |- (a u {a}) c= U({a, {a}}) *)
    val fm_x_in_a = In ctx cta
    val fm_x_in_succ_a = In ctx e_succ_a
    val c_xa_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_a_set])
    val th_xa_in_a = InCtx c_a_set (Ident Fau fm_x_in_a)
    val th_xa_x_set = in_to_set ctx cta th_xa_in_a
    val th_xa_a_in_pair = Weak (ctx1 fm_x_in_a) th_aset_a_in_pair
    val th_xa_ex_y =
      ExisR (Fm_EQuote (And fm_y_in_pair fm_x_in_y)) (lo_class cta) vy
        (AndR th_xa_a_in_pair th_xa_in_a)
    val th_xa_in_uunion =
      def_to_intro
        (Weak c_xa_aset th_x_in_uunion_iff_kappa)
        (def_to_intro (Weak c_xa_aset th_x_in_kappa_uunion_iff) (AndR th_xa_x_set th_xa_ex_y))
    val c_xsng_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_a_set])
    val th_xsng_in_sng = InCtx c_a_set (Ident Fau fm_x_in_sng_a)
    val th_xsng_x_set = in_to_set ctx e_sng_a th_xsng_in_sng
    val th_xsng_sng_in_pair = Weak (ctx1 fm_x_in_sng_a) th_aset_sng_in_pair
    val th_xsng_ex_y =
      ExisR (Fm_EQuote (And fm_y_in_pair fm_x_in_y)) (lo_class e_sng_a) vy
        (AndR th_xsng_sng_in_pair th_xsng_in_sng)
    val th_xsng_in_uunion =
      def_to_intro
        (Weak c_xsng_aset th_x_in_uunion_iff_kappa)
        (def_to_intro (Weak c_xsng_aset th_x_in_kappa_uunion_iff) (AndR th_xsng_x_set th_xsng_ex_y))
    val th_or_in_uunion = OrL th_xa_in_uunion th_xsng_in_uunion
    val c_xsucc_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_a, fm_a_set])
    val th_xsa_in_succ = InCtx c_a_set (Ident Fau fm_x_in_succ_a)
    val th_xsa_or =
      MP th_xsa_in_succ
         (Weak c_xsucc_aset
           (inst (lo_class ctx)
             (inst (lo_class cta) (close_forall_direct vB th_fa_in_succ_to_or))))
    val th_xsa_in_uunion =
      MP th_xsa_or (Weak (ctx1 fm_x_in_succ_a) (ImplR th_or_in_uunion))
    val th_aset_succ_sub_uunion =
      def_to_intro
        (Weak c_a_set (inst (lo_class e_union_pair) (inst (lo_class e_succ_a) (Thm.SubDef vX vY vx))))
        (close_forall vx th_xsa_in_uunion)
    (* Inclusion 2: [a set] |- U({a, {a}}) c= (a u {a}) *)
    val fm_x_in_uunion = In ctx e_union_pair
    val fm_x_in_a_or_sng = Or fm_x_in_a fm_x_in_sng_a
    val b_bunion_a = (ClassBound vx fm_x_in_a_or_sng)
    val kappa_bunion_a = CKappa (b_bunion_a)
    val th_bunion_a_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.BinUnionDef vA vB vx))
    val th_lis_bunion_a =
      inst (lo_class kappa_bunion_a)
        (inst (lo_class e_succ_a) (LeftInSound vX vY vz))
    val th_x_in_succ_a_iff_kappa =
      inst (lo_class ctx) (MP th_bunion_a_def th_lis_bunion_a)
    val th_x_in_kappa_bunion_a_iff = ComprIff b_bunion_a
    (* From [y = a, x in y] |- x in (a u {a}) *)
    val c_yeqa_xy = Ctx_EQuote (XCtx_of_formulas [fm_y_eq_a, fm_x_in_y])
    val th_ya_eq = InCtx (ctx1 fm_x_in_y) (Ident Fau fm_y_eq_a)
    val th_ya_x_in_y = Weak (ctx1 fm_y_eq_a) (Ident Fau fm_x_in_y)
    val th_ya_x_set = in_to_set ctx cty th_ya_x_in_y
    val th_lis_y_a =
      inst (lo_class cta) (inst (lo_class cty) (LeftInSound vX vY vz))
    val th_ya_forall_z = MP th_ya_eq (Weak c_yeqa_xy th_lis_y_a)
    val th_ya_x_in_a = def_to_elim (inst (lo_class ctx) th_ya_forall_z) th_ya_x_in_y
    val th_ya_or = Or1R (Fm_EQuote fm_x_in_sng_a) th_ya_x_in_a
    val th_ya_in_succ =
      def_to_intro
        (Weak c_yeqa_xy th_x_in_succ_a_iff_kappa)
        (def_to_intro (Weak c_yeqa_xy th_x_in_kappa_bunion_a_iff) (AndR th_ya_x_set th_ya_or))
    (* From [y = {a}, x in y] |- x in (a u {a}) *)
    val c_yeqsng_xy = Ctx_EQuote (XCtx_of_formulas [fm_y_eq_sng, fm_x_in_y])
    val th_ys_eq = InCtx (ctx1 fm_x_in_y) (Ident Fau fm_y_eq_sng)
    val th_ys_x_in_y = Weak (ctx1 fm_y_eq_sng) (Ident Fau fm_x_in_y)
    val th_ys_x_set = in_to_set ctx cty th_ys_x_in_y
    val th_lis_y_sng =
      inst (lo_class e_sng_a) (inst (lo_class cty) (LeftInSound vX vY vz))
    val th_ys_forall_z = MP th_ys_eq (Weak c_yeqsng_xy th_lis_y_sng)
    val th_ys_x_in_sng = def_to_elim (inst (lo_class ctx) th_ys_forall_z) th_ys_x_in_y
    val th_ys_or = Or2R (Fm_EQuote fm_x_in_a) th_ys_x_in_sng
    val th_ys_in_succ =
      def_to_intro
        (Weak c_yeqsng_xy th_x_in_succ_a_iff_kappa)
        (def_to_intro (Weak c_yeqsng_xy th_x_in_kappa_bunion_a_iff) (AndR th_ys_x_set th_ys_or))
    val th_yor_xy_to_succ = OrL th_ya_in_succ th_ys_in_succ
    val fm_ypair_and_xy = And fm_y_in_pair fm_x_in_y
    val c_ypair_xy = ctx1 fm_ypair_and_xy
    val th_ypx_id = Ident Fau fm_ypair_and_xy
    val th_ypx_in_pair = and_elim1_I th_ypx_id
    val th_ypx_x_in_y = and_elim2_I th_ypx_id
    val th_ypx_or =
      and_elim2_I
        (def_to_elim
          (Weak c_ypair_xy th_y_in_kappa_pair_as_iff)
          (def_to_elim (Weak c_ypair_xy th_y_in_pair_as_iff_kappa) th_ypx_in_pair))
    val th_ypx_to_succ =
      MP th_ypx_or
         (MP th_ypx_x_in_y (Weak c_ypair_xy (ImplR (ImplR th_yor_xy_to_succ))))
    val th_ex_y_to_succ =
      ImplR (ExisL (Fm_EQuote fm_ypair_and_xy) vy vy TClass th_ypx_to_succ)
    val c_xuunion = ctx1 fm_x_in_uunion
    val th_xu_id = Ident Fau fm_x_in_uunion
    val th_xu_ex =
      and_elim2_I
        (def_to_elim
          (Weak c_xuunion th_x_in_kappa_uunion_iff)
          (def_to_elim (Weak c_xuunion th_x_in_uunion_iff_kappa) th_xu_id))
    val th_xu_in_succ = MP th_xu_ex (Weak c_xuunion th_ex_y_to_succ)
    val th_uunion_sub_succ =
      def_to_intro
        (inst (lo_class e_succ_a) (inst (lo_class e_union_pair) (Thm.SubDef vX vY vx)))
        (close_forall vx th_xu_in_succ)
    val th_aset_succ_eq_uunion =
      def_to_intro
        (Weak c_a_set (inst (lo_class e_union_pair) (inst (lo_class e_succ_a) (Thm.EqDef vA vB))))
        (AndR th_aset_succ_sub_uunion (Weak c_a_set th_uunion_sub_succ))
in
val thm_ord_succ_is_ordinal = th_fa_ord_succ_is_ord;
end;

val thm_upair_diag_eq_singleton = DefGen.verify "lem_pair_of_equals_is_singleton" thm_upair_diag_eq_singleton;
val thm_ord_succ_is_ordinal = DefGen.verify "lem_successor_of_ordinal_is_ordinal" thm_ord_succ_is_ordinal;

val () = List.app (fn (name, th) => DefGen.cite_as name th)
  [("thm_upair_diag_eq_singleton", thm_upair_diag_eq_singleton)];
