(* No class is a member of itself; ON and V are proper. *)
use "mktd1/library/checked_twice.ML";
use "mktd1/library/class_of_ordinals.ML";
use "mktd1/library/power_and_union_members.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_in_power_iff_PX =
      close_forall_direct vP
        (close_forall_direct vx
          (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))
    (* ---------------------------------------------------------------------- *)
    (* 7. Universal Membership Irreflexivity (forall x, ~(x in x)),           *)
    (*    Burali-Forti Properness of ON (ON proper), and                      *)
    (*    Cantor/Russell Properness of V (V proper)                           *)
    (* ---------------------------------------------------------------------- *)
    val b_Wirr = (ClassBound vu (Neg (In ctu ctu)))
    val eWirr = CKappa (b_Wirr)
    val ePowWirr = EInject (CHPower eWirr)
    val th_u_in_Wirr_iff = close_forall_direct vu (ComprIff b_Wirr)
    val fm_x_in_PowWirr = In ctx ePowWirr
    val c_x_PowWirr = ctx1 fm_x_in_PowWirr
    val th_pw_unf =
      def_to_elim
        (Weak c_x_PowWirr (inst (lo_class ctx) (inst (lo_class eWirr) th_in_power_iff_PX)))
        (Ident Fau fm_x_in_PowWirr)
    val th_pw_x_set = and_elim1_I th_pw_unf
    val th_pw_x_sub =
      def_to_elim
        (Weak c_x_PowWirr (inst (lo_class eWirr) (inst (lo_class ctx) (Thm.SubDef vP vQ vy))))
        (and_elim2_I th_pw_unf)
    val fm_x_in_x = In ctx ctx
    val c_xx_PowWirr = Ctx_EQuote (XCtx_of_formulas [fm_x_in_x, fm_x_in_PowWirr])
    val th_xx_in_x = InCtx c_x_PowWirr (Ident Fau fm_x_in_x)
    val th_xx_in_Wirr =
      MP th_xx_in_x (Weak (ctx1 fm_x_in_x) (inst (lo_class ctx) th_pw_x_sub))
    val th_xx_not_in_x =
      and_elim2_I
        (def_to_elim (Weak c_xx_PowWirr (inst (lo_class ctx) th_u_in_Wirr_iff)) th_xx_in_Wirr)
    val th_xx_bot = MP th_xx_in_x (MP th_xx_not_in_x (A9 c_xx_PowWirr fm_x_in_x))
    val th_pw_not_x_in_x = NegR th_xx_bot
    val th_pw_x_in_Wirr =
      def_to_intro
        (Weak c_x_PowWirr (inst (lo_class ctx) th_u_in_Wirr_iff))
        (AndR th_pw_x_set th_pw_not_x_in_x)
    val th_PowWirr_sub_Wirr =
      def_to_intro
        (inst (lo_class eWirr) (inst (lo_class ePowWirr) (Thm.SubDef vP vQ vx)))
        (close_forall vx th_pw_x_in_Wirr)
    val th_V_sub_Wirr = MP th_PowWirr_sub_Wirr (EpsIndAx eWirr)
    val th_V_sub_Wirr_unf =
      def_to_elim
        (inst (lo_class eWirr) (inst (lo_class eSets) (Thm.SubDef vP vQ vx)))
        th_V_sub_Wirr
    val c_xx = ctx1 fm_x_in_x
    val th_xx_id = Ident Fau fm_x_in_x
    val th_xx_set = in_to_set ctx ctx th_xx_id
    val th_xx_in_V =
      MP th_xx_set (Weak c_xx (inst (lo_class ctx) thm_set_in_universal_class))
    val th_xx_in_W =
      MP th_xx_in_V (Weak c_xx (inst (lo_class ctx) th_V_sub_Wirr_unf))
    val th_xx_neg =
      and_elim2_I
        (def_to_elim (Weak c_xx (inst (lo_class ctx) th_u_in_Wirr_iff)) th_xx_in_W)
    val th_xx_absurd = MP th_xx_id (MP th_xx_neg (A9 c_xx fm_x_in_x))
    val th_not_in_self = close_forall_direct vx (NegR th_xx_absurd)
    val c_On_set = ctx1 (Set eOn)
    val th_On_in_On =
      MP (AndR (Ident Fau (Set eOn)) (Weak c_On_set thm_on_is_ordinal))
         (Weak c_On_set (inst (lo_class eOn) thm_set_ord_to_in_on))
    val th_not_On_in_On = Weak c_On_set (inst (lo_class eOn) th_not_in_self)
    val th_On_bot = MP th_On_in_On (MP th_not_On_in_On (A9 c_On_set (In eOn eOn)))
    val th_On_proper =
      def_to_intro (inst (lo_class eOn) (Thm.ProperClassDef vK)) (NegR th_On_bot)
    val c_V_set = ctx1 (Set eSets)
    val th_V_in_V =
      MP (Ident Fau (Set eSets))
         (Weak c_V_set (inst (lo_class eSets) thm_set_in_universal_class))
    val th_not_V_in_V = Weak c_V_set (inst (lo_class eSets) th_not_in_self)
    val th_V_bot = MP th_V_in_V (MP th_not_V_in_V (A9 c_V_set (In eSets eSets)))
    val th_V_proper =
      def_to_intro (inst (lo_class eSets) (Thm.ProperClassDef vK)) (NegR th_V_bot)
in
val thm_not_in_self = th_not_in_self;
val thm_burali_forti_on_proper = th_On_proper;
val thm_v_is_proper_class = th_V_proper;
end;

(* [WHY] #8448: named where proved, so every later use cites them instead of copying the proof. *)
val thm_not_in_self = Thm.name_theorem "thm_not_in_self" thm_not_in_self;

val thm_burali_forti_on_proper = Thm.name_theorem "thm_burali_forti_on_proper" thm_burali_forti_on_proper;
val thm_v_is_proper_class = Thm.name_theorem "thm_v_is_proper_class" thm_v_is_proper_class;

val () = List.app (verified_twice "a theorem of proper_classes.ML is not proved again")
  [thm_not_in_self,
   thm_burali_forti_on_proper,
   thm_v_is_proper_class];
