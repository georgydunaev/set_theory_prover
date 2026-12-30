(* Two sets that are members of the same classes are equal. *)
use "mktd1/library/class_equality.ML";
use "mktd1/library/checked_twice.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    (* ---------------------------------------------------------------------- *)
    (* 0. thm_intensionality (classified as Theorem: admissible):         *)
    (*    forall X Y, ((X set) /\ (Y set)) ->                                 *)
    (*      ((forall W, ((X in W) <-> (Y in W))) -> (X = Y))                  *)
    (* ---------------------------------------------------------------------- *)
    val fm_XY_set = And (Set ctX) (Set ctY)
    val fm_all_W_iff =
      Fora (TyVariable_id (vW, TClass)) (Iff (In ctX ctW) (In ctY ctW))
    val c_int = Ctx_EQuote (XCtx_of_formulas [fm_all_W_iff, fm_XY_set])
    val th_int_all_W = InCtx (ctx1 fm_XY_set) (Ident Fau fm_all_W_iff)
    val th_int_XY_set = Weak (ctx1 fm_all_W_iff) (Ident Fau fm_XY_set)
    val th_int_X_set = and_elim1_I th_int_XY_set
    val b_SX = (ClassBound vu (Eq ctu ctX))
    val eSX = CKappa (b_SX)
    val th_u_in_SX_iff = close_forall_direct vu (ComprIff b_SX)
    val th_int_X_eq_X = Weak c_int (inst (lo_class ctX) thm_eq_refl)
    val th_int_X_in_SX =
      def_to_intro
        (Weak c_int (inst (lo_class ctX) th_u_in_SX_iff))
        (AndR th_int_X_set th_int_X_eq_X)
    val th_int_SX_iff = inst (lo_class eSX) th_int_all_W
    val th_int_Y_in_SX = def_to_elim th_int_SX_iff th_int_X_in_SX
    val th_int_Y_eq_X =
      and_elim2_I
        (def_to_elim (Weak c_int (inst (lo_class ctY) th_u_in_SX_iff)) th_int_Y_in_SX)
    val th_int_X_eq_Y =
      MP th_int_Y_eq_X
         (Weak c_int (inst (lo_class ctX) (inst (lo_class ctY) thm_eq_sym)))
    val th_3_11_intensionality =
      close_forall_direct vX
        (close_forall_direct vY (ImplR (ImplR th_int_X_eq_Y)))
in
val thm_3_11_intensionality = th_3_11_intensionality;
end;

val thm_3_11_intensionality = Thm.name_theorem "thm_intensionality" thm_3_11_intensionality;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of intensionality.ML is not proved again")
  [thm_3_11_intensionality];
