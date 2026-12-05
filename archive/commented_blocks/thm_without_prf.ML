(* archive/commented_blocks/thm_without_prf.ML
   Commented-out draft of a theorem structure without proof terms (a faster LCF kernel).
   Taken from program/newchecker/07_theorems.ML at 549775c^ (lines 26-76); removed by the
   dead-code cleanup 549775c. Not loaded, not maintained (#8188 option a). *)

(**** TODO! WIP, UNCOMMENT
structure ThmWithoutPrf:>ThmWithoutPrf =
struct
  type Thm = Stmt_Expression

  (** Getters **)
  fun Stmt_Expression (t:Thm): Stmt.Expression = t;

  (** Inference rules **)

  val cheat = cheat_Stmt_Expression;
  val Weakening = Weakening_Stmt_Expression;
  val Weak = Weak_Stmt_Expression;
  val InCtx = InCtx_Stmt_Expression;
  val Ident = Ident_Stmt_Expression;
  val Cut = Cut_Stmt_Expression;
  val ImplL = ImplL_Stmt_Expression;
  val ImplR : Thm->Thm = ImplR_Stmt_Expression;
  val Or1R = Or1R_Stmt_Expression;
  val Or2R = Or2R_Stmt_Expression;
  val OrL = OrL_Stmt_Expression;
  val And1L = And1L_Stmt_Expression;
  val And2L = And2L_Stmt_Expression;
  val AndR = AndR_Stmt_Expression;

  val NegL = NegL_Stmt_Expression;
  val NegR = NegR_Stmt_Expression;
  (*val ForaL = ForaL_Stmt_Expression;*)
  (*val ForaL = ForaL_Stmt_Expression; *)
  val ForaL = ForaL_Stmt_Expression;
  val ExisR = ExisR_Stmt_Expression;
  val ForaR = ForaR_Stmt_Expression;
  val ExisL = ExisL_Stmt_Expression;
  val SubDef = SubDef_Stmt_Expression;
  val SetDef = SetDef_Stmt_Expression;

  val A0 = A0_Stmt_Expression;
  val MP = MP_Stmt_Expression;
  (* val MP = MP_Stmt_Expression; *)
  val IffDef = IffDef_Stmt_Expression;
  val EqDef = EqDef_Stmt_Expression;
  val ComprAx = ComprAx_Stmt_Expression;
  val EpsIndAx = EpsIndAx_Stmt_Expression;
  val PowSetAx = PowSetAx_Stmt_Expression;
  val PowDef = PowDef_Stmt_Expression;

  fun show_proof (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt.Expression.show th);
  fun prf_show (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt.Expression.show th);
end
;
****)
