(* The axioms and rules of propositional logic, and the formula letters, as the entries of the index show them (entries.ML).
   No library that proves a theorem uses this file. *)

(** unicode smart quotation function: **)

val strquote = string_textquote NONE;

    fun VCtx ce = VSmall_Obj (EInject (HSO (SDpCtx ce)));

    fun VCtx_Expression ce =
    (
      let
        val ce0 = (EInject (HLO (VCtx (ce))))
      in
        VSmall_Obj (EInject (HSO (SDpExpression ce0)))
      end
    );

val empctx = Ctx_EQuote (XCtx []);

(* mkka (comprehension binder) is defined in the pedestal, 06_definitions.ML. *)

(**

[| Subst (\phi:Fm) (<x>:Large.Obj.Expression) (<z>:Variable.Expression) |]
===
\phi[x/(z:[|typeof <x>|])]
===
\phi[x/(z:[|<Class>|])]
===
\phi[x/(z:Class)]

**)
    val ef = (EVar GlobVar.vphi);

(***********)
    val A = (EAnti (EVar GlobVar.valpha));
    val B = (EAnti (EVar GlobVar.vbeta));
    val C = (EAnti (EVar GlobVar.vgamma));
    val AtoB = (
      (EInject (HP (TpImpl
      (
        A
      ,
        B
      )
      )))
    );

    val Bot = (EInject (HP (TpBot)));
    val negA = (
      (EInject (HP (TpNeg
      (
        A
      )
      )))
    );


   
(* [WHY] define once (#8239): the entry of a propositional axiom shows the closed statement of the pedestal axiom *)
fun closed_axiom_fm (ax : Thm) : Truth.Expression =
  case Thm.Stmt_Expression ax of
    EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f
  | _ => raise Fail "closed_axiom_fm: not a statement of a formula";
fun A01_axm_fm () = closed_axiom_fm Thm.A1_closed;
fun A02_axm_fm () = closed_axiom_fm Thm.A2_closed;
fun A03_axm_fm () = closed_axiom_fm Thm.A3_closed;
fun A04_axm_fm () = closed_axiom_fm Thm.A4_closed;
fun A05_axm_fm () = closed_axiom_fm Thm.A5_closed;
fun A06_axm_fm () = closed_axiom_fm Thm.A6_closed;
fun A07_axm_fm () = closed_axiom_fm Thm.A7_closed;
fun A08_axm_fm () = closed_axiom_fm Thm.A8_closed;
fun A09_axm_fm () = closed_axiom_fm Thm.A9_closed;
fun A10_axm_fm () = closed_axiom_fm Thm.A10_closed;
fun A11_axm_fm () = closed_axiom_fm Thm.A11_closed;
fun A12_axm_fm () = closed_axiom_fm Thm.A12_closed;
fun A13_axm_fm () = closed_axiom_fm Thm.A13_closed;

fun MP_rul () : Rule = (
  let
    open GlobVar;
     


    val ur = ("MP", [], [A, AtoB], B);
  in
    ur
  end
);

(* [WHY] The biconditional is governed by three axioms that use implication
   only (pedestal IffFwd, IffBwd, IffIntro); iff_def_fm is the theorem thm_iff_conjunction. *)
fun iff_fwd_fm () = closed_axiom_fm Thm.IffFwd_closed;
fun iff_bwd_fm () = closed_axiom_fm Thm.IffBwd_closed;
fun iff_intro_fm () = closed_axiom_fm Thm.IffIntro_closed;

fun iff_def_fm () = (
  let
    open GlobVar;
    val BtoA = (
      (EInject (HP (TpImpl
      (
        B
      ,
        A
      )
      )))
    );
    val rhs = (
      (EInject (HP (TpConj
      [
        AtoB
      ,
        BtoA
      ]
      )))
    );
    val lhs = (
      (EInject (HP (TpIff
      (
        A
      ,
        B
      )
      )))
    );
    val f = (
      (EInject (HP (TpIff
      (
        lhs
      ,
        rhs
      )
      )))
    );
  in
    f
  end
);
