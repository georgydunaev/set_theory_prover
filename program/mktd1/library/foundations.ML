(***
Verification of all theorem's proofs is too time consuming.
Writing its statement formally is a reasonable compromise.
***)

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

(***************************************************)

(*** 2) Predicate logic ***)

    val TX = (EAnti (EVar GlobVar.vX));
    val myvx = (IVariable_t (EVar vx));

val (
   (FxA    :Truth.Expression.t)
  ,(ExA    :Truth.Expression.t)
  ,(Atx_let:Truth.Expression.t)
) = (
  let
    open GlobVar;

    val FxA = (
      (Fora 
        (TyVariable_id (
            myvx
          ,
            TX
        ))
        A
      )
    );
    val ExA = (
      (Exis 
        (TyVariable_id (
            myvx
          ,
            TX
        ))
        A
      )
    )
    val t = (EVar vt);
    val t' = (
      (EInject (HLO (VClass
        t
      )))
    );
    
    val Atx_let = (
      (ESubst
        (
          A   
        ,
          t'
        ,
          myvx
        )
      )
    );
  in
    (FxA, ExA, Atx_let)
  end   
);

val (
   (Fxphi:Truth.Expression.t)
  ,(Exphi:Truth.Expression.t)
  ,(phitx_let:Truth.Expression.t)
  ,(phitx:Truth.Expression.t)
) = (
  let
    open GlobVar;
    val zphi  = (EVar vphi);
    val t  = (EVar vt);

    val Fxphi = (
      (Fora 
        (TyVariable_id (
            myvx
          ,
            TX
        ))
        (EAnti zphi)
      )
    );
    val Exphi = (
      (Exis 
        (TyVariable_id (
            myvx
          ,
            TX
        ))
        (EAnti zphi)
      )
    )

    val t' = (
      (EInject (HLO (VClass
        t
      )))
    );
    
    val phitx_let = (
      (ESubst
        (
          (EAnti zphi)
        ,
          t'
        ,
          GlobVar.vx
        )
      )
    );

    val phitx = (
      (EAnti (EInject
      (HSubst
        (
          zphi   
        ,
          (*loe
          (EInject (HQuote
          t''
          ))
          *)
          
          (EVar vt)
          
        ,
          ( (EVar
          GlobVar.vx
          ))
        )
      )
      ))
    );

  in
    (Fxphi, Exphi, phitx_let, phitx)
  end   
);

   val Top = (EInject (HP (TpTop)));
   
fun D1_axm_fm () = closed_axiom_fm Thm.A0_closed;


structure PREDICATE_FORMULAS =
struct
    open GlobVar;
    
    val Fxphi_to_phitx = (
      (EInject (HP (TpImpl
      (
        Fxphi
      ,
        phitx
      )
      )))
    );

    val phitx_to_Exphi = (
      (EInject (HP (TpImpl
      (
        phitx
      ,
        Exphi
      )
      )))
    );



(**)
    val FxA_to_Atx_let = (
      (EInject (HP (TpImpl
      (
        FxA
      ,
        Atx_let
      )
      )))
    );
    val res_Alet = FxA_to_Atx_let;
    val FxA_to_phitx_let = (
      (EInject (HP (TpImpl
      (
        FxA
      ,
        phitx_let
      )
      )))
    );

    val res_philet = FxA_to_phitx_let;
    
    

end

val sidconFFI = (FFI ((EVar GlobVar.vt),(EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vphi)));

val sidconNFV = (NFV ((EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vbeta)));
(* [WHY] rul_forall_abstraction/2.05 are shown for theorems (empty context); the pedestal rule with a context Gamma
   also needs x not free in Gamma (same formula as in axm_meta_generalisation). *)
val sidconCtxNFV = CondFm (EInject (HP (TpNeg (
  EInject (HP (TpCtxIFV (
    EVar GlobVar.vx,
    EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EVar GlobVar.vGamma)))))))))))));

(* *)


val sidconxvar = (termIsOf 
  (
    (EVar GlobVar.vx), 
    TVariable
  )
);


val sidconphifm = (termIsOf 
  (
    (EVar GlobVar.vphi), 
    TFm
  )
);

(* *)

fun FI_rul () : Rule = (
  let
    open GlobVar;
     
    (* [WHY] A rule without premises is an axiom schema; the pedestal rule ForaL
       has a premise (sequent left rule), shown for theorems like rul_forall_abstraction/2.05:
       from phi[t/x] --> beta derive (forall x phi) --> beta. *)
    fun impl (a, b) = EInject (HP (TpImpl (a, b)))
    val ur = ("FI", [sidconFFI], [impl (phitx, B)], impl (Fxphi, B));
  in
    ur
  end
);

fun EI_rul () : Rule = (
  let
    open GlobVar;

    (* [WHY] The pedestal rule ExisR (sequent right rule) has a premise:
       from phi[t/x] derive exists x phi. *)
    val ur = ("EI", [sidconFFI], [phitx], Exphi);
  in
    ur
  end
);


    
(* ========================================================================= *)
(* Quantifier Inference Rules (Section 2: rul_forall_abstraction FA, rul_exists_abstraction EA, rul_generalisation Gen)        *)
(* Context Freshness Formalization in MKTD1A-system (MKTD1A-theory):           *)
(*   - In the MKTD1A-system sequent pedestal (program/mktd1/pedestal/05_rules.ML),  *)
(*     the primitive quantifier rules PForaR_prf (ForaR_Stmt_Expression) and *)
(*     PExisL_prf (ExisL_Stmt_Expression) explicitly enforce the context     *)
(*     freshness side condition not Ctx.IFV(v, Gamma) over the undischarged  *)
(*     assumption context Gamma.                                             *)
(*   - The Section 2 object-level inference rule displays below              *)
(*     (rul_forall_abstraction, rul_exists_abstraction, and            *)
(*     rul_generalisation) represent theorem-level rules specialized     *)
(*     to the empty undischarged context Gamma = [] (where closed background *)
(*     axioms have no free variables, so not Ctx.IFV(x, []) holds            *)
(*     vacuously).                                                           *)
(*   - Accordingly, rul_forall_abstraction (FA_rul) and rul_exists_abstraction (EA_rul) carry the formula        *)
(*     freshness side condition sidconNFV = NFV(X, x, beta) ("variable x     *)
(*     of type X does not occur free in formula beta"), while rul_generalisation           *)
(*     (Generalisation_rul) has empty object-level side condition list []    *)
(*     for Gamma = [] and is paired with its full context-indexed metatheory *)
(*     counterpart axm_meta_generalisation (generalisation_def_entry_fm), *)
(*     which explicitly requires the context freshness side condition        *)
(*     not Ctx.IFV(v, Gamma) via TpNeg (TpCtxIFV (v, Gamma)).                *)
(* ========================================================================= *)

fun FA_rul () : Rule = (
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

    val B_to_FxA = (
      (EInject (HP (TpImpl
      (
        B
      ,
        FxA
      )
      )))
    );
    
    val ur = ("FA", [sidconNFV, sidconCtxNFV], [BtoA], B_to_FxA);
  in
    ur
  end
);


fun EA_rul () : Rule = (
  let
    open GlobVar;
     
    val ExA_to_B = (
      (EInject (HP (TpImpl
      (
        ExA
      ,
        B
      )
      )))
    );
    
    val ur = ("EA", [sidconNFV, sidconCtxNFV], [AtoB], ExA_to_B);
  in
    ur
  end
);


fun Generalisation_rul () : Rule = (
  let
    open GlobVar;

    val FxA = (
      (Fora 
        (TyVariable_id (
            myvx
          ,
            TX
        ))
        A
      )
    );

    val ur = ("Gen", [(*NFV ()*)], [A], FxA);
  in
    ur
  end
);

fun emptyset_is_subclass_thm_fm () = (
  let
    open GlobVar;

    val emptysubx : Truth.Expression = (
      (EInject (HPSub (
        (EInject (CHEmptySet))
      ,
        (EVar vX)
      )))
    );
    val f : Truth.Expression = (
      Fora (TyVariable_id (vX,TClass))
      emptysubx
    );


  in
    f
  end
);


fun left_in_sound_axm_fm () = (
  let
    open GlobVar;
    val vZ = vz;
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HPEq (
          (EVar vX)
        ,
          (EVar vY)
        )))
      ,
        (
          (Fora (TyVariable_id (vZ,TClass))  
      (EInject (HP (TpIff
      (
          (EInject (HP (TpIn (
            (EVar vZ)
          ,
            (EVar vX)
          ))))
      ,
          (EInject (HP (TpIn (
            (EVar vZ)
          ,
            (EVar vY)
          ))))
      )
      )))
          )
        )
      )
      )))
      )
      )
    )
  in
    f
  end
);

fun right_in_sound_axm_fm () = (
  let
    open GlobVar;

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HPEq (
          (EVar vX)
        ,
          (EVar vY)
        )))
      ,
        (
          (Fora (TyVariable_id (vW,TClass))  
      (EInject (HP (TpIff
      (
          (EInject (HP (TpIn (
            (EVar vX)
          ,
            (EVar vW)
          ))))
      ,
          (EInject (HP (TpIn (
            (EVar vY)
          ,
            (EVar vW)
          ))))
      )
      )))
          )
        )
      )
      )))
      )
      )
    )
  in
    f
  end
);


fun extensionality_axm_fm () = (
  let
    open GlobVar;
    val vZ = vz;
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      (EInject (HP (TpImpl
      (
        (
          (Fora (TyVariable_id (vZ,TClass))  
      (EInject (HP (TpIff
      (
          (EInject (HP (TpIn (
            (EVar vZ)
          ,
            (EVar vX)
          ))))
      ,
          (EInject (HP (TpIn (
            (EVar vZ)
          ,
            (EVar vY)
          ))))
      )
      )))
          )
        )
      ,
        (EInject (HPEq (
          (EVar vX)
        ,
          (EVar vY)
        )))

      )
      )))
      )
      )
    )
  in
    f
  end
);

fun EIn p = (EInject (HP (TpIn p )));
fun EEq p = (EInject (HPEq p));


fun intensionality_axm_fm () = (
  let
    open GlobVar;

    val f0 : Truth.Expression = ( 
      (EInject (HP (TpImpl
      (
        (
          (Fora (TyVariable_id (vW,TClass))  
      (EInject (HP (TpIff
      (
          (EInject (HP (TpIn
          (
            (EVar vX)
          ,
            (EVar vW)
          )
          )))
      ,
          (EInject (HP (TpIn (
            (EVar vY)
          ,
            (EVar vW)
          ))))
      )
      )))
          )
        )
      ,
        (EInject (HPEq (
          (EVar vX)
        ,
          (EVar vY)
        )))

      )
      )))
    );

val f1 = (
      (EInject (HP (TpConj
      [
          (EInject (HPSet (EVar vX)))
      ,
          (EInject (HPSet (EVar vY)))
      ]
      )))
);


val f2 = (
      (EInject (HP (TpImpl
      (
      f1
      ,
      f0
      )
      )))
);
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      f2
      )
      )
    );

  in
    f
  end
);


fun heredity_axm_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HP (TpConj
      [
      (EInject (HPSub (
        (EVar vA)
      ,
        (EVar vB)
      )))
      ,
      (EInject (HPSet (EVar vB)))
      ]
      )))
    );
    
    val kon = (
      (EInject (HPSet (EVar vA)))
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

  in
    f
  end
);


fun exponent_axm_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HPSet (EVar vX)))
    );
    
    val kon = (
      (EInject (HPSet (Power (EVar vX))))
    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vX,TClass)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

  in
    f
  end
);


fun regularity_axm_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HPSub (
        (Power (EVar vX))
      ,
        (EVar vX)
      )))
    );
    
    val kon = (
      (EInject (HPSub (
        constV 
      ,
        (EVar vX)
      )))
    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vX,TClass)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

  in
    f
  end
);


fun on_ord_thm_entry_fm () = (
  let
    open GlobVar;
    val f : Truth.Expression = (
      (EInject (HPOrd (
          (EInject (CHOn))
        )))
    );
  in
    f
  end
);


fun simple_if_then_else_def_entry_show () = (
  let
    val _ = print_endl ("Def.:  simple_if : " ^ s_pi ^ "(" ^ s_te ^ " : Type), (" ^ s_pi ^ "(b : Bool) (" ^ st1 ^ " : [| " ^ s_te ^ " |]) (" ^ st2 ^ " : [| " ^ s_te ^ " |]), [| " ^ s_te ^ " |])");
    val _ = print_endl ("       ((simple_if(" ^ s_te ^ ", true,  " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ ") /\\ (simple_if(" ^ s_te ^ ", false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ "))");
  in
    ()
  end
);

fun if_dep_def_entry_show () = (
  let
    val _ = print_endl ("Def.:  " ^ s_if_dep ^ " : " ^ s_pi ^ "(" ^ s_te ^ " : (Bool -> Type)), (" ^ s_pi ^ "(b : Bool) (" ^ st1 ^ " : [| " ^ s_te ^ "(true) |]) (" ^ st2 ^ " : [| " ^ s_te ^ "(false) |]), [| " ^ s_te ^ "(b) |])");
    val _ = print_endl ("       ((" ^ s_if_dep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ") : [| " ^ s_te ^ "(b) |]) /\\ ((" ^ s_if_dep ^ "(true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ ") /\\ (" ^ s_if_dep ^ "(false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ ")))");
  in
    ()
  end
);

val dependent_if_then_else_def_entry_show = if_dep_def_entry_show;


(* ON Dom(F), evaluation takes the union of the fibre at x. *)
fun family_eval_thm_entry_fm () =
  let
    open GlobVar ThmWithPrf
    val F = EVar vF and x = EVar vx
    val fibre = CKappa (ClassBound vs (In (EInject (CHOPair (x, EVar vs))) F))
  in
    Fora (TyVariable_id (vF, TClass)) (Fora (TyVariable_id (vx, TClass))
      (Impl (In x (EInject (CHDom F))) (Eq (EInject (CHValOf (F, x))) (EInject (CHUnion fibre)))))
  end;

fun size_limitation_axm_entry_fm () = (
  let
    open GlobVar;
    val ant = (
      (EInject (HP (TpIn
      (
        (EVar vX)
      ,
        constV
      )
      )))
    );
    
    val kon = (
      (EInject (HPLess (
        (CCard (EVar vX))        
      ,
        (CCard constV)
      )))
    );

    val f : Truth.Expression = (
      Fora (TyVariable_id (vX,TClass)) 
      (EInject (HP (TpIff
      (
        ant
      ,
        kon
      )
      )))
    );
  in
    f
  end
);


(** Successor-inductive (Peano 0-successor-inductive) class predicate isIndClass(X):
    isIndClass(X) <-> (emptyset in X) /\ forall (a:Class), (a in X) -> ((a U {a}) in X)
    Here "inductive" is used in the narrowest possible sense (closed under 0 = emptyset
    and ordinal successor a |-> a U {a}), and the bounded quantifier
      forall (a in X), (a U {a}) in X
    is an abbreviation for forall (a:Class), (a in X) -> ((a U {a}) in X),
    where Class is the default type.
**)


fun nat_num_models_entry_show () = (
  let
    open GlobVar;

    val sc0 = s_empty_set;
    val sc1 = "{"^sc0^"}";
    val sc2 = "{"^sc0^","^sc1^"}";
    val sc3 = "{"^sc0^","^sc1^","^sc2^"}";
    

    val _ = print ("\r");
    val _ = print_endl ("Def.:  (0:Class) =  " ^ sc0);
    val _ = print_endl ("Def.:  (1:Class) = "  ^ sc1);
    val _ = print_endl ("Def.:  (2:Class) = "  ^ sc2);
    val _ = print_endl ("Def.:  (3:Class) = "  ^ sc3);
    val _ = print_endl ("Def.:  ...");

  in
    ()
  end
);

fun classlist_entry_show () = (
  let
    open GlobVar;
    
    val _ = print ("\r");
    val _ = print_endl ("Def.:  mark(A,n) = { {0,n} } "^s_bin_union^" { ( { {{{a}}} , n } : Class ) | (a "^s_in^" A)}");
    val _ = print_endl ("Def.:      [] = "^s_empty_set);
    val _ = print_endl ("Def.:     [A] = mark(A,1)");
    val _ = print_endl ("Def.:   [A,B] = mark(A,1) "^s_bin_union^" mark(B,2)");
    val _ = print_endl ("Def.:  ...");
    val _ = print_endl ("");

    val opd = "Ordered pair(Dunaev's)";
    val _ = newsubsection_adv YDef (
      opd
    );
    val _ = print ("\r");
    val _ = print_endl ("Def.:   (A,B) = [A,B]");
    val _ = print_endl ("");
    
    val prjstr = "Projections";

    val _ = newsubsection_adv YDef (
      prjstr
    );
    val _ = print ("\r");

    val _ = print_endl ("Def.:  pr1(L) = { a | ({{{{a}}},1} "^s_in^" L)}");
    val _ = print_endl ("Def.:  pr2(L) = { b | ({{{{b}}},2} "^s_in^" L)}");
    val _ = print_endl ("Def.:  ...");

  in
    ()
  end
);

(* eOmega/eOn/eSets/eEmptySet are defined in the pedestal (06_definitions.ML, TKT-8105). *)


fun dunaev_pr1_expanded_fm () : Truth.Expression = (
  let
    open GlobVar
    val c0 = EInject (CHEmptySet)
    val c1 = EInject (CHSingleton c0)
    fun sng t = EInject (CHSingleton t)
    fun up (t1, t2) = EInject (CHUPair (t1, t2))
    val pairAB = EInject (CHOPair (EVar vA, EVar vB))
    val cofo = EInject (HP (TpIn (up (sng (sng (sng (EVar va))), c1), pairAB)))
    val pr1_pair = EInject (HC (CpKappa (mkka va cofo)))
  in
    Fora (TyVariable_id (vA, TClass))
      (Fora (TyVariable_id (vB, TClass))
        (EInject (HPEq (pr1_pair, EVar vA))))
  end
);

fun dunaev_pr2_expanded_fm () : Truth.Expression = (
  let
    open GlobVar
    val c0 = EInject (CHEmptySet)
    val c1 = EInject (CHSingleton c0)
    val c2 = EInject (CHUPair (c0, c1))
    fun sng t = EInject (CHSingleton t)
    fun up (t1, t2) = EInject (CHUPair (t1, t2))
    val pairAB = EInject (CHOPair (EVar vA, EVar vB))
    val cofo = EInject (HP (TpIn (up (sng (sng (sng (EVar vb))), c2), pairAB)))
    val pr2_pair = EInject (HC (CpKappa (mkka vb cofo)))
  in
    Fora (TyVariable_id (vA, TClass))
      (Fora (TyVariable_id (vB, TClass))
        (EInject (HPEq (pr2_pair, EVar vB))))
  end
);


fun binary_union_def_entry_cmd () = (
  let
    val _ = print_endl ("");
    val _ = print_endl ("Special Def.:  (x "^s_bin_union^" y) = "^s_union^"{x,y}                                       ( bad def)");
    val _ = print_endl ("General Def.:  (A "^s_bin_union^" B) = { z | (z "^s_in^" A) "^s_or^" (z "^s_in^" B)}                     (good def)");
  in
    ()
  end
);


(** General definition of omega as the intersection of all successor-inductive
    (Peano-inductive) classes:
      forall (x:Class), (x in omega) <-> (forall (Q:Class), isIndClass(Q) -> (x in Q))
    By this definition and isIndClass(omega), omega is not only the smallest
    successor-inductive ordinal, but also the subseteq-minimal (least) element
    among all successor-inductive classes in the subclass (subseteq) order:
      isIndClass(omega) /\ forall (Q:Class), isIndClass(Q) -> (omega subseteq Q),
    which directly expresses countable mathematical (Peano) induction up to omega.
**)


fun omega_def_entry_cmd () = (
  let
    val _ = print_endl ("");
    val _ = print_endl ("Special Def.:            "^s_omega^"  =  "^s_inter^"{ q | isIndClass(q) }                        ( bad def)");
    val _ = print_endl ("General Def.:  "^s_fora^" x, (x "^s_in^" "^s_omega^") "^s_iff^" ("^s_fora^"  Q,  isIndClass(Q) "^s_impl^" (x "^s_in^" Q))               (good def)");
  in
    ()
  end
);


fun omega_set_axm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPSet (
        eOmega
      )))
    );
  in
    f
  end
);


fun v_ind_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPInd (
        eSets
      )))
    );
  in
    f
  end
);

fun omega_ind_thm_entry_fm () = (
  let
    open GlobVar;

    val f = (
      (EInject (HPInd (
        eOmega
      )))
    );
  in
    f
  end
);

fun on_ind_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPInd (
        eOn
      )))
    );
  in
    f
  end
);

fun tr_omega_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPTrans (
        eOmega
      )))
    );
  in
    f
  end
);

fun ord_omega_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPOrd (
        eOmega
      )))
    );
  in
    f
  end
);

fun omega_in_on_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HP (TpIn
      (
        eOmega
      ,
        eOn
      )
      )))
    );
  in
    f
  end
);


fun omega_card_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPCard (
        eOmega
      )))
    );
  in
    f
  end
);

fun on_card_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HPCard (
        eOn
      )))
    );
  in
    f
  end
);

fun v_not_card_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HP (TpNeg
      (
      (EInject (HPCard (
        eSets
      )))
      )
      )))
    );
  in
    f
  end
);


fun tarski_axm_entry_fm () =
  let
    open GlobVar
    val x = EVar vx
    val u = EVar vu
  in
    Fora (TyVariable_id (vx, TClass))
      (Impl (EInject (HPSet x))
        (Exis (TyVariable_id (vu, TClass)) (And (EInject (HPUniverse u)) (In x u))))
  end;

(* [WHY] axm_tarski_universes is a primitive pedestal axiom (TarskiAx, 06_definitions.ML). The index formula
   above must be exactly the pedestal statement; loading fails otherwise. *)
val _ =
  if Thm.Stmt_Expression (TarskiAx ()) =
     Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((tarski_axm_entry_fm ()))
  then ()
  else raise Fail "axm_tarski_universes: index formula differs from the pedestal axiom TarskiAx";

fun transitive_class_induction_thm_entry_fm () = (
  let
    open GlobVar;

    val ant1 = (
      (EInject (CHBinInter (
        (EVar vK)
      ,
        (EInject (CHPower (EVar vA)))
      )))
    );    

    val ant0 = (
      (EInject (HPSub (
        ant1
      ,
        (EVar vA)
      )))
    );    

    val ant = (
      (EInject (HP (TpConj
      [
        (EInject (HPTrans (EVar vK)))
      ,
        ant0
      ]
      )))
    );
    
    val kon = (
      (EInject (HPSub (
        (EVar vK)       
      ,
        (EVar vA)
      )))
    );

    val f
        : Truth.Expression = (
      (Fora (TyVariable_id (vK,TClass))
      (Fora (TyVariable_id (vA,TClass))
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

  in
    f
  end
);

fun soundness_def_entry_show () = (
  
);

fun soundness_of_T_axm_entry_fm () = (
  let
    open GlobVar;

    val right_fm = (EVar vphi);
    
    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        right_fm
        (***(EVar vphi)***)
      )
      )))
      )))
    );

       
    val eval_kon = (
      (EEval
        (EVar vphi)
      )
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        eval_kon
      )
      )))
      )
    );

  in
    f
  end
);


fun soundness_of_F_axm_entry_fm () = (
  let
    open GlobVar;
    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    
    val kon = (
      (EEval
        (EVar vphi)
      )
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
    );

  in
    f
  end
);

(* Omnis (pedestal rule POmnis_prf, Thm.Omnis): from a derivation of (T, G |- phi) in any theory T,
   derive (F, [] |- Holds(T, G |- phi)). The premise has no free variable of sort Variable or Type
   (PedestalDefinitions.free_codes_stmt, #8239). Displayed for T = F and G = []:
   premise <<alpha>>, conclusion Holds(F, [] |- alpha). *)
fun omnis_rul () : Rule = (
  let
    open GlobVar;
    val prem = EAnti (EVar valpha)
    val concl =
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpFau)))
      ,
        empctx
      ,
        (EVar valpha)
      )
      )))
      )))
  in
    ("Omnis", [], [prem], concl)
  end
);

(* Credo (pedestal rule PCredo_prf, Thm.Credo), entry rul_soundness_of_full_theory: from (F, [] |- Holds(S)) derive S, the
   converse of Omnis. [WHY] Until then shown as the formula
   forall phi ((F, [] |- phi) --> eval(phi)), which reads as an axiom; the pedestal rule has a premise.
   Displayed like Omnis: premise Holds(F, [] |- alpha), conclusion <<alpha>>. *)
fun credo_rul () : Rule = (
  let
    open GlobVar;
    val prem =
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpFau)))
      ,
        empctx
      ,
        (EVar valpha)
      )
      )))
      )))
  in
    ("Credo", [], [prem], EAnti (EVar valpha))
  end
);

(* The rule BinderDef with a registered binder definition of the pedestal (D11 option 2): the
   conclusion is the definition, shown with its body variable P. *)
fun binder_definition_rul (rule_name, definition) () : Rule =
  (rule_name, [], [], PedestalDefinitions.binder_canonical_formula definition);

val at_most_one_binder_rul = binder_definition_rul ("AtMostOneBinder", "def_at_most_one");
val exists_unique_binder_rul = binder_definition_rul ("ExistsUniqueBinder", "def_exists_unique");
val description_binder_rul = binder_definition_rul ("DescriptionBinder", "def_description");

(* InT (pedestal rule PInT_prf, Thm.InT): from (F, G |- phi), derived without Omnis, Credo and
   unchecked postulates, derive (T, G |- phi). *)
fun in_t_rul () : Rule = (
  let
    open GlobVar;
    fun stmt th = EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI th), EVar vGamma, EVar vphi))))))
  in
    ("InT", [TransferableProof],
     [stmt IpFau], stmt IpTau)
  end
);

fun soundness_def_entry_show () = (
  let
    val _ = Truth.Expression.show (soundness_of_T_axm_entry_fm ());
    val _ = Truth.Expression.show (soundness_of_F_axm_entry_fm ());
  in
    ()
  end
);

(* ========================================================================= *)
(* Decoupled Semantic Completeness (Omniscience, stm_semantic_completeness_of_full_theory) vs. Syntactic         *)
(* Negation-Completeness (stm_negation_completeness_of_full_theory) in MKTD1A-system (MKTD1A-theory) [Goal 4.1]:   *)
(*   Note: Fixes a previous AI model's erroneous comment that had described  *)
(*   syntactic negation-completeness on the semantic completeness formula    *)
(*   by completely decoupling the two principles into separate entries:      *)
(*   1. Semantic Completeness / Omniscience (Entry stm_semantic_completeness_of_full_theory                      *)
(*      stm_semantic_completeness_of_full_theory, pedestal constructor              *)
(*      POmnisSem_prf / POmnis_prf):                                         *)
(*        forall (phi:Fm), eval(phi) ==> (F, [] |- phi)                      *)
(*      Asserts that every sentence phi that evaluates to true under the     *)
(*      intended metatheoretic evaluation operator EEval (eval_M) is         *)
(*      derivable in the full theory F with empty undischarged context [].   *)
(*   2. Syntactic Negation-Completeness (Entry stm_negation_completeness_of_full_theory                          *)
(*      stm_negation_completeness_of_full_theory, pedestal constructor              *)
(*      POmnisNeg_prf):                                                      *)
(*        forall (phi:Fm), not (F, [] |- not phi) ==> (F, [] |- phi)         *)
(*      Asserts syntactic negation-completeness of the full theory F: if     *)
(*      the negation of sentence phi is not derivable in F from [], then     *)
(*      phi itself is derivable in F from [].                                *)
(*   3. Conditional Equivalence (reconciled with foundations/010_logic.tex): *)
(*      In a fixed classical interpretation M, soundness of F                *)
(*      ((F, [] |- psi) ==> eval_M(psi), Entry rul_soundness_of_full_theory)*)
(*      together with syntactic negation-completeness (stm_negation_completeness_of_full_theory) implies         *)
(*      semantic completeness (omniscience, stm_semantic_completeness_of_full_theory): if eval_M(phi) holds,     *)
(*      soundness rules out (F, [] |- not phi), so negation-completeness     *)
(*      yields (F, [] |- phi). Conversely, semantic completeness (stm_semantic_completeness_of_full_theory)      *)
(*      together with classical semantic bivalence (eval_M(phi) or           *)
(*      eval_M(not phi)) implies syntactic negation-completeness (stm_negation_completeness_of_full_theory).     *)
(* ========================================================================= *)

fun semantic_completeness_of_F_axm_entry_fm () = (
  let
    open GlobVar;
    
    val kon = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    
    val ant = (
      (EEval 
        (EVar vphi)
      )
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
    );
  in
    f
  end
);

val completeness_of_F_axm_entry_fm = semantic_completeness_of_F_axm_entry_fm;

fun negation_completeness_of_F_axm_entry_fm () = (
  let
    open GlobVar;

    val neg_phi = (
      EInject (HP (TpNeg
      (
        EAnti (EVar vphi) (* inside a formula, 'phi : Fm' is used through its antiquotation *)
      )))
    );

    val not_f_derives_neg_phi = (
      EInject (HP (TpNeg
      (
        EInject (HP (TpHolds
        (EInject (HA (ApStmt
        (
          EInject (HI (IpFau)),
          empctx,
          Fm_EQuote neg_phi (* D1: the slot holds the formula <~[phi]> *)
        )
        )))
        ))
      )))
    );

    val f_derives_phi = (
      EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        EInject (HI (IpFau)),
        empctx,
        EVar vphi
      )
      )))
      ))
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (EInject (HP (TpImpl
      (
        not_f_derives_neg_phi
      ,
        f_derives_phi
      )
      )))
      )
    );

  in
    f
  end
);

fun in_T_then_in_F_axm_entry_fm () = (
  let
    open GlobVar;
    
    (** Local variables: **)
    val localctxvar = vGamma;
    

    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        
        ( (EVar localctxvar))
      ,
        (EVar vphi)
      )
      )))
      )))
    );

    val kon = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        
        ( (EVar localctxvar))
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    (**  **)
    val f : Truth.Expression = (
      (Fora (TyVariable_id (localctxvar,TCtx))
      (Fora (TyVariable_id (vphi,TTruth_Expression))
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );
  in
    f
  end
);


(*********************************************************)

mute();
    open GlobVar;


    val th1 = Weak (Ctx_EQuote (XCtx_of_formulas [( (In ctB ctx))])) (SetDef vB (vx));
    val th2 = inst (EInject (HLO (VClass ctB))) th1;


    val inference = (def_to_intro th2);
    val th5 = ExisR (Fm_EQuote (In ctB ctx)) (EInject (HLO (VClass ctx))) vx (Ident Fau ( (In ctB ctx)));
    val arg = th5;
unmute();

fun example_Feature_elementary () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    val _ = (show_types:=false);

    val _ = newsubsection (
      "Elementary theorems"
    );
    val _ = Thm_show th5;

    val _ = Thm_show th1;
    val _ = Thm_show th2;
    val _ = print_endl ("");
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);


fun example_Feature_inference () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    val _ = (show_types:=false);

    
    val _ = newsubsection (
      "An example of inference rule"
    );

    val _ = Thm_show arg;
    val _ = print_endl "------------------------------------------  (def_to_intro th2)";
    val res = (inference arg);
    val _ = Thm_show res;
    val _ = print_endl ("");
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);


fun example_Feature_deduction () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    val _ = (show_types:=false);

    val _ = newsubsection (
      "An application of a deduction rule"
    );

    val res = (inference arg);
    val res2 = ImplR res;
    val _ = Thm_show res2;

    val _ = Omnis res2;
    val _ = Credo res2;

    (** GOOD: **)
    val _ = shen_test ();
    (**)

    val _ = Omnis res2;
    val _ = Credo res2;
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);


fun example_theories () = (
  let
    val _ = newsubsection_adv YAxm (
      "Theories"
    );
    val _ = print ("\r");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init (EVar GlobVar.vTheory))^" be an arbitrary theory.");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Tau)^" be a recursively axiomatizable theory of classes. (The base theory of the proof assistant.)");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Fau)^" be the theory of the intended model: the set of all sentences true in it. It is a complete extension of "^(Theory_Expression_dStr dStr_init Tau)^", not recursively axiomatizable, and admits the reflection rules.");
    val _ = print_endl ("The introducing of the types allows to hide both "^s_goedel^"'s encoding and decoding,"^(*\n*)""^" and to keep all variables on the same metalevel.");
  (*"The types are even more simple than \"simple\" types of STLC: they don't even have functions. "*)
    val _ = print_endl ("");
  in
    ()
  end
);


fun loeb_thm_entry_fm () : Truth.Expression =
  let
    open GlobVar
    val newefphi = (EVar vphi) : Truth.Expression expression
    fun Loeb (efphi:Truth.Expression expression) : Truth.Expression =
      let
        val stm1 = Stmt_Expression Tau ectx (mk_anti efphi)
        val f001 = Holds stm1
        val fphi : Truth.Expression = mk_anti (efphi)
        val f002 = Impl f001 fphi
        val f003 = Holds (Stmt_Expression Tau ectx (f002))
        val f004 = Holds (Stmt_Expression Tau ectx (mk_anti efphi))
        val f005 = Impl f003 f004
        (* [WHY] #8194, 2026-12-05: stated in F, not in the parameter E. E has no clause in the
           model (docs/reference/models/mktd1_model.tex), and read as T the statement is false, since T has
           no derivability conditions for Holds(T, .). In F it is true: it says that Loeb's
           theorem holds for T. *)
        val f006 = Holds (Stmt_Expression Fau ectx (f005))
      in
        f006
      end
  in
    Fora (TyVariable_id (vphi,TFm)) (Loeb newefphi)
  end;

fun second_incompleteness_thm_entry_fm () : Truth.Expression =
  let
    val f001 = Holds (
      (EInject (HA (ApStmt (Tau, ectx, Fm_EQuote Bot))))
    )
    val f002 = Neg f001
    val f003 = Holds (Stmt_Expression Tau ectx (f002))
    val f004 = Holds (Stmt_Expression Tau ectx (Bot) )
    val f005 = Impl (Neg f004) (Neg f003)
    (* [WHY] #8194, 2026-12-05: stated in F, as thm_loeb. *)
    val f006 = Holds (Stmt_Expression Fau ectx (f005))
  in
    f006
  end;

fun example_Loeb () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    val _ = (show_types:=false);



    val newefphi = (EVar vphi): Truth.Expression expression;


    fun Loeb (efphi:Truth.Expression expression) : Truth.Expression = (  (*(fphi:Truth.Expression)*)
      let
        val stm1 = Stmt_Expression Tau ectx (mk_anti efphi) (* D1: plain conclusion *);
        val _ = Stmt.Expression.dStr dStr_init stm1;
        val f001 = Holds stm1;

        val fphi : Truth.Expression = mk_anti (efphi);
        val f002 = Impl f001 fphi;
        val f003 = Holds (Stmt_Expression Tau ectx (f002));
        (**
        Idea:
        type depends on metalevel
        every type of every variable(?) becomes a class,
        **)
        val f004 = Holds (Stmt_Expression Tau ectx (mk_anti efphi)) ;
        val f005 = Impl f003 f004;

        val f006 = Holds (Stmt_Expression Fau ectx (f005));
      in
        f006
      end
    );  

    val _ = newsubsection_adv YThm (
      s_loeb ^ "'s theorem"
    );

    val f007 = Fora (TyVariable_id (vphi,TFm)) (Loeb newefphi);
    val _ = Truth.Expression.show f007;
    val _ = print_endl ("");
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);


fun example_SecondIncompleteness () = (
  let
    val f001 = Holds (
      (EInject (HA (ApStmt (Tau, ectx, Fm_EQuote Bot))))
    );
    val f002 = Neg f001;
    val f003 = Holds (Stmt_Expression Tau ectx (f002));
    val f004 = Holds (Stmt_Expression Tau ectx (Bot) );
    val f005 = Impl (Neg f004) (Neg f003);
    val f006 = Holds (Stmt_Expression Fau ectx (f005));

    val _ = newsubsection_adv YThm (
      s_goedel^"'s second incompleteness theorem"
    );
    val _ = Truth.Expression.show f006;
  in
    ()
  end
);

(* [WHY] useIfNeeded (shared/libs/check_selection.ML): the chain is linear; a selected check stops after
   the file named by OBELISK_CHECK_UPTO. Without it every file loads, as before. *)
val _ = CheckSelection.useIfNeeded "mktd1/library/incompleteness.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/def_generators.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/seq_kit_base.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/thm_store.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/union_from_tarski.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/conditional_from_comprehension.ML";
(* [WHY] eq_subst.ML before universe_definitions.ML (2026-12-10): definitions there use Succ,
   and their proofs get the expanded definiens by equality substitution (DefGen.unfold). *)
val _ = CheckSelection.useIfNeeded "mktd1/library/class_equality.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/eq_subst.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/numerals.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/class_injections.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/universe_definitions.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/guarded_definitions.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/let_subst.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/seq_kit.ML";
(* [WHY] PLAN 12 (#8480): the translated library files are .mktd1 files, read by
   mktd1/theories/mktd1_reader.ML after the forward kit it names (seq_kit.ML); later files cite
   their lemmas with Mktd1Reader.theorem. No file before this point cites type_conditionals. *)
val _ = CheckSelection.useIfNeeded "shared/libs/display_name.ML";
val _ = CheckSelection.useIfNeeded "mktd1/ansii_parser.ML";
val _ = CheckSelection.useIfNeeded "mktd1/theories/mktd1_reader.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/formula_lists.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/class_maps.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/universal_class_size.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/universal_class_cardinality.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/type_conditionals.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/epsilon_quantifiers.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/universal_class_tightness.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cardinal_bounds.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/unordered_set_pair.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/unordered_pair_members.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/kuratowski_injectivity.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/union_from_tightness.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/regularity.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_comparison.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/omega_cardinal.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/projection_sets.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/pair_interface_laws.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordered_pairs.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/family_models.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/type_former_models.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/m_type_coinduction.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/class_function_graphs.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/set_images.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/class_injection_bounds.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/proper_universe.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/universe_hierarchy_closure.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/class_preuniverses.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/empty_recursion_approximation.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/successor_recursion_approximation.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/limit_recursion_approximation.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/von_neumann_stages.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/set_rank.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/class_universe_stages.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/card_order_choice.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/tightness_from_union.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_iteration.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_sum.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/m_type_corecursion.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/w_type_recursion.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_sum_laws.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_product.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_product_laws.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_power.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/ordinal_arithmetic_limits.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_induction.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_cantor.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_successor.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_products.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_sums.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_squares.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_infinite_squares.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_regular.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_powers.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_cofinality.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_power_laws.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_induction_cases.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_hausdorff.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/cardinal_aleph_powers.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/aleph_sequence.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/grothendieck_universe.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/universe_height.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/inaccessible_stages.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_codes.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_relations.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_derivations.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_axioms.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_provability.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_encoding.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_code_terms.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_code_substitution.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_calculus.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_code_images.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_code_sorts.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_code_inequality.ML";
val _ = CheckSelection.useIfNeeded "mktd1/library/syntax_code_relations.ML";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/tree_branches.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/program_semantics.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_substitutions.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_kan.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_free.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_free_maps.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_shift.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_tube.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_spheres.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/cubical_chain.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/program_expressions.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/program_assignments.mktd1";
val _ = CheckSelection.readTheoryIfNeeded "mktd1/theories/hoare_triples.mktd1";
val _ = CheckSelection.useIfNeeded "mktd1/library/def_generators_apply.ML";

(** All 52 conservative definitions in entries.ML are certified and registered
    in program/mktd1/pedestal/06_definitions.ML and program/mktd1/library/universe_definitions.ML
    via PedestalDefinitions :> PEDESTAL_DEFINITIONS. **)


