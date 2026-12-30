(* The axioms and rules of predicate logic, with their side conditions, as the entries of the index show them (entries.ML).
   No library that proves a theorem uses this file. *)
use "mktd1/library/propositional_formulas.ML";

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
(*     for Gamma = []. The pedestal rule ForaR has any context, in which     *)
(*     the variable must not be free.                                        *)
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
    
    val ur = ("FA", [sidconNFV], [BtoA], B_to_FxA);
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
    
    val ur = ("EA", [sidconNFV], [AtoB], ExA_to_B);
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
