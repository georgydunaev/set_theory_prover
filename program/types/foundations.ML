(***
Verification of all theorem's proofs is too time consuming.
Writing its statement formally is a reasonable compromise.
***)

(** non-unicode version with simple double quotes:
fun strquote s = ("\"" ^ s ^ "\"");
**)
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

    val locavari = 
          (IVariable_t 
            (EVar
              GlobVar.vx
            )
          )

val empctx = (
    (EInject (Ctx_Expre_id ((*EInject*) (HL (
      LpNil
    )))))
);

(* mkka (comprehension binder) is defined in the kernel, 06_definitions.ML. *)

(*
val k_classterm0 = (
  let
    open GlobVar
  in
           (*(EInject (HQuote*)
          (EInject (HLO (VSmall_Obj
            (EInject (HSO (SDpExpression
            (** (EInject (HQuote **)
            (EInject (HLO (VClass
            (EAnti (EVar vk))
            )))
            (** )) **)
            )))
          )))
          (*))*)
  end
);

val k_classterm1 = (
  let
    open GlobVar
  in
           (*(EInject (HQuote*)
          (EInject (HLO (VSmall_Obj
            (EInject (HSO (SDpExpression
          (EInject (HLO (VSmall_Obj
            (EInject (HSO (SDpExpression

            (EInject (HLO (VClass
            (EAnti (EVar vk))
            )))

            )))
          )))
            )))
          )))
          (*))*)
  end
);

val k_classterm2 = (
  let
    open GlobVar
  in
           (*(EInject (HQuote*)
          (EInject (HLO (VSmall_Obj
            (EInject (HSO (SDpExpression
          (EInject (HLO (VSmall_Obj
            (EInject (HSO (SDpExpression

            (*(EInject (HLO (VClass*)
            (EVar vk)
            (*)))*)

            )))
          )))
            )))
          )))
          (*))*)
  end
);
*)
(****
val k_classterm000 = (
  let
    open GlobVar
  in
    (EInject (HLO (VClass_Expression
      (* (EAnti *)
        (EVar vk)
      (* ) *)
    )))
  end
); (**DEPRECATED? NO! (see the comprehension scheme) **)
****)
val k_classterm001 = (
  let
    open GlobVar
  in
    (EInject (HLO (VClass
      (EAnti 
        (EVar vk)
      )
    )))
  end
);

(*val k_classterm = k_classterm001;*)

(**

[| Subst (\phi:Fm) (<x>:Large.Obj.Expression) (<z>:Variable.Expression) |]
===
\phi[x/(z:[|typeof <x>|])]
===
\phi[x/(z:[|<Class>|])]
===
\phi[x/(z:Class)]

**)
(**not used
    val evty = (EInject (HTyV (
      (
        (EInject (IVariable_Expre 
        tmp_Name_EXPRESSION vz
        ))
      ,
        (EInject (HQuote
          TClass
        ))
      )
    )));
**)
(* 
    val ef =
        (EInject (HQuote (
          (EVar vphi)
        )));
*)  
    val ef = (EVar GlobVar.vphi);

(**REJ
    val internal = (
       (EInject (H_Fm_TyBound (
       (EInject (HTyB (
       (**AnyBind**)
       (
         evty
       ,
         ef
       )
       )))     
       )))
      );
**)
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


   
fun A01_axm_fm () = (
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

    val f = (
      (EInject (HP (TpImpl
      (
        A
      ,
        BtoA
      )
      )))
    );

  in
    f
  end
);



fun A02_axm_fm () = (
  let
    open GlobVar;
     
        
    val BtoC = (
      (EInject (HP (TpImpl
      (
        B
      ,
        C
      )
      )))
    );

    val AtoB = (
      (EInject (HP (TpImpl
      (
        A
      ,
        B
      )
      )))
    );

    val AtoC = (
      (EInject (HP (TpImpl
      (
        A
      ,
        C
      )
      )))
    );

    val AtoB_to_AtoC = (
      (EInject (HP (TpImpl
      (
        AtoB
      ,
        AtoC
      )
      )))
    );

    val A_to_BtoC = (
      (EInject (HP (TpImpl
      (
        A
      ,
        BtoC
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        A_to_BtoC
      ,
        AtoB_to_AtoC
      )
      )))
    );

  in
    f
  end
);


fun A03_axm_fm () = (
  let
    open GlobVar;
             
    val AandB = (
      (EInject (HP (TpAnd
      (
        A
      ,
        B
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        AandB
      ,
        A
      )
      )))
    );

  in
    f
  end
);



fun A04_axm_fm () = (
  let
    open GlobVar;
        
    val AandB = (
      (EInject (HP (TpAnd
      (
        A
      ,
        B
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        AandB
      ,
        B
      )
      )))
    );

  in
    f
  end
);



fun A05_axm_fm () = (
  let
    open GlobVar;
             
    val AandB = (
      (EInject (HP (TpAnd
      (
        A
      ,
        B
      )
      )))
    );

    val B_to_AandB = (
      (EInject (HP (TpImpl
      (
        B
      ,
        AandB
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        A
      ,
        B_to_AandB
      )
      )))
    );

  in
    f
  end
);



fun A06_axm_fm () = (
  let
    open GlobVar;
             
    val AorB = (
      (EInject (HP (TpOr
      (
        A
      ,
        B
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        A
      ,
        AorB
      )
      )))
    );

  in
    f
  end
);



fun A07_axm_fm () = (
  let
    open GlobVar;
             
    val AorB = (
      (EInject (HP (TpOr
      (
        A
      ,
        B
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        B
      ,
        AorB
      )
      )))
    );

  in
    f
  end
);



fun A08_axm_fm () = (
  let
    open GlobVar;
     
        
    val AorB = (
      (EInject (HP (TpOr
      (
        A
      ,
        B
      )
      )))
    );

    val AtoC = (
      (EInject (HP (TpImpl
      (
        A
      ,
        C
      )
      )))
    );

    val BtoC = (
      (EInject (HP (TpImpl
      (
        B
      ,
        C
      )
      )))
    );

    val AorB_to_C = (
      (EInject (HP (TpImpl
      (
        AorB
      ,
        C
      )
      )))
    );

    val BtoC__to__AorB_to_C = (
      (EInject (HP (TpImpl
      (
        BtoC
      ,
        AorB_to_C
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        AtoC
      ,
        BtoC__to__AorB_to_C
      )
      )))
    );

  in
    f
  end
);





fun A09_axm_fm () = (
  let
    open GlobVar;
     



    val Atobot = (
      (EInject (HP (TpImpl
      (
        A
      ,
        Bot
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        negA
      ,
        Atobot
      )
      )))
    );

  in
    f
  end
);



fun A10_axm_fm () = (
  let
    open GlobVar;
     
    

    val negB = (
      (EInject (HP (TpNeg
      (
        B
      )
      )))
    );


    val AtonegB = (
      (EInject (HP (TpImpl
      (
        A
      ,
        negB
      )
      )))
    );

    val AtonegB_to_negA = (
      (EInject (HP (TpImpl
      (
        AtonegB
      ,
        negA
      )
      )))
    );

    val f = (
      (EInject (HP (TpImpl
      (
        AtoB
      ,
        AtonegB_to_negA
      )
      )))
    );

  in
    f
  end
);





fun A11_axm_fm () = (
  let
    open GlobVar;

    val f = (
      (EInject (HP (TpImpl
      (
        Bot
      ,
        A
      )
      )))
    );

  in
    f
  end
);



fun A12_axm_fm () = (
  let
    open GlobVar;
         

    val f = (
      (EInject (HP (TpOr
      (
        A
      ,
        negA
      )
      )))
    );

    (*
    val f = (
      (EInject (HP (TpOr
      (
        A
      ,
        f
      )
      )))
    );
    *)

  in
    f
  end
);


fun A13_axm_fm () = (
  let
    open GlobVar;

    val f = (
      (EInject (HP (TpTop)))
    );

  in
    f
  end
);


fun MP_rul () : Rule = (
  let
    open GlobVar;
     


(*
    val _ = newsubsection_adv YRul (
      "Modus Ponens"
    );
    val _ = print_endl "(((((((((";
    val _ = print "min : ";
    val _ = Truth.Expression.show A;
    val _ = print "maj : ";
    val _ = Truth.Expression.show AtoB;
    (*val _ = Thm_show arg;*)
    val _ = print_endl "------------------------------------------  (MP)";
    (*val res = (inference arg);*)
    val _ = print "res : ";
    val _ = Truth.Expression.show B;
    (*val _ = Thm_show res;*)
    val _ = print_endl ")))))))))";
    val _ = print_endl ("");
*)
    val ur = ("MP", [], [A, AtoB], B);
  in
    ur
  end
);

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
      (EInject (HP (TpAnd
      (
        AtoB
      ,
        BtoA
      )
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
    (*val A  = (EVar vA);*)

    val FxA = (
      (Fora 
        (TyVariable_id (
            myvx
          ,
            TX(*TClass*)
        ))
        A
      )
    );
    val ExA = (
      (Exis 
        (TyVariable_id (
            myvx
          ,
            TX(*TClass*)
        ))
        A
      )
    )
    (*val A = (EVar vA);*)
    val t = (EVar vt);
    val t' = (
      (EInject (HLO (VClass(**TODO: !!! ???**)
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
(*
    val TX = (EVar vX);
*)
    val t  = (EVar vt);

    val Fxphi = (
      (Fora 
        (TyVariable_id (
            myvx
          ,
            TX(*TClass*)
        ))
        (EAnti zphi)
      )
    );
    val Exphi = (
      (Exis 
        (TyVariable_id (
            myvx
          ,
            TX(*TClass*)
        ))
        (EAnti zphi)
      )
    )

    val t' = (
      (EInject (HLO (VClass(**TODO: !!! ??? for _let **)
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
          (***
          (EInject (HLT (VClass    (** i.e. a class-term is given **)
          (EVar vt)
          )))
          ***)
          
          (*** REJECTED?: NO TYPE NEEDED?
          (EInject (HLT (VTyVa    (** i.e. a class-term is given **)
          (
            (EVar vt)
          ,
            (*TX*) ((EVar vX))
          )          
          )))
          ***)
          (EVar vt)
          
        ,
          ((*EAnti*) (EVar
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
   
fun D1_axm_fm () = (
  let
    open GlobVar;

    val f = (
      (Exis 
        (TyVariable_id (
            vK
          ,
            (TClass)
        ))
        Top
      )
    );
  in
    f
  end
);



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

(*    val res_phi = Fxphi_to_phitx; *)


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
    
    
(*    val res = res_phi *)

end

val sidconFFI = (FFI ((EVar GlobVar.vt),(EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vphi)));

val sidconNFV = (NFV ((EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vbeta)));

(* *)

(** orig
val sidconxvar = (varIsOf
   (
     (EVar GlobVar.vx),
     TVariable
     (*(EVar GlobVar.vX)*)
   )
);
**)

val sidconxvar = (termIsOf 
  (
    (EVar GlobVar.vx), 
    TVariable(*TName*)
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
     
    (** 
    val _ = print_endl "(((((((((";
    val _ = print_endl ffistr;
    val _ = print_endl "------------------------------------------  (FI)";(*S1*)
    (*val res = (inference arg);*)
    (***)
    val _ = print_endl "res : (forall ({|x|}:[|X|]), [|phi|]) -> [|phi(t/x)|]";
    (***)
    val _ = print_endl ")))))))))";

    val _ = print_endl "Alternatives(WIP):";
    val _ = print "Either res1 : ";
    val _ = Truth.Expression.show PREDICATE_FORMULAS.res;
    val _ = print "    or res2 : ";
    val _ = Truth.Expression.show PREDICATE_FORMULAS.res_philet;
(**
    val _ = print "    or res3 : bad";
    val _ = Truth.Expression.show res_let;
**)
    val _ = print_endl ("");
    **)
    val ur = ("FI", [sidconFFI], [], PREDICATE_FORMULAS.Fxphi_to_phitx);
  in
    ur
  end
);
(*
fun unused_FI_cmd () : Rule = (
    val _ = print_endl "Alternatives(WIP):";
    val _ = print "Either res1 : ";
    (*val _ = print_endl "res : (forall ({|x|}:[|X|]), [|phi|]) -> [|phi(t/x)|]";*)
    val _ = Truth.Expression.show PREDICATE_FORMULAS.res;
    val _ = print "    or res2 : ";
    val _ = Truth.Expression.show PREDICATE_FORMULAS.res_philet;
);
*)

fun EI_rul () : Rule = (
  let
    open GlobVar;
(*     
    val A = (EVar vA);
    val B = (EVar vB);

    val AtoB = (
      (EInject (HP (TpImpl
      (
        A
      ,
        B
      )
      )))
    );

    val _ = print_endl "(((((((((";
    val _ = print_endl ffistr;
    val _ = print_endl "------------------------------------------  (EI)"; (*S2*)
    (*val res = (inference arg);*)
    val _ = print "res : [|phi(t/x)|] -> (exists (x:X), [|phi|]) \n";
    (*val _ = Truth.Expression.show B;*)
    (*val _ = Thm_show res;*)
    val _ = print_endl ")))))))))";
    val _ = print_endl ("");
*)  

    val ur = ("EI", [sidconFFI], [], PREDICATE_FORMULAS.phitx_to_Exphi);
  in
    ur
  end
);



    
(* ========================================================================= *)
(* Quantifier Inference Rules (Section 2: 2.04 FA, 2.05 EA, 2.06 Gen)        *)
(* Context Freshness Formalization in MKTD1-system (MKTD1-theory):           *)
(*   - In the MKTD1-system sequent kernel (program/newchecker/05_rules.ML),  *)
(*     the primitive quantifier rules PForaR_prf (ForaR_Stmt_Expression) and *)
(*     PExisL_prf (ExisL_Stmt_Expression) explicitly enforce the context     *)
(*     freshness side condition not Ctx.IFV(v, Gamma) over the undischarged  *)
(*     assumption context Gamma.                                             *)
(*   - The Section 2 object-level inference rule displays below              *)
(*     (2.04 RulForallAbstraction, 2.05 RulExistsAbstraction, and            *)
(*     2.06 RulGeneralisation) represent theorem-level rules specialized     *)
(*     to the empty undischarged context Gamma = [] (where closed background *)
(*     axioms have no free variables, so not Ctx.IFV(x, []) holds            *)
(*     vacuously).                                                           *)
(*   - Accordingly, 2.04 (FA_rul) and 2.05 (EA_rul) carry the formula        *)
(*     freshness side condition sidconNFV = NFV(X, x, beta) ("variable x     *)
(*     of type X does not occur free in formula beta"), while 2.06           *)
(*     (Generalisation_rul) has empty object-level side condition list []    *)
(*     for Gamma = [] and is paired with its full context-indexed metatheory *)
(*     counterpart 4.02 AxmMetaGeneralisation (generalisation_def_entry_fm), *)
(*     which explicitly requires the context freshness side condition        *)
(*     not Ctx.IFV(v, Gamma) via TpNeg (TpCtxIFV (v, Gamma)).                *)
(* ========================================================================= *)

fun FA_rul () : Rule = (
  let
    open GlobVar;
     
(*
    val A = (EVar vA);
    val B = (EVar vB);
*)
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
    (*B1*)
    val ur = ("FA", [sidconNFV], [BtoA], B_to_FxA);
  in
    ur
  end
);


fun EA_rul () : Rule = (
  let
    open GlobVar;
     
(*
    val A = (EVar vA);
    val B = (EVar vB);

    val AtoB = (
      (EInject (HP (TpImpl
      (
        A
      ,
        B
      )
      )))
    );
*)
    val ExA_to_B = (
      (EInject (HP (TpImpl
      (
        ExA
      ,
        B
      )
      )))
    );
    (*B2*)
    val ur = ("EA", [sidconNFV], [AtoB], ExA_to_B);
  in
    ur
  end
);





fun Generalisation_rul () : Rule = (
  let
    open GlobVar;
(*
    val A  = (EVar vA);
    val TX = (EAnti (EVar vX));
*)

    val FxA = (
      (Fora 
        (TyVariable_id (
            myvx
          ,
            TX(*TClass*)
        ))
        A
      )
    );

(*
    val nfvstr = "[variable x of type X does not occure free in formula B]";
    val nfvstr = "[variable x does not occure free in context Gamma]"; stop.
*)
(*
    val _ = print_endl "(((((((((";
    (*NO val _ = print_endl nfvstr;*)
    (*
    val _ = print_endl "asm : A";
    *)
    val _ = print "asm : ";
    val _ = Truth.Expression.show A;

    val _ = print_endl "------------------------------------------  (Gen)";
    (*
    val _ = print_endl "res : (forall (x:X), A)";
    *)
(**)
    val _ = print "res : ";
    val _ = Truth.Expression.show FxA;
(**)
    (*val _ = Thm_show res;*)
    val _ = print_endl ")))))))))";
    val _ = print_endl ("");
    *)
    val ur = ("Gen", [(*NFV ()*)], [A], FxA);
  in
    ur
  end
);


fun class_comprehension_rul () = (
  let
    open GlobVar

   
    val xinccxphi : Truth.Expression = (
      (EInject (HP (TpIn
      (
        (EVar
          locavari
        )
      (*
      (EInject (HC (CpSets
      )))
      *)
      ,
        (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 
(**
(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vx,TClass))
      ,
        (EInject (HP (TpTop)))
      )
)))
**)
(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (*(LVariable_id vx)*)
        (*(LVariable_id (IVariable_t (EVar vx)))*)
        (LVariable_id locavari)
      ,
        (*
        (EInject ((*HQuote*) ((*EInject*) (HP (TpTop)))))
        *)
        (EAnti 
          (EVar
            GlobVar.vphi
          )
        )
      )
)))


        )))))
      )
      )))
    );
    
    val anvxset = (
      (EInject (HP (TpSet
      (
        (*(EAnti (EVar GlobVar.vphi))*)
        (EVar (IVariable_t (EVar 
          GlobVar.vx
        )))
      )
      )))
    );
    
    val con = (
      (EInject (HP (TpAnd
      (
        anvxset
      ,
        (EAnti (EVar GlobVar.vphi))
      )
      )))
    );

    val f = (
      (EInject (HP (TpIff
      (
        xinccxphi
      ,
        con
      )
      )))
    );

    val ur =
      ("CCR", [sidconxvar, sidconphifm], [], f);
  in
    ur
  end
);

(***
fun class_comprehension_rul_show () = (
  let
    open GlobVar;


    
    val res = (
    
    );
    (*val _ = print_endl ("(((((((((");*)
(*
    val _ = print_endl nfvstr;
    val _ = print_endl "asm : A";
*)
    val _ = print_endl ("["^sphi^" is a formula]");
    val _ = print_endl ("[x is a class variable]");
    val _ = print_endl ("------------------------------------------  (CCR)");
    (*val res = (inference arg);*)
    val _ = print_endl (
 "(({|x|}"
 ^sIn
 ^"{ {|x|} |[|"^sphi^"|]}) <-> (({|x|} set)/\\[|"^sphi^"|]))"
    );
(**
    val _ = print "res : ";
    val _ = Truth.Expression.show res;
**)
    (*val _ = Thm_show res;*)
    (*val _ = print_endl (")))))))))");*)
    (*val _ = print_endl ("");*)
  in
    ()
  end
);
***)





fun class_comprehension_meta_axm_fm () = (
  let
    open GlobVar;
    
    val lhs = (
      (EInject (HP (TpIn
      (
        (EAnti (EVar vk))
      ,
        (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 
          (Fm_LBound_id (LBound_id ((**AnyBind**)
          (
            (*
            (LVariable_id vx)
            *)
            (LVariable_id locavari)
          ,
            (EAnti
              (EVar vphi)
            )
          )
          )))
        )))))
      )
      )))
    );

    val rhs1 = (
      (EInject (HP (TpSet
      (
        (EAnti (EVar vk))
      )
      )))
    );

    val rhs2 = (
      ((*EAnti*)(**sic! let **)
        (ESubst
          (
            (EAnti
              (EVar vphi)
            )
          ,
            (***
            (EInject (HLO (VClass
              (EVar vk)
            )))
            ***)
            (*(EInject (HQuote *)
            k_classterm001
            (*))*)
            (*(EInject (EVar vk))*)
          ,
            (**(vx)**)
            (*(IVariable_t (EVar vx))*)
            (IVariable_t 
            (*(EAnti*)
            (EVar vx)
            (* )*)
            )
            
          )
        )
      )
    );
    
    (***?
    val rhs2 = (
      (EAnti
        (EInject
        (HSubst
          (
            (EVar vphi)
          ,
            (***
            (EInject (HLO (VClass
              (EVar vk)
            )))
            ***)
            (*(EInject (HQuote *)
            k_classterm001
            (*))*)
            (*(EInject (EVar vk))*)
          ,
            (vx)
          )
        )
        )
      )
    );
    ***)

    val rhs = (
      (EInject (HP (TpAnd
      (
        rhs1
      ,
        rhs2
      )
      )))
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression))
      (Fora 
        (TyVariable_id (
            vx
          ,
            (*TClass_Variable*) 
            TVariable
            (*(TName)*)
        ))
      (Fora (TyVariable_id (vk,TClass_Expression))

      (EInject (HP (TpImpl
        (
        
      (EInject (HP (TpFFI
        (
          (** ((*EInject*)EVar vphi) **)
          (*(EInject (HLO (VTruth_Expression
            (EVar vphi)
          )))*)
            (EInject (HLT (VTruth(*_Expression*)
                (EVar vphi)
            )))

        ,
          (**
          (EInject (HQuote (
            (EInject (HLO (VClass
              (EVar vk)
            )))
          )))
          **)
          (**
          (EVar vk)
          **)
          (** ???
            (EInject (HLO (VSmall_Obj'
            (EInject (HSO (SDpExpression
            (* (EInject (HLO (VLarge_Obj *)
            (EInject (HQuote
            (EInject (HLO (VClass
              (EVar vk) (* VClass_Expression *)
            )))
            ))
            (* ))) *)
            )))
            )))
          **)
          (*(EVar vk)*)
          (*
          (EInject (HQuote
          (EInject (HLO (VSmall_Obj
            (EInject (HSO (SDpExpression
            (** (EInject (HQuote **)
            (EInject (HLO (VClass
            (EAnti (EVar vk))
            )))
            (** )) **)
            )))
          )))
          ))
          *)
          (**LAST-1
          k_classterm000
          **)
          (**LAST
          (EInject (HQuote (
            (EInject (HLO (VClass(*_Expression*)
              (EAnti
                (EVar vk)
              )
            )))
          )))
          **)
            (EInject (HLT (VClass(*_Expression*)
                (EVar vk)
            )))
        ,
          (EVar vx)
          (**((*EInject*)EVar vx)**)
            (**(IVariable_t 
            (*(EAnti*)
            (EVar vx)
            (* )*)
            )**)
            (*
            (EInject
            (IVariable_Expre
              (HQuote
              (EVar vx)
              )
            )
            )
            *)
          
        )
      )))

        ,
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpTau)))
      ,
        empctx
      ,
        ((EInject (HP (TpIff
        (
          lhs
        ,
          rhs
        )
        ))))
      )
      )))
      )))
      
        )
      )))

      )
      )
      )
    );
  in
    f
  end
);

(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun isSet_def_fm () = (
  let
    open GlobVar;

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (EInject (HP (TpIff
      (
        (EInject (HP (TpSet
          (EVar vX)
        )))
      ,
        (
          Exis
          (TyVariable_id (vY,TClass))  
          (EInject (HP (TpIn (
            (EVar vX)
          ,
            (EVar vY)
          ))))
        )
      )
      )))
      )
    )
  in
    f
  end
);

fun isProper_def_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HP (TpProper
      (
        (EVar vK)
      )
      )))
    );
    
    val kon = (
      (EInject (HP (TpNeg
      (EInject (HP (TpSet
        (EVar vK)
      )))
      )))
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vK,TClass))
      (EInject (HP (TpIff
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


fun empty_set_def_fm () = (
  let
    open GlobVar;

    val f : Truth.Expression = (
      (EInject (HP (TpEq
      (
      (EInject (HC (CpEmptySet
      )))
      ,
      (EInject (HC (CpKappa ((*EInject*) ((*HQuote*)
      
(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id vx)
      ,
        (EInject ((*HQuote*) ((*EInject*) (HP (TpBot)))))
      )
)))

      )))))
      )
      )))
    );

  in
    f
  end
);

(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun universal_class_def_fm () = (
  let
    open GlobVar;
    
    val f : Truth.Expression = (
      (EInject (HP (TpEq
      (
      (EInject (HC (CpSets
      )))
      ,
      (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 
(**
(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vx,TClass))
      ,
        (EInject (HP (TpTop)))
      )
)))
**)
(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id vx)
      ,
        (EInject ((*HQuote*) ((*EInject*) (HP (TpTop)))))
      )
)))


      )))))
      )
      )))
    );

  in
    f
  end
);
**)


fun subclass_def_fm () = (
  let
    open GlobVar;

    val XsubY : Truth.Expression = (
      (EInject (HP (TpSub (
        (EVar vX)
      ,
        (EVar vY)
      ))))
    );

    val ainX : Truth.Expression = (
      (EInject (HP (TpIn (
        (EVar va)
      ,
        (EVar vX)
      ))))
    );

    val ainY : Truth.Expression = (
      (EInject (HP (TpIn (
        (EVar va)
      ,
        (EVar vY)
      ))))
    );

    
    val rhs : Truth.Expression = (
      (Fora (TyVariable_id (va,TClass))
      (EInject (HP (TpImpl (
        ainX
      ,
        ainY
      ))))
      )
    );
    
(*
    val YsubX : Truth.Expression = (
      (EInject (HP (TpSub (
        (EVar vY)
      ,
        (EVar vX)
      ))))
    );

    val XeqX : Truth.Expression = (
      (EInject (HP (TpSub (
        (EVar vY)
      ,
        (EVar vX)
      ))))
    );
*)

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      (EInject (HP (TpIff (
        XsubY
      ,
        rhs
      ))))

      )
      )
    );
  in
    f
  end
);
**)



fun emptyset_is_subclass_thm_fm () = (
  let
    open GlobVar;

    val emptysubx : Truth.Expression = (
      (EInject (HP (TpSub (
        (EInject (HC (CpEmptySet)))
      ,
        (EVar vX)
      ))))
    );
    val f : Truth.Expression = (
      Fora (TyVariable_id (vX,TClass))
      emptysubx
    );

    (** Explanations:
    val vx = Name "x": Variable;
    val TClass
            = (EInject (HHI OClass)) : Huge_Col_Expre sion;
    val ... = (EInject (HC (CpEmptySet))) : Class_Expre sion;
    val ... = (EVar vx) : Class_Expre sion;
    **)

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
        (EInject (HP (TpEq
        (
          (EVar vX)
        ,
          (EVar vY)
        )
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
        (EInject (HP (TpEq
        (
          (EVar vX)
        ,
          (EVar vY)
        )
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
        (EInject (HP (TpEq
        (
          (EVar vX)
        ,
          (EVar vY)
        )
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
fun EEq p = (EInject (HP (TpEq p )));
(*...*)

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
        (EInject (HP (TpEq
        (
          (EVar vX)
        ,
          (EVar vY)
        )
        )))

      )
      )))
    );

val f1 = (
      (EInject (HP (TpAnd
      (
          (EInject (HP (TpSet (EVar vX))))
      ,
          (EInject (HP (TpSet (EVar vY))))
      )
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
      (EInject (HP (TpAnd
      (
      (EInject (HP (TpSub
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
      ,
      (EInject (HP (TpSet
        (EVar vB)
      )))
      )
      )))
    );
    
    val kon = (
      (EInject (HP (TpSet
        (EVar vA)
      )))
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
      (EInject (HP (TpSet
        (EVar vX)
      )))
    );
    
    val kon = (
      (EInject (HP (TpSet
        (Power (EVar vX))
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




fun regularity_axm_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HP (TpSub
      (
        (Power (EVar vX))
      ,
        (EVar vX)
      )
      )))
    );
    
    val kon = (
      (EInject (HP (TpSub
      (
        constV 
      ,
        (EVar vX)
      )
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

(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun hereditary_def_fm () = (
  let
    open GlobVar;

    val kon : Truth.Expression = (
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpIn
          (
            (EVar vB)
          ,
            (EVar vA)
          )
        )))
      ,
        (Fora (TyVariable_id (vX,TClass))
        (EInject (HP (TpImpl
        (
          (EInject (HP (TpSub
            (
              (EVar vX)
            ,
              (EVar vB)
            )
          )))
        ,
          (EInject (HP (TpIn
            (
              (EVar vX)
            ,
              (EVar vA)
            )
          )))
        )
        )))
        )
      )
      )))
      )
    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vA,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpHereditary
          (EVar vA)
        )))
      ,
        kon
      )
      )))
    );
  in
    f
  end
);

fun powerful_def_fm () = (
  let
    open GlobVar;

    val kon : Truth.Expression = (
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpIn
          (
            (EVar vB)
          ,
            (EVar vU)
          )
        )))
      ,
        (EInject (HP (TpIn
        (
          (EInject (HC (CpPower
            (
              (EVar vB)
            )
          )))
        ,
          (EVar vU)
        )
        )))
      )
      )))
      )
    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpPowerful
          (EVar vU)
        )))
      ,
        kon
      )
      )))
    );
  in
    f
  end
);

fun pairful_def_fm () = (
  let
    open GlobVar;
        
    val ainu = (
        (EInject (HP (TpIn
          (
            (EVar vA)
          ,
            (EVar vU)
          )
        )))
    );

    val binu = (
        (EInject (HP (TpIn
          (
            (EVar vB)
          ,
            (EVar vU)
          )
        )))
    );

    
    val together = (
        (EInject (HP (TpAnd
          (
            ainu
          ,
            binu
          )
        )))
    );

    val kon : Truth.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpImpl
      (
        together
      ,
        (EInject (HP (TpIn
        (
          (EInject (HC (CpUPair
            (
              (EVar vA)
            ,
              (EVar vB)
            )
          )))
        ,
          (EVar vU)
        )
        )))
      )
      )))
      )
      )
    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpPairful
          (EVar vU)
        )))
      ,
        kon
      )
      )))
    );
  in
    f
  end
);


fun tight_def_fm () = (
  let
    open GlobVar;

    val kon : Truth.Expression = (
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpSub
          (
            (EVar vB)
          ,
            (EVar vU)
          )
        )))
      ,
        (EInject (HP (TpIff
        (

        (EInject (HP (TpLess
        (
          (EVar vB)
        ,
          (EVar vU)
        )
        )))

        ,

        (EInject (HP (TpIn
        (
          (EVar vB)
        ,
          (EVar vU)
        )
        )))

        )
        )))
      )
      )))
      )
    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpTight
          (EVar vU)
        )))
      ,
        kon
      )
      )))
    );
  in
    f
  end
);
**)


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun universe_def_entry_fm () = (
  let
    open GlobVar;

    val kon : Truth.Expression = (
    (EInject (HP (TpAnd
    (
      (EInject (HP (TpIn
      (
        eOmega (*(EInject (HC (CpOmega)))*)
      ,
        (EVar vU)
      )
      )))
    ,
      (EInject (HP (TpAnd
      (
        (EInject (HP (TpAnd
          (
            (EInject (HP (TpTrans
              (EVar vU)
            )))
          ,
            (EInject (HP (TpHereditary
              (EVar vU)
            )))
          )
        )))
      ,
        (EInject (HP (TpAnd
          (
            (EInject (HP (TpPowerful
              (EVar vU)
            )))
          ,
            (EInject (HP (TpTight
              (EVar vU)
            )))
          )
        )))
      )
      )))
    )
    )))
    );

    val konnew : Truth.Expression = (
      (EInject (HP (TpAnd
      (
          kon
        ,
          (EInject (HP (TpPairful
            (EVar vU)
          )))
      )
      )))

    );

    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpUniverse
          (EVar vU)
        )))
      ,
        konnew
      )
      )))
    );
  in
    f
  end
);


(*
fun hereditary_def_entry_show () = ();
fun   powerful_def_entry_show () = ();
fun      tight_def_entry_show () = ();
fun   universe_def_entry_show () = ();
*)



fun trans_def_fm () = (
  let
    open GlobVar;

    val kon : Truth.Expression = (
      Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpIn
          (
            (EVar vB)
          ,
            (EVar vA)
          )
        )))
      ,
        (EInject (HP (TpSub
          (
            (EVar vB)
          ,
            (EVar vA)
          )
        )))
      )
      )))

    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vA,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpTrans
          (EVar vA)
        )))
      ,
        kon
      )
      )))
    )
  in
    f
  end
);
**)



(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun ord_def_fm () = (
  let
    open GlobVar;

    val kon : Truth.Expression = (
      (EInject (HP (TpAnd
      (
        (EInject (HP (TpTrans
          (EVar vA)
        )))
      ,
        Fora (TyVariable_id (vB,TClass))
        (EInject (HP (TpImpl
          (
            (EInject (HP (TpIn
              (
                (EVar vB)
              ,
                (EVar vA)
              )
            )))
          ,
            (EInject (HP (TpTrans
              (EVar vB)
            )))
          )
        )))
      )
      )))

    );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (vA,TClass)) 
      (EInject (HP (TpIff
      (
        (EInject (HP (TpOrd
          (EVar vA)
        )))
      ,
        kon
      )
      )))
    );
  in
    f
  end
);

fun uniq_def_fm () = (
  let
    open GlobVar;

(**** GOOD, PREVIOUS VARIANT
    val ant = (
      (EInject (HP (TpUniq 

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vz, TClass))
      ,
        (EVar vphi)
      )
)))

      )))
    );
****)
    (*val evty = (EInject (HTyV (
      (
        (EInject (tmp_Name_EXPRESSION vz))
      ,
        (EInject (HQuote
          TClass
        ))
      )
    )));

    val ef = (EVar vphi);

    val internal = (
       (EInject (H_Fm_TyBound (
       (EInject (HTyB (
       (**AnyBind**)
       (
         evty
       ,
         ef
       )
       )))     
       )))
      );


    val ant = (
      (EInject (HP (TpUniq
      
      )))
    );*)

(**** lll*)
    val ant = (
      (EInject (HP (TpUniq(*OLD*)

(**REJ internal **)
(**)
(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vz, TClass))
      ,
        (EAnti (EVar vphi))
      )
)))
(**)

      )))
    );
(*****)
(** OBSOLETE
    val su1 = (
      (EInject (HP (TpSubst3

(
  (Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vz, TClass))
      ,
        ((*EAnti*) (EVar vphi))
      )
  )))
,
  (** do not confuse with just (EVar vx) **)
  (EInject (HLO (VClass
    (EVar vx)
  )))
)
      )))
    );

    val su2 = (
      (EInject (HP (TpSubst

(
  (Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vz, TClass))
      ,
        ((*EAnti*) (EVar vphi))
      )
  )))
,
(*EVar vy*)
  (EInject (HLO (VClass
    (EVar vy)
  )))
)

      )))
    );


**)
    val su1 = (
      (** (EInject (HP (TpSubst **)
      (EAnti (EInject (HSubst
(
  (* (EInject (HQuote *)
  (EVar vphi)
  (* )) *)
,
  (*
  (** do not confuse with just (EVar vx) **)
  (EInject (HLO (VClass
    (EVar vx)
  )))
  *)

  (** better, but still not great
  (EInject (HLO (VClass_Expression
    (EInject (HQuote (EVar vx)))
  )))
  **)
  (***
  (EInject (HQuote
  (EInject (HLO (VClass(*_Expression*)
    ((**EInject**) ((**HQuote**) (EVar vx)))
  )))
  ))
  **)
  (EInject (HLT (VClass
  (* (EVar vq) *)
  (EVar vx)
  )))
,
  (*
  (EInject (Name(*=Variable_id*) vz))
  *)
  (*(*EVar*) vz*)
  (***
  EInject (tmp_Name_EXPRESSION vz)
  ***)
  (EInject (IVariable_Expre 
  (HQuote (EInject (IName_Expre
  ((*EInject*) (HS
    "z"
  ))  
  )))
  ))
)
      )))
      (** ))) **)

    );


    val su2 = (
      (** (EInject (HP (TpSubst **)
      (ESubst
(
      (EAnti
  (EVar vphi)
      )
,
  (** do not confuse with just (EVar vx) **)
  (EInject (HLO (VClass
    (EVar vy)
  )))
,
  (*(EInject (Name(*=Variable_id*) vz))*)
  ((*EVar*) vz)
)
      )
      

      (** ))) **)      
    );


    val kon = (
      (Fora (TyVariable_id (vx,TClass))
      (Fora (TyVariable_id (vy,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpAnd
        (
          su1
        ,
          su2
        )
        )))
      ,
        (EInject (HP (TpEq
        (
          (EVar vx)
        ,
          (EVar vy)
        )
        )))
      )
      )))
      )
      )
    );

    val f : Truth.Expression = (
      Fora (TyVariable_id (vphi,TTruth_Expression))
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






fun unary_IU_def_fm_f arCpU arTpE arTpAnd _ () = (
  let
    open GlobVar;

    val lhs = (
      (EInject (HC (arCpU 
        (EVar vK)
      )))
    );

    val xiny = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        (EVar vy)
      )
      )))
    );

    val yinK = (
      (EInject (HP (TpIn
      (
        (EVar vy)
      ,
        (EVar vK)
      )
      )))
    );

    val fpa = (
      (EInject (HP (arTpAnd
      (
        yinK
      ,
        xiny
      )
      )))
    );


    val eyyinKxiny = (
      (EInject (HP (arTpE

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vy, TClass))
      ,
        fpa
      )
)))

      )))
    );

    val rhs = (
       (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 

(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id vx)
      ,
        ((*EInject*) ((*HQuote*) eyyinKxiny))
      )
)))

      )))))
 
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vK,TClass)) 
      (EInject (HP (TpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
    );
  in
    f
  end
);

fun unary_union_def_fm () = (
  unary_IU_def_fm_f CpUnion TpExis TpAnd  "Union"        ()
);

fun unary_intersection_def_fm () = (
  unary_IU_def_fm_f CpInter TpFora TpImpl "Intersection" ()
);


fun big_domain_def_entry_fm () = (
  let
    open GlobVar;

    val lhs = (
      (EInject (HC (CpDom 
        (EVar vF)
      )))
    );

    val pa = (
      (EInject (HC (CpOPair
      (
        (EVar vx)
      ,
        (EVar vb)
      )
      )))
    );

    val fpa = (
      (EInject (HP (TpIn
      (
        pa
      ,
        (EVar vF)
      )
      )))
    );

    val efpa = (
      (EInject (HP (TpExis

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vb, TClass))
      ,
        fpa
      )
)))

      )))
    );

    val rhs = (
       (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 

(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id vx)
      ,
        ((*EInject*) ((*HQuote*) efpa))
      )
)))

      )))))
 
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass)) 
      (EInject (HP (TpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
    );

  in
    f
  end
);

fun exis_uniq_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HP (TpExisUniq 

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vx, TClass))
      ,
        (EAnti (EVar vphi))
      )
)))

      )))
    );

    val kon1 = (
      (EInject (HP (TpExis

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vx, TClass))
      ,
        (EAnti (EVar vphi))
      )
)))

      )))
    );


    val kon2 = (
      (EInject (HP (TpUniq 
(**REJ
internal
**)
(**)
(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vx, TClass))
      ,
        (EAnti (EVar vphi))
      )
)))
(**)
      )))
    );
(**WORKING FM FROM OTHER EXAMPLE
    val eyyinKxiny = (
      (EInject (HP (TpUniq

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vy, TClass))
      ,
        fpa
      )
)))

      )))
    );
**)

    val kon = (
      (EInject (HP (TpAnd
      (
        kon1
      ,
        kon2
      )
      )))
    );
    
    val f_iff_part = (
      (EInject (HP (TpIff
      (
        ant
      ,
        kon
      )
      )))    
    );
    
    (*
    val f_exis_uniq_def_DEPRECATED : Truth.Expression = (
      Fora (TyVariable_id (vphi,TTruth_Expression))
      f_iff_part
    );
    *)
    
    val qqq_fm = (
      Fora (TyVariable_id (vphi,TTruth_Expression))
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        (**(EVar vphi)**)
        (EInject (HQuote
          f_iff_part
        ))
      )
      )))
      )))
    );
    
    (*val qqq_kon = (
      (EAnti
        (EVar vphi)
      )
    );
    val qqq_kon = (
      (EInject (HQuote
        vphi
      ))
    );**)


    val f = qqq_fm;
  in
    f
  end
);

fun on_def_entry_fm () = (
  let
    open GlobVar;
    val f : Truth.Expression = (
      (EInject (HP (TpEq
        (
          (EInject (HC (CpOn  )))
        ,
          (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 
            (Fm_LBound_id (LBound_id ((**AnyBind**)
              (
                (LVariable_id vw)
              ,
                ((*EInject*) ((*HQuote*)
                (EInject (HP (TpOrd
                  (EVar vw)
                )))
                ))
              )
            )))
          )))))
        )
      )))
    );
  in
    f
  end
);
**)

fun on_ord_thm_entry_fm () = (
  let
    open GlobVar;
    val f : Truth.Expression = (
      (EInject (HP (TpOrd
        (
          (EInject (HC (CpOn  )))
        )
      )))
    );
  in
    f
  end
);

(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun v_universe_thm_entry_fm () = (
  let
    open GlobVar;
    val f : Truth.Expression = (
      (EInject (HP (TpUniverse
        (
          (EInject (HC (CpSets  )))
        )
      )))
    );
  in
    f
  end
);

(** Formal Kernel Proof of 3.69 #ThmUniversalClassIsUniverse:
    Derives (F, [] |- (V universe)) from:
    - 3.68 DefGrothendieckUniverse (UniverseDef)
    - 3.05 DefUniversalClass (UnivClassDef) + 3.08 AxmLeftInSound (LeftInSoundAx) + 3.01 RulClassComprehension (ComprAx) + 1.13 AxmPropVerum (A13)
    - 3.57 AxmOmegaIsSet (OmegaSetAx)
    - 3.15 DefTransitiveClass (TransDef) + 3.06 DefSubclass (SubDef) + 3.02 DefIsSet (SetDef)
    - 3.44 DefHereditaryClass (HereditaryDef) + 3.12 AxmHeredity (HeredityAx)
    - 3.45 DefPowerfulClass (PowerfulDef) + 3.13 AxmExponent (PowSetAx)
    - 3.47 DefTightClass (TightDef) + 3.43 AxmSizeLimitation (SizeLimAx) + 3.41/3.42 DefCardinality/DefCardLess (CardLessOrderAx)
    - 3.46 DefPairfulClass (PairfulDef) + 3.49 DefUnorderedPair sethood (PairSetAx)
    Also retains backup axiom constructor VUniverseAx () (PVUniverseAx_prf) just in case.
**)
val (
  v_universe_lemma_in_v_to_set,
  v_universe_lemma_set_to_in_v,
  v_universe_lemma_1_omega_in_v,
  v_universe_lemma_2_transitive,
  v_universe_lemma_3_hereditary,
  v_universe_lemma_4_powerful,
  v_universe_lemma_5_tight,
  v_universe_lemma_6_pairful,
  v_universe_def_inst,
  v_universe_thm,
  v_universe_axm_backup
) =
  let
    open GlobVar
    val _ = mute ()
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY
    val lvU = LVariable_id vU
    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun iff_intro_empty (A: Truth.Expression) (B: Truth.Expression) (th_ab: Thm) (th_ba: Thm) : Thm =
      impl_to_infer (iff_elim1 A B) (AndR th_ab th_ba)

    (* 0. Characterization of V: forall (x:Class), ((x in V) -> (x set)) and forall (x:Class), ((x set) -> (x in V)) *)
    val b_top = LBound_id (LVariable_id vx, Top)
    val kappa_top = CKappa (Fm_LBound_id b_top)
    val th_v_def = UnivClassDef (LVariable_id vx)
    val th_lis_1 = inst (lo_class eSets) (LeftInSoundAx lvX lvY (LVariable_id vz))
    val th_lis_2 = inst (lo_class kappa_top) th_lis_1
    val th_forall_z_iff = MP th_v_def th_lis_2
    val th_x_in_v_iff_kappa = inst (lo_class ctx) th_forall_z_iff
    val th_x_in_kappa_iff = ComprAx b_top

    val fm_x_in_v = In ctx eSets
    val fm_x_set = Set ctx
    val c_x_in_v = ctx1 fm_x_in_v
    val c_x_set = ctx1 fm_x_set

    val s1 = def_to_elim (Weak c_x_in_v th_x_in_v_iff_kappa) (Ident Fau fm_x_in_v)
    val s2 = def_to_elim (Weak c_x_in_v th_x_in_kappa_iff) s1
    val s3 = and_elim1_I s2
    val th_in_v_to_set = ForaR (Fm_EQuote (Impl fm_x_in_v fm_x_set)) vx vx TClass (ImplR s3)

    val s4 = AndR (Ident Fau fm_x_set) (Weak c_x_set (A13 ectx))
    val s5 = def_to_intro (Weak c_x_set th_x_in_kappa_iff) s4
    val s6 = def_to_intro (Weak c_x_set th_x_in_v_iff_kappa) s5
    val th_set_to_in_v = ForaR (Fm_EQuote (Impl fm_x_set fm_x_in_v)) vx vx TClass (ImplR s6)

    fun in_v_to_set_at (t: Class.Expression) : Thm = inst (lo_class t) th_in_v_to_set
    fun set_to_in_v_at (t: Class.Expression) : Thm = inst (lo_class t) th_set_to_in_v

    (* 1. (omega in V) *)
    val th_1_omega_in_v = MP (OmegaSetAx ()) (set_to_in_v_at eOmega)

    (* 2. (V transitive) *)
    val fm_a_in_B = In cta ctB
    val fm_a_in_V = In cta eSets
    val c_a_in_B = ctx1 fm_a_in_B
    val t1 = ExisR (Fm_EQuote (In cta ctY)) (lo_class ctB) vY (Ident Fau fm_a_in_B)
    val t2 = def_to_intro (Weak c_a_in_B (inst (lo_class cta) (SetDef lva lvY))) t1
    val t3 = MP t2 (Weak c_a_in_B (set_to_in_v_at cta))
    val t4 = ForaR (Fm_EQuote (Impl fm_a_in_B fm_a_in_V)) va va TClass (ImplR t3)
    val th_sub_BV_def = inst (lo_class eSets) (inst (lo_class ctB) (SubDef lvX lvY lva))
    val t5 = def_to_intro th_sub_BV_def t4
    val fm_B_in_V = In ctB eSets
    val fm_B_sub_V = Sub ctB eSets
    val t6 = ForaR (Fm_EQuote (Impl fm_B_in_V fm_B_sub_V)) vB vB TClass (ImplR (Weak (ctx1 fm_B_in_V) t5))
    val th_2_transitive = def_to_intro (inst (lo_class eSets) (TransDef lvA lvB)) t6

    (* 3. (V Hereditary) *)
    val fm_X_sub_B = Sub ctX ctB
    val fm_X_in_V = In ctX eSets
    val c_XB = Ctx_EQuote (XCtx [fm_X_sub_B, fm_B_in_V])
    val h1 = InCtx (ctx1 fm_B_in_V) (Ident Fau fm_X_sub_B)
    val h2 = Weak (ctx1 fm_X_sub_B) (Ident Fau fm_B_in_V)
    val h3 = MP h2 (Weak c_XB (in_v_to_set_at ctB))
    val h4 = AndR h1 h3
    val th_hered_XB = inst (lo_class ctB) (inst (lo_class ctX) (HeredityAx lvA lvY))
    val h5 = MP h4 (Weak c_XB th_hered_XB)
    val h6 = MP h5 (Weak c_XB (set_to_in_v_at ctX))
    val h7 = ForaR (Fm_EQuote (Impl fm_X_sub_B fm_X_in_V)) vX vX TClass (ImplR h6)
    val h8 = ImplR h7
    val fm_hered_B = Impl fm_B_in_V (Fora (TyVariable_id (vX, TClass)) (Impl fm_X_sub_B fm_X_in_V))
    val h9 = ForaR (Fm_EQuote fm_hered_B) vB vB TClass h8
    val th_3_hereditary = def_to_intro (inst (lo_class eSets) (HereditaryDef lvA lvB lvX)) h9

    (* 4. (V Powerful) *)
    val powB = Power ctB
    val fm_powB_in_V = In powB eSets
    val c_B_in_V = ctx1 fm_B_in_V
    val p1 = MP (Ident Fau fm_B_in_V) (Weak c_B_in_V (in_v_to_set_at ctB))
    val p2 = MP p1 (Weak c_B_in_V (PowSetAx ctB))
    val p3 = MP p2 (Weak c_B_in_V (set_to_in_v_at powB))
    val p4 = ForaR (Fm_EQuote (Impl fm_B_in_V fm_powB_in_V)) vB vB TClass (ImplR p3)
    val th_4_powerful = def_to_intro (inst (lo_class eSets) (PowerfulDef lvU lvB)) p4

    (* 5. (V Tight) *)
    val fm_B_less_V = EInject (HP (TpLess (ctB, eSets)))
    val th_sl_B = inst (lo_class ctB) (SizeLimAx lvX)
    val th_co_BV = inst (lo_class eSets) (inst (lo_class ctB) (CardLessOrderAx lvX lvY))
    val c_B_less_V = ctx1 fm_B_less_V
    val tg1 = def_to_intro (Weak c_B_less_V th_co_BV) (Ident Fau fm_B_less_V)
    val tg2 = def_to_intro (Weak c_B_less_V th_sl_B) tg1
    val th_less_to_in = ImplR tg2
    val tg3 = def_to_elim (Weak c_B_in_V th_sl_B) (Ident Fau fm_B_in_V)
    val tg4 = def_to_elim (Weak c_B_in_V th_co_BV) tg3
    val th_in_to_less = ImplR tg4
    val th_less_iff_in = iff_intro_empty fm_B_less_V fm_B_in_V th_less_to_in th_in_to_less
    val tg5 = ImplR (Weak (ctx1 fm_B_sub_V) th_less_iff_in)
    val fm_tight_B = Impl fm_B_sub_V (Iff fm_B_less_V fm_B_in_V)
    val tg6 = ForaR (Fm_EQuote fm_tight_B) vB vB TClass tg5
    val th_5_tight = def_to_intro (inst (lo_class eSets) (TightDef lvU lvB)) tg6

    (* 6. (V Pairful) *)
    val upair_AB = EInject (HC (CpUPair (ctA, ctB)))
    val fm_A_in_V = In ctA eSets
    val fm_AB_in_V = And fm_A_in_V fm_B_in_V
    val fm_upair_in_V = In upair_AB eSets
    val c_AB_in_V = ctx1 fm_AB_in_V
    val pf_id = Ident Fau fm_AB_in_V
    val pf_A_in_V = and_elim1_I pf_id
    val pf_B_in_V = and_elim2_I pf_id
    val pf_A_set = MP pf_A_in_V (Weak c_AB_in_V (in_v_to_set_at ctA))
    val pf_B_set = MP pf_B_in_V (Weak c_AB_in_V (in_v_to_set_at ctB))
    val pf_AB_set = AndR pf_A_set pf_B_set
    val th_pair_set_AB = inst (lo_class ctB) (inst (lo_class ctA) (PairSetAx lvX lvY))
    val pf_upair_set = MP pf_AB_set (Weak c_AB_in_V th_pair_set_AB)
    val pf_upair_in_V = MP pf_upair_set (Weak c_AB_in_V (set_to_in_v_at upair_AB))
    val pf_impl = ImplR pf_upair_in_V
    val fm_pf_B = Impl fm_AB_in_V fm_upair_in_V
    val pf_fora_B = ForaR (Fm_EQuote fm_pf_B) vB vB TClass pf_impl
    val fm_pf_AB = Fora (TyVariable_id (vB, TClass)) fm_pf_B
    val pf_fora_AB = ForaR (Fm_EQuote fm_pf_AB) vA vA TClass pf_fora_B
    val th_6_pairful = def_to_intro (inst (lo_class eSets) (PairfulDef lvU lvA lvB)) pf_fora_AB

    (* Combine the 6 conjuncts into Universe(V) via 3.68 DefGrothendieckUniverse *)
    val th_23 = AndR th_2_transitive th_3_hereditary
    val th_45 = AndR th_4_powerful th_5_tight
    val th_2345 = AndR th_23 th_45
    val th_12345 = AndR th_1_omega_in_v th_2345
    val th_all6 = AndR th_12345 th_6_pairful
    val th_univ_def_V = inst (lo_class eSets) (UniverseDef lvU)
    val th_v_univ = def_to_intro th_univ_def_V th_all6

    (* Verify through the 3-pass proof pipeline & slow_check at load time *)
    val (checked_thm, _) = Thm.checkPipeline (Thm.prf th_v_univ)
    val slow_checked_thm = Thm.slow_check (Thm.prf th_v_univ)
    val expected_stmt = Stmt_Expression Fau ectx ((v_universe_thm_entry_fm ()))
    val _ =
      if Thm.Stmt_Expression checked_thm = expected_stmt andalso
         Thm.Stmt_Expression slow_checked_thm = expected_stmt then ()
      else raise Fail "Kernel proof check failed for 3.69 ThmUniversalClassIsUniverse"
    val th_axm_backup = VUniverseAx ()
    val _ = unmute ()
  in
    (fn () => th_in_v_to_set,
     fn () => th_set_to_in_v,
     fn () => th_1_omega_in_v,
     fn () => th_2_transitive,
     fn () => th_3_hereditary,
     fn () => th_4_powerful,
     fn () => th_5_tight,
     fn () => th_6_pairful,
     fn () => th_univ_def_V,
     fn () => th_v_univ,
     fn () => th_axm_backup)
  end;

fun v_universe_thm_proof () : Thm = v_universe_thm ();
**)

(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun card_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HC (CpCard
        (EVar vK)
      )))
    );

    val kon = (
      (EInject (HC (CpBinInter
      (
        (EInject (HC (CpOn)))
      ,
        (EInject (HC (CpInter
        (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 

(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id va)
      ,
        ((*EInject*) ((*HQuote*)
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpIn
          (
            (EVar va)
          ,
            (EInject (HC (CpOn)))
          )
          )))
        ,
          (EInject (HP (TpLessEq
          (
            (EVar vK)
          ,
            (EVar va)
          )
          )))
          (*(EInject (HP (TpTop)))TODO(EVar vK)*)
        )
        )))
        ))
      )
)))

        )))))
        )))
      )


      )))
    );

    val f : Truth.Expression = (
      Fora (TyVariable_id (vK,TClass)) 
      (EInject (HP (TpEq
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
(*
    val _ = is_singleton_def_entry_show ();
    val _ = has_concentrated_def_entry_show ();
    val _ = flat_def_entry_show ();
    val _ = family_def_entry_show ();
    val _ = class_function_def_entry_show ();
*)
fun is_singleton_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
          (EInject (HP (TpSingleton
            (EVar vs)
          )))
    );


    val kon = (
      (EInject (HP (TpExisUniq

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vx, TClass))
      ,
        (EInject (HP (TpIn
        (
          (EVar vx)
        ,
          (EVar vs)
        )
        )))
      )
)))

      )))
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vs,TClass))
      (EInject (HP (TpIff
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

fun is_set_valued_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
          (EInject (HP (TpSetValued
            (EVar vF)
          )))
    );


    val con0 = (
          (EInject (HP (TpIn
          (
            (EVar vx)
          ,
            (EInject (HC (CpDom
              (EVar vF)
            )))
          )
          )))
    );

    val con1 = (
          (EInject (HP (TpSet
          (EInject (HC (CpValOf
          (
            (EVar vF)
          ,
            (EVar vx)
          )
          )))
          )))
    );




    val kon = (
          (Fora (TyVariable_id (vx,TClass))
          (EInject (HP (TpImpl
          (
            con0
          ,
            con1
          )
          )))
          )
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (TpIff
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



fun has_concentrated_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
          (EInject (HP (TpConcentrated
            (EVar vF)
          )))
    );


    val con0 = (
          (EInject (HP (TpIn
          (
            (EVar vx)
          ,
            (EInject (HC (CpDom
              (EVar vF)
            )))
          )
          )))
    );

    val con1 = (
          (EInject (HP (TpSet
          (EInject (HC (CpValOf
          (
            (EVar vF)
          ,
            (EVar vx)
          )
          )))
          )))
    );

(*** WRONG
    val con2 = (
          (EInject (HP (TpSingleton
          (EInject (HC (CpImage
          (
            (EVar vF)
          ,
            (EInject (HC (CpSingleton
              (EVar vx)
            )))
          )
          )))
          )))
    );
***)
    val con2 = (
        (
(**          ExisUniq (TyVariable_id (vy,TClass)) **)

      (EInject (HP (TpExisUniq

(Fm_TyBound_id (TyBound_id ((**AnyBind**)
      (
        (TyVariable_id (vy, TClass))
      ,

            (EInject (HP (TpIn
            (
              (EInject (HC (CpOPair
              (
                (EVar vx)
              ,
                (EVar vy)
              )
              )))
            ,
              (EVar vF)
            )
            )))
      )
)))

      )))


        )
    );



    val kon = (
          (Fora (TyVariable_id (vx,TClass))
          (EInject (HP (TpImpl
          (
            con0
          ,
          (EInject (HP (TpImpl
          (
            con1
          ,
            con2
          )
          )))
          )
          )))
          )
    );

    val f(*_concentrated_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (TpIff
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

fun flat_def_entry_fm () = (
  let
    open GlobVar;
    
    val ant = (
          (EInject (HP (TpFlat
            (EVar vF)
          )))
    );

    val con0 = (
          (EInject (HP (TpIn
          (
            (EVar vx)
          ,
            (EInject (HC (CpDom
              (EVar vF)
            )))
          )
          )))
    );

    val con1 = (
          (EInject (HP (TpProper
          (EInject (HC (CpValOf
          (
            (EVar vF)
          ,
            (EVar vx)
          )
          )))
          )))
    );


    val con2 = (
        (
          Fora (TyVariable_id (vb,TClass))
          (EInject (HP (TpImpl
          (
            (EInject (HP (TpIn
            (
              (EInject (HC (CpOPair
              (
                (EVar vx)
              ,
                (EVar vb)
              )
              )))
            ,
              (EVar vF)
            )
            )))
          ,
            (EInject (HP (TpSingleton
            (
              (EVar vb)
            )
            )))
          )
          )))
        )
    );


    val kon = (
          (Fora (TyVariable_id (vx,TClass))
          (EInject (HP (TpImpl
          (
            con0
          ,
          (EInject (HP (TpImpl
          (
            con1
          ,
            con2
          )
          )))
          )
          )))
          )
    );

    val f(*_flat_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (TpIff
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


fun family_def_entry_fm () = (
  let
    open GlobVar;
    
    val ant = (
          (EInject (HP (TpFamily
            (EVar vF)
          )))
    );


    val con1 = (
          (EInject (HP (TpConcentrated
            (EVar vF)
          )))
    );


    val con2 = (
          (EInject (HP (TpFlat
            (EVar vF)
          )))
    );

    
    val kon = (
          (EInject (HP (TpAnd
          (
            con1
          ,
            con2
          )
          )))
    );

    val f(*_family_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (TpIff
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


fun class_function_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
          (EInject (HP (TpClassFunc
            (EVar vF)
          )))
    );


    val con1 = (
          (EInject (HP (TpFamily
            (EVar vF)
          )))
    );


    val con2 = (
          (EInject (HP (TpSetValued
            (EVar vF)
          )))
    );
    
    val kon = (
          (EInject (HP (TpAnd
          (
            con1
          ,
            con2
          )
          )))
    );
(* no need here
    val con3 = (
          (EInject (HP (TpInjective
            (EVar vF)
          )))
    );

    val newkon = (
          (EInject (HP (TpAnd
          (
            kon
          ,
            con3
          )
          )))
    );
*)
    val newkon = kon;


    val f(*_class_function_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (TpIff
      (
        ant
      ,
        newkon
      )
      )))
      )
    );
  in
    f
  end
);


fun injective_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
          (EInject (HP (TpInjective
            (EVar vF)
          )))
    );

    (** PREVIOUS (before adaptation to DefInjectiveClassFunction):
    val con1 = (
          (EInject (HP (TpFamily
            (EVar vF)
          )))
    );


    val con2 = (
          (EInject (HP (TpSetValued
            (EVar vF)
          )))
    );
    **)
    val kon = (
          (EInject (HP (TpClassFunc
            (EVar vF)
          )))
    );

    (**
    val con3 = (
          (EInject (HP (TpInjective
            (EVar vF)
          )))
    );
    **)
    val con3 = (
      (Fora (TyVariable_id (vx,TClass))
      (Fora (TyVariable_id (vy,TClass))
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpAnd
          (
            (EInject (HP (TpIn
            (
              (EVar vx)
            ,
              (EInject (HC (CpDom (EVar vF))))
            )
            )))
          ,
            (EInject (HP (TpIn
            (
              (EVar vy)
            ,
              (EInject (HC (CpDom (EVar vF))))
            )
            )))
          )
          )))
        ,
          (EInject (HP (TpEq
          (
            (EInject (HC (CpValOf
            (
              (EVar vF)
            ,
              (EVar vx)
            )
            )))
          ,
            (EInject (HC (CpValOf
            (
              (EVar vF)
            ,
              (EVar vy)
            )
            )))
          )
          )))
        )
        )))
      ,
        (EInject (HP (TpEq
        (
          (EVar vx)
        ,
          (EVar vy)
        )
        )))
      )
      )))
      ))
    );
    
    val kon = (
          (EInject (HP (TpAnd
          (
            con1
          ,
            con2
          )
          )))
    );

    val newkon = (
          (EInject (HP (TpAnd
          (
            kon
          ,
            con3
          )
          )))
    );

    (* val newkon = kon; *)


    val f(*_class_function_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (TpIff
      (
        ant
      ,
        newkon
      )
      )))
      )
    );
  in
    f
  end
);


fun function_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
          (EInject (HP (TpFunc
            (EVar vf)
          )))
    );


    val con1 = (
          (EInject (HP (TpClassFunc
            (EVar vf)
          )))
    );


    val con2 = (
          (EInject (HP (TpSet
            (EVar vf)
          )))
    );

    
    val kon = (
          (EInject (HP (TpAnd
          (
            con1
          ,
            con2
          )
          )))
    );

    val f(*_function_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vf,TClass))
      (EInject (HP (TpIff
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

fun class_if_then_else_def_entry_fm () = (
  let
    open GlobVar;

    val varused = IVariable_t (EVar vv);
    
    (* EIf decoupled from termantiq and Class_p into 'a_expression *)
    val ant = EIf (EAnti (EVar vpsi), EVar vA, EVar vB);
    
    val fir = EInject (HP (TpAnd (EAnti (EVar vpsi), EInject (HP (TpIn (EVar varused, EVar vA))))));

    val sec = EInject (HP (TpAnd (EInject (HP (TpNeg (EAnti (EVar vpsi)))), EInject (HP (TpIn (EVar varused, EVar vB))))));
        
    val kon = EInject (HC (CpKappa (Fm_LBound_id (LBound_id (LVariable_id varused, EInject (HP (TpOr (fir, sec))))))));

    (** PREVIOUS:
    val v_notin_FV_psi = EInject (HP (TpNeg (EInject (HP (TpIn (EInject (HC (CpEnc (EVar varused))), EInject (HC (CpFV (EInject (HLT (VFm (EVar vpsi))))))))))));
    **)
    val v_notin_FV_psi = EInject (HP (TpNeg (EInject (HP (TpIFV (EVar vv, EInject (HLT (VFm (EVar vpsi)))))))));

    val eq_stmt = EInject (HP (TpEq (ant, kon)));

    val localctx = EVar vGamma;

    val holds_stmt = Holds (EInject (HA (ApStmt (Wau, localctx, eq_stmt))));

    val body = Impl v_notin_FV_psi holds_stmt;

    val f : Truth.Expression = (
      Fora (TyVariable_id (vGamma, TCtx)) (
      Fora (TyVariable_id (vv, TVariable)) (
      Fora (TyVariable_id (vpsi, TTruth_Expression)) (
      Fora (TyVariable_id (vA, TClass)) (
      Fora (TyVariable_id (vB, TClass)) (
        body
      )))))
    );
  in
    f
  end
);
**)

fun simple_if_then_else_def_entry_show () = (
  let
    val _ = print_endl ("Def.:  simple_if : " ^ sPi ^ "(" ^ sTe ^ " : Type), (" ^ sPi ^ "(b : Bool) (" ^ st1 ^ " : [| " ^ sTe ^ " |]) (" ^ st2 ^ " : [| " ^ sTe ^ " |]), [| " ^ sTe ^ " |])");
    val _ = print_endl ("       ((simple_if(" ^ sTe ^ ", true,  " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ ") /\\ (simple_if(" ^ sTe ^ ", false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ "))");
  in
    ()
  end
);

fun if_dep_def_entry_show () = (
  let
    val _ = print_endl ("Def.:  " ^ sIfDep ^ " : " ^ sPi ^ "(" ^ sTe ^ " : (Bool -> Type)), (" ^ sPi ^ "(b : Bool) (" ^ st1 ^ " : [| " ^ sTe ^ "(true) |]) (" ^ st2 ^ " : [| " ^ sTe ^ "(false) |]), [| " ^ sTe ^ "(b) |])");
    val _ = print_endl ("       ((" ^ sIfDep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ") : [| " ^ sTe ^ "(b) |]) /\\ ((" ^ sIfDep ^ "(true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ ") /\\ (" ^ sIfDep ^ "(false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ ")))");
  in
    ()
  end
);

val dependent_if_then_else_def_entry_show = if_dep_def_entry_show;


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun value_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
            (EInject (HC (CpValOf
            (
              (EVar vF)
            ,
              (EVar va)
            )
            )))
    );

    val con = (
      Exis (TyVariable_id (vs,TClass)) 
      (EInject (HP (TpIn
      (
        (EInject (HC (CpOPair
        (
          (EVar va)
        ,
          (EVar vs)
        )
        )))
      ,
        (EVar vF)
      )
      )))   
    );
    
    val valu = (
        (EInject (HC (CpUnion
        (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 

(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id vs)
      ,
        ((*EInject*) ((*HQuote*)
        (EInject (HP (TpIn
        (
          (EInject (HC (CpOPair
          (
            (EVar va)
          ,
            (EVar vs)
          )
          )))
        ,
          (EVar vF)
        )
        )))
        ))
      )
)))
        )))))
        )))
    );

    (* Upgraded to first-class decoupled 'a_expression constructor EIf *)
    val kon = EIf (con, valu, constV);

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (Fora (TyVariable_id (va,TClass))
      (EInject (HP (TpEq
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

fun image_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HC (CpImage
      (
        (EVar vf)
      ,
        (EVar vA)
      )
      )))
    );
    
    val kon = (
      (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 
      (
(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id vb)
      ,
        ((*EInject*) ((*HQuote*)
        (Exis (TyVariable_id (va,TClass))
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpIn
          (
            (EVar va)
          ,
            (EVar vA)
          )
          )))
        ,
          (EInject (HP (TpEq
          (
            (EInject (HC (CpValOf
            (
              (EVar vf)
            ,
              (EVar va)
            )
            )))
          ,
            (EVar vb)
          )
          )))
        )
        )))
        )
        ))
      )
)))

      )
      )))))
    );

    val f(*_image_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vf,TClass))
      (Fora (TyVariable_id (vA,TClass))
      (EInject (HP (TpEq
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


(* ========================================================================== *)
(* Dependent Type & Family Evaluation Models (Foundations ch. 110 & 130)      *)
(* ========================================================================== *)

(* Semi-singleton predicate:
   forall s x y : Class. ((x in s) /\ (y in s)) -> (x = y) *)
fun semi_singleton_def_entry_fm () = (
  let
    open GlobVar;
    val f = (
      Fora (TyVariable_id (vs, TClass))
      (
      Fora (TyVariable_id (vx, TClass))
      (
      Fora (TyVariable_id (vy, TClass))
      (
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpIn (EVar vx, EVar vs))))
        ,
          (EInject (HP (TpIn (EVar vy, EVar vs))))
        )
        )))
      ,
        (EInject (HP (TpEq (EVar vx, EVar vy))))
      )
      )))
      )
      )
      )
    );
  in
    f
  end
);


(* Semi-singleton subset (s sss A):
   forall s A : Class. (s c= A) /\ (forall x y : Class. ((x in s) /\ (y in s)) -> (x = y)) *)
fun sss_def_entry_fm () = (
  let
    open GlobVar;
    val f = (
      Fora (TyVariable_id (vs, TClass))
      (
      Fora (TyVariable_id (vA, TClass))
      (
      (EInject (HP (TpAnd
      (
        (EInject (HP (TpSub (EVar vs, EVar vA))))
      ,
        (
          Fora (TyVariable_id (vx, TClass))
          (
          Fora (TyVariable_id (vy, TClass))
          (
          (EInject (HP (TpImpl
          (
            (EInject (HP (TpAnd
            (
              (EInject (HP (TpIn (EVar vx, EVar vs))))
            ,
              (EInject (HP (TpIn (EVar vy, EVar vs))))
            )
            )))
          ,
            (EInject (HP (TpEq (EVar vx, EVar vy))))
          )
          )))
          )
          )
        )
      )
      )))
      )
      )
    );
  in
    f
  end
);
**)


(* Family Evaluation Theorem (Foundations ch. 110, Theorem [evaluation of family]):
   For a family F = (Lambda x. t) = { (x, s) | s sss t } and argument x in Dom(F),
   evaluating F(x) = U { s | (x, s) in F } recovers t[x].
   Guarded domain condition reconciles with DefValueAtArg (3.25). *)
fun family_eval_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      Fora (TyVariable_id (vF, TClass))
      (
      Fora (TyVariable_id (vx, TClass))
      (
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpFamily (EVar vF))))
        ,
          (EInject (HP (TpIn
          (
            (EVar vx)
          ,
            (EInject (HC (CpDom (EVar vF))))
          )
          )))
        )
        )))
      ,
        (EInject (HP (TpEq
        (
          (EInject (HC (CpValOf (EVar vF, EVar vx))))
        ,
          (EInject (HC (CpUnion
          (
            (EInject (HC (CpKappa
            (Fm_LBound_id (LBound_id
            (
              (LVariable_id vs)
            ,
              (EInject (HP (TpIn
              (
                (EInject (HC (CpOPair (EVar vx, EVar vs))))
              ,
                (EVar vF)
              )
              )))
            )
            ))
            )))
          )
          )))
        )
        )))
      )
      )))
      )
      )
    );
  in
    f
  end
);


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
(* Dependent Sum (Sigma-Type) Model (Foundations ch. 130):
   Sigma(B) = { (x, y) | (x in dom(B)) /\ (y in B(x)) } *)
fun sigma_model_def_entry_fm () = (
  let
    open GlobVar;
    val f = (
      Fora (TyVariable_id (vB, TClass))
      (
      Fora (TyVariable_id (vx, TClass))
      (
      Fora (TyVariable_id (vy, TClass))
      (
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpFamily (EVar vB))))
      ,
        (EInject (HP (TpIff
        (
          (EInject (HP (TpAnd
          (
            (EInject (HP (TpIn
            (
              (EVar vx)
            ,
              (EInject (HC (CpDom (EVar vB))))
            )
            )))
          ,
            (EInject (HP (TpIn
            (
              (EVar vy)
            ,
              (EInject (HC (CpValOf (EVar vB, EVar vx))))
            )
            )))
          )
          )))
        ,
          (EInject (HP (TpIn
          (
            (EInject (HC (CpOPair (EVar vx, EVar vy))))
          ,
            (EInject (HC (CpKappa
            (Fm_LBound_id (LBound_id
            (
              (LVariable_id vs)
            ,
              (Exis (TyVariable_id (va, TClass))
              (Exis (TyVariable_id (vb, TClass))
              (EInject (HP (TpAnd
              (
                (EInject (HP (TpEq
                (
                  (EVar vs)
                ,
                  (EInject (HC (CpOPair (EVar va, EVar vb))))
                )
                )))
              ,
                (EInject (HP (TpAnd
                (
                  (EInject (HP (TpIn
                  (
                    (EVar va)
                  ,
                    (EInject (HC (CpDom (EVar vB))))
                  )
                  )))
                ,
                  (EInject (HP (TpIn
                  (
                    (EVar vb)
                  ,
                    (EInject (HC (CpValOf (EVar vB, EVar va))))
                  )
                  )))
                )
                )))
              )
              )))
              )
              )
            )
            ))
            )))
          )
          )))
        )
        )))
      )
      )))
      )
      )
      )
    );
  in
    f
  end
);


(* Dependent Product (Pi-Type) Predicate & Section Model (Foundations ch. 130):
   (f : Pi(B)) <-> ((Family(f) /\ (dom(f) = dom(B))) /\ (forall x : Class. (x in dom(B)) -> (f(x) in B(x)))) *)
fun pi_predicate_model_def_entry_fm () = (
  let
    open GlobVar;
    val f = (
      Fora (TyVariable_id (vB, TClass))
      (
      Fora (TyVariable_id (vf, TClass))
      (
      (EInject (HP (TpImpl
      (
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpFamily (EVar vB))))
        ,
          (EInject (HP (TpAnd
          (
            (EInject (HP (TpFamily (EVar vf))))
          ,
            (EInject (HP (TpAnd
            (
              (EInject (HP (TpEq
              (
                (EInject (HC (CpDom (EVar vf))))
              ,
                (EInject (HC (CpDom (EVar vB))))
              )
              )))
            ,
              (
                Fora (TyVariable_id (vu, TClass))
                (
                (EInject (HP (TpImpl
                (
                  (EInject (HP (TpIn
                  (
                    (EVar vu)
                  ,
                    (EInject (HC (CpDom (EVar vB))))
                  )
                  )))
                ,
                  (EInject (HP (TpIn
                  (
                    (EInject (HC (CpValOf (EVar vf, EVar vu))))
                  ,
                    (EInject (HC (CpValOf (EVar vB, EVar vu))))
                  )
                  )))
                )
                )))
                )
              )
            )
            )))
          )
          )))
        )
        )))
      ,
        (
          Fora (TyVariable_id (vx, TClass))
          (
          (EInject (HP (TpImpl
          (
            (EInject (HP (TpIn
            (
              (EVar vx)
            ,
              (EInject (HC (CpDom (EVar vB))))
            )
            )))
          ,
            (EInject (HP (TpIn
            (
              (EInject (HC (CpValOf (EVar vf, EVar vx))))
            ,
              (EInject (HC (CpValOf (EVar vB, EVar vx))))
            )
            )))
          )
          )))
          )
        )
      )
      )))
      )
      )
    );
  in
    f
  end
);


fun lesseq_def_entry_fm () = (
  let
    open GlobVar;

    val ant = (
      (EInject (HP (TpLessEq
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
    );

    val kon = (
      (EInject (HP (TpAnd
      (
        (EInject (HP (TpAnd
        (
          (EInject (HP (TpClassFunc
            (EVar vf)
          )))
        ,
          (EInject (HP (TpSub
          (
            (EVar vA)
          ,
            (EInject (HC (CpDom
              (EVar vf)
            )))
          )
          )))
        )
        )))
      ,
        (EInject (HP (TpSub
        (
          (EInject (HC (CpImage
            (
              (EVar vf)
            ,
              (EVar vA)
            )
          )))
        ,
          (EVar vB)
        )
        )))
      )
      )))
    );

    val con3 = (
          (EInject (HP (TpInjective
            (EVar vf)
          )))
    );

    val newkon = (
          (EInject (HP (TpAnd
          (
            kon
          ,
            con3
          )
          )))
    );

    
    val whole = (
      (Exis (TyVariable_id (vf,TClass))
        newkon
      )
    );



    val f(*_less_eq_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpIff
      (
        ant
      ,
        whole(*newkon*)
      )
      )))
      )
      )
    );
  in
    f
  end
);


fun less_def_entry_fm () = (
  let
    open GlobVar;
    val ant = (
      (EInject (HP (TpLess
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
    );
    
    val kon = (
      (EInject (HP (TpNeg
      (EInject (HP (TpLessEq
      (
        (EVar vB)
      ,
        (EVar vA)
      )
      )))
      )))
    );


    val f(*_less_def*) : Truth.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpIff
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
**)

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
      (EInject (HP (TpLess
      (
        (CCard (EVar vX))        
      ,
        (CCard constV)
      )
      )))
    );

    val f(*_size_limitation_axm*) : Truth.Expression = (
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


(** Successor-inductive (Peano 0-successor-inductive) class predicate Ind(X):
    Ind(X) <-> (emptyset in X) /\ forall (a:Class), (a in X) -> ((a U {a}) in X)
    Here "inductive" is used in the narrowest possible sense (closed under 0 = emptyset
    and ordinal successor a |-> a U {a}), and the bounded quantifier
      forall (a in X), (a U {a}) in X
    is an abbreviation for forall (a:Class), (a in X) -> ((a U {a}) in X),
    where Class is the default type.
**)
(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun ind_def_entry_fm () = (
  let
    open GlobVar;

    val f_left = (
      (EInject (HP (TpInd
      (
        (EVar vX)
      )
      )))
    );

    val f0 = (
      (EInject (HP (TpIn
      (
        (eEmptySet)
      ,
        (EVar vX)
      )
      )))
    );


    val ainX = (
      (EInject (HP (TpIn
      (
        (EVar va)
      ,
        (EVar vX)
      )
      )))
    );

    val sa = (
      (EInject (HC (CpSingleton
      (
        (EVar va)
      )
      )))
    );
    
    val ausa = (
      (EInject (HC (CpBinUnion
      (
        (EVar va)
      ,
        sa
      )
      )))
    );

    val ausainX = (
      (EInject (HP (TpIn
      (
        ausa
      ,
        (EVar vX)
      )
      )))
    );
    
    val fS = (
      (Fora (TyVariable_id (va,TClass))
      (EInject (HP (TpImpl
      (
        ainX
      ,
        ausainX
      )
      )))
      )
    );


    val f_right = (
      (EInject (HP (TpAnd
      (
        f0
      ,
        fS
      )
      )))
    );

    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (EInject (HP (TpIff
      (
        f_left
      ,
        f_right
      )
      )))
      )
    );

  in
    f
  end
);
**)


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun singleton_def_entry_fm () = (
  let
    open GlobVar;
    
    val cofo = (
      (EInject (HP (TpEq
      (
        (EVar vx)
      ,
        (EVar va)
      )
      )))
    );
    
    val lhs = (
      (EInject (HC (CpSingleton
      (
        (EVar va)
      )
      )))
    );


    val rhs = (
      (EInject (HC (CpKappa
      (mkka vx cofo)
      )))
      );
    
    val f : Truth.Expression = (
      Fora (TyVariable_id (va,TClass))
      (EInject (HP (TpEq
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

fun upair_def_entry_fm () = (
  let
    open GlobVar;
    
    val cofo1 = (
      (EInject (HP (TpEq
      (
        (EVar vx)
      ,
        (EVar va)
      )
      )))
    );

    val cofo2 = (
      (EInject (HP (TpEq
      (
        (EVar vx)
      ,
        (EVar vb)
      )
      )))
    );

    val cofo = (
      (EInject (HP (TpOr
      (
        cofo1
      ,
        cofo2
      )
      )))
    );
    
    val lhs = (
      (EInject (HC (CpUPair
      (
        (EVar va)
      ,
        (EVar vb)
      )
      )))
    );

    val rhs = (
      (EInject (HC (CpKappa
        (mkka vx cofo)
      )))
      );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (va,TClass))
      (Fora (TyVariable_id (vb,TClass))
      (EInject (HP (TpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
      )
    );

  in
    f
  end
);
**)



fun nat_num_models_entry_show () = (
  let
    open GlobVar;

    val sc0 = sEmptySet;
    val sc1 = "{"^sc0^"}";
    val sc2 = "{"^sc0^","^sc1^"}";
    val sc3 = "{"^sc0^","^sc1^","^sc2^"}";
    

    val _ = print ("\r");
    val _ = print_endl ("Def.:  (0:Class) =  " ^ sc0);(**ok*)
    val _ = print_endl ("Def.:  (1:Class) = "  ^ sc1);
    val _ = print_endl ("Def.:  (2:Class) = "  ^ sc2);
    val _ = print_endl ("Def.:  (3:Class) = "  ^ sc3);
    val _ = print_endl ("Def.:  ...");
    (*val _ = print_endl ("");*)

  in
    ()
  end
);

fun classlist_entry_show () = (
  let
    open GlobVar;
    
    val _ = print ("\r");
    val _ = print_endl ("Def.:  mark(A,n) = { {0,n} } "^sBinUnion^" { ( { {{{a}}} , n } : Class ) | (a "^sIn^" A)}");
    val _ = print_endl ("Def.:      [] = "^sEmptySet);
    val _ = print_endl ("Def.:     [A] = mark(A,1)");
    val _ = print_endl ("Def.:   [A,B] = mark(A,1) "^sBinUnion^" mark(B,2)");
    val _ = print_endl ("Def.:  ...");
    val _ = print_endl ("");

    val opd = "Ordered pair(Dunaev's)";
    (**
    val _ = print_endl (opd^":")
    val _ = print_endl ("");
    **)
    val _ = newsubsection_adv YDef (
      opd
    );
    val _ = print ("\r");
    val _ = print_endl ("Def.:   (A,B) = [A,B]");
    val _ = print_endl ("");
    
    val prjstr = "Projections";
    (**
    val _ = print_endl (prjstr^":")
    val _ = print_endl ("");
    **)

    val _ = newsubsection_adv YDef (
      prjstr
    );
    val _ = print ("\r");

    val _ = print_endl ("Def.:  pr1(L) = { a | ({{{{a}}},1} "^sIn^" L)}");
    val _ = print_endl ("Def.:  pr2(L) = { b | ({{{{b}}},2} "^sIn^" L)}");
    val _ = print_endl ("Def.:  ...");
    (*
    val _ = print_endl ("Def.:     nil = []");    
    val _ = print_endl ("Def.:     nil = []");
    *)   
    (** TODO LATER
    val _ = print_endl ("");
    val _ = print_endl ("Def.:  X :: L = write(push(L),X)");

    **)

    (** maybe todo change
    val _ = print_endl ("");
    val _ = print_endl ("Def.:  (a,b) = {{a,a},{a,b}}");
    **)
  in
    ()
  end
);

(* mark_class_term and eOmega/eOn/eSets/eEmptySet are defined in the kernel (06_definitions.ML, TKT-8105). *)

(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun dunaev_opair_def_entry_fm () : Truth.Expression = (
  let
    open GlobVar
    val c0 = EInject (HC CpEmptySet)
    val c1 = EInject (HC (CpSingleton c0))
    val c2 = EInject (HC (CpUPair (c0, c1)))
    val lhs = EInject (HC (CpOPair (EVar vA, EVar vB)))
    val rhs = EInject (HC (CpBinUnion (mark_class_term (EVar vA, c1), mark_class_term (EVar vB, c2))))
  in
    Fora (TyVariable_id (vA, TClass))
      (Fora (TyVariable_id (vB, TClass))
        (EInject (HP (TpEq (lhs, rhs)))))
  end
);
**)

fun dunaev_pr1_def_entry_fm () : Truth.Expression = (
  let
    open GlobVar
    val c0 = EInject (HC CpEmptySet)
    val c1 = EInject (HC (CpSingleton c0))
    fun sng t = EInject (HC (CpSingleton t))
    fun up (t1, t2) = EInject (HC (CpUPair (t1, t2)))
    val pairAB = EInject (HC (CpOPair (EVar vA, EVar vB)))
    val cofo = EInject (HP (TpIn (up (sng (sng (sng (EVar va))), c1), pairAB)))
    val pr1_pair = EInject (HC (CpKappa (mkka va cofo)))
  in
    Fora (TyVariable_id (vA, TClass))
      (Fora (TyVariable_id (vB, TClass))
        (EInject (HP (TpEq (pr1_pair, EVar vA)))))
  end
);

fun dunaev_pr2_def_entry_fm () : Truth.Expression = (
  let
    open GlobVar
    val c0 = EInject (HC CpEmptySet)
    val c1 = EInject (HC (CpSingleton c0))
    val c2 = EInject (HC (CpUPair (c0, c1)))
    fun sng t = EInject (HC (CpSingleton t))
    fun up (t1, t2) = EInject (HC (CpUPair (t1, t2)))
    val pairAB = EInject (HC (CpOPair (EVar vA, EVar vB)))
    val cofo = EInject (HP (TpIn (up (sng (sng (sng (EVar vb))), c2), pairAB)))
    val pr2_pair = EInject (HC (CpKappa (mkka vb cofo)))
  in
    Fora (TyVariable_id (vA, TClass))
      (Fora (TyVariable_id (vB, TClass))
        (EInject (HP (TpEq (pr2_pair, EVar vB)))))
  end
);


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun kuratowsky_opair_def_entry_fm () = (
  let
    open GlobVar;
    
    val lhs = (
      (EInject (HC (CpOPair
      (
        (EVar va)
      ,
        (EVar vb)
      )
      )))
    );


    val p1 = (
      (EInject (HC (CpUPair
      (
        (EVar va)
      ,
        (EVar va)
      )
      )))
    );

    val p2 = (
      (EInject (HC (CpUPair
      (
        (EVar va)
      ,
        (EVar vb)
      )
      )))
    );
    
    val rhs = (
      (EInject (HC (CpUPair
      (
        p1
      ,
        p2
      )
      )))
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (va,TClass))
      (Fora (TyVariable_id (vb,TClass))
      (EInject (HP (TpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
      )
    );

  in
    f
  end
);

fun binary_union_def_entry_fm () = (
  let
    open GlobVar;
    
    val cofo1 = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        (EVar vA)
      )
      )))
    );

    val cofo2 = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        (EVar vB)
      )
      )))
    );

    val cofo = (
      (EInject (HP (TpOr
      (
        cofo1
      ,
        cofo2
      )
      )))
    );
    
    val lhs = (
      (EInject (HC (CpBinUnion
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
    );

    val rhs = (
      (EInject (HC (CpKappa
        (mkka vx cofo)
      )))
      );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
      )
    );

  in
    f
  end
);
**)

fun binary_union_def_entry_cmd () = (
  let
    val _ = print_endl ("");
    val _ = print_endl ("Special Def.:  (x "^sBinUnion^" y) = "^sUnion^"{x,y}                                       ( bad def)");
    val _ = print_endl ("General Def.:  (A "^sBinUnion^" B) = { z | (z "^sIn^" A) "^sOr^" (z "^sIn^" B)}                     (good def)");
  in
    ()
  end
);


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun binary_inter_def_entry_fm () = (
  let
    open GlobVar;
    
    val cofo1 = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        (EVar vA)
      )
      )))
    );

    val cofo2 = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        (EVar vB)
      )
      )))
    );

    val cofo = (
      (EInject (HP (TpAnd
      (
        cofo1
      ,
        cofo2
      )
      )))
    );
    
    val lhs = (
      (EInject (HC (CpBinInter
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
    );

    val rhs = (
      (EInject (HC (CpKappa
        (mkka vx cofo)
      )))
      );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
      )
    );

  in
    f
  end
);
**)

(** General definition of omega as the intersection of all successor-inductive
    (Peano-inductive) classes:
      forall (x:Class), (x in omega) <-> (forall (Q:Class), Ind(Q) -> (x in Q))
    By this definition and Ind(omega), omega is not only the smallest
    successor-inductive ordinal, but also the subseteq-minimal (least) element
    among all successor-inductive classes in the subclass (subseteq) order:
      Ind(omega) /\ forall (Q:Class), Ind(Q) -> (omega subseteq Q),
    which directly expresses countable mathematical (Peano) induction up to omega.
**)
(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun omega_def_entry_fm () = (
  let
    open GlobVar;    
    
    val ant = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        eOmega (** maybe constOmega as constV? *)
      )
      )))
    );

    val ind_Q = (
      (EInject (HP (TpInd
      (
        (EVar vQ)
      )
      )))
    );

    val x_in_Q = (
      (EInject (HP (TpIn
      (
        (EVar vx)
      ,
        (EVar vQ)
      )
      )))
    );
        
    val kon = (
      (Fora (TyVariable_id (vQ,TClass))
      (EInject (HP (TpImpl
      (
        ind_Q   
      ,
        x_in_Q
      )
      )))
      )
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vx,TClass))
      (EInject (HP (TpIff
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
**)


fun omega_def_entry_cmd () = (
  let
    val _ = print_endl ("");
    val _ = print_endl ("Special Def.:            "^sOmega^"  =  "^sInter^"{ q | Ind(q) }                        ( bad def)");
    val _ = print_endl ("General Def.:  "^sFora^" x, (x "^sIn^" "^sOmega^") "^sIff^" ("^sFora^"  Q,  Ind(Q) "^sImpl^" (x "^sIn^" Q))               (good def)");
  in
    ()
  end
);



fun omega_set_axm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HP (TpSet
      (
        eOmega
      )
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
      (EInject (HP (TpInd
      (
        eSets
      )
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
      (EInject (HP (TpInd
      (
        eOmega
      )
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
      (EInject (HP (TpInd
      (
        eOn
      )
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
      (EInject (HP (TpTrans
      (
        eOmega
      )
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
      (EInject (HP (TpOrd
      (
        eOmega
      )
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


(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun isCard_def_entry_fm () = (
  let
    open GlobVar;
    val f1 = (
      (EInject (HP (TpCard
      (
        (EVar vC)
      )
      )))
    );

    val fq = (
      (EInject (HC (CpCard
      (
        (EVar vK)
      )
      )))
    );

    val f2 = (
      (Exis (TyVariable_id (vK,TClass))
      (EInject (HP (TpEq
      (
        fq   
      ,
        (EVar vC)
      )
      )))
      )
    );

    val f = (
      (Fora (TyVariable_id (vC,TClass))
      (EInject (HP (TpIff
      (
        f1
      ,
        f2
      )
      )))
      )
    );
  in
    f
  end
);
**)

fun omega_card_thm_entry_fm () = (
  let
    open GlobVar;
    val f = (
      (EInject (HP (TpCard
      (
        eOmega
      )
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
      (EInject (HP (TpCard
      (
        eOn
      )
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
      (EInject (HP (TpCard
      (
        eSets
      )
      )))
      )
      )))
    );
  in
    f
  end
);


fun tarski_axm_entry_fm () = (
  let
    open GlobVar;
 
    val vX = vx;
    val vU = vu;
        
    val ant = (
      (EInject (HP (TpSet
      (
        (EVar vX)
      )
      )))
    );
    

    val kona = (
      (EInject (HP (TpUniverse
        (EVar vU)        
      )))
    );

    val konb = (
      (EInject (HP (TpIn
      (
        (EVar vX)
      ,
        (EVar vU)
      )
      )))
    );

    val konc = (
      (EInject (HP (TpSet
        (EVar vU)        
      )))
    );


    val konab = (
      (EInject (HP (TpAnd
      (
        kona       
      ,
        konb
      )
      )))
    );

    val kon = (
      (Exis (TyVariable_id (vU,TClass))
      (EInject (HP (TpAnd
      (
        konab   
      ,
        konc
      )
      )))
      )
    );


    val f(*_tarski*) : Truth.Expression = (
      (Fora (TyVariable_id (vX,TClass))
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

(* [WHY] 3.70 is a primitive kernel axiom (TarskiAx, 06_definitions.ML). The catalogue formula
   above must be exactly the kernel statement; loading fails otherwise. *)
val _ =
  if Thm.Stmt_Expression (TarskiAx ()) =
     Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((tarski_axm_entry_fm ()))
  then ()
  else raise Fail "3.70 AxmTarskiUniverses: catalogue formula differs from the kernel axiom TarskiAx";

fun transitive_class_induction_thm_entry_fm () = (
  let
    open GlobVar;

    val ant1 = (
      (EInject (HC (CpBinInter
      (
        (EVar vK)
      ,
        (EInject (HC (CpPower
          (EVar vA)
        )))
      )
      )))
    );    

    val ant0 = (
      (EInject (HP (TpSub
      (
        ant1
      ,
        (EVar vA)
      )
      )))
    );    

    val ant = (
      (EInject (HP (TpAnd
      (
        (EInject (HP (TpTrans
          (EVar vK)
        )))
      ,
        ant0
      )
      )))
    );
    
    val kon = (
      (EInject (HP (TpSub
      (
        (EVar vK)       
      ,
        (EVar vA)
      )
      )))
    );

    val f(*_transitive_class_induction_thm*)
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

(** TODO? **)
fun soundness_def_entry_show () = (
  
);

fun soundness_of_T_axm_entry_fm () = (
  let
    open GlobVar;

    val right_fm = (EVar vphi);
    (**
    val wrong_fm =
      (EAnti 
        (EInject (HCode 
          (EVar vphi)
        ))
      );
    **)
    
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

    (**
    val wrong_kon = (
      (EAnti
        (EVar vphi)
      )
    );
    **)
       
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

(* Omnis (kernel rule POmnis_prf, Thm.Omnis): from a derivation of (T, G |- phi) in any theory T,
   derive (F, [] |- Holds(T, G |- phi)). Displayed for T = F and G = []:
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

fun soundness_def_entry_show () = (
  let
    val _ = Truth.Expression.show (soundness_of_T_axm_entry_fm ());
    val _ = Truth.Expression.show (soundness_of_F_axm_entry_fm ());
  in
    ()
  end
);

(* ========================================================================= *)
(* Decoupled Semantic Completeness (Omniscience, 3.73) vs. Syntactic         *)
(* Negation-Completeness (3.74) in MKTD1-system (MKTD1-theory) [Goal 4.1]:   *)
(*   Note: Fixes a previous AI model's erroneous comment that had described  *)
(*   syntactic negation-completeness on the semantic completeness formula    *)
(*   by completely decoupling the two principles into separate entries:      *)
(*   1. Semantic Completeness / Omniscience (Entry 3.73                      *)
(*      StmSemanticCompletenessOfFullTheory, kernel constructor              *)
(*      POmnisSem_prf / POmnis_prf):                                         *)
(*        forall (phi:Fm), eval(phi) ==> (F, [] |- phi)                      *)
(*      Asserts that every sentence phi that evaluates to true under the     *)
(*      intended metatheoretic evaluation operator EEval (eval_M) is         *)
(*      derivable in the full theory F with empty undischarged context [].   *)
(*   2. Syntactic Negation-Completeness (Entry 3.74                          *)
(*      StmNegationCompletenessOfFullTheory, kernel constructor              *)
(*      POmnisNeg_prf):                                                      *)
(*        forall (phi:Fm), not (F, [] |- not phi) ==> (F, [] |- phi)         *)
(*      Asserts syntactic negation-completeness of the full theory F: if     *)
(*      the negation of sentence phi is not derivable in F from [], then     *)
(*      phi itself is derivable in F from [].                                *)
(*   3. Conditional Equivalence (reconciled with foundations/010_logic.tex): *)
(*      In a fixed classical interpretation M, soundness of F                *)
(*      ((F, [] |- psi) ==> eval_M(psi), Entry 3.72 RulSoundnessOfFullTheory)*)
(*      together with syntactic negation-completeness (3.74) implies         *)
(*      semantic completeness (omniscience, 3.73): if eval_M(phi) holds,     *)
(*      soundness rules out (F, [] |- not phi), so negation-completeness     *)
(*      yields (F, [] |- phi). Conversely, semantic completeness (3.73)      *)
(*      together with classical semantic bivalence (eval_M(phi) or           *)
(*      eval_M(not phi)) implies syntactic negation-completeness (3.74).     *)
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
        EAnti (EVar vphi) (* D1: 'phi : Fm' is a code; in a conclusion it is used through its antiquotation *)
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
          neg_phi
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
        EAnti (EVar vphi)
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
        (* empctx *)
        ((***EAnti*) (EVar localctxvar))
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
        (* empctx *)
        ((***EAnti*) (EVar localctxvar))
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    (**  **)
    val f : Truth.Expression = (
      (Fora (TyVariable_id (localctxvar,TCtx(*_Expression*)))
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



(** MOVED TO program/types/universe_definitions.ML (registered via KernelDefinitions :> KERNEL_DEFINITIONS):
fun instantiation_def_entry_fm () = (
  let
    open GlobVar;
(**
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));
**)
    val quantifiertypeA = (EAnti (EVar vA));
    val       evaltypeA = (EEval (EVar vA));
    val quantifiertypeA_Expression = addexpr evaltypeA;
    (*val laty = lazyboxedA;*)

    (*val latyvar =
      (EInject (HHI (OpConstructor (Us_Variable laty))));*)

    
    (**
    val OBSOLETE = 
        (EInject (HP (TpSubst3   
        (
          (Fm_TyBound_id (TyBound_id ((**(**AnyBind**)**) (
            (TyVariable_id (vx,EVar vA))
            ,
            (EVar vphi)
          ))))
        ,
          (EVar vt)
          (*(EInject (HLO (VClass (EVar vt))))*)
        )
      )))
    **)
    (**
    TType = Huge_Col_Expression
    **)

    val finst : Truth.Expression = (
      (Fora
        (TyVariable_id (vA,TType))
        (
      (Fora
        (TyVariable_id (vG,TCtx_Expression))
        (
      (Fora
        (TyVariable_id (vphi,TTruth_Expression))
        (
      (Fora
        (TyVariable_id (vt,
        quantifiertypeA_Expression
        (*lazyboxedA_Expression*)
        )))
        (
      (Fora
        (** (TyVariable_id (vx,latyvar)) DEPRECATED: there should be only one type of variables. **)
        (TyVariable_id (vv,TVariable))
        (


     Holds
      (EInject (HA (ApStmt 
      (
      Wau,
      (EAnti (EVar vG)) (*ectx*), 
      ((



      Impl 
      (
        (Fora 
        (TyVariable_id (
        (** DEPR: vx **)
        (**(IVariable_t (EVar vv))**)
          (* vx *)
          (IVariable_t (EVar vv))
        ,
          quantifiertypeA
        )
        )
        (EAnti (EVar vphi))    (*EInject (HP TpBot)*)
        )
      )
      
      (** Maybe later *)

      
      (ESubst (

      (EAnti 
        (EVar vphi)
      )

      ,
        (EInject (HLO (VClass
        (** TODO: approx "V[|A|] ..." **)
        ((EAnti) (EVar vt))
      )))
      , 
      (**DEPR:**)
      (*vx*)
      (**)
      (IVariable_t (EAnti (EVar vv))) (**todo?**)
      (**)
      ))
      

      (** (EInject (HP (TpSubst **)
      (** (EVar vchi) **)
(***************************
      (EAnti ((*ESubst*) 
        (EInject o HSubst)
      
        (
          (EVar vphi)
        ,
          (*(EVar vt)*)
          (*(EInject (HLO (VClass (EVar vt))))*)
          (EInject (HQuote
          (EInject (HLO (VClass_Expression (EVar vt))))
          ))
        ,
          
          ((EVar)(*Variable_id*) vx) (**TODO!**)
          
        )
      ))
***************************)
      (** ))) **)
      
      (*TODO*)


      ))))))


))
))
))
))
))


    (*
    val _ = print_endl "(todo: add explicit substitutions)"
    *)
(**
    val _ = Truth.Expression.show finst;
    val _ = print_endl ("");    

    val _ = (show_types:=show_types_saved);
**)
  in
    finst
  end
);

(* ========================================================================= *)
(* Entry 4.02: AxmMetaGeneralisation (generalisation_def_entry_fm)           *)
(* Context-indexed generalisation rule on the metalevel in MKTD1-system      *)
(* (MKTD1-theory) with explicit context freshness restriction:               *)
(*   forall (A::Type) (Gamma:Ctx) (phi:Fm) (v:Variable),                     *)
(*     not Ctx.IFV(v, Gamma) ==>                                             *)
(*     ((W, Gamma |- phi) ==> (W, Gamma |- forall (v:A), phi))               *)
(* Here f000 encodes the context freshness side condition                    *)
(* not Ctx.IFV(v, Gamma) via TpNeg (TpCtxIFV (EVar vv, ...)), ensuring       *)
(* soundness under non-empty assumption contexts Gamma (reconciled with      *)
(* the Gamma = [] specialization in Section 2 rules 2.04, 2.05, 2.06).       *)
(* ========================================================================= *)

fun generalisation_def_entry_fm () : Truth.Expression = (
  let
    open GlobVar;
    (**DEPR:val localctx = (EAnti (EVar vG))**)
    val localctx = (EVar vGamma)
    
    (** PREVIOUS:
    val f000 = (
            (EInject (HP (TpNeg
            (EInject (HP (TpIn
            (
              (EInject (HC (CpEnc
                (**(EVar vx)**)
      (** DEPR: vx **)
      (EVar (IVariable_t (EVar vv)))
      (**TODO FIX, IT MUST BE EMBEDDED!**)
              )))
            (*(TyVariable_id (vx,EVar vA))*)
            ,
              (** PREVIOUS
              (EInject (HC (CpFV
                (EInject (HQuote
            (*nogood
            (EInject (HLO (VCtx localctx))) (*TODO*)
            *)
                  (**DEPR:
                  (EInject (HLO (VCtx_Expression 
            
                    (EAnti (EVar vG))
            
                  )))
                  **)
                  (EInject (HLO (VCtx
            
                    localctx
            
                  ))) 
                  
                  (*TODO*)
                ))
              )))
              **)

(**********
              (EInject (HC (CpFV
(EInject (HLT (
                    (VSmall_Obj (EInject (HST (SDpCtx
                      (EInject (HQuote (EVar vGamma)))
(** OR
                      ((*EAnti*) (EVar vG))
    OR
                      ((*EAnti*) (EVar vGamma))
    ?
**)                      
                    ))))
)))
              )))
***********)
              (EInject (HC (CpCtxFV
                (EVar vGamma)
              )))

            )
            )))
            )))
    );
    **)
    val f000 = (
      EInject (HP (TpNeg (
        EInject (HP (TpCtxIFV (
          EVar vv,
          EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EVar vGamma))))))
        )))
      )))
    );
    (*of 'Value*)

    val f001 = (
      Holds
      (EInject (HA (ApStmt (Wau, localctx, ((* D1: the code variable phi, antiquoted *)
        FAntiquote (EVar vphi)
      )))))
    );

    val f002 = (
      (Holds
      (EInject (HA (ApStmt (Wau, localctx, (
      
      (
        Fora
        (TyVariable_id 
        (
          (**DEPR:vx**)
          (IVariable_t (EVar vv))
        ,
          (EAnti ((*EAnti*) (EVar vA)))
        )
        )
        (EAnti (EVar vphi))   (*EInject (HP TpBot)*)
      )

      )))))
      )
    );
    
    val f : Truth.Expression = (
      (
        Fora
        (TyVariable_id (vA,TType))
        (
      (
        Fora
        (**DEPR:
        (TyVariable_id (vG,TCtx_Expression))
        **)
        (**)
        (TyVariable_id (vGamma,TCtx))
        (**)
        (
      (
        Fora
        (TyVariable_id (vphi,TTruth_Expression))
        (
      (
        Fora
        (**DEPR:(TyVariable_id (vx,latyvar))**)
        (TyVariable_id (vv,TVariable))
        (
      Impl
      (
        f000
      )
      ( 
      Impl
      (
        f001
      )
      (
        f002
      )
      )
        )
      )
        )
      )
        )
      )
        )
      )
    );
  in
    f
  end
);

fun generalisation_def_entry_show () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));
    val f : Truth.Expression = generalisation_def_entry_fm ();
    (*
    val _ = print_endl ("\\forall (\\phi:\\Fm), (x is not free in G) ->");
    *)

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");


    (*DEL
    val _ = print_endl ("1) Instantiation");
    val _ = print_endl ("2) Generalisation");
    *)

    val _ = print_endl (
      "(A theory " ^ sWau ^ " is assumed here to contain only formulas without free variables, so the variable x has no free occurences in any formula of a set of formulas [|Dec(Theory.Expression)(W)|]. (Strictly: even if the type is different from X?) )"
    );
    (*val _ = print_endl ("");*)

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);



fun conecessitation_def_entry_fm () : Truth.Expression = (
  let
    open GlobVar;
    val localctx = (EVar vGamma);
    val inner_stmt = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpFau)))
      ,
        localctx
      ,
        (EAnti (EVar vphi)) (* D1: 'phi : Fm' is a code; in a conclusion it is used through its antiquotation *)
      )
      )))
      )))
    );
    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpFau)))
      ,
        empctx
      ,
        (inner_stmt)
      )
      )))
      )))
    );
    val kon = inner_stmt;
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vGamma,TCtx))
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

fun conecessitation_def_entry_show () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));
    
    (**DEPR:val localctx = (EAnti (EVar vG))**)
    (*val localctx = (EVar vGamma)*)
    val f : Truth.Expression = conecessitation_def_entry_fm ();
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

    val _ = print_endl (
      "If a formula < "^sFau^","^sGamma^sDerives^sphi^"> is derived in "^sFau^" from the empty context, then the formula "^sphi^" is derived in "^sFau^" from the context "^sGamma^"."
    );
    (*val _ = print_endl ("");*)
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);
**)






(*********************************************************)

mute();
    open GlobVar;


    val th1 = Weak (Ctx_EQuote (XCtx [((*Fm_EQuote*) (In ctB ctx))])) (SetDef lvB (LVariable_id vx));
    val th2 = inst (EInject (HLO (VClass ctB))) th1;

  (*val pre_th5 = (Ident Fau ((*Fm_EQuote*) (In ctB ctx)));*)

    val inference = (def_to_intro th2);
    val th5 = ExisR (Fm_EQuote (In ctB ctx)) (EInject (HLO (VClass ctx))) vx (Ident Fau ((*Fm_EQuote*) (In ctB ctx)));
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
    (**OK
    val _ = print "th5 : ";
    **)
    val _ = Thm_show th5;

    (**OK
    val _ = print "th1 : ";
    **)
    val _ = Thm_show th1;
    (**OK
    val _ = print "th2 : ";
    **)
    val _ = Thm_show th2;
    val _ = print_endl ("");
    val _ = (show_types:=show_types_saved);
    (**val _ = print_endl ("");**)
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

    (**OK
    val _ = print_endl "(((((((((";
    val _ = print "th5 : ";
    **)
    val _ = Thm_show arg;
    val _ = print_endl "------------------------------------------  (def_to_intro th2)";
    val res = (inference arg);
    (**OK
    val _ = print "res : ";
    **)
    val _ = Thm_show res;
    (**OK
    val _ = print_endl ")))))))))";
    **)
    val _ = print_endl ("");
    val _ = (show_types:=show_types_saved);
    (**val _ = print_endl ("");**)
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
    (**OK
    val _ = print "res2 : ";
    **)
    val _ = Thm_show res2;

    val _ = Omnis res2;
    val _ = Credo res2;

    (** GOOD: **)
    (*?
    val _ = print_endl "Using: shen_test ();";
    *)
    val _ = shen_test ();
    (**)
    (**
    (** VERY GOOD:*)
    val _ = print_endl "Using: prf_show res2;";
    val _ = prf_show res2;
    **)

    val _ = Omnis res2;
    val _ = Credo res2;
    val _ = (show_types:=show_types_saved);
    (**val _ = print_endl ("");**)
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
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Wau)^" be an arbitrary theory.");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Eau)^(" be an elementary metatheory chosen from {I" ^ gGreekCapSigma ^ "_1, ")^(Theory.Expression.dStr dStr_init Tau)^(", NBG, MK} (capable of proving the Hilbert-Bernays-L" ^ gLatinSmallOWithDiaeresis ^ "b derivability conditions D1-D3; not Robinson's Q, which lacks " ^ gGreekCapSigma ^ "_1-induction)."));
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Tau)^" be a recursively axiomatizable theory of classes. (The base theory of the proof assistant.)");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Fau)^" be the theory of the intended model: the set of all sentences true in it. It is a complete extension of "^(Theory_Expression_dStr dStr_init Tau)^", not recursively axiomatizable, and admits the reflection rules.");
    val _ = print_endl ("The introducing of the types allows to hide both "^sGoedel^"'s encoding and decoding,"^(*\n*)""^" and to keep all variables on the same metalevel.");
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
        val stm1 = Stmt_Expression Tau ectx (FAntiquote efphi)
        val f001 = Holds stm1
        val fphi : Truth.Expression = FAntiquote (efphi)
        val f002 = Impl f001 fphi
        val f003 = Holds (Stmt_Expression Tau ectx (f002))
        val f004 = Holds (Stmt_Expression Tau ectx (FAntiquote efphi))
        val f005 = Impl f003 f004
        val f006 = Holds (Stmt_Expression Eau ectx (f005))
      in
        f006
      end
  in
    Fora (TyVariable_id (vphi,TFm(*TTruth*))) (Loeb newefphi)
  end;

fun second_incompleteness_thm_entry_fm () : Truth.Expression =
  let
    val f001 = Holds (
      (EInject (HA (ApStmt (Tau, ectx, (Bot)))))
    )
    val f002 = Neg f001
    val f003 = Holds (Stmt_Expression Tau ectx (f002))
    val f004 = Holds (Stmt_Expression Tau ectx (Bot) )
    val f005 = Impl (Neg f004) (Neg f003)
    val f006 = Holds (Stmt_Expression Eau ectx (f005))
  in
    f006
  end;

fun example_Loeb () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    val _ = (show_types:=false);

   (* val CTruth_Expression = CEnc (VLarge_Type TTruth); *)
  (**! may not be true, but interesting:
  "
  val CTruth_Expression = CEmb TTruth;
  "
  now it should be something like
  "
  val CTruth_Expression = CKappa (PEmb TTruth);
  "
  PEmb = sem ???!!!
  **)

    (*
    val CEncTau = CEnc (VTheory_Expression Tau);
    val CEncFau = CEnc (VTheory_Expression Fau);
    val CEncEau = CEnc (VTheory_Expression Eau);
    *)
  (*(CMetaTruth_Expression (CMetaClass ))*)
(**
    val vphicode =
    namelvl (sphi^sCode, Nat.zero, SOME Nat.zero);
**)
    (*val vphicode : Variable.t =
      vari (sphi^sCode);*)

(*    val vphicode = Variable_meta vphi;*)
    (*val tphi = CEVar (LVariable_id vphicode);*)
    (*val fphi = (FVar vphi);*)
    (*val fphicode = (CDecTruth_Expression (CEVar (LVariable_id vphicode))); (*DEPRECATED*)*)
    (*val efphicode = (CDecTruth_Expression_Expression (CEVar (LVariable_id vphicode)));*)
    val newefphi = (EVar vphi): Truth.Expression expression;
    (*val newfphi : Truth.Expression = FAntiquote (newefphi);*)


    fun Loeb (efphi:Truth.Expression expression) : Truth.Expression = (  (*(fphi:Truth.Expression)*)
      let
      (*val stm1 = Stmt_Expression Tau ectx (CMetaTruth_Expression (CMetaClass tphi));*)
        val stm1 = Stmt_Expression Tau ectx (FAntiquote efphi) (* D1: plain conclusion *);
        val _ = Stmt.Expression.dStr dStr_init stm1;
    (*  val _ = print_endl ("03");*)
        val f001 = Holds stm1;

        val fphi : Truth.Expression = FAntiquote (efphi);
        val f002 = Impl f001 fphi;
        val f003 = Holds (Stmt_Expression Tau ectx (f002));
        (**
        Idea:
        type depends on metalevel
        every type of every variable(?) becomes a class,
        **)
        val f004 = Holds (Stmt_Expression Tau ectx (FAntiquote efphi)) (* D1 *); (*(CMetaTruth_Expression tphi)*)
      (*
  (**EERRRORORRR**)  val f004 = Holds (Stmt_Expression Tau ectx (*fphi*)(Val2VTruth_Expression [] (VDec tphi)));(*(CMetaTruth_Expression tphi)*)
      *)
        val f005 = Impl f003 f004;

        val f006 = Holds (Stmt_Expression Eau ectx (f005));
      in
        f006
      end
    );  

    val _ = newsubsection_adv YThm (
      sLoeb ^ "'s theorem"
    );
(*****  SEE OLD SCREENSHOTS
    (*val _ = print_endl ("");*)
    val s1 = "partially unfolded version, for demonstration purposes";
    val s2 = "in the most laconic higher-order notation";

    (*
    val _ = print_endl ("");
    val _ = print_endl ("(a) "^s1);
    *)
    val _ = newsubsubsection s1;

    val f007 = Fora (TyVariable_id (vphicode,TClass))
  (Impl (EInject (HP (TpIs (tphi,PTruth_Expression)))) (Loeb (efphicode)));
    val _ = Truth.Expression.show f007;
    val _ = print_endl ("");
  (*val _ = print_endl ("");*)
  (*val _ = print_endl (subsectioncolor^sLoeb ^ "'s theorem"^Color_Off^" (in the most laconic higher-order notation):"^Color_Off);*)
    (*
    val _ = print_endl ("");
    val _ = print_endl ("(b) "^s2);
    *)
    val _ = newsubsubsection s2;
*****)    

    val f007 = Fora (TyVariable_id (vphi,TFm(*TTruth*))) (Loeb newefphi);
    val _ = Truth.Expression.show f007;
    val _ = print_endl ("");
    (*
    val f007 = Fora (vphicode,OpClass) (Impl (Is tphi PTruth_Expression ) f006);
    *)
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);


fun example_SecondIncompleteness () = (
  let
    val f001 = Holds (
      (EInject (HA (ApStmt (Tau, ectx, (Bot)))))
    );
    val f002 = Neg f001;
    val f003 = Holds (Stmt_Expression Tau ectx (f002));
    val f004 = Holds (Stmt_Expression Tau ectx (Bot) );
    val f005 = Impl (Neg f004) (Neg f003);
    val f006 = Holds (Stmt_Expression Eau ectx (f005));

    val _ = newsubsection_adv YThm (
      sGoedel^"'s second incompleteness theorem"
    );
    val _ = Truth.Expression.show f006;
  in
    ()
  end
);

val _ = PolyML.use "incompleteness.ML";
val _ = PolyML.use "types/def_generators.ML";
val _ = PolyML.use "types/universe_definitions.ML";
val _ = PolyML.use "types/eq_subst.ML";
val _ = PolyML.use "types/guarded_definitions.ML";
val _ = PolyML.use "types/let_subst.ML";
val _ = PolyML.use "types/seq_kit.ML";
val _ = PolyML.use "types/omega_cardinal.ML";
val _ = PolyML.use "types/family_models.ML";
val _ = PolyML.use "types/type_former_models.ML";
val _ = PolyML.use "types/def_generators_apply.ML";

(** All 52 conservative definitions in entries.ML are certified and registered
    in program/newchecker/06_definitions.ML and program/types/universe_definitions.ML
    via KernelDefinitions :> KERNEL_DEFINITIONS. **)








