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


val asdfg = 0;

val demo_show_types = ref (asdfg = 1);

val empctx = (
    (EInject (Ctx_Expre_id ((*EInject*) (HL (
      LpNil
    )))))
);

fun mkka vx cofo = (
  (Fm_LBound_id (LBound_id (
      (
        (LVariable_id vx)
      ,
        cofo
      )
  )))
);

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

fun A01_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
        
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



fun A02_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
    val C = (EVar vC);
        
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


fun A03_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
        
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



fun A04_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
        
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



fun A05_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
        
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



fun A06_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
        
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



fun A07_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
        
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



fun A08_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
    val C = (EVar vC);
        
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





fun A09_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);

    val Bot = (EInject (HP (TpBot)));

    val negA = (
      (EInject (HP (TpNeg
      (
        A
      )
      )))
    );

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



fun A10_axm_f () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
    

    val negA = (
      (EInject (HP (TpNeg
      (
        A
      )
      )))
    );

    val negB = (
      (EInject (HP (TpNeg
      (
        B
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





fun A11_axm_f () = (
  let
    open GlobVar;

    val Bot = (EInject (HP (TpBot)));
         
    val A = (EVar vA);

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



fun A12_axm_f () = (
  let
    open GlobVar;
         
    val A = (EVar vA);

    val negA = (
      (EInject (HP (TpNeg
      (
        A
      )
      )))
    );

    val f = (
      (EInject (HP (TpOr
      (
        A
      ,
        negA
      )
      )))
    );

  in
    f
  end
);


fun MP_rule () = (
  let
    open GlobVar;
     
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
  in
    ()
  end
);

(***************************************************)


val (
   (FxA:Truth.Expression.t)
  ,(ExA:Truth.Expression.t)
  ,(Atx_let:Truth.Expression.t)
) = (
  let
    open GlobVar;
    val A  = (EVar vA);
    val TX = (EVar vX);
    val FxA = (
      (Fora 
        (TyVariable_id (
            vx
          ,
            TX(*TClass*)
        ))
        A
      )
    );
    val ExA = (
      (Exis 
        (TyVariable_id (
            vx
          ,
            TX(*TClass*)
        ))
        A
      )
    )
    val A = (EVar vA);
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
          vx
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
    val zphi  = (EAnti (EVar vphi));
    val TX = (EVar vX);
    val t  = (EVar vt);
    val Fxphi = (
      (Fora 
        (TyVariable_id (
            vx
          ,
            TX(*TClass*)
        ))
        zphi
      )
    );
    val Exphi = (
      (Exis 
        (TyVariable_id (
            vx
          ,
            TX(*TClass*)
        ))
        zphi
      )
    )

    val t' = (
      (EInject (HLO (VClass(**TODO: !!! ??? for _let **)
        t
      )))
    );
    
    val t'' = (
      (EInject (HLO (VClass_Expression(**TODO: !!! ???**)
        (EAnti t)
      )))
    );
    
    val phitx_let = (
      (ESubst
        (
          zphi   
        ,
          t'
        ,
          vx
        )
      )
    );

    val phitx = (
      (EAnti (EInject
      (HSubst
        (
          zphi   
        ,
          (EInject (HQuote
          t''
          ))
        ,
          ((*EAnti*) (EVar
          vx
          ))
        )
      )
      ))
    );

  in
    (Fxphi, Exphi, phitx_let, phitx)
  end   
);


fun nonempty_axm () = (
  let
    open GlobVar;
     
    val A = (EVar vA);
    val B = (EVar vB);
    val Top = (EInject (HP (TpTop)));

    val AtoB = (
      (EInject (HP (TpImpl
      (
        A
      ,
        B
      )
      )))
    );

    
    val _ = newsubsection_adv YAxm (
      "Discourse domain is non-empty"
    );

    val f = (
      (Exis 
        (TyVariable_id (
            vX
          ,
            (TClass)
        ))
        Top
      )
    );

    val _ = Truth.Expression.show f;
    val _ = print_endl ("");

  in
    ()
  end
);
(**
    val _ =       nonempty_axm ();
    val _ = Instantiation1_rule ();
    val _ = Instantiation2_rule ();
    val _ =       Bernays1_rule ();
    val _ =       Bernays2_rule ();

    val _ = Generalisation_rule ();
**)

val ffistr = "[t is a term of type X which is free for substitution instead of all free occurences of the variable x in formula phi]";

fun Instantiation1_rule () = (
  let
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
    val res_phi = Fxphi_to_phitx;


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
    val res = res_phi
    
    val _ = newsubsection_adv YRul (
      "Forall Instantiation"
    );
    val _ = print_endl "(((((((((";
    val _ = print_endl ffistr;
    val _ = print_endl "------------------------------------------  (S1)";
    (*val res = (inference arg);*)
    (***)
    val _ = print_endl "res : (forall (x:X), [|phi|]) -> [|phi(t/x)|]";
    (***)
    val _ = print_endl ")))))))))";

    val _ = print_endl "Alternatives(WIP):";
    val _ = print "Either res1 : ";
    val _ = Truth.Expression.show res;
    val _ = print "    or res2 : ";
    val _ = Truth.Expression.show res_philet;
(**
    val _ = print "    or res3 : bad";
    val _ = Truth.Expression.show res_let;
**)
    val _ = print_endl ("");

  in
    ()
  end
);


fun Instantiation2_rule () = (
  let
    open GlobVar;
     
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


    val _ = newsubsection_adv YRul (
      "Exists Instantiation"
    );
    val _ = print_endl "(((((((((";
    val _ = print_endl ffistr;
    val _ = print_endl "------------------------------------------  (S2)";
    (*val res = (inference arg);*)
    val _ = print "res : [|phi(t/x)|] -> (exists (x:X), [|phi|]) \n";
    (*val _ = Truth.Expression.show B;*)
    (*val _ = Thm_show res;*)
    val _ = print_endl ")))))))))";
    val _ = print_endl ("");
  in
    ()
  end
);


val nfvstr = "[variable x of type X does not occure free in formula B]";
    
fun Bernays1_rule () = (
  let
    open GlobVar;
     

    val A = (EVar vA);
    val B = (EVar vB);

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

    val _ = newsubsection_adv YRul (
      "Forall Abstraction"
    );
    val _ = print_endl "(((((((((";
    val _ = print_endl nfvstr;
(*    val _ = print "asm: (B -> A)\n";*)
    val _ = print "asm : ";
    val _ = Truth.Expression.show BtoA;
    val _ = print_endl "------------------------------------------  (B1)";
    (*val res = (inference arg);*)
    (**
    val _ = print_endl "res : (B -> (forall (x:X), A))";
    **)
    (**)
    val _ = print("res : ");
    val _ = Truth.Expression.show(B_to_FxA);
    (**)

    val _ = print_endl ")))))))))";
    val _ = print_endl ("");
  in
    ()
  end
);


fun Bernays2_rule () = (
  let
    open GlobVar;
     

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

    val ExA_to_B = (
      (EInject (HP (TpImpl
      (
        ExA
      ,
        B
      )
      )))
    );


    val _ = newsubsection_adv YRul (
      "Exists Abstraction"
    );
    val _ = print_endl "(((((((((";
    val _ = print_endl nfvstr;
    val _ = print "asm : ";
    val _ = Truth.Expression.show AtoB;
    val _ = print_endl "------------------------------------------  (B2)";
    (*val res = (inference arg);*)
    (**
    val _ = print_endl "res : ((exists (x:X), A) -> B)";
    **)
    (**)
    val _ = print "res : ";
    val _ = Truth.Expression.show ExA_to_B;
    (**)

    val _ = print_endl ")))))))))";
    val _ = print_endl ("");
  in
    ()
  end
);





fun Generalisation_rule () = (
  let
    open GlobVar;
    val A  = (EVar vA);
    val TX = (EVar vX);
    val FxA = (
      (Fora 
        (TyVariable_id (
            vx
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
    val _ = newsubsection_adv YRul (
      "Generalisation (admissible rule)"
    );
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
  in
    ()
  end
);


fun class_comprehension_rule () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YRul (
      "Class comprehension axiom scheme"
    );
    
    val res = (
    
    );
    val _ = print_endl ("(((((((((");
(*
    val _ = print_endl nfvstr;
    val _ = print_endl "asm : A";
*)
    val _ = print_endl ("["^sphi^" is a formula]");
    val _ = print_endl ("[x is a class variable]");
    val _ = print_endl ("------------------------------------------  (CCR)");
    (*val res = (inference arg);*)
    val _ = print_endl (
 "res : ((x"
 ^sIn
 ^"{ x |[|"^sphi^"|]}) <-> ((x set)/\\[|"^sphi^"|]))"
    );
(**
    val _ = print "res : ";
    val _ = Truth.Expression.show res;
**)
    (*val _ = Thm_show res;*)
    val _ = print_endl (")))))))))");
    val _ = print_endl ("");
  in
    ()
  end

);



fun class_comprehension_axm_f () = (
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
            (LVariable_id vx)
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
    
    val VSmall_Obj' = VSmall_Obj;
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression))
      (Fora 
        (TyVariable_id (
            vx
          ,
            (*TClass_Variable*) 
            (**TVariable**)
            (TName)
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
          (**((*EInject*)EVar vx)**)
            (**(IVariable_t 
            (*(EAnti*)
            (EVar vx)
            (* )*)
            )**)
            (EInject
            (IVariable_Expre
              (HQuote
              (EVar vx)
              )
            )
            )
          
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
        (EInject (HQuote
        (EInject (HP (TpIff
        (
          lhs
        ,
          rhs
        )
        )))
        ))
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

fun isSet_def_f () = (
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

fun isProper_def_f () = (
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


fun empty_set_def_f () = (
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

fun universal_class_def_f () = (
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


fun subclass_def_f () = (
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



fun emptyset_is_subclass_thm_f () = (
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



fun in_sound_left_axm_f () = (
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

fun in_sound_right_axm_f () = (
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


fun extensionality_axm_f () = (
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



fun intensionality_axm_f () = (
  let
    open GlobVar;

    val f0 : Truth.Expression = ( 
      (EInject (HP (TpImpl
      (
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



fun heredity_axm_f () = (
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



fun exponent_axm_f () = (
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




fun regularity_axm_f () = (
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


fun trans_def_f () = (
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

fun hereditary_def_f () = (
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

fun powerful_def_f () = (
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

fun pairful_def_f () = (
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


fun tight_def_f () = (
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

val eOmega = (EInject (HC (CpOmega)));
val eOn = (EInject (HC (CpOn)));
val eSets = (EInject (HC (CpSets)));
val eEmptySet = (EInject (HC (CpEmptySet)));

fun universe_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
        (*"Predicate "*)""
      ^ (string_textquote NONE "Is a universe")
      ^ " predicate"
    );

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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


(*
fun hereditary_def () = ();
fun powerful_def () = ();
fun tight_def () = ();
fun universe_def () = ();
*)

fun ord_def_f () = (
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

fun uniq_def_f () = (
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
  (EInject (HQuote
  (EInject (HLO (VClass(*_Expression*)
    ((**EInject**) ((**HQuote**) (EVar vx)))
  )))
  ))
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






fun unary_IU_def_f arCpU strname () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
        strname
      ^ " of the elements of a class"
    );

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
      (EInject (HP (TpAnd
      (
        yinK
      ,
        xiny
      )
      )))
    );


    val eyyinKxiny = (
      (EInject (HP (TpExis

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


    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun unary_union_def () = (
  unary_IU_def_f CpUnion "Union"
);

fun unary_intersection_def () = (
  unary_IU_def_f CpInter "Intersection"
);


fun big_domain_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Domain (includes arguments with proper class values)"
    );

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


    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun exis_uniq_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
        "Quantifier "
      ^ (strquote "exists and unique")^"(meta,WIP)"
(*previously WIP: add .Expression to phi in 'E!' and 'E', remove .Expression from phi in '!'*)
    );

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
    
    val f_exis_uniq_def_DEPRECATED : Truth.Expression = (
      Fora (TyVariable_id (vphi,TTruth_Expression))
      f_iff_part
    );
    
    val qqq_f = (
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


    val f = f_exis_uniq_def_DEPRECATED;
    val f = qqq_f;
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun on_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Class of all ordinal sets(ordinal numbers)"(*"sets"*)
    );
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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun on_ord_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "The class of all ordinals is an ordinal class"
    );
    val f : Truth.Expression = (
      (EInject (HP (TpOrd
        (
          (EInject (HC (CpOn  )))
        )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun v_universe_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "The class of all sets is a universe"
    );
    val f : Truth.Expression = (
      (EInject (HP (TpUniverse
        (
          (EInject (HC (CpSets  )))
        )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun card_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Class cardinality" (* functional symbol*)
    );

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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);
(*
    val _ = is_singleton_def ();
    val _ = has_concentrated_def ();
    val _ = flat_def ();
    val _ = family_def ();
    val _ = class_function_def ();
*)
fun is_singleton_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (*"The definition of "*)
      (*"Predicate "*)""
      ^ (strquote "Has exactly one element")
      ^ " predicate"
    );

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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

  in
    ()
  end
);

fun is_set_valued_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (strquote "Is set-valued")^" predicate"
    );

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
    val _ = Truth.Expression.show f;
    val _ = print_endl ("");

  in
    ()
  end
);



fun has_concentrated_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (*"Predicate "*)""
      ^ (strquote "Has concentrated set values")
      ^ " predicate"
    );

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
    val _ = Truth.Expression.show f;
    val _ = print_endl ("");
  in
    ()
  end
);

fun flat_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (*"Predicate "*)""
      ^ (strquote "Has flat proper values")
      ^ " predicate"
    );
    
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
    val _ = Truth.Expression.show f;
    val _ = print_endl ("");
  in
    ()
  end
);


fun family_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (*"Predicate "*)""
      ^ (strquote "Is a family")
      ^ " predicate"
    );
    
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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun class_function_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (*"Predicate "*)""
      ^ (strquote "Is a class-function")
      ^ " predicate"
    );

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

    val con3 = (
          (EInject (HP (TpInjective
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

    val newkon = (
          (EInject (HP (TpAnd
          (
            kon
          ,
            con3
          )
          )))
    );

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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun function_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      (*"Predicate "*)""
      ^ (strquote "Is a function")
      ^ " predicate"
    );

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
    val _ = Truth.Expression.show f(*_function_def*);
    val _ = print_endl ("");
  in
    ()
  end
);

fun class_if_then_else_def () = (
  let
    open GlobVar;

    (**previously: 
    val varused = vx; **)
    val varused = IVariable_t (EVar vv);
    
    val _ = newsubsection_adv YDef (
      "IF-THEN-ELSE-FI(meta,semantic,Class-specific,WIP, TODO: add side condition that v is not free in psi, add (W,G|-<... = ... >)" (*functional symbol *)
    );

    val ant = (
            (EInject (HC (CpIf
            (
              (EAnti (EVar vpsi))
            ,
              (EVar vA)
            ,
              (EVar vB)
            )
            )))
    );
    
    (** PREVIOUS
    val fm_FV = (
              (EInject (HC (CpFV
                (EInject (HQuote
                  (EInject (HLO (VCtx_Expression             
                    (EAnti (EVar vG))
                  )))
                ))
              )))

    );
    **)
    val fm_FV = (
              (EInject (HC (CpFV
                (* (EInject (HQuote *)
                  (EInject (HLT ((*VCtx*)(*_Expression*)
                    (VSmall_Obj (EInject (HST (SDpCtx
                      ((*EAnti*) (EVar vG))
                    ))))
                  )))
                (* )) *)
              )))

    );
    
    val x_notin_FV = (
        (EInject (HP (TpNeg
          (EInject (HP (TpIn
          (
            (EInject (HC (CpEnc
              (EVar varused)(**TODO FIX, IT MUST BE EMBEDDED!**)
            )))
          ,
            fm_FV
          )
          )))
        )))
    );

    val fir = (
            (EInject (HP (TpAnd
            (
              (EAnti (EVar vpsi))
            ,
              (EInject (HP (TpIn
              (
                (EVar varused)(*(EVar vx)*)
              ,
                (EVar vA)
              )
              )))
            )
            )))
    );


    val sec = (
          (EInject (HP (TpAnd
          (
            (EInject (HP (TpNeg
              (EAnti (EVar vpsi))
            )))
          ,
            (EInject (HP (TpIn
            (
              (EVar varused)
            ,
              (EVar vB)
            )
            )))
          )
          )))
    );
        
    val kon = (
          (EInject (HC (CpKappa ((*EInject*) ((*HQuote*) 

(Fm_LBound_id (LBound_id ((**AnyBind**)
      (
        (LVariable_id varused)
      ,
        ((*EInject*) ((*HQuote*)
        (EInject (HP (TpOr
        (
          fir
        ,
          sec
        )
        )))
        ))
      )
)))
          )))))
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vv,TVariable))
      ((*Fora (TyVariable_id (vv,TName(*_Expression*))) *)
      ((*Fora (TyVariable_id (vv,TVariable_Expression)) *)
      (Fora (TyVariable_id (vpsi,TTruth_Expression))
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (TpEq
      (
        ant
      ,
        kon
      )
      )))
      )
      )
      )
      )
      )
      )
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");    
  in
    ()
  end
);

fun simple_if_then_else_def () = (
  let
    open GlobVar;

    (**previously: 
    val varused = vx; **)
    val varused = IVariable_t (EVar vv);
    
    val _ = newsubsection_adv YDef (
      "if-then-else-fi(meta,syntactic,polymorphic over one type,non-dependent,TBI)" (* parametrically *)
    );

    val _ = print_endl (
        "(ToDo: "
      ^ (strquote "simple_if")
      ^ ", a non-dependent type-theoretic verison of the conditional, which works not only for Class, but also for any other type)"
    );
    val _ = print_endl ("");
  in
    ()
  end
);

fun dependent_if_then_else_def () = (
  let
    open GlobVar;

    (**previously: 
    val varused = vx; **)
    val varused = IVariable_t (EVar vv);
    
    val _ = newsubsection_adv YDef (
      "If-Then-Else-Fi(meta,syntactic,polymorphic over one value,dependent,TBI)"
    );

    val _ = print_endl (
        "(ToDo: Add "
      ^ (strquote "typeof(if b then t1 else t2) := [| simple_if b then typeof(t1) else typeof(t2) fi |]")
      ^ "; simple_if is an instance using polymorphic over one metatype variable; The expression inside [|-|] brackets has type Type.)"
    );
    val _ = print_endl ("");
  in
    ()
  end
);



fun value_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Evaluation of a [function|class-function|family]" (*functional symbol*)
    );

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

    val kon = (
            (EInject (HC (CpIf
            (
              con
            ,
              valu
            ,
              constV
            )
            )))
    );

    val f(*_value_def*) : Truth.Expression = (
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
    val _ = Truth.Expression.show f(*_value_def*);
    val _ = print_endl ("");
  in
    ()
  end
);

fun image_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Image class"
    );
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

    val _ = Truth.Expression.show f(*_image_def*);
    val _ = print_endl ("");
  in
    ()
  end
);


fun lesseq_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
        (strquote 
        "Not larger"
        )
      ^ " relation"
    );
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
      (Exis (TyVariable_id (vf,TClass))
      (EInject (HP (TpAnd
      (
        (EInject (HP (TpClassFunc
          (EVar vf)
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
      )
    );

    val f(*_less_eq_def*) : Truth.Expression = (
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

    val _ = Truth.Expression.show f(*_less_eq_def*);
    val _ = print_endl ("");
  in
    ()
  end
);


fun less_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
        ""
      ^ (strquote 
        "(Strictly) smaller"
        )
      ^ " relation"
    );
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

    val _ = Truth.Expression.show f(*_less_def*);
    val _ = print_endl ("");
  in
    ()
  end
);

fun size_limitation_axm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YAxm (
      (*"A statement related to the axiom of limitation of size"*)
      "Size limitation axiom-related statement"
    );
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

    val _ = Truth.Expression.show f(*_size_limitation_axm*);
    val _ = print_endl ("");
  in
    ()
  end
);


fun ind_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
        (strquote "Is inductive")
      ^ " predicate"
    );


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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun singleton_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Singleton set"
    );
    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

  in
    ()
  end
);

fun upair_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Unordered pair"
    );
    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

  in
    ()
  end
);

fun kuratowsky_opair_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Ordered pair(Kuratowsky's)"
    );
    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

  in
    ()
  end
);

fun binary_union_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Binary union"
    );
    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

  in
    ()
  end
);

fun binary_inter_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "Binary intersection"
    );
    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");

  in
    ()
  end
);

(** more general definition **)
fun omega_def () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YDef (
      "The intersection of all inductive classes is called omega"
    );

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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun omega_set_axm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YAxm (
        (strquote
          "Infinity"
        )
      ^ "(" 
      ^ sOmega 
      ^ " is a set"
      ^ ")"
    );
    val f = (
      (EInject (HP (TpSet
      (
        eOmega
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun v_ind_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "Class of all sets is inductive"
    );
    val f = (
      (EInject (HP (TpInd
      (
        eSets
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun omega_ind_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "Intersection of all inductive classes is an inductive class itself"
    );
    val f = (
      (EInject (HP (TpInd
      (
        eOmega
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun on_ind_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "Class of all ordinal numbers is inductive"
    );
    val f = (
      (EInject (HP (TpInd
      (
        eOn
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun tr_omega_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      sOmega ^ " is transitive"
    );
    val f = (
      (EInject (HP (TpTrans
      (
        eOmega
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun ord_omega_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      sOmega ^ " is ordinal"
    );
    val f = (
      (EInject (HP (TpOrd
      (
        eOmega
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun omega_in_on_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      sOmega ^ " is in a class of ordinal numbers"
    );
    val f = (
      (EInject (HP (TpIn
      (
        eOmega
      ,
        eOn
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun isCard_def () = (
  let
    open GlobVar;

    val _ = newsubsection_adv YDef (
      (*"Predicate "*)""
      ^ (strquote "Is cardinal")
      ^ " predicate"
    );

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


    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun omega_card_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      ""^sOmega^" is cardinal"
    );
    val f = (
      (EInject (HP (TpCard
      (
        eOmega
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun on_card_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "On is a cardinal class"
    );
    val f = (
      (EInject (HP (TpCard
      (
        eOn
      )
      )))
    );
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun v_not_card_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "Class of all sets is not a cardinal class"
    );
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
    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun tarski_axm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YAxm (
      (strquote
        "Tarski's axiom"
      )
    );
    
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

    val _ = Truth.Expression.show f(*_tarski*);
    val _ = print_endl ("");
  in
    ()
  end
);

fun transitive_class_induction_thm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YThm (
      "General form of the induction principle on a transitive class"
    );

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

    val _ = Truth.Expression.show f(*_transitive_class_induction_thm*);
    val _ = print_endl ("");
  in
    ()
  end
);

(** TODO? **)
fun soundness_def () = (
  
);

fun soundness_of_T_axm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YAxm (
      "Soundness of the theory " ^ sTau
    );

    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);


fun soundness_of_F_axm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YAxm (
      "Soundness of the theory " ^ sFau
    );
    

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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun completeness_of_F_axm () = (
  let
    open GlobVar;
    val _ = newsubsection_adv YAxm (
      "Completeness of the theory " ^ sFau
    );
    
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);

fun in_T_then_in_F_axm () = (
  let
    open GlobVar;
    
    val _ = newsubsection_adv YAxm (
      "If a formula is derivable in "^sTau^", then it is derivable in "^sFau^""
    );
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

    val _ = Truth.Expression.show(f);
    val _ = print_endl ("");
  in
    ()
  end
);



fun instantiation_def () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));

    val quantifiertypeA = (EAnti (EVar vA));
    val       evaltypeA = (EEval (EVar vA));
    val quantifiertypeA_Expression = addexpr evaltypeA;
    val laty = lazyboxedA;

    val latyvar =
      (EInject (HHI (OpConstructor (Us_Variable laty))));

    val _ = newsubsection_adv YAxm (
      "Instantiation(meta,WIP)"
    );
    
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
      (Fm_EQuote (



      Impl 
      (
        (Fora 
        (TyVariable_id (
        (** DEPR: vx **)
        (**(IVariable_t (EVar vv))**)
          vx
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
    val _ = Truth.Expression.show finst;
    val _ = print_endl ("");    

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);

fun generalisation_def () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));

    val _ = newsubsection_adv YAxm (
      "Generalisation(meta,WIP)"
    );
    
    (**DEPR:val localctx = (EAnti (EVar vG))**)
    val localctx = (EVar vGamma)
    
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
    (*of 'Value*)

    val f001 = (
      Holds
      (EInject (HA (ApStmt (Wau, localctx, ((*Fm_EQuote*)
        (EVar vphi)
      )))))
    );

    val f002 = (
      Holds
      (EInject (HA (ApStmt (Wau, localctx, (Fm_EQuote 
      
      (
        Fora
        (TyVariable_id 
        (
          (**DEPR:vx**)
          (IVariable_t (EVar vv))
        ,
          ((*EAnti*) ((*EAnti*) (EVar vA)))
        )
        )
        (EAnti (EVar vphi))   (*EInject (HP TpBot)*)
      )

      )))))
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
      "(A theory "^sWau^" is assumed here to contain only formulas without free variables, so the variable x has no free occurences in any formula of a set of formulas [|Dec(Theory.Expression)(W)|].)"
    );
    val _ = print_endl ("");

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);



fun conecessitation_def () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));

    val _ = newsubsection_adv YRul (
      "CoNecessitation(meta,WIP)"
    );
    
    (**DEPR:val localctx = (EAnti (EVar vG))**)
    val localctx = (EVar vGamma)

    val _ = print_endl (
      "If a formula < "^sFau^","^sGamma^sDerives^sphi^"> is derived in "^sFau^" from the empty context, then the formula "^sphi^" is derived in "^sFau^" from the context "^sGamma^"."
    );
    val _ = print_endl ("");
    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);



fun example_WIP_003 () = (
  let
    open GlobVar;
    (*
    val thm_3_3_goal:Goal = ([], (In tB tA)-->(Set tB) );
    val _ = Stmt.Expression.show thm_3_3_goal;
    val thm1 = SetDef vB vx;
    val _ = Thm_show (thm1);
    val f = (Iff (Set tB) (Exis vx (In tx tB)));
    val thm2 = instance (f) tB vB;
    val _ = Thm_show (thm2);
    val thm3 = Cut thm1 thm2;
    val _ = Thm_show (thm3);
    *)
    (* idea: use VClass(*VClass*) instead of VClass at least here*)
  in
    ()
  end
);

fun example_WIP_004 () = (
  let
    open GlobVar;
(**
    val _ = print
("\
\Host functional symbols:\n\
\(DecTruth : Class.Expression -> Truth.Expression),\n\
\(EncTruth : Truth.Expression -> Class.Expression).\n\
\ ");
**)
  in
    ()
  end
);

(*
val _ = PolyML.use "fformulas.ML";
*)
val _ = PolyML.use "types/entries.ML";

fun example_propositional_logic () = (
  let
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((not) false));*)
    val _ = (show_types:=(!demo_show_types));
    
    val _ = newsection (
      "Propositional logic"
    );

    val _ = A01_axm ();
    val _ = A02_axm ();
    val _ = A03_axm ();
    val _ = A04_axm ();
    val _ = A05_axm ();
    val _ = A06_axm ();
    val _ = A07_axm ();
    val _ = A08_axm ();
    val _ = A09_axm ();
    val _ = A10_axm ();
    val _ = A11_axm ();
    val _ = A12_axm ();


    val _ = MP_rule ();

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);

fun example_all_predicate_logic () = (
  let
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((not) false));*)
    val _ = (show_types:=(!demo_show_types));
    
    val _ = newsection (
      "Predicate logic"
    );

    val _ =       nonempty_axm ();
    val _ = Instantiation1_rule ();
    val _ = Instantiation2_rule ();
    val _ =       Bernays1_rule ();
    val _ =       Bernays2_rule ();

    val _ = Generalisation_rule ();
  in
    ()
  end
);



fun example_set_theory () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((not) false));*)
    val _ = (show_types:=(!demo_show_types));


    val _ = example_propositional_logic ();
    val _ = example_all_predicate_logic ();

    val _ = newsection (
      "Set/class-theoretic foundations of mathematics"
    );
    (*
    val _ = print_endl (
      "=================================================="
    );
    val _ = print_endl ("");
    *)
    (***)
    val _ = class_comprehension_rule ();
    val _ = isSet_def ();
    val _ = isProper_def ();
    (*
    val _ = unordered_pair_def ();
    val _ = ordered_pair_def ();
    *)
    val _ = empty_set_def ();
    val _ = universal_class_def ();
    val _ = subclass_def ();
    val _ = emptyset_is_subclass_thm ();

    val _ = in_sound_left_axm  ();
    val _ = in_sound_right_axm ();

    val _ = extensionality_axm ();
    val _ = intensionality_axm ();
    val _ = heredity_axm ();

    val _ = exponent_axm ();
    val _ = regularity_axm ();
    val _ = trans_def ();
    val _ = ord_def ();
    val _ = on_def ();
    val _ = on_ord_thm ();
    val _ = unary_union_def ()
    val _ = unary_intersection_def ()
    val _ = big_domain_def ();
    val _ =     class_if_then_else_def ();
    val _ =    simple_if_then_else_def ();
    val _ = dependent_if_then_else_def ();
    val _ = value_def ();
    val _ = image_def ();

    val _ = is_singleton_def ();
    val _ = is_set_valued_def ();
    val _ = has_concentrated_def ();
    val _ = flat_def ();
    val _ = family_def ();
    val _ = class_function_def ();
    val _ = function_def ();
    val _ = lesseq_def ();
    val _ = card_def ();
    val _ = less_def ();
    val _ = size_limitation_axm ();
    val _ = hereditary_def ();
    val _ = powerful_def ();
    val _ = pairful_def ();
    val _ = tight_def ();
(*!!!!*)
    (**
    val _ = print_endl ("Def.:   {a}  = { x | (x=a)}");
    **)
    val _ = singleton_def ();
    (**
    val _ = print_endl ("Def.:  {a,b} = { x | (x=a) "^sOr^" (x=b)}");
    **)
    val _ =     upair_def ();
    val sc0 = sEmptySet;
    val sc1 = "{"^sc0^"}";
    val sc2 = "{"^sc0^","^sc1^"}";
    val sc3 = "{"^sc0^","^sc1^","^sc2^"}";

    val stm = "Set-theoretic models of natural numbers(TBI)";
    (**
    val _ = print_endl (stm^":")
    val _ = print_endl ("");
    **)
    val _ = newsubsection_adv YDef (
      stm
    );
    val _ = print ("\r");
    val _ = print_endl ("Def.:  (0:Class) =  " ^ sc0);(**ok*)
    val _ = print_endl ("Def.:  (1:Class) = "  ^ sc1);
    val _ = print_endl ("Def.:  (2:Class) = "  ^ sc2);
    val _ = print_endl ("Def.:  (3:Class) = "  ^ sc3);
    val _ = print_endl ("Def.:  ...");
    val _ = print_endl ("");
    
    val cld = "General definition of lists of classes which applicable not only for sets, but for proper classes too(TBI)"
    (**
    val _ = print_endl (cld^":")
    val _ = print_endl ("");
    **)
    val _ = newsubsection_adv YDef (
      cld
    );
    val _ = print ("\r");
    val _ = print_endl ("Def.:  mark(A,n) = { {0,n} } "^sBinUnion^" { ( { {{a}} , n } : Class ) | (a "^sIn^" A)}");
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
    val _ = print_endl ("Def.:  pr1(L) = { a | ({{{a}},1} "^sIn^" L)}");
    val _ = print_endl ("Def.:  pr2(L) = { b | ({{{b}},2} "^sIn^" L)}");
    val _ = print_endl ("Def.:  ...");
    val _ = print_endl ("");
    (*
    val _ = print_endl ("Def.:     nil = []");    
    val _ = print_endl ("Def.:     nil = []");
    *)   
    (** TODO LATER
    val _ = print_endl ("Def.:  X :: L = write(push(L),X)");
    val _ = print_endl ("");
    **)


    (** maybe todo change
    val _ = print_endl ("Def.:  (a,b) = {{a,a},{a,b}}");
    **)    
    val _ = kuratowsky_opair_def ();

    val _ = print_endl ("Special Def.:  (x "^sBinUnion^" y) = "^sUnion^"{x,y}                                       ( bad def)");
    val _ = print_endl ("General Def.:  (A "^sBinUnion^" B) = { z | (z "^sIn^" A) "^sOr^" (z "^sIn^" B)}                     (good def)");
    val _ = print_endl ("");
    val _ = binary_union_def ();
    val _ = binary_inter_def ();        


    (**
    val _ = print_endl ("Def.:  Ind(X) <-> (("^sEmptySet^sIn^"X) "^sAnd^" ("^sFora^" a, (a "^sIn^" X) -> ((a "^sBinUnion^" {a}) "^sIn^" X))");
    **)
    val _ = ind_def ();
    
    val _ = print_endl ("Special Def.:  "^sOmega^" = "^sInter^"{ q | Ind(q) }                                     ( bad def)");
    val _ = print_endl ("General Def.:  "^sFora^" x, (x "^sIn^" "^sOmega^") "^sIff^" ("^sFora^" Q, Ind(Q) "^sImpl^" (x "^sIn^" Q))                 (good def)");
    val _ = print_endl ("");
    val _ = omega_def ();

(**
    val _ = print_endl ("Thm.:  ("^sOmega^" set)");
**)
    val _ = omega_set_axm ();
    (**
    val _ = print_endl ("Thm.:  Ind(V)");
    **)
    val _ = v_ind_thm ();
    (**
    val _ = print_endl ("Thm.:  Ind("^sOmega^")");
    **)
    val _ = omega_ind_thm ();
(** 
    val _ = print_endl ("Thm.:  Ind(On)");
    val _ = print_endl ("Thm.:  Tr("^sOmega^")");
    val _ = print_endl ("Thm.:  Ord("^sOmega^")");
    val _ = print_endl ("Thm.:  ("^sOmega^sIn^"On)");
**)
    val _ = on_ind_thm ();
    val _ = tr_omega_thm ();
    val _ = ord_omega_thm ();
    val _ = omega_in_on_thm ();

    (**
    val _ = print_endl ("Def.:  Card(K) <-> ("^sExis^" C, |C| = K)");
    **)
    val _ = isCard_def ();

    (**
    val _ = print_endl ("Thm.:  Card("^sOmega^")");
    **)
    val _ = omega_card_thm ();
    (**
    val _ = print_endl ("Thm.:  Card(On)");
    **)
    val _ = on_card_thm ();
    (**
    val _ = print_endl ("Thm.:  "^sNeg^"Card(V)");
    **)
    val _ = v_not_card_thm ();
    
    val _ = universe_def ();
    val _ = v_universe_thm ();
    val _ = tarski_axm ();
    val _ = transitive_class_induction_thm ();
    val _ = soundness_of_T_axm ();
    val _ = soundness_of_F_axm ();
    val _ = completeness_of_F_axm ();
    val _ = in_T_then_in_F_axm ();
    (***)

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);

