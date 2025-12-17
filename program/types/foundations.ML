val asdfg = 1
;

val demo_show_types = ref (asdfg = 0);

val empctx = (
    (EInject (Ctx_Expre_id ((*EInject*) (HL (
      LpNil
    )))))
);
(*
val k_classterm0 = (
  let
    open GlobVar
  in
           (*(EInject (HInject*)
          (EInject (HLR (VSmall_Obj
            (EInject (HSR (SDpExpression
            (** (EInject (HInject **)
            (EInject (HLR (VClass
            (ELazy (EVar vk))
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
           (*(EInject (HInject*)
          (EInject (HLR (VSmall_Obj
            (EInject (HSR (SDpExpression
          (EInject (HLR (VSmall_Obj
            (EInject (HSR (SDpExpression

            (EInject (HLR (VClass
            (ELazy (EVar vk))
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
           (*(EInject (HInject*)
          (EInject (HLR (VSmall_Obj
            (EInject (HSR (SDpExpression
          (EInject (HLR (VSmall_Obj
            (EInject (HSR (SDpExpression

            (*(EInject (HLR (VClass*)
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
val k_classterm = (
  let
    open GlobVar
  in
    (EInject (HLR (VClass_Expression
      (* (ELazy *)
        (EVar vk)
      (* ) *)
    )))
  end
);


    val evty = (EInject (HTyV (
      (
        (EInject (tmp_Variable_t GlobVar.vz))
      ,
        (EInject (HInject
          TClass
        ))
      )
    )));
(* 
    val ef =
        (EInject (HInject (
          (EVar GlobVar.vphi)
        )));
*)  
    val ef = (EVar GlobVar.vphi);

    val internal = (
       (EInject (H_Fm_TyBound (
       (EInject (HTyB (
       AnyBind
       (
         evty
       ,
         ef
       )
       )))     
       )))
      );


fun class_comprehension_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "Class comprehension axiom schema(WIP)"
    );
    (** val vx' = vx; This was a signal that sth's wrong. **)
    val lhs = (
      (EInject (HP (PpIn
      (
        (ELazy (EVar vk))
      ,
        (EInject (HC (CpKappa (EInject (HInject 
          (Fm_LBound_id (LBound_id (AnyBind
          (
            (LVariable_id vx)
          ,
            (EVar vphi)
          )
          )))
        )))))
      )
      )))
    );

    val rhs1 = (
      (EInject (HP (PpSet
      (
        (ELazy (EVar vk))
      )
      )))
    );

    val rhs2 = (
      (ELazy
        (ESubst
          (
            (EVar vphi)
          ,
            (***
            (EInject (HLR (VClass
              (EVar vk)
            )))
            ***)
            (*(EInject (HInject *)
            k_classterm
            (*))*)
            (*(EInject (EVar vk))*)
          ,
            (vx)
          )
        )
      )
    );
    (***?
    val rhs2 = (
      (ELazy
        (EInject
        (HSubst
          (
            (EVar vphi)
          ,
            (***
            (EInject (HLR (VClass
              (EVar vk)
            )))
            ***)
            (*(EInject (HInject *)
            k_classterm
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
      (EInject (HP (PpAnd
      (
        rhs1
      ,
        rhs2
      )
      )))
    );
    val VSmall_Obj' = VSmall_Obj;
    val f_class_comprehension_axm : Prop.Expression = (
      (Fora (TyVariable_id (vphi,TProp_Expression))
      (Fora (TyVariable_id (vx,(*TClass_Variable*) TVariable))
      (Fora (TyVariable_id (vk,TClass_Expression))

      (EInject (HP (PpImpl
        (
        
      (EInject (HP (PpFFI
        (
          ((*EInject*)EVar vphi)
          (*(EInject (HLR (VProp_Expression
            (EVar vphi)
          )))*)
        ,
          (**
          (EInject (HInject (
            (EInject (HLR (VClass
              (EVar vk)
            )))
          )))
          **)
          (**
          (EVar vk)
          **)
          (** ???
            (EInject (HLR (VSmall_Obj'
            (EInject (HSR (SDpExpression
            (* (EInject (HLR (VLarge_Obj *)
            (EInject (HInject
            (EInject (HLR (VClass
              (EVar vk) (* VClass_Expression *)
            )))
            ))
            (* ))) *)
            )))
            )))
          **)
          (*(EVar vk)*)
          (*
          (EInject (HInject
          (EInject (HLR (VSmall_Obj
            (EInject (HSR (SDpExpression
            (** (EInject (HInject **)
            (EInject (HLR (VClass
            (ELazy (EVar vk))
            )))
            (** )) **)
            )))
          )))
          ))
          *)
          k_classterm
        ,
          ((*EInject*)EVar vx)
        )
      )))

        ,
      (EInject (HP (PpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpTau)))
      ,
        empctx
      ,
        (EInject (HInject
        (EInject (HP (PpIff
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

    val _ = Prop.Expression.show f_class_comprehension_axm;
  in
    ()
  end
);

fun isSet_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "A definition of the predicate \"is a set\""
    );
    val f_isSet_def : Prop.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (EInject (HP (PpIff
      (
        (EInject (HP (PpSet
          (EVar vX)
        )))
      ,
        (
          Exis
          (TyVariable_id (vY,TClass))  
          (EInject (HP (PpIn (
            (EVar vX)
          ,
            (EVar vY)
          ))))
        )
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_isSet_def;
  in
    ()
  end
);

fun isProper_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "A definition of the predicate \"is a proper class\""
    );

    val ant = (
      (EInject (HP (PpProper
      (
        (EVar vK)
      )
      )))
    );
    
    val kon = (
      (EInject (HP (PpNeg
      (EInject (HP (PpSet
        (EVar vK)
      )))
      )))
    );

    val f_isProper_def : Prop.Expression = (
      (Fora (TyVariable_id (vK,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );

    val _ = Prop.Expression.show f_isProper_def;
  in
    ()
  end
);


fun empty_set_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the empty set"
    ;
    val f_empty_set_def : Prop.Expression = (
      (EInject (HP (PpEq
      (
      (EInject (HC (CpEmptySet
      )))
      ,
      (EInject (HC (CpKappa (EInject (HInject
      
(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vx)
      ,
        (EInject (HInject (EInject (HP (PpBot)))))
      )
)))

      )))))
      )
      )))
    );

    val _ = Prop.Expression.show f_empty_set_def;
  in
    ()
  end
);

fun universal_class_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the universal class"
    ;
    
    val f_universal_class_def : Prop.Expression = (
      (EInject (HP (PpEq
      (
      (EInject (HC (CpSets
      )))
      ,
      (EInject (HC (CpKappa (EInject (HInject 
(**
(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vx,TClass))
      ,
        (EInject (HP (PpTop)))
      )
)))
**)
(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vx)
      ,
        (EInject (HInject (EInject (HP (PpTop)))))
      )
)))


      )))))
      )
      )))
    );

    val _ = Prop.Expression.show f_universal_class_def;

  in
    ()
  end
);

fun emptyset_is_subclass_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A statement \"The empty class is a subclass of any class\""
    ;
    val emptysubx : Prop.Expression =
      (EInject (HP (PpSub (
        (EInject (HC (CpEmptySet)))
      ,
        (EVar vx)
      ))))
    ;
    val f_emptyset_is_subclass_def : Prop.Expression = (
      Fora (TyVariable_id (vx,TClass))
      emptysubx
    )

    (** Explanations:
    val vx = Name "x": Variable;
    val TClass
            = (EInject (HLI OClass)) : Large_Col_Expre sion;
    val ... = (EInject (HC (CpEmptySet))) : Class_Expre sion;
    val ... = (EVar vx) : Class_Expre sion;
    **)
    ;
    val _ = Prop.Expression.show f_emptyset_is_subclass_def;
  in
    ()
  end
);



fun extensionality_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The axiom of extensionality of the membership relation"
    );
    val f_extensionality_axm : Prop.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      (EInject (HP (PpIff
      (
        (EInject (HP (PpEq
        (
          (EVar vX)
        ,
          (EVar vY)
        )
        )))
      ,
        (
          (Fora (TyVariable_id (vZ,TClass))  
      (EInject (HP (PpIff
      (
          (EInject (HP (PpIn (
            (EVar vZ)
          ,
            (EVar vX)
          ))))
      ,
          (EInject (HP (PpIn (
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
    );
    val _ = Prop.Expression.show f_extensionality_axm;
  in
    ()
  end
);

fun equality_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The axiom of equality"
    );
    val f_equality_axm : Prop.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (Fora (TyVariable_id (vY,TClass))
      (EInject (HP (PpIff
      (
        (EInject (HP (PpEq
        (
          (EVar vX)
        ,
          (EVar vY)
        )
        )))
      ,
        (
          (Fora (TyVariable_id (vW,TClass))  
      (EInject (HP (PpIff
      (
          (EInject (HP (PpIn (
            (EVar vX)
          ,
            (EVar vW)
          ))))
      ,
          (EInject (HP (PpIn (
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
    );
    val _ = Prop.Expression.show f_equality_axm;
  in
    ()
  end
);

fun heredity_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The hereditary axiom"
    );

    val ant =
      (EInject (HP (PpAnd
      (
      (EInject (HP (PpSub
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
      ,
      (EInject (HP (PpSet
        (EVar vB)
      )))
      )
      )))
    ;
    
    val kon =
      (EInject (HP (PpSet
        (EVar vA)
      )))
    ;
    
    val f_hereditary_axm : Prop.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

    val _ = Prop.Expression.show f_hereditary_axm;
  in
    ()
  end
);

fun power_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The power class of a set is also a set axiom"
    );

    val ant =
      (EInject (HP (PpSet
        (EVar vX)
      )))
    ;
    
    val kon = 
      (EInject (HP (PpSet
        (Power (EVar vX))
      )))
    ;
    
    val f_power_axm : Prop.Expression = (
      Fora (TyVariable_id (vX,TClass)) 
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

    val _ = Prop.Expression.show f_power_axm;
  in
    ()
  end
);


fun regularity_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The axiom of regularity"
    );

    val ant = 
      (EInject (HP (PpSub
      (
        (Power (EVar vX))
      ,
        (EVar vX)
      )
      )))
    ;
    
    val kon = 
      (EInject (HP (PpSub
      (
        constV 
      ,
        (EVar vX)
      )
      )))
    ;
    
    val f_regularity_axm : Prop.Expression = (
      Fora (TyVariable_id (vX,TClass)) 
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

    val _ = Prop.Expression.show f_regularity_axm;
  in
    ()
  end
);


fun trans_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of class transitivity predicate"
    );

    val kon : Prop.Expression = (
      Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpImpl
      (
        (EInject (HP (PpIn
          (
            (EVar vB)
          ,
            (EVar vA)
          )
        )))
      ,
        (EInject (HP (PpSub
          (
            (EVar vB)
          ,
            (EVar vA)
          )
        )))
      )
      )))

    );
    
    val f_trans_def : Prop.Expression = (
      Fora (TyVariable_id (vA,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpTrans
          (EVar vA)
        )))
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f_trans_def;
  in
    ()
  end
);

fun hereditary_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is hereditary\" predicate"
    );

    val kon : Prop.Expression = (
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpImpl
      (
        (EInject (HP (PpIn
          (
            (EVar vB)
          ,
            (EVar vA)
          )
        )))
      ,
        (Fora (TyVariable_id (vX,TClass))
        (EInject (HP (PpImpl
        (
          (EInject (HP (PpSub
            (
              (EVar vX)
            ,
              (EVar vB)
            )
          )))
        ,
          (EInject (HP (PpIn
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
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vA,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpHereditary
          (EVar vA)
        )))
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f;
  in
    ()
  end
);

fun powerful_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is powerful\" predicate"
    );

    val kon : Prop.Expression = (
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpImpl
      (
        (EInject (HP (PpIn
          (
            (EVar vB)
          ,
            (EVar vU)
          )
        )))
      ,
        (EInject (HP (PpIn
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
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpPowerful
          (EVar vU)
        )))
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f;
  in
    ()
  end
);

fun pairful_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is powerful\" predicate"
    );
    
    val ainu = (
        (EInject (HP (PpIn
          (
            (EVar vA)
          ,
            (EVar vU)
          )
        )))
    );

    val binu = (
        (EInject (HP (PpIn
          (
            (EVar vB)
          ,
            (EVar vU)
          )
        )))
    );

    
    val together = (
        (EInject (HP (PpAnd
          (
            ainu
          ,
            binu
          )
        )))
    );

    val kon : Prop.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpImpl
      (
        together
      ,
        (EInject (HP (PpIn
        (
          (EInject (HC (CpPair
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
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpPairful
          (EVar vU)
        )))
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f;
  in
    ()
  end
);


fun tight_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is tight\" predicate"
    );

    val kon : Prop.Expression = (
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpImpl
      (
        (EInject (HP (PpSub
          (
            (EVar vB)
          ,
            (EVar vU)
          )
        )))
      ,
        (EInject (HP (PpIff
        (

        (EInject (HP (PpLess
        (
          (EVar vB)
        ,
          (EVar vU)
        )
        )))

        ,

        (EInject (HP (PpIn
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
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpTight
          (EVar vU)
        )))
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f;
  in
    ()
  end
);

fun universe_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is a universe\" predicate"
    );

    val kon : Prop.Expression = (
      (EInject (HP (PpAnd
      (
        (EInject (HP (PpAnd
          (
            (EInject (HP (PpTrans
              (EVar vU)
            )))
          ,
            (EInject (HP (PpHereditary
              (EVar vU)
            )))
          )
        )))
      ,
        (EInject (HP (PpAnd
          (
            (EInject (HP (PpPowerful
              (EVar vU)
            )))
          ,
            (EInject (HP (PpTight
              (EVar vU)
            )))
          )
        )))
      )
      )))

    );

    val konnew : Prop.Expression = (
      (EInject (HP (PpAnd
      (
          kon
        ,
          (EInject (HP (PpPairful
            (EVar vU)
          )))
      )
      )))

    );

    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vU,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpUniverse
          (EVar vU)
        )))
      ,
        konnew
      )
      )))
    );
    val _ = Prop.Expression.show f;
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

fun ord_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of class ordinality predicate"
    );

    val kon : Prop.Expression = (
      (EInject (HP (PpAnd
      (
        (EInject (HP (PpTrans
          (EVar vA)
        )))
      ,
        Fora (TyVariable_id (vB,TClass))
        (EInject (HP (PpImpl
          (
            (EInject (HP (PpIn
              (
                (EVar vB)
              ,
                (EVar vA)
              )
            )))
          ,
            (EInject (HP (PpTrans
              (EVar vB)
            )))
          )
        )))
      )
      )))

    );
    
    val f_ord_def : Prop.Expression = (
      Fora (TyVariable_id (vA,TClass)) 
      (EInject (HP (PpIff
      (
        (EInject (HP (PpOrd
          (EVar vA)
        )))
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f_ord_def;
  in
    ()
  end
);


fun uniq_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the quantifier \"unique\" (WIP)"
    ;
    (*" add side conditions for variables in phi"*)
(**** GOOD, PREVIOUS VARIANT
    val ant = (
      (EInject (HP (PpUniq 

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vz, TClass))
      ,
        (EVar vphi)
      )
)))

      )))
    );
****)
    val ant = (
      (EInject (HP (PpUniq 

internal
(*(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vz, TClass))
      ,
        (EVar vphi)
      )
)))*)

      )))
    );
(** OBSOLETE
    val su1 = (
      (EInject (HP (PpSubst3

(
  (Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vz, TClass))
      ,
        ((*ELazy*) (EVar vphi))
      )
  )))
,
  (** do not confuse with just (EVar vx) **)
  (EInject (HLR (VClass
    (EVar vx)
  )))
)
      )))
    );

    val su2 = (
      (EInject (HP (PpSubst

(
  (Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vz, TClass))
      ,
        ((*ELazy*) (EVar vphi))
      )
  )))
,
(*EVar vy*)
  (EInject (HLR (VClass
    (EVar vy)
  )))
)

      )))
    );


**)
    val su1 = (
      (** (EInject (HP (PpSubst **)
      (ELazy (ESubst
(
  (EVar vphi)
,
  (** do not confuse with just (EVar vx) **)
  (EInject (HLR (VClass
    (EVar vx)
  )))
,
  (*
  (EInject (Name(*=Variable_id*) vz))
  *)
  (*EVar*) vz
)
      ))
      (** ))) **)

    );


    val su2 = (
      (** (EInject (HP (PpSubst **)
      (ELazy (ESubst
(
  (EVar vphi)
,
  (** do not confuse with just (EVar vx) **)
  (EInject (HLR (VClass
    (EVar vy)
  )))
,
  (*(EInject (Name(*=Variable_id*) vz))*)
  ((*EVar*) vz)
)
      ))
      (** ))) **)      
    );


    val kon = (
      (Fora (TyVariable_id (vx,TClass))
      (Fora (TyVariable_id (vy,TClass))
      (EInject (HP (PpImpl
      (
        (EInject (HP (PpAnd
        (
          su1
        ,
          su2
        )
        )))
      ,
        (EInject (HP (PpEq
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

    val f_uniq_def : Prop.Expression = (
      Fora (TyVariable_id (vphi,TProp_Expression))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
    );


    val _ = Prop.Expression.show f_uniq_def;
  in
    ()
  end
);
(**)
fun unary_union_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the union of the elements of a class:"
    ;

    val lhs = (
      (EInject (HC (CpUnion 
        (EVar vK)
      )))
    );

    val xiny = (
      (EInject (HP (PpIn
      (
        (EVar vx)
      ,
        (EVar vy)
      )
      )))
    );

    val yinK = (
      (EInject (HP (PpIn
      (
        (EVar vy)
      ,
        (EVar vK)
      )
      )))
    );

    val fpa = (
      (EInject (HP (PpAnd
      (
        yinK
      ,
        xiny
      )
      )))
    );


    val eyyinKxiny = (
      (EInject (HP (PpExis

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vy, TClass))
      ,
        fpa
      )
)))

      )))
    );

    val rhs = (
       (EInject (HC (CpKappa (EInject (HInject 

(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vx)
      ,
        (EInject (HInject eyyinKxiny))
      )
)))

      )))))
 
    );

    val f : Prop.Expression = (
      (Fora (TyVariable_id (vK,TClass)) 
      (EInject (HP (PpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
    );


    val _ = Prop.Expression.show f;
  in
    ()
  end
);
(**)

fun big_domain_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the [class-valued] domain:"
    ;

    val lhs = (
      (EInject (HC (CpDom 
        (EVar vF)
      )))
    );

    val pa = (
      (EInject (HC (CpPair
      (
        (EVar vx)
      ,
        (EVar vb)
      )
      )))
    );

    val fpa = (
      (EInject (HP (PpIn
      (
        pa
      ,
        (EVar vF)
      )
      )))
    );

    val efpa = (
      (EInject (HP (PpExis

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vb, TClass))
      ,
        fpa
      )
)))

      )))
    );

    val rhs = (
       (EInject (HC (CpKappa (EInject (HInject 

(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vx)
      ,
        (EInject (HInject efpa))
      )
)))

      )))))
 
    );

    val f_big_domain_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass)) 
      (EInject (HP (PpEq
      (
        lhs
      ,
        rhs
      )
      )))
      )
    );


    val _ = Prop.Expression.show f_big_domain_def;
  in
    ()
  end
);

fun exis_uniq_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the quantifier \"exists and unique\"(WIP: add .Expression to phi in 'E!' and 'E', remove .Expression from phi in '!')"
    ;

    val ant = (
      (EInject (HP (PpExisUniq 

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vx, TClass))
      ,
        (EVar vphi)
      )
)))

      )))
    );

    val kon1 = (
      (EInject (HP (PpExis

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vx, TClass))
      ,
        (EVar vphi)
      )
)))

      )))
    );

    val kon2 = (
      (EInject (HP (PpUniq 
internal
(*
(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vx, TClass))
      ,
        (EVar vphi)
      )
)))
*)
      )))
    );


    val kon = (
      (EInject (HP (PpAnd
      (
        kon1
      ,
        kon2
      )
      )))
    );

    val f_exis_uniq_def : Prop.Expression = (
      Fora (TyVariable_id (vphi,TProp_Expression)) 
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
    );


    val _ = Prop.Expression.show f_exis_uniq_def;
  in
    ()
  end
);

fun on_def () = (
  let
    open GlobVar;
    val _ = newsubsection
      "A definition of the class of all ordinal sets"
    ;
    val f_on_def : Prop.Expression = (
      (EInject (HP (PpEq
        (
          (EInject (HC (CpOn  )))
        ,
          (EInject (HC (CpKappa (EInject (HInject 
            (Fm_LBound_id (LBound_id (AnyBind
              (
                (LVariable_id vw)
              ,
                (EInject (HInject
                (EInject (HP (PpOrd
                  (EVar vw)
                )))
                ))
              )
            )))
          )))))
        )
      )))
    );
    val _ = Prop.Expression.show f_on_def;
  in
    ()
  end
);

fun on_ord_thm () = (
  let
    open GlobVar;
    val _ = newsubsection
      "Theorem: The class of all ordinals is an ordinal class"
    ;
    val f_on_ord_thm : Prop.Expression = (
      (EInject (HP (PpOrd
        (
          (EInject (HC (CpOn  )))
        )
      )))
    );
    val _ = Prop.Expression.show f_on_ord_thm;
  in
    ()
  end
);

fun v_universe_thm () = (
  let
    open GlobVar;
    val _ = newsubsection
      "Theorem: The class of all sets is a universe"
    ;
    val f : Prop.Expression = (
      (EInject (HP (PpUniverse
        (
          (EInject (HC (CpSets  )))
        )
      )))
    );
    val _ = Prop.Expression.show f;
  in
    ()
  end
);

fun card_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of class cardinality functional symbol"
    );

    val ant = 
      (EInject (HC (CpCard
        (EVar vK)
      )))
    ;

    val kon = 
      (EInject (HC (CpBinInter
      (
        (EInject (HC (CpOn)))
      ,
        (EInject (HC (CpInter
        (EInject (HC (CpKappa (EInject (HInject 

(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id va)
      ,
        (EInject (HInject
        (EInject (HP (PpAnd
        (
          (EInject (HP (PpIn
          (
            (EVar va)
          ,
            (EInject (HC (CpOn)))
          )
          )))
        ,
          (EInject (HP (PpLessEq
          (
            (EVar vK)
          ,
            (EVar va)
          )
          )))
          (*(EInject (HP (PpTop)))TODO(EVar vK)*)
        )
        )))
        ))
      )
)))

        )))))
        )))
      )


      )))
    ;

    val f_card_def : Prop.Expression = (
      Fora (TyVariable_id (vK,TClass)) 
      (EInject (HP (PpEq
      (
        ant
      ,
        kon
      )
      )))
    );
    val _ = Prop.Expression.show f_card_def;
  in
    ()
  end
);
(*
    val _ = singleton_def ();
    val _ = concentrated_def ();
    val _ = flat_def ();
    val _ = family_def ();
    val _ = class_function_def ();
*)
fun singleton_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"has exactly one element\" predicate"
    );

    val ant = (
          (EInject (HP (PpSingleton
            (EVar vs)
          )))
    );


    val kon = (
      (EInject (HP (PpExisUniq

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vx, TClass))
      ,
        (EInject (HP (PpIn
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

    val f_singleton_def : Prop.Expression = (
      (Fora (TyVariable_id (vs,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_singleton_def;

  in
    ()
  end
);

fun set_valued_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is set-valued\" predicate"
    );

    val ant = (
          (EInject (HP (PpSetValued
            (EVar vF)
          )))
    );


    val con0 = (
          (EInject (HP (PpIn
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
          (EInject (HP (PpSet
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
          (EInject (HP (PpImpl
          (
            con0
          ,
            con1
          )
          )))
          )
    );

    val f_set_valued_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_set_valued_def;

  in
    ()
  end
);



fun concentrated_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"has concentrated set values\" predicate"
    );

    val ant = (
          (EInject (HP (PpConcentrated
            (EVar vF)
          )))
    );


    val con0 = (
          (EInject (HP (PpIn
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
          (EInject (HP (PpSet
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
          (EInject (HP (PpSingleton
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

      (EInject (HP (PpExisUniq

(Fm_TyBound_id (TyBound_id (AnyBind
      (
        (TyVariable_id (vy, TClass))
      ,

            (EInject (HP (PpIn
            (
              (EInject (HC (CpPair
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
          (EInject (HP (PpImpl
          (
            con0
          ,
          (EInject (HP (PpImpl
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

    val f_concentrated_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_concentrated_def;

  in
    ()
  end
);

fun flat_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"has flat proper values\" predicate"
    );
    
    val ant = (
          (EInject (HP (PpFlat
            (EVar vF)
          )))
    );

    val con0 = (
          (EInject (HP (PpIn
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
          (EInject (HP (PpProper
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
          (EInject (HP (PpImpl
          (
            (EInject (HP (PpIn
            (
              (EInject (HC (CpPair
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
            (EInject (HP (PpSingleton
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
          (EInject (HP (PpImpl
          (
            con0
          ,
          (EInject (HP (PpImpl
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

    val f_flat_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_flat_def;

  in
    ()
  end
);


fun family_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is a family\" predicate"
    );
    
    val ant = (
          (EInject (HP (PpFamily
            (EVar vF)
          )))
    );


    val con1 = (
          (EInject (HP (PpConcentrated
            (EVar vF)
          )))
    );


    val con2 = (
          (EInject (HP (PpFlat
            (EVar vF)
          )))
    );

    
    val kon = (
          (EInject (HP (PpAnd
          (
            con1
          ,
            con2
          )
          )))
    );

    val f_family_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_family_def;

  in
    ()
  end
);


fun class_function_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is a class-function\" predicate"
    );

    val ant = (
          (EInject (HP (PpClassFunc
            (EVar vF)
          )))
    );


    val con1 = (
          (EInject (HP (PpFamily
            (EVar vF)
          )))
    );


    val con2 = (
          (EInject (HP (PpSetValued
            (EVar vF)
          )))
    );

    val con3 = (
          (EInject (HP (PpInjective
            (EVar vF)
          )))
    );
    
    val kon = (
          (EInject (HP (PpAnd
          (
            con1
          ,
            con2
          )
          )))
    );

    val newkon = (
          (EInject (HP (PpAnd
          (
            kon
          ,
            con3
          )
          )))
    );

    val newkon = kon;


    val f_class_function_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        newkon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_class_function_def;
  in
    ()
  end
);


fun function_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"is a function\" predicate"
    );

    val ant = (
          (EInject (HP (PpFunc
            (EVar vf)
          )))
    );


    val con1 = (
          (EInject (HP (PpClassFunc
            (EVar vf)
          )))
    );


    val con2 = (
          (EInject (HP (PpSet
            (EVar vf)
          )))
    );

    
    val kon = (
          (EInject (HP (PpAnd
          (
            con1
          ,
            con2
          )
          )))
    );

    val f_function_def : Prop.Expression = (
      (Fora (TyVariable_id (vf,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
    );
    val _ = Prop.Expression.show f_function_def;
  in
    ()
  end
);

fun if_then_else_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of if-then-else functional symbol(WIP:side conditions) for classes" (*functional symbol*)
    );

    val ant = 
            (EInject (HC (CpIf
            (
              (ELazy (EVar vpsi))
            ,
              (EVar vA)
            ,
              (EVar vB)
            )
            )))
    ;

    val fir = (
            (EInject (HP (PpAnd
            (
              (ELazy (EVar vpsi))
            ,
              (EInject (HP (PpIn
              (
                (EVar vx)
              ,
                (EVar vA)
              )
              )))
            )
            )))
    );


    val sec = (
          (EInject (HP (PpAnd
          (
            (EInject (HP (PpNeg
              (ELazy (EVar vpsi))
            )))
          ,
            (EInject (HP (PpIn
            (
              (EVar vx)
            ,
              (EVar vB)
            )
            )))
          )
          )))
    );

    val kon = (
          (EInject (HC (CpKappa (EInject (HInject 

(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vx)
      ,
        (EInject (HInject
        (EInject (HP (PpOr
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

    val f_if_then_else_def : Prop.Expression = (
      (Fora (TyVariable_id (vpsi,TProp_Expression))
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpEq
      (
        ant
      ,
        kon
      )
      )))
      )
      )
      )
    );
    val _ = Prop.Expression.show f_if_then_else_def;
  in
    ()
  end
);



fun value_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of evaluation (of a function/class-function/family)" (*functional symbol*)
    );

    val ant = 
            (EInject (HC (CpValOf
            (
              (EVar vF)
            ,
              (EVar va)
            )
            )))
    ;

    val con = (
      Exis (TyVariable_id (vs,TClass)) 
      (EInject (HP (PpIn
      (
        (EInject (HC (CpPair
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
        (EInject (HC (CpKappa (EInject (HInject 

(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vs)
      ,
        (EInject (HInject
        (EInject (HP (PpIn
        (
          (EInject (HC (CpPair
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

    val kon = 
            (EInject (HC (CpIf
            (
              con
            ,
              valu
            ,
              constV
            )
            )))
    ;

    val f_value_def : Prop.Expression = (
      (Fora (TyVariable_id (vF,TClass))
      (Fora (TyVariable_id (va,TClass))
      (EInject (HP (PpEq
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );
    val _ = Prop.Expression.show f_value_def;
  in
    ()
  end
);

fun image_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of image"
    );
    val ant = 
      (EInject (HC (CpImage
      (
        (EVar vf)
      ,
        (EVar vA)
      )
      )))
    ;
    
    val kon = (
      (EInject (HC (CpKappa (EInject (HInject 
      (
(Fm_LBound_id (LBound_id (AnyBind
      (
        (LVariable_id vb)
      ,
        (EInject (HInject
        (Exis (TyVariable_id (va,TClass))
        (EInject (HP (PpAnd
        (
          (EInject (HP (PpIn
          (
            (EVar va)
          ,
            (EVar vA)
          )
          )))
        ,
          (EInject (HP (PpEq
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
      )
    ;

    val f_image_def : Prop.Expression = (
      (Fora (TyVariable_id (vf,TClass))
      (Fora (TyVariable_id (vA,TClass))
      (EInject (HP (PpEq
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

    val _ = Prop.Expression.show f_image_def;
  in
    ()
  end
);


fun lesseq_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of \"not larger\" relation"
    );
    val ant = 
      (EInject (HP (PpLessEq
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
    ;
    
    val kon = 
      (Exis (TyVariable_id (vf,TClass))
      (EInject (HP (PpAnd
      (
        (EInject (HP (PpClassFunc
          (EVar vf)
        )))
      ,
        (EInject (HP (PpSub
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
    ;

    val f_less_eq_def : Prop.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

    val _ = Prop.Expression.show f_less_eq_def;
  in
    ()
  end
);


fun less_def () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The definition of (strictly) \"smaller\" relation"
    );
    val ant = 
      (EInject (HP (PpLess
      (
        (EVar vA)
      ,
        (EVar vB)
      )
      )))
    ;
    
    val kon = 
      (EInject (HP (PpNeg
      (EInject (HP (PpLessEq
      (
        (EVar vB)
      ,
        (EVar vA)
      )
      )))
      )))
    ;

    val f_less_def : Prop.Expression = (
      (Fora (TyVariable_id (vA,TClass))
      (Fora (TyVariable_id (vB,TClass))
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

    val _ = Prop.Expression.show f_less_def;
  in
    ()
  end
);

fun size_limitation_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "A statement related to axiom of limitation of size."
    );
    val ant = 
      (EInject (HP (PpIn
      (
        (EVar vX)
      ,
        constV
      )
      )))
    ;
    
    val kon = 
      (EInject (HP (PpLess
      (
        (CCard (EVar vX))        
      ,
        (CCard constV)
      )
      )))
    ;

    val f_size_limitation_axm : Prop.Expression = (
      Fora (TyVariable_id (vX,TClass)) 
      (EInject (HP (PpIff
      (
        ant
      ,
        kon
      )
      )))
    );

    val _ = Prop.Expression.show f_size_limitation_axm;
  in
    ()
  end
);


fun tarski_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "Tarski's axiom"
    );
    val ant = 
      (EInject (HP (PpSet
      (
        (EVar vX)
      )
      )))
    ;
    

    val kona = (
      (EInject (HP (PpUniverse
        (EVar vU)        
      )))
    );

    val konb = (
      (EInject (HP (PpIn
      (
        (EVar vX)
      ,
        (EVar vU)
      )
      )))
    );

    val konc = (
      (EInject (HP (PpSet
        (EVar vU)        
      )))
    );


    val konab = (
      (EInject (HP (PpAnd
      (
        kona       
      ,
        konb
      )
      )))
    );

    val kon = (
      (Exis (TyVariable_id (vU,TClass))
      (EInject (HP (PpAnd
      (
        konab   
      ,
        konc
      )
      )))
      )
    );


    val f_tarski : Prop.Expression = (
      (Fora (TyVariable_id (vX,TClass))
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
    );

    val _ = Prop.Expression.show f_tarski;
  in
    ()
  end
);

fun transitive_class_induction_thm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "Theorem: a general form of the induction principle on a transitive class"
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
      (EInject (HP (PpSub
      (
        ant1
      ,
        (EVar vA)
      )
      )))
    );    

    val ant = (
      (EInject (HP (PpAnd
      (
        (EInject (HP (PpTrans
          (EVar vK)
        )))
      ,
        ant0
      )
      )))
    );
    
    val kon = (
      (EInject (HP (PpSub
      (
        (EVar vK)       
      ,
        (EVar vA)
      )
      )))
    );

    val f_transitive_class_induction_thm
        : Prop.Expression = (
      (Fora (TyVariable_id (vK,TClass))
      (Fora (TyVariable_id (vA,TClass))
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

    val _ = Prop.Expression.show f_transitive_class_induction_thm;
  in
    ()
  end
);


fun soundness_def () = (
  
);

fun soundness_of_T_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The axiom of the soundness of the system T"
    );
    

    val ant = 
      (EInject (HP (PpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        (EVar vphi)
      )
      )))
      )))
    ;
    
    val kon = 
      (ELazy 
        (EVar vphi)
      )
    ;
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vphi,TProp_Expression)) 
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

    val _ = Prop.Expression.show f;
  in
    ()
  end
);


fun soundness_of_F_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The axiom of the soundness of the system F"
    );
    

    val ant = 
      (EInject (HP (PpHolds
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
    ;
    
    val kon = 
      (ELazy 
        (EVar vphi)
      )
    ;
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vphi,TProp_Expression)) 
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

    val _ = Prop.Expression.show f;
  in
    ()
  end
);

fun completeness_of_F_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "The axiom of the completeness of the system F"
    );
    
    val kon = 
      (EInject (HP (PpHolds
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
    ;
    
    val ant = 
      (ELazy 
        (EVar vphi)
      )
    ;
    
    val f : Prop.Expression = (
      Fora (TyVariable_id (vphi,TProp_Expression)) 
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
    );

    val _ = Prop.Expression.show f;
  in
    ()
  end
);

fun in_T_then_in_F_axm () = (
  let
    open GlobVar;
    val _ = newsubsection (
      "If a formula is derivable in T, then it is derivable in F"
    );
    

    val ant = 
      (EInject (HP (PpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        (* empctx *)
        ((***ELazy*) (EVar vG))
      ,
        (EVar vphi)
      )
      )))
      )))
    ;

    val kon = 
      (EInject (HP (PpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        (* empctx *)
        ((***ELazy*) (EVar vG))
      ,
        (EVar vphi)
      )
      )))
      )))
    ;
    (**  **)
    val f : Prop.Expression = (
      (Fora (TyVariable_id (vG,TCtx(*_Expression*)))
      (Fora (TyVariable_id (vphi,TProp_Expression))
      (EInject (HP (PpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );

    val _ = Prop.Expression.show f;
  in
    ()
  end
);



fun example_predicate_logic () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((*not *)false));*)
    val _ = (show_types:=(!demo_show_types));
    val _ = newsection
      "Metalogical laws"
    ;

    val laty = lazyboxedA;

    val latyvar =
      (EInject (HLI (OpConstructor (Us_Variable laty))));

    val _ = newsubsection
      "Instantiation (WIP)"
    ;
    
    (**
    val OBSOLETE = 
        (EInject (HP (PpSubst3   
        (
          (Fm_TyBound_id (TyBound_id (AnyBind (
            (TyVariable_id (vx,EVar vA))
            ,
            (EVar vphi)
          ))))
        ,
          (EVar vt)
          (*(EInject (HLR (VClass (EVar vt))))*)
        )
      )))
    **)
    (**
    TType = Large_Col_Expression
    **)

    val finst : Prop.Expression = (
      (
        Fora
        (TyVariable_id (vA,TType))
        (
      (
        Fora
        (TyVariable_id (vG,TCtx_Expression))
        (
      (
        Fora
        (TyVariable_id (vphi,TProp_Expression))
        (
      (
        Fora
        (TyVariable_id (vt,lazyboxedA_Expression))
        (
      (
        Fora
        (TyVariable_id (vx,latyvar))
        (


     Holds
      (EInject (HA (ApStmt (Wau, ELazy (EVar vG) (*ectx*), (Fm_EQuote (



      Impl 
      (
      Fora (TyVariable_id (vx,EVar vA))
      (EVar vphi)      (*EInject (HP PpBot)*)
      )
      (** (EInject (HP (PpSubst **)
      (EVar vchi)
(***************************
      (ELazy ((*ESubst*) 
        (EInject o HSubst)
      
        (
          (EVar vphi)
        ,
          (*(EVar vt)*)
          (*(EInject (HLR (VClass (EVar vt))))*)
          (EInject (HInject
          (EInject (HLR (VClass_Expression (EVar vt))))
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

    );
    (*
    val _ = print_endl "(todo: add explicit substitutions)"
    *)
    val _ = Prop.Expression.show finst;

    
    val _ = newsubsection (
      "Generalisation (WIP)"
    );

    fun VCtx ce = VSmall_Obj (EInject (HSR (SDpCtx ce)));
    
    val f000 = (
            (EInject (HP (PpNeg
            (EInject (HP (PpIn
            (
              (EInject (HC (CpEnc
                (EVar vx)(**TODO FIX, IT MUST BE EMBEDDED!**)
              )))
            (*(TyVariable_id (vx,EVar vA))*)
            ,
            (EInject (HC (CpFV
            (EInject (HInject
            (EInject (HLR (VCtx (ELazy (EVar vG))))) (*TODO*)
            ))
            )))
            )
            )))
            )))
    );
    (*of 'Value*)

    val f001 = Holds
      (EInject (HA (ApStmt (Wau, ELazy (EVar vG) (*ectx*), ((*Fm_EQuote*)
        (EVar vphi)
      )))))
    ;

    val f002 = Holds
      (EInject (HA (ApStmt (Wau, ELazy (EVar vG) (*ectx*), (Fm_EQuote 
      
      (
        Fora
        (TyVariable_id (vx,EVar vA))
        (ELazy (EVar vphi))   (*EInject (HP PpBot)*)
      )

      )))))
    ;
    
    val f_generalisation : Prop.Expression = (
      (
        Fora
        (TyVariable_id (vA,TType))
        (
      (
        Fora
        (TyVariable_id (vG,TCtx_Expression))
        (
      (
        Fora
        (TyVariable_id (vphi,TProp_Expression))
        (
      (
        Fora
        (TyVariable_id (vx,latyvar))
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
    val _ = print_endl "\\forall (\\phi:\\Fm), (x is not free in G) ->";
    *)

    val _ = Prop.Expression.show f_generalisation;

    val _ = ();

    (*DEL
    val _ = print_endl ("1) Instantiation");
    val _ = print_endl ("2) Generalisation");
    *)

    val _ = print_endl "(A theory W is assumed here to contain only formulas without free variables, so the variable x has no free occurences in any formula of a set of formulas [|Dec(Theory.Expression)(W)|].)";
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
\(DecProp : Class.Expression -> Prop.Expression),\n\
\(EncProp : Prop.Expression -> Class.Expression).\n\
\ ");
**)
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
    
    val _ = newsection
      "Set/class-theoretic foundations of mathematics"
    ;
    (***)
    val _ = class_comprehension_axm ();
    val _ = isSet_def ();
    val _ = isProper_def ();
    (*
    val _ = unordered_pair_def ();
    val _ = ordered_pair_def ();
    *)
    val _ = empty_set_def ();
    val _ = universal_class_def ();
    val _ = emptyset_is_subclass_def ();
    val _ = extensionality_axm ();
    val _ = equality_axm ();
    val _ = heredity_axm ();

    val _ = power_axm ();
    val _ = regularity_axm ();
    val _ = trans_def ();
    val _ = ord_def ();
    val _ = on_def ();
    val _ = on_ord_thm ();
    val _ = big_domain_def ();
    val _ = if_then_else_def ();
    val _ = value_def ();
    val _ = image_def ();
    val _ = uniq_def ();
    val _ = exis_uniq_def ();
    val _ = singleton_def ();
    val _ = set_valued_def ();
    val _ = concentrated_def ();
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

