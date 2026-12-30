(* The axioms, definitions and first theorems of the theory of classes, as the entries of the index show them (entries.ML).
   No library that proves a theorem uses this file. *)
use "mktd1/library/predicate_formulas.ML";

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
