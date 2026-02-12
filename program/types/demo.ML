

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


fun example_AllPropositionalLogic () = (
  let
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((not) false));*)
    val _ = (show_types:=(!demo_show_types));
    
    val _ = newsection (
      "Propositional logic"
    );
(*
    val _ = A01_axm_show ();
    val _ = A02_axm_show ();
    val _ = A03_axm_show ();
    val _ = A04_axm_show ();
    val _ = A05_axm_show ();
    val _ = A06_axm_show ();
    val _ = A07_axm_show ();
    val _ = A08_axm_show ();
    val _ = A09_axm_show ();
    val _ = A10_axm_show ();
    val _ = A11_axm_show ();
    val _ = A12_axm_show ();
*)    
    val allPropEntries = (
      List.map (fn f => f ()) (allPropEntriesU ())
    );
    
    val _ = List.map Entry.show allPropEntries;
    


    val _ = MP_rul ();

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);

fun example_AllPredicateLogic () = (
  let
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((not) false));*)
    val _ = (show_types:=(!demo_show_types));
    
    val _ = newsection (
      "Predicate logic"
    );

    val _ =             D1_axm_show ();
    val _ = FI_rul ();
    val _ = EI_rul ();
    val _ =       Bernays1_rul ();
    val _ =       Bernays2_rul ();

    val _ = Generalisation_rul ();
  in
    ()
  end
);


(*** LOGGING 1) Propositional logic***)

(*** LOGGING 2) Predicate logic ***)

(*** LOGGING 3) Set/class-theoretic foundations of mathematics ***)

(*** LOGGING 4) Metalogical laws(WIP) ***)

(*** LOGGING 5) Tactics and inference rules ***)

(*** LOGGING 6) Incompleteness-related statements ***)



(*****************************************************)


fun example_AllClassTheory () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    (*val _ = (show_types:=((not) false));*)
    val _ = (show_types:=(!demo_show_types));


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
    val _ = class_comprehension_rul ();
    val _ = isSet_def_show ();
    val _ = isProper_def_show ();
    (*
    val _ = unordered_pair_def_show ();
    val _ = ordered_pair_def_show ();
    *)
    val _ = empty_set_def_show ();
    val _ = universal_class_def_show ();
    val _ = subclass_def_show ();
    val _ = emptyset_is_subclass_thm_show ();

    val _ =  left_in_sound_axm_show ();
    val _ = right_in_sound_axm_show ();

    val _ = extensionality_axm_show ();
    val _ = intensionality_axm_show ();
 
    val _ =   heredity_axm_show ();

    val _ =   exponent_axm_show ();
    val _ = regularity_axm_show ();

    val _ =      trans_def_show ();
    val _ =        ord_def_show ();
    val _ =         on_def_show ();
    val _ =     on_ord_thm_show ();

    val _ =            unary_union_def_show ();
    val _ =     unary_intersection_def_show ();

    val _ =             big_domain_def_show ();
    val _ =     class_if_then_else_def_show ();
    val _ =    simple_if_then_else_def_show ();
    val _ = dependent_if_then_else_def_show ();

    val _ = value_def_show ();
    val _ = image_def_show ();

    val _ =     is_singleton_def_show ();
    val _ =    is_set_valued_def_show ();
    val _ = has_concentrated_def_show ();
    val _ =             flat_def_show ();
    val _ =           family_def_show ();
    val _ =   class_function_def_show ();
    val _ =         function_def_show ();

    val _ =           lesseq_def_show ();
    val _ =             card_def_show ();
    val _ =             less_def_show ();
    val _ =  size_limitation_axm_show ();

    val _ =       hereditary_def_show ();
    val _ =         powerful_def_show ();
    val _ =          pairful_def_show ();
    val _ =            tight_def_show ();
(*!!!!*)
    (**
    val _ = print_endl ("Def.:   {a}  = { x | (x=a)}");
    **)
    val _ = singleton_def_show ();
    (**
    val _ = print_endl ("Def.:  {a,b} = { x | (x=a) "^sOr^" (x=b)}");
    **)
    val _ =     upair_def_show ();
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
    val _ = kuratowsky_opair_def_show ();

    val _ = print_endl ("Special Def.:  (x "^sBinUnion^" y) = "^sUnion^"{x,y}                                       ( bad def)");
    val _ = print_endl ("General Def.:  (A "^sBinUnion^" B) = { z | (z "^sIn^" A) "^sOr^" (z "^sIn^" B)}                     (good def)");
    val _ = print_endl ("");
    val _ = binary_union_def_show ();
    val _ = binary_inter_def_show ();        


    (**
    val _ = print_endl ("Def.:  Ind(X) <-> (("^sEmptySet^sIn^"X) "^sAnd^" ("^sFora^" a, (a "^sIn^" X) -> ((a "^sBinUnion^" {a}) "^sIn^" X))");
    **)
    val _ = ind_def_show ();
    
    val _ = print_endl ("Special Def.:  "^sOmega^" = "^sInter^"{ q | Ind(q) }                                    ( bad def)");
    
    
    val _ = print_endl ("General Def.:  "^sFora^" x, (x "^sIn^" "^sOmega^") "^sIff^" ("^sFora^" Q, Ind(Q) "^sImpl^" (x "^sIn^" Q))                 (good def)");
    val _ = print_endl ("");
    val _ = omega_def_show ();

(**
    val _ = print_endl ("Thm.:  ("^sOmega^" set)");
**)
    val _ = omega_set_axm_show ();
    (**
    val _ = print_endl ("Thm.:  Ind(V)");
    **)
    val _ = v_ind_thm_show ();
    (**
    val _ = print_endl ("Thm.:  Ind("^sOmega^")");
    **)
    val _ = omega_ind_thm_show ();
(** 
    val _ = print_endl ("Thm.:  Ind(On)");
    val _ = print_endl ("Thm.:  Tr("^sOmega^")");
    val _ = print_endl ("Thm.:  Ord("^sOmega^")");
    val _ = print_endl ("Thm.:  ("^sOmega^sIn^"On)");
**)
    val _ =      on_ind_thm_show ();
    val _ =    tr_omega_thm_show ();
    val _ =   ord_omega_thm_show ();
    val _ = omega_in_on_thm_show ();

    (**
    val _ = print_endl ("Def.:  Card(K) <-> ("^sExis^" C, |C| = K)");
    **)
    val _ = isCard_def_show ();

    (**
    val _ = print_endl ("Thm.:  Card("^sOmega^")");
    **)
    val _ = omega_card_thm_show ();
    (**
    val _ = print_endl ("Thm.:  Card(On)");
    **)
    val _ = on_card_thm_show ();
    (**
    val _ = print_endl ("Thm.:  "^sNeg^"Card(V)");
    **)
    val _ = v_not_card_thm_show ();
    
    val _ =                   universe_def_show ();
    val _ =                 v_universe_thm_show ();
    val _ =                     tarski_axm_show ();
    val _ = transitive_class_induction_thm_show ();
    val _ =             soundness_of_T_axm_show ();
    val _ =             soundness_of_F_axm_show ();
    val _ =          completeness_of_F_axm_show ();
    val _ =             in_T_then_in_F_axm_show ();
    (***)

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);





    open GlobVar;


    val th1 = Weak (Ctx_EQuote (XCtx [((*Fm_EQuote*) (In ctB ctx))])) (SetDef lvB (LVariable_id vx));
    val th2 = inst (EInject (HLO (VClass ctB))) th1;

  (*val pre_th5 = (Ident Fau ((*Fm_EQuote*) (In ctB ctx)));*)

    val inference = (def_to_intro th2);
    val th5 = ExisR (Fm_EQuote (In ctB ctx)) (EInject (HLO (VClass ctx))) vx (Ident Fau ((*Fm_EQuote*) (In ctB ctx)));
    val arg = th5;


fun example_Feature_elementary () = (
  let
    open GlobVar;
    val show_types_saved = !show_types;
    val _ = (show_types:=false);

    val _ = newsubsection (
      "Elementary theorems"
    );

    val _ = print "th5 : ";
    val _ = Thm_show th5;


    val _ = print "th1 : ";
    val _ = Thm_show th1;
    val _ = print "th2 : ";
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


    val _ = print_endl "(((((((((";
    val _ = print "th5 : ";
    val _ = Thm_show arg;
    val _ = print_endl "------------------------------------------  (def_to_intro th2)";
    val res = (inference arg);
    val _ = print "res : ";
    val _ = Thm_show res;
    val _ = print_endl ")))))))))";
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
    val _ = print "res2 : ";
    val _ = Thm_show res2;

    val res2 = Omnis res2;
    val res2 = Credo res2;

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

    val res2 = Omnis res2;
    val res2 = Credo res2;
    val _ = (show_types:=show_types_saved);
    (**val _ = print_endl ("");**)
  in
    ()
  end
);


fun example_AllFeatures () = (
  let
(*
    val _ = newsection (
      "Features"
    );
*)
    val _ = newsection (
      "Tactics and inference rules"
    );
    
    val _ = example_Feature_elementary ();
    val _ = example_Feature_inference ();
    val _ = example_Feature_deduction ();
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
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Qau)^" be Robinson's arithmetic.");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Tau)^" be a recursively axiomatizable theory of classes. (The base theory of the proof assistant.)");
    val _ = print_endl ("Let "^(Theory.Expression.dStr dStr_init Fau)^" be an extension(note: it is not recursively axiomatizable) of "^(Theory_Expression_dStr dStr_init Tau)^" (in the extension"^(*\n*)""^"\
\ of the language that has all Henkin constants), which is complete"^(*\n*)""^"\
\ and admits the reflection axiom.");
    val _ = print_endl ("The introducing of the types allows to hide both "^sGoedel^"'s encoding and decoding,"^(*\n*)""^" and to keep all variables on the same metalevel.");
  (*"The types are even more simple than \"simple\" types of STLC: they don't even have functions. "*)
    val _ = print_endl ("");
  in
    ()
  end
);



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
    val CEncQau = CEnc (VTheory_Expression Qau);
    *)
  (*(CMetaTruth_Expression (CMetaClass ))*)
(**
    val vphicode =
    namelvl (sphi^sCode, Nat.zero, SOME Nat.zero);
**)
    val vphicode : Variable.t =
      vari (sphi^sCode);

(*    val vphicode = Variable_meta vphi;*)
    val tphi = CEVar (LVariable_id vphicode);
    val fphi = (FVar vphi);
    val fphicode = (CDecTruth_Expression (CEVar (LVariable_id vphicode))); (*DEPRECATED*)
    val efphicode = (CDecTruth_Expression_Expression (CEVar (LVariable_id vphicode)));
    val newefphi = (EVar vphi): Truth.Expression expression;
    val newfphi : Truth.Expression = FAntiquote (newefphi);


    fun Loeb (efphi:Truth.Expression expression) : Truth.Expression = (  (*(fphi:Truth.Expression)*)
      let
      (*val stm1 = Stmt_Expression Tau ectx (CMetaTruth_Expression (CMetaClass tphi));*)
        val stm1 = Stmt_Expression Tau ectx efphi(*(Fm_EQuote fphi)*);
        val _ = Stmt.Expression.dStr dStr_init stm1;
    (*  val _ = print_endl ("03");*)
        val f001 = Holds stm1;

        val fphi : Truth.Expression = FAntiquote (efphi);
        val f002 = Impl f001 fphi;
        val f003 = Holds (Stmt_Expression Tau ectx (Fm_EQuote f002));
        (**
        Idea:
        type depends on metalevel
        every type of every variable(?) becomes a class,
        **)
        val f004 = Holds (Stmt_Expression Tau ectx efphi(*(Fm_EQuote fphi)*)); (*(CMetaTruth_Expression tphi)*)
      (*
  (**EERRRORORRR**)  val f004 = Holds (Stmt_Expression Tau ectx (*fphi*)(Val2VTruth_Expression [] (VDec tphi)));(*(CMetaTruth_Expression tphi)*)
      *)
        val f005 = Impl f003 f004;

        val f006 = Holds (Stmt_Expression Qau ectx (Fm_EQuote f005));
      in
        f006
      end
    );  

    val _ = newsubsection_adv YThm (
      sLoeb ^ "'s theorem"
    );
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
    val f001 = Holds
      (EInject (HA (ApStmt (Tau, ectx, (Fm_EQuote Bot)))))
    ;
    val f002 = Neg f001;
    val f003 = Holds (Stmt_Expression Tau ectx (Fm_EQuote f002));
    val f004 = Holds (Stmt_Expression Tau ectx (Fm_EQuote Bot) );
    val f005 = Impl (Neg f004) (Neg f003);
    val f006 = Holds (Stmt_Expression Qau ectx (Fm_EQuote f005));

    val _ = newsubsection_adv YThm (
      sGoedel^"'s second incompleteness theorem"
    );
    val _ = Truth.Expression.show f006;
  in
    ()
  end
);

fun example_AllMetalogical () = (
  let
    (**********************)
    val _ = newsection (
      "Metalogical laws(WIP)"
    );

    val _ =   instantiation_def_show ();
    val _ =  generalisation_def_show ();
    val _ = conecessitation_def_show ();


    val _ =      uniq_def_show ();
    val _ = exis_uniq_def_show ();
    
    val _ = class_comprehension_axm_show ();
  in
    ()
  end
);



fun example_AllIncompletenessRelated () = (
  let
    val _ = newsection (
      "Incompleteness-related statements"
    );

    (**********************)

    val _ = example_theories ();

    (**********************)

    val _ = example_Loeb ();

    (**********************)

    val _ = example_SecondIncompleteness ();

  in
    ()
  end
);



(*** UNFINISHED ***)
fun example_WIP_001 () = (
  let
  (****
    val f  = (QuoteTruth_Expression (In (AntiquoteClass ctta) ctb));
    val Truth_Expression_Expression_dStr = Expression_dStr (OpTruth:Huge.Col.Expression(*Type*)) (Truth_Expression_dStr:dStr.state -> Truth.Expression -> string) dStr_init;
  fun InBold i j = (QuoteTruth_Expression (In (AntiquoteClass i) (AntiquoteClass j)))

    val f2 = (InBold ctta (QuoteClass ctb));
    val _ = print_endl ("");
    val _ = print_endl (
    (sectioncolor^
    "Example of computation of antiquotations"
    ^Color_Off^":"^(*\n*)""^"")^
    (Truth.Expression.Expression.dStr dStr_init f2)^
    "  "^ sRSquiggle ^"  "^
    (Truth.Expression.Expression.dStr dStr_init (f))
    );
    ****)
    (* TODO!!!: val _ = print_endl ((!Truth_Expression_pp (QuoteTruth_Expression f))^"  "^ sIff ^"  "^(!Truth_Expression_pp (f2))); *)
    (*
    val q = Fora vf (Holds (Impl (Is tf PTruth_Expression )(CMetaTruth_Expression tA));
    val q = Fora vf (Impl (Is tf PTruth_Expression ) (CMetaTruth_Expression A));
    val _ = Truth.Expression.show q;
    *)
    (*val _ = show_proof res2;*)
  in
    (* forward proof
         ⊢ (B set)

      B∈A ⊢ (B set)
         ⊢ (B∈A→ (B set))
    *)
    ()
  end
);
 
fun example_WIP_002 () = (
  let 
    (* REPL, but I think it would be better and handy just to use this file as a library for PolyML.
  In absence of "theorems as types" approach, this opens ability to write a code that proves false statements. Therefore writing the run-time part is inevitable for safety.

  Technically, for debug purposes, I can just write code outside the main, instead of compiling and running.(Not with REPL.)

  let
    val a = TextIO.inputLine TextIO.stdIn;
    val s = case a of SOME s => s | NONE => "!"
  in
    print s
  end;
  *)
  (*
    val _ = show tvar x;
    val _ = show class (CEVar x);
    val _ = show fm (In (CEVar a) (CEVar b));
  *)
  in
    ()
  end
);



fun main_DEMO() = (
  use_color(); (**)
  print_endl ("");
  print_endl ("===================================");
  print_endl ("===============DEMO================");
  print_endl ("===================================");
  (*
  show class (Class va (In ta tb));
  show fm (Neg (Exis vb (In tb (Class va (In ta tb)))));
  shen_test ();
  *)
  (* explicit forward proof *)
  let
    open GlobVar;
    val inFile = "demo_newchecker.ML";
    val _ = copyContentBetweenMarkers inFile;

    val show_types_saved = !show_types;
    val _ = (show_types:=(!demo_show_types));
     
    (********** EXAMPLES ************)

    val _ = example_AllPropositionalLogic ();

    val _ = example_AllPredicateLogic ();
    
    val _ = example_AllClassTheory ();

    val _ = example_AllMetalogical ();
    
    val _ = example_AllFeatures ();

    val _ = example_AllIncompletenessRelated ();
  
    (**********************)
  
    val _ = example_WIP_001 ();

    (**********************)
    
    val _ = example_WIP_002 ();

    (**********************)
    
    val _ = example_WIP_003 ();

    (**********************)
    
    val _ = example_WIP_004 ();

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);

(** Theorems:
(P proper class) /\ (M set) --> ((P minus M) proper class)

Global choice axiom for classes: (works even for proper classes)

c - constructor

For all class A:
|-  (A non-empty) --> (c(A) in A)

Or maybe c is class?.. (No! then it is not a class!!! rather conglomerate.)

ax1: (A non-empty) --> (c(A) in A)
nice property: (c(A) in A) --> (c(A) defined)
thm: (A non-empty) --> (c(A) defined)

**)


