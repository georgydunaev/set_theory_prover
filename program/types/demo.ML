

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


fun tovallist allU = (
  List.map (fn f => f ()) (allU ())
);

fun ushowall allU = (List.map Entry.show (tovallist allU));


fun example_AllPropositionalLogic () = (
  let
    val show_types_saved = !show_types;
    val _ = (show_types:=(!demo_show_types));
    
    val _ = newsection (
      "Propositional logic"
    );

    val _ = ushowall allPropEntriesU;

    val _ = MP_rul_show ();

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

(*
    val _ = D1_axm_show ();
    val _ = FI_rul_show ();
    val _ = EI_rul_show ();
    val _ = FA_rul_show ();
    val _ = EA_rul_show ();

    val _ = Generalisation_rul_show ();
*)
    val _ = ushowall allPredEntriesU;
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

    val _ = ushowall allClassEntriesU;
    (*
    val _ = print_endl (
      "=================================================="
    );
    val _ = print_endl ("");
    *)
    (***)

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

    val _ = ushowall allMetaEntriesU;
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


