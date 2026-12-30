(* Example derivations that print their steps (demo_examples.ML shows them), as the entries of the index show them (entries.ML).
   No library that proves a theorem uses this file. *)
use "mktd1/library/judgement_formulas.ML";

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
