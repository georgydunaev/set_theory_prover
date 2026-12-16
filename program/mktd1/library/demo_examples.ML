(**
  program/mktd1/library/demo_examples.ML
  The demonstration functions of the index (split from mktd1/library/demo.ML on 2026-12-05 so that a
  selected check, shared/libs/check_selection.ML, can stop before the index). Needs
  mktd1/library/entries.ML. Loaded by mktd1/library/demo.ML.
**)
fun example_WIP_003 () = (
  let
    open GlobVar;
    (* idea: use VClass(*VClass*) instead of VClass at least here*)
  in
    ()
  end
);

fun example_WIP_004 () = (
  let
    open GlobVar;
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

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);

fun example_AllPredicateLogic () = (
  let
    val show_types_saved = !show_types;
    val _ = (show_types:=(!demo_show_types));
    
    val _ = newsection (
      "Predicate logic"
    );

    val _ = ushowall allPredEntriesU;
    val _ = (show_types:=show_types_saved);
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
    val _ = (show_types:=(!demo_show_types));


    val _ = newsection (
      "Set/class-theoretic foundations of mathematics"
    );

    val _ = ushowall allClassEntriesU;

    val _ = (show_types:=show_types_saved);
  in
    ()
  end
);


fun example_AllFeatures () = (
  let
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


fun example_AllMetalogical () = (
  let
    (**********************)
    val _ = newsection (
      "Metalogical laws"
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
    val _ = loeb_thm_entry_cmd ();

    (**********************)

    val _ = example_SecondIncompleteness ();
    val _ = second_incompleteness_thm_entry_cmd ();

  in
    ()
  end
);



fun example_WIP_001 () = (
  let
  in
    ()
  end
);
 
fun example_WIP_002 () = (
  let 
  in
    ()
  end
);


fun main_DEMO() = (
    let
        val _ = CommandLine.arguments();
        val timeanddate = Date.toString(Date.fromTimeLocal(Time.now()));
        val sCopyright = g_copyright_sign;
        val stripaname = "Obelisk";
    in
  use_color(); (**)
  print_endl ("====================================================================");
  print_endl ("Demonstration of the " ^ (strquote stripaname) ^ " proof assistant.");
  print_endl ("Variant: higher-order logic");
  print_endl (" Author: Georgy Dunaev");
  print_endl ("  Email: contact@obelisk.mozmail.com");
  print_endl ("   Date: " ^ timeanddate ^ "");
  print_endl ("License: All rights reserved." ^ sCopyright ^ ""); (* "(c)" "&copy;" *)
  print_endl ("====================================================================");
  (* explicit forward proof *)
  let
    open GlobVar;
    val inFile = "mktd1/kernel/01_core_ast.ML"; (* [WHY] experiments/demo_newchecker.ML archived (#8187) *)
    val _ = copyContentBetweenMarkers inFile;

    val show_types_saved = !show_types;
    val _ = (show_types:=(!demo_show_types));
     
    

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



structure NewChecker = struct
  fun main() = (

    main_DEMO ();
    ()
  );
end;
(**)
(**)


