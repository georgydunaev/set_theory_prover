(**
  program/newchecker/11_meta_and_main.ML
  Component lines 13967..14033 of newchecker architecture.
**)



(*bad naming*)
fun CMetaTruth_Expression
    (t:Class.Expression)
    : Truth.Expression =
    ELOS (EInject (HLO (VDec (t,TTruth)))); (* == (DecTruth_Expression t) *)

fun CMetaClass
    (t:Class.Expression)
    : Class.Expression =
    ELOS (EInject (HLO (VDec (t,TClass)))); (* == (DecClass t)    *)

fun CMetaTruth_Expression_Expression
    (t:Class.Expression)
    : Truth.Expression.Expression =
    ELOS (EInject (HLO (VDec (t,TTruth_Expression)))); (* == (DecTruth_Expression t) *)

val CDecTruth_Expression_Expression = CMetaTruth_Expression_Expression;
val CDecTruth_Expression     = CMetaTruth_Expression;
val CDecClass        = CMetaClass;







val constV = (EInject (HC (CpSets)));
    

val _ = PolyML.use "types/demo.ML";


structure NewChecker = struct
  fun main() = (

    (**
    use_color ();

    print_axioms ();
    **)
    main_DEMO ();
    ()
  );
end;
(*
PolyML.Compiler.output := oldOut;
PolyML.Compiler.error_output := oldErr;
**)
(**
 print_endl "";
print_endl ("");
val _ = main ();
val _ = print_endl "";
(*val _ : unit = ERROR "(end of demonstration)";*)
**)
(**
https://askubuntu.com/questions/647805/how-to-print-the-output-of-tree-to-pdf-without-losing-the-color
val _ = print_endl "IT WAS A SUCCESSFUL RUN: NOW QUITTING THE PROGRAM VIA THE EXCEPTION.";
val _ = print_endl "";
**)
(**)
(**)
(**END****)


