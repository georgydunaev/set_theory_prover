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


val constV = (EInject (CHSets));
    

val _ = PolyML.use "types/demo.ML";


structure NewChecker = struct
  fun main() = (

    main_DEMO ();
    ()
  );
end;
(**)
(**)


