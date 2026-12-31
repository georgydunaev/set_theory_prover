(* Formulas "x in ON" and "x in ON, and x is a nonempty limit", for definitions that speak about all ordinals.
   [WHY] The predicate "ordinal" also holds for the class ON itself. A law stated for every ordinal then speaks about
   ON too, where the value of an operation is no ordinal, and no operation satisfies it (issue #615). *)
use "mktd1/library/limit_ordinals.ML";

fun ordinal_in_on (x : Class.Expression) : Truth.Expression = EInject (HP (TpIn (x, EInject CHOn)));

fun limit_in_on (x : Class.Expression) : Truth.Expression =
  And (ordinal_in_on x) (EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [EInject (HLO (VClass x))]))));
