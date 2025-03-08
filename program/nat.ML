datatype nat =
  ze
| su of nat
;

fun nat_toInt_acc (acc:int) (n : nat): int = 
case n of
  ze => acc
| su x => nat_toInt_acc (acc+1) x 
;

val nat_toInt = nat_toInt_acc 0;

fun nat_toString q = Int.toString (nat_toInt q);
