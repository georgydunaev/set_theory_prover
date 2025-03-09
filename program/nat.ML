datatype nat =
  ze
| su of nat
;

signature NAT =
sig
  eqtype t
  (*...*)
end

structure Nat =
struct
  type t = nat

  fun toInt_acc (acc:int) (n : nat) : int =
  case n of
    ze => acc
  | su x => toInt_acc (acc+1) x;

  val toInt = toInt_acc 0;

  fun toString q = Int.toString (toInt q)
end;
