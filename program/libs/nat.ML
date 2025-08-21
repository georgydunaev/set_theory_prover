signature NatSig =
sig
  eqtype t
  (*...*)
end

structure Nat (*: NatSig*) =
struct

datatype nat =
  zero
| succ of nat
;
  type t = nat
(*  
  val zero = ze;
  val succ = su;
*)
  fun toInt_acc (acc:int) (n : nat) : int =
  case n of
    zero   => acc
  | succ x => toInt_acc (acc+1) x;

  val toInt = toInt_acc 0;

  fun toString q = Int.toString (toInt q)

end;

type nat = Nat.t;
