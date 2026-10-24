(** Outdated*)
signature NatSig =
sig
  eqtype t
  (*...*)
end

structure nat (*: NatSig*) =
struct

datatype nat_t =
  zero
| succ of nat_t
;
  type t = nat_t
(*
  val zero = ze;
  val succ = su;
*)
  fun toInt_acc (acc:int) (n : nat_t) : int =
  case n of
    zero   => acc
  | succ x => toInt_acc (acc+1) x;

  val toInt = toInt_acc 0;

  fun toString q = Int.toString (toInt q)

end;

type nat = nat.t;
structure Nat = nat;


