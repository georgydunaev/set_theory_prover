signature VoidSig =
sig
  type t
  val elim : t -> 'a
end;

structure Void :> VoidSig =
struct
  datatype t = Absurd of t;
  fun elim (Absurd x) = elim x;
end;

type Void = Void.t;
