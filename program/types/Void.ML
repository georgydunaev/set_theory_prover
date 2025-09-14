(*-----------------------------*)
(*
signature VoidSig =
sig
  eqtype t
end;

structure Void :> VoidSig =
struct
  type t = unit;
end;

type Void = Void.t;
*)
(*-----------------------------*)

