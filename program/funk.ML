(*
functor FUNK2(I : TRANSPARENT_PRF) : TRANSPARENT_PRF where type t = I.t =
struct
  structure S: DERIVATION where type t = I.t = FUNK1(I);
  open S;
end;
*)
structure this_code_must_fail_correctly : TRANSPARENT_PRF =
struct
  open PrfOpaqueType;
end;

