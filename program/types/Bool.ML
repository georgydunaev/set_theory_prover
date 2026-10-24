datatype BoolVal =
  BFalse
| BTrue
;

structure BoolModule =
struct
  type t = bool;
  fun not b = if b then false else true;
  fun andb (a, b) = a andalso b;
  fun orb (a, b) = a orelse b;
end;

type Bool_t = bool;
