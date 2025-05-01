(** Empty datatype **)
signature VOID =
sig
  type t
end;

structure Void :> VOID =
struct
  type t = unit; (* it doesn't matter which type is here because it will be unavailible *)
end;
