(* tools/sml_vector.ML: the vectors of the Basis as trees in which each left part has half of the elements. tools/sml_to_obt.py puts this text
   before a program that uses Vector or Array. No program loads this file. *)
structure Vector =
struct
  datatype 'a vector = Nothing | One of 'a | Both of int * 'a vector * 'a vector   (* the number of elements on the left *)
  fun half n = if n < 2 then 0 else half (n - 2) + 1
  fun built (n, l) =
    if n = 0 then (Nothing, l)
    else if n = 1 then (case l of x :: rest => (One x, rest) | [] => (Nothing, []))
    else (case built (half n, l) of (a, rest) => (case built (n - half n, rest) of (b, rest) => (Both (half n, a, b), rest)))
  fun fromList l = case built (List.length l, l) of (v, _) => v
  fun filled (n, x) = if n = 0 then Nothing else if n = 1 then One x else Both (half n, filled (half n, x), filled (n - half n, x))
  (* v with x at the place i *)
  fun changed (i, x, v) =
    case v of
      Nothing => raise Subscript
    | One _ => if i = 0 then One x else raise Subscript
    | Both (n, a, b) => if i < n then Both (n, changed (i, x, a), b) else Both (n, a, changed (i - n, x, b))
  fun length v = case v of Nothing => 0 | One _ => 1 | Both (n, _, b) => n + length b
  fun sub (v, i) =
    case v of
      Nothing => raise Subscript
    | One x => if i = 0 then x else raise Subscript
    | Both (n, a, b) => if i < n then sub (a, i) else sub (b, i - n)
end
type 'a vector = 'a Vector.vector;
