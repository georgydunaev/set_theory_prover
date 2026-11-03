(* PolyML.print_depth 1000; *)
fun print_endl s = print (s^"\n")
exception excErr of string

signature SET =
sig
  eqtype 'a t
  val empty: ('a t)
  val contains: (''a t) * ''a -> bool
  val insert: (''a t) * ''a -> (''a t)
  val isEmpty: ('a t) -> bool
  val toList: ('a t) -> 'a list
end;

structure Set :> SET =
struct
  (* Explicitly require 'a to be an equality type *)
  type 'a t = 'a list
  val empty = ([] : 'a t)
  fun contains(s:''a t, n:''a) = List.exists (fn (elem:''a) => elem = n) s
  fun insert(s:''a t, n:''a) = if contains (s,n) then s else (n :: s)
  fun isEmpty(s) = List.null s
  fun toList(s) = s
end;

Set.empty;

fun set_main() = (
  print_endl "main_begin";
  (let
  in
    ()
  end) handle
    excErr msg => print ("Caught exception: " ^ msg ^ "\n");
  print_endl "main_end";
  ()
);

