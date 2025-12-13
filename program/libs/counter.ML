(**
signature Primitive =
sig
  type t1
  type t2  
  val inc  : t1 -> t1
  val get  : t1 -> t2
end
**)

signature PreCounter =
sig
  type t
  val cnt  : t ref
end

signature Simple =
sig
  val inc  : unit -> unit
  val get  : unit -> int
end

signature SimpleCounter =
sig
  include PreCounter
  include Simple
end
(*
signature SimpleCounter =
sig
  type t
  val cnt  : t ref
  val inc  : unit -> unit
  val get  : unit -> int
end
*)

signature Counter =
sig
  include SimpleCounter
  val click  : unit -> int
end

(*
functor mkPreCounter () :> PreCounter =
struct
  type t = int
  val cnt = ref 0
end
*)

signature Ind = 
sig
  type t
  val zero : t
  val inc : t -> t
end

signature Hide =
sig
  type u
  type t
  val get : t -> u
end


functor mkSimpleCounter () :> SimpleCounter =
struct
  type t = int
  val cnt = ref 0

  fun get () = (!cnt)  

  fun inc () = (cnt:=((get ()) + 1))
end


(*
functor mkCounter () :  =
struct
  structure W = mkSimpleCounter ();
  open W
  val click = get o inc
  (*fun click () = get (inc ()) *)
end
*)

functor mkAdvanced (W:SimpleCounter) =
struct
  open W
  val click = get o inc
end

functor mkCounter () = mkAdvanced (mkSimpleCounter ());


structure C1 = mkCounter()
structure C2 = mkCounter()

(** it must fail:
*)
val _ = (C1.cnt:=(!C2.cnt));

(***)



(*
functor Start () : COUNTER =
struct
  type t = int
  val cnt = ref 0

  fun get () = (!cnt)  

  fun click () = (cnt:=((!cnt) + 1)); get())


end
*)




