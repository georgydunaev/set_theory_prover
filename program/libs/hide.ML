
signature Hide =
sig
  type u
  type t
  val get : t -> u
end

(**
functor mkHidden (type u) :> Hide =
struct
  (*type u = i*)
  type t = u
  fun get (x:t) : u = x
end
**)


functor print (W:ExpSYM) =
struct
  type value = int
  
end

