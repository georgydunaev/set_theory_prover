
signature Hide =
sig
  type u
  type t
  val get : t -> u
end


functor print (W:ExpSYM) =
struct
  type value = int
  
end

