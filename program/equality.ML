
structure Eq :> EQ =
struct
  type 'a t = 'a * 'a;

  type 'a Memoryt = ('a t) Set.t; 
  type 'a Q = 'a Memoryt ref;
  
  (*val mem : 'a Q ref;*)
  (*
  fun reset_memory () : ''_a Q = ref (Set.empty); *)
(*
  val memory:'_a Memoryt ref = ref (Set.empty:'_a Memoryt Set.t);
*)  
  fun isEq (x:''a) (y:''a) : bool = (
    (x=y)
  );
  fun isEq (x:'a) (y:'a) : bool = (
    false
  );
  

  val refl = (fn a => (a,a));
  val sym = (fn (x,y) => (y,x));
  val trans = (fn (x,y1) => fn (y2,z) => 
    if isEq y1 y2 then (x,z) else raise errPaths
  );

  fun ap (f:'x->'y) (p:'x t) : 'y t = case p of (x1,x2) => (f x1, f x2);
  
  
  fun elim ((f,g) : ('x -> 'y) t) (p:'x t) : 'y t = case p of (x1,x2) => (f x1, g x2);
  
  fun abs ((y1,y2):'y t) : ('x -> 'y) t  = ((fn x => y1),(fn x => y2)); (* bad *)
  
  fun base (x1:''a) (x2:''a) : ''a t = if x1=x2 then (x1,x2) else raise errEqObj;
   
  (*fun wap (f:'x->'y) (p:'x t) : 'y t = case p of (x1,x2) => (f x1, f x2);*)
(*
  fun intro : ('x -> 'y) t = ;
 *) 
  structure EqFn = 
  struct
    type 'a q = 'a t

  end;
  
end;


structure EqFn =
struct
(*
  f : 'a -> 'b
  g : 'a -> 'b  
  
  p : 'a Eq.t -> 'b Eq.t
  

  type ('a,'b) t = ('a,'a) t -> ('b,'b) t;
*)
end;

(*
(*
but we can use exception mechanism and universal type...
*)


open Universal

val x1 : int tag = tag ();
val x2 : int tag = tag ();
val u : universal = tagInject x1 3;
val r = tagProject x2 u;


val unittag : unit tag = tag ();
val u : universal = tagInject unittag ();

fun tryit (f:'a -> 'b) =
let
  fun g u = tagProject unittag u
in
  ()
end

(**
val answe = isEq f1 f2;
**)
*)




(* OLD
structure Type =
struct
  type 'a t = 'a;
  datatype ('a,'b) AnyFunction =
      Fn of ('a -> 'b);
      
(*  val obj : ('a t) option ref = ref NONE;
  val save = fn objnew => obj := SOME objnew;*)
end

 
(*  type 'a Memory = ('a t) Set.t; *)
(*val me:'_a ref = ref (Set.empty:'_a);*)



(*
signature EQ2 =
sig
  type 'a t
  val iseq : 'a -> 'a -> bool
end;

structure Eq2  =
struct
  type 'a t = 'a * 'a;
end;
*)
*)


(*
funext : (forall x, f(x) = g(x)) -> (f = g)

f:'a -> 'b
g:'a -> 'b

(refl x) : 'a t

(f(x) = g(x)) : 'b t


p : 'a -> ('b t)

(f=g) : ('a -> 'b) t



*)

