PolyML.use "set";
(** Functional extensivity **)

val errEqObj = excErr "Objects are not equal."
val errPaths = excErr "Equality error: the paths being used don't have a common endpoint."

(**
Idea: store function as an expression.
Computing a type of a lambda expression is obtaining a function.
But then the type of actual function will be depending on data, this is not possible here.
**)
signature lol = sig end;

signature EQ =
sig
  type 'a t
  val refl : 'a -> 'a t;
  val sym  : 'a t -> 'a t;
  val trans  : 'a t -> 'a t -> 'a t; 
  structure EqFn: lol;
(*
  val r : 'a -> 'a;
  val l : 'a -> 'a;
( (x=y) ) handle e => false
*)
end;

fun f1 x:bool = x;
fun f2 x:bool = x;

(*val w = (f1 = f2);*)

datatype ''a myref = myref of ''a ref;

(*
Idea:
instead of objects "'a" use ": unit -> 'a"
so every type will be a function type.

don't try to dynamically distinguish between function and object types, it seems to be impossible
*)

(**
 function overloading is not supported
**)
fun isEq (x:'a->'b) (y:'a->'b) : bool = (
  false
 );
fun isEq (x:unit ->''b) (y:unit ->''b) : bool = (
  ((x ())=(y ()))
);

(*
I want some reasonable computable definition of equality of functions.



lam v t
ap t s

e: v -> ?

(fn (x,y)=> x) (a,a) = (fn (x,y)=> y) (a,a)

a=a /\ a=a ==> (a,a) = (a,a)

fst(a,a) = a

snd(a,a) = a

a=a


swp(swp(x,y))=(x,y)

swp(x,y) = (y,x)

swp(swp(x,y)) = swp(y,x) = (x,y)

(x,y) = (x,y)

APP SWP (APP SWP (PAIR "X" "Y"))

1) case analysis by datatypes
2) computation via syntactic rules
3) providing a function from opaque type structure to syntactic datatype gives syntactic presentation of a computed object. (so not evrything need to be implemented)

instead of 'a, i need 'a Value.t, which has presentation in syntax.

What is inside ('x -> 'y) Value.t ?

Do I need functor?

*)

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

