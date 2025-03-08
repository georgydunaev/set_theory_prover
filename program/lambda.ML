PolyML.use "errorhandling";
PolyML.use "unicodedefs";
PolyML.use "nat";
PolyML.use "main";
PolyML.use "devhelpers";

(*** Completely new: **)

(* type as part of variiable name...? *)

(*


type Name = string;
type 'type Vari = Name  * 'type;



signature ATOM = 
sig
  type t
  val eq : t * t -> bool
  val isFree : t * t -> bool
  val isFreeCon : t * t -> bool
end;


structure Atom : ATOM =
struct
  type t = string
  val eq = (op =)
  val isFree = eq
  val isFreeCon = eq
end;
*)


signature ATOM = 
sig
  type ''a t
  val eq : ''a t -> ''a t -> bool
  val isFree : ''a t -> ''a t -> bool
end;

structure Atom : ATOM =
struct
  type ''a t = (string * (''a option));
  fun eq (x1:''a t) (x2:''a t) = (x1=x2);
  fun isFree (x1:''a t) (x2:''a t) = (x1=x2);
end;

(*

  type ''a t = (string * (unit -> ''a));

Maybe delayed computation of the type 

 : unit -> ''a

U n : U (n+1)

fun U (n:nat) : Atom = ("U_"^(nat_toString n), (fn () => (fn m => U (su m)) ); 

(string * (unit -> ''a))
*)


datatype re = 
  rc of (string * (unit -> re))
;


fun U (n:nat) : re = 
  rc ("U_"^(nat_toString n), (fn () => U (su n) ))
; 

U ze;

fun typeof (r:re) : re = case r of rc (_,f) => (f ());

val U0 = U ze;

val U1 = typeof U0;
val U2 = typeof U1;



structure Expr =
struct
datatype 'a t =
  var of 'a
| con of 'a
| abs of 'a b
| app of ('a t) * ('a t)
and 'a b = 
  bind of 'a * ('a t)

end;

(**
Atom's type is an expression.
Expression is made of atoms.
**)
datatype collect = 
  co of (collect Atom.t) Expr.t

val UU = co (Expr.con ("U", NONE));

(*********************

(*
Атом зависит от выражения, поэтому 'a.
Сначала по параметризованному атому получим параметризованные выражения.
...

datatype collect = 
  co of (collect Atom.t) Expr.t
  
  
Как избежать зацикливания? только за счёт унивёрсов, которые не зависят ни от чего.
*)

(*
fun eq (w,ty) (s,ty') = ((w=s) andalso (ty=ty');
*)


functor make_expr (structure Atom : ATOM) (*: ... *) =
struct

datatype Expr =
  var of Atom.t
| con of Atom.t
| abs of BExpr
| app of Expr * Expr
and BExpr = 
  bind of Atom.t * Expr
;

(*a = (x',ty') *)

fun isFree (a:Atom.t) (e:Expr) : bool =
  case e of
    var a' => Atom.eq (a,a')
  | con va => Atom.isFreeCon a va (**?**)
  | abs be => bisFree a be
  | app (e1, e2) =>
  (
    (isFree a e1)
      orelse 
    (isFree a e2)
  )
and bisFree (a:Atom.t) (be:BExpr) : bool = (
  case be of 
   bind (a',e) => if Atom.eq (a,a') then false else
  (
   (isFree a e)
     orelse
   (isFreeTypeY (x',ty') ty)  
  )
);

;



(* l list of atoms "above" , i.e context! *)
fun substitute l a x u = (
  case u of 
    var a' => ( 
      if Atom.eq (a,a') then 
       (if notbad l x then x else raise (excErr "illegal subst"))
      else 
       (var a')
    )
  | con va => con va
  | abs be => abs (bsubstitute l a x be)
  | app (e1,e2) => app (substitute a x e1, substitute a x e2)
)
and bsubstitute l a x be = (
  case be of 
   bind (a',e) => (bind (a', if Atom.eq (a,a') then e else (substitute (a'::l) a x e)))
);

(*
fun substitute a x u = (
  case u of 
    var a' => if Atom.eq (a,a') then x else var a'
  | con va => con va
  | abs be => abs (bsubstitute a x be)
  | app (e1,e2) => app (substitute a x e1, substitute a x e2)
)
and bsubstitute a x be = (
  case be of 
   bind (a',e) => (bind (a', if Atom.eq (a,a') then e else (substitute a x e)))
);
*)


end


datatype 'atom GExpr =
  var of 'atom
| con of 'atom
| abs of 'atom GBExpr
| app of ('atom GExpr) * ('atom GExpr)
and 'atom GBExpr = 
  bind of 'atom * 'atom GExpr
;



(*
fun substitute (w,ty) x u = (
  case u of 
    var (s,ty') => if (w=s) andalso (ty=ty') then x else var (s,ty')
  | con va => con va
  | abs ((s,ty'),e) => (
    if (w=s) andalso (ty=ty') then
      abs((s,ty),e)
    else 
      abs((s,ty),substitute (w,ty) x e)
    (* todo: raise exception if variables of different type have the same name *)
    )
  | app (e1,e2) => app (substitute (w,ty) x e1, substitute (w,ty) x e2)
);


fun computeG (*(get_expr : ''value -> (''value,''type) GExpr)*)
      (e: (''value,''type) GExpr) : (''value,''type) GExpr =
  case e of
    var (st,ty) => var (st,ty)
  | con va => con va
  | abs ((st,ty),w) => (* todo: try eta-reduction here *) 
          (abs ((st,ty), computeG (*get_expr*) w)) (* going "in depth" will be more efficient *)
  | app (e1, e2) => 
     let
       val e1' = computeG (*get_expr*) e1
       val e2' = computeG (*get_expr*) e2
     in
       case e1' of
         abs ((st,ty),w) => substitute (st,ty) e2' w
       | con va => app (e1', e2') (*get_expr va (**!**)*)
       |  _ => raise (excErr "terra incognito")
     end
; 

*)
**********************)
