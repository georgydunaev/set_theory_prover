PolyML.use "fun";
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

(**********
signature ATOM = 
sig
  type ''a t
  val eq : ''a t -> ''a t -> bool
  (*val isFree : ''a t -> ''a t -> bool*)
  (*val isFree : ''y t -> ''y t -> (''y t -> ''y -> bool ) -> bool*)
  val typeof : 'a t -> 'a;
end;


structure Atom : ATOM =
struct
  type ''y t = (string * (unit -> ''y));
  fun typeof (a:''y t) : ''y = (case a of (nm, f) => (f ()))
  fun eq (x1:''y t) (x2:''y t) =
    ((fst x1)=(fst x2)) andalso (eq (typeof x1) (typeof x2));
  


(*  
  (** todo: functor **)
  fun isFree (isFreeExpr:''y t -> ''y -> bool ) (a:''y t) (e:''y t)  : bool = (
    (eq a e)
      orelse
    (case e of (nm, f) => (isFreeExpr a (f ())))
  );
*)
  
  
  (*(a:Atom.t) (e:Expr) : bool =*)
end;
***********)
(*((fst a)=(fst e))val eq = equ;

  type ''a t = (string * (unit -> ''a));

Maybe delayed computation of the type 

 : unit -> ''a

U n : U (n+1)

fun U (n:nat) : Atom = ("U_"^(nat_toString n), (fn () => (fn m => U (su m)) ); 
(* old: type ''a t = (string * (''a option));*)
(string * (unit -> ''a))
*)

(**
datatype re = 
  rc of (string * (unit -> re))
;


fun U (n:nat) : re = 
  rc ("U_"^(nat_toString n), (fn () => U (su n) ))
; 

fun typeof (r:re) : re = case r of rc (_,f) => (f ());

val U0 = U ze;
val U1 = typeof U0;
val U2 = typeof U1;
**)

(**NO NEED
signature ATOM =
sig
  type 'Expr t
  val intro: string * 'Expr -> 'Expr t;  
  val destr: 'Expr t -> string * 'Expr
  (*  
  val nameofa: 'Expr Atom -> string; 
  val typeofa: 'Expr Atom -> 'Expr;
  *)
end

**)

signature LAZY =
sig
  eqtype 'a t
  val eager : 'a -> ('a t)
  val lazy : (unit -> 'a) -> ('a t)  
  val force : 'a t -> 'a
  val force2 : 'a t * 'a t -> 'a * 'a
  val effequal : ((''a t)*(''a t)) -> bool
(*
  val eq : ((''a t)*(''a t)) -> bool
  val EQ : ((''a t)*(''a t)) -> bool
  val EQUAL : ((''a t)*(''a t)) -> bool
*)
end

structure Lazy :> LAZY =
struct
    (** Having parameter is better than having another "type a", because there is no need to choose between type and eqtype **)
    datatype 'a lazy_val =
      Unevaluated of (unit -> 'a)
    | Evaluated   of 'a
    
    type 'a t = 'a lazy_val ref
    
    (* Creates an eager value from a value *)
    fun eager v = ref (Evaluated v);

    (* Creates a lazy value from a function *)
    fun lazy f = ref (Unevaluated f);

    (* Forces evaluation of the lazy value *)
    fun force r =
      case !r of
        Evaluated v => v
      | Unevaluated f =>
          let
            val v = f () 
          in
            r := Evaluated v;
            v
          end;
    
    fun force2 (r1,r2) = ((force r1),(force r2));
      
    (* Effective equality. Unfortunately it does not overrides primitive comparison. *)
    fun effequal p = (op =) (force2 p)
(*
    val eq = equal
    val EQ = equal
    val EQUAL = equal
*)
end;

print_endl "TEST EFF";
(Lazy.eager 0) = (Lazy.lazy (fn _ => 0));

curry Lazy.effequal (Lazy.eager 0) (Lazy.lazy (fn _ => 0));

 
(* good but thereis better
signature LAZY =
sig
  type 'ty t
  val intro: 'ty -> 'ty t;  
  val destr: 'ty t -> 'ty
end

structure Lazy:>LAZY =
struct
  type 'ty t = (unit -> 'ty)
  fun intro (e:'ty  ) = (fn (_:unit) => e);
  fun destr (f:'ty t) = (f ());
end;
*)
  (** good, no need
structure Atom:>ATOM =
struct
  (*type 'Expr Atom = Atom*)
  datatype 'Expr t =
    atom of string * (unit -> 'Expr)
  fun intro (s,e) = atom (s, fn (_:unit) => e);
  fun destr (a:'Expr t) = case a of atom (s,f) => (s,(f ()));
  (*
  fun nameofa (a:Atom) : string = case a of atom (s,_) => s;  
  fun typeofa (a:Atom) : Expr = case a of atom (_,f) => (f ());
  *)
end;
**)
(*888888*)
signature ATOM =
sig
  eqtype Atom
  (*
  val intro: string * 'Expr -> 'Expr t;  
  val destr: 'Expr t -> string * 'Expr
  *)
  (*
  val nameofa: 'Expr Atom -> string; 
  val typeofa: 'Expr Atom -> 'Expr;
  *)
  val Atom_toString : bool -> Atom -> string;
end;
(*
structure Atom:>ATOM =
struct
end;
*)
signature EXPR =
sig
  include ATOM
  eqtype Expr
  eqtype BExpr
  val typeof : Expr -> Expr;
  
  (** All expressions **)
  val var : Atom -> Expr
  val con : Atom -> Expr 
  val abs : BExpr -> Expr
  val app : Expr * Expr -> Expr
  (** Types **)
  val pi : BExpr -> Expr
  (** Universes **)
  val un : nat -> Expr; 
  val U : nat -> Expr;
  (** Pretty-printing **)
  val Expr_toString : bool -> Expr -> string;
  val BExpr_toString : bool -> BExpr -> string;
end;


structure Expr :> EXPR =
struct
  datatype Atom =
    latom of string * (Expr Lazy.t)
  and Expr =
    var of Atom (*Expr Atom.t*)
  | con of Atom (*Expr Atom.t*)
  | abs of BExpr
  | app of Expr * Expr
  | pi of BExpr
  | un of nat
  and BExpr = 
    bind of Atom * Expr
  ;
  
  (*
  type Atom = Expr Atom.t;
  fun nameofa (a:Atom) : string = fst (Atom.destr a); 
  fun typeofa (a:Atom) : Expr   = snd (Atom.destr a);
  *)
  fun atom (s,ty) = (latom (s, Lazy.eager ty));
  fun  nameof_Atom (latom p:Atom)       : string = fst p; 
  fun  typeof_Atom (latom p:Atom)       : Expr   = Lazy.force (snd p);
  (**!!! fix it **)fun compute_Atom (latom (na,lty):Atom) : Atom   = (Lazy.force lty; latom (na, lty));

(*  fun toString (f:Expr) : string =
    case f of
      var of Atom (*Expr Atom.t*)
    | con of Atom (*Expr Atom.t*)
    | abs of BExpr
    | app of Expr * Expr
    | pi of BExpr
    | un of nat*)
  
  fun prpa s1 s2 = paren (s1^" "^s2);
  
  
  (** "itiste" is true for term, and false for type **)
  (* fun prn (itiste:bool) 
  
  and *)
  fun Atom_toString (itiste:bool) (a:Atom) : string =
    case a of
      latom (s,le) => (
        if itiste then
          (paren (s^":"^(Expr_toString false (Lazy.force le))))
        else
          s
      )
  and Expr_toString (itiste:bool) (e:Expr) : string =
    case e of
      var a  => if itiste then prpa "var" (Atom_toString itiste a) else (Atom_toString itiste a)
    | con a  => if itiste then prpa "con" (Atom_toString itiste a) else (Atom_toString itiste a)
    | abs be =>  prpa sLam (BExpr_toString itiste be)
    | app (e1, e2) => paren((Expr_toString itiste e1)^" "^(Expr_toString itiste e2))
    (** Types **)
    | pi be =>  sPi ^ (paren(BExpr_toString itiste be))
    | un n =>   Atom_toString itiste (atom ("U"^(Nat.toString n), un (su n)))
  and BExpr_toString (itiste:bool) (be:BExpr) : string =
    case be of
      bind (a, e) => paren((Atom_toString true a)^sMaps^(Expr_toString false e))
  ;

  
  fun typeof  (e:Expr) : Expr = (
    case e of
      var a' => typeof_Atom a'
    | con a' => typeof_Atom a'
    | abs be => raise (excErr "TODO!")
    | app (e1, e2) => raise (excErr "TODO!")
    | pi be => (un ze) (*TODO!*)
    | un n => un (su n)
  );
  (* con (latom ("U_"^(nat_toString n), Lazy.lazy (fn () => U (su n) )))*)





  (* l list of atoms "above" , i.e context! *)
  fun substitute l a x u = (
    case u of 
      var a' => ( 
        if eq_Atom a a' then 
         (if "notbad l x"="" then x else raise (excErr "illegal subst"))
        else
         (var a')
      )
    | con va => con va
    | abs be => abs (bsubstitute l a x be)
    | app (e1,e2) => app (substitute l a x e1, substitute l a x e2)
  )
  and bsubstitute l a x be = (
    case be of 
      bind (a',e) => (bind (a', if eq_Atom a a' then e else (substitute (a'::l) a x e)))
  )
  and compute (e: Expr) : Expr =
    case e of
      var a => var (compute_Atom a)
    | con a => con (compute_Atom a)
    | abs be => abs (compute_BExpr be)
    | app (e1, e2) => 
       let
         val e1' = compute e1
         val e2' = compute e2
       in
         case e1' of
           abs (bind (a',w)) => substitute [] a' e2' w
         | con va => app (e1', e2') (*get_expr va (**!**)*)
         |  _ => raise (excErr "terra incognito")
       end
  and compute_BExpr (be:BExpr) : BExpr = (
    case be of 
      bind (a',e) => (* todo: try eta-reduction here *)         
        (bind (compute_Atom a', compute e)) (* going "in depth" may be more efficient *)
  )
  and eq_Expr (e1:Expr) (e2:Expr) = ((compute e1) = (compute e2))
  
  and eq_Atom (x1:Atom) (x2:Atom) =
    ((nameof_Atom x1) = (nameof_Atom x2)) andalso (eq_Expr (typeof_Atom x1) (typeof_Atom x2));


  (** lazy evaluation are needed to avoid infinite descend
  fun U (n:nat) : Expr = 
    con (Atom.intro ("U_"^(Nat.toString n), U (su n) ))
  ;
  *)

  (** Universes **)
  fun U (n:nat) : Expr = 
    con (latom ("U_"^(Nat.toString n), Lazy.lazy (fn () => U (su n) )))
  ;

  (*fun isFree_Atom (a:Atom) (e:Atom)  : bool = (
    (eq_Atom a e)
      orelse
    (case e of atom (nm, ty) => (isFreeExpr a (f ())))
  )
  and*)
  
  fun isFree (a:Atom) (e:Expr) : bool =
    case e of
      var a' => (eq_Atom a a') orelse (isFree a (typeof_Atom a')) (**sic!**)
    | con va => isFree a (typeof_Atom va)
    | abs be => bisFree a be
    | app (e1, e2) =>
    (
      (isFree a e1)
        orelse 
      (isFree a e2)
    )
  and bisFree (a:Atom) (be:BExpr) : bool = (
    case be of 
     bind (a',e) => (if eq_Atom a a' then false else isFree a e)
  )

end;

open Expr;


PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(Expr_toString true v));

(**
This code must fail here despite being ok, because it must not possible to define lazy constructions outside of structure of expressions.
  fun U (n:nat) : Expr = 
    con (latom ("U_"^(nat_toString n), Lazy.lazy (fn () => U (su n) )))
  ;
**)
(*val U0 = U ze;*)
val U0 = un ze;
val U1 = typeof U0;
val U2 = typeof U1;


val idX = abs (("x",STRING), var ("x",STRING));



(*
functor make_expr (structure Atom : ATOM) (*: ... *) =
struct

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


fun isFree (a:Atom.t) (e:Expr.t) : bool =
  case e of
    var a' => (Atom.eq a a') orelse (isFree a (Atom.typeof a'))
    (*Atom.isFree isFree a va (*Atom.eq a a'*)*)
  | con a' => (isFree a (Atom.typeof a')) (*Atom.isFree isFree a va (**?**)*)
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

);

end;
*)



(**
Atom's type is an expression.
Expression is made of atoms.
**)
(****
datatype collect = 
  co of (collect Atom.t) Expr.t

val UU = co (Expr.con ("U", NONE));
****)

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


  datatype Atom =
    atom of string * (unit -> Expr)
  and Expr =
    var of Atom
  | con of Atom
  | abs of BExpr
  | app of Expr * Expr
  | pi of BExpr
  and BExpr = 
    bind of Atom * Expr

*)
**********************)
