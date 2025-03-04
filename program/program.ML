(*
Here the mechanism of theories will be implemented.

https://github.com/polyml/polyml/tree/master/basis
*)

(*
polyc program.ML ; ./a.out
sed -i 's/[[:blank:]]*$//' program.ML

polyc program.ML & ./a.out
rlwrap poly --use program.ML

*)

PolyML.print_depth 1000;
fun print_endl s = print (s^"\n")
exception excErr of string
fun ERROR s = (raise (excErr s));
(** Error strings **)
val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution."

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


fun paren s = "("^s^")"
(*fun parenf s flag = if flag then paren s else s*)
val sImpl = "\226\134\146 " (*→*)
val sDerives = "\226\138\162 "
val sPi = "\226\136\143" (*∏*)
val sCoPi = "\226\136\144" (*the symbol ∐ has non-standard view, and it is drawn poorly in terminal *)
val sSi = "\226\136\145" (*∑*)
val sSigma = sSi;
val sMaps = "\226\134\166 " (*↦*)

(*226 136 144*)
(*structure FmAtom =
struct
datatype 'a t =
   CAtom of string
 | Ext of 'a
end;*)

(*datatype void = ;*)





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

(*
structure Expr =
struct
  datatype t =
    var of string
  | con of string
  | abs of string * t
  | app of t * t
end
*)
(*
wrapping of application

fun eval f x = 
(
case f of
  abs w s => substitute w x s
| _ => error
)
*)
(*
(** untyped **)
datatype 'a Expr =
  var of string
| con of 'a
| abs of string * 'a Expr
| app of 'a Expr * 'a Expr
;

fun substitute w x u = ( 
  case u of 
    var s => var (if w=s then x else s)
  | con s => con s
  | abs (s,e) => if w=s then abs(s,e) else abs(s,substitute w x e)
  | app (e1,e2) => app (substitute w x e1,substitute w x e2)
);
*)

datatype nat =
  ze
| su of nat
;


(*
datatype Expr = (* de Brujin (to avoid alpha-conversion) *)
  nom of nat * Type
| con of Value
| abs of nat * Expr
| app of Expr * Expr
*)




datatype Expr =
  var of (string * Type)
| con of Value
| abs of (string * Type) * Expr
| app of Expr * Expr
(*
and Fam =
| FAM of Type * nat (* universe number n *)
*)
and Type =
(** 1) usual data **)
  UNIT
| BOOL
| STRING
(** 2) higher-order functions **)
(*| IMP of Type * Type (* too simple non-dependent variant *) *)
| PI of Expr
(** 3) types are also data **)
(*| TYPE  (* leads to contradictions, use universes instead *) *)
| U of nat
(** 4) user-defined constants? **)
(*| VALUE (* no need for such container of itself yet *) *)
(** 5) uncalculated lambda expression **)
| RAW of Expr (* types are also depend on global and local context of other named types and values *)
and Value =
(** 1) usual data **)
  Unit
| Bool of bool
| String of string
(** 2) higher-order functions **)
| Fun of Expr
(* | DepPair of ... (deliberately not included) *)
(** 3) types are also data **)
| Type of Type
(** 4) user-defined constants? **)
| User of (string * Type)
(*
first approach: 
a) let global variables be user-defined constants 
b) try to store computational rules somehow if it is possible
second approach:
if it doesn't work, maybe parametrise Expr or Value somehow
*)
(*
| Value of Value
*)
;




(** User-defined constants: **)
val user_consts : (string * Type) list ref = ref [];



(*val idX = abs (("x",STRING), var ("x",STRING));*)


val consts : (string * Value) list = [];

fun lookupConst name =
    case List.find (fn (n, _) => n = name) consts of
        SOME (_, v) => v
      | NONE => raise (excErr "There are no such constant!")

fun max_hlp (n1:nat) (n2:nat) : bool = (
 case n1 of 
   ze => false
 | su x1 => (
   case n2 of
     ze => true
   | su x2 => max_hlp x1 x2
 )
);
fun max (n1:nat) (n2:nat) : nat = (if (max_hlp n1 n2) then n1 else n2);

val test32 = max (su(su(su ze))) (su(su ze));
val test12 = max (su ze) (su(su ze));

fun get_expr (v:Value) : Expr =
  case v of
    Fun e => e 
  | _ => raise (excErr "This value is not a function!")
;
fun get_type (v:Value) : Type =
  case v of
    Type ty => ty 
  | User (st, ty) => ty
  | _ => raise (excErr "This value is not a type!")
;

fun get_abs (e:Expr) =
case e of
  abs ((st,ty),w) => ((st,ty),w)
| _ => raise (excErr "This expression is not an abstraction!")
;


fun max_universe (u1:Type) (u2:Type) : Type =
  case (u1,u2) of
    (U n1, U n2) => U (max n1 n2)
  | _ => raise (excErr "Both args must be universes.")
;

fun inc_universe (u:Type) : Type =
  case u of
    U n => U (su n)
  | _ => raise (excErr "The arg must be a universe.")
;
(*get_nondepfuntype*)
 
fun get_nondepfuntype_opt (r:Expr) : (Type * Type) option =
  let
    val  ((st,ty1),w) = get_abs r (** todo: it may be better **)
    (*val famtype = typeofexpr r *)
    (*val ty2 = typeofexpr w; (*WRONG?*)*)
    val ty2 = RAW w;
  in
    if isFree (st,ty1) w then NONE else SOME (ty1,ty2)
  end
and get_nondepfuntype (r:Expr) : Type * Type =
  let
    val  ((st,ty1),w) = get_abs r
    (*val famtype = typeofexpr r *)
    val _ = if isFree (st,ty1) w then raise (excErr "Family of types must not be dependent function!") else ()
    val ty2 = typeofexpr w;
  in
    (ty1,ty2)
  end
and isFreeValue (x',ty')(v:Value):bool =
  case v of
    Unit => false
  | Bool _ => false (*const, but later a reflection will be developed *)
  | String _ => false
  | Fun e => isFree (x',ty') e
  | Type ty => (isFreeType (x',ty') ty) 
  | User (st,ty) => (isFreeType (x',ty') ty)
and isFreeType (x',ty')(ty:Type):bool = (* Is the variable free in this type ?*)
  case ty of
    UNIT => false
  | BOOL => false
  | STRING =>false
  | PI r => (isFree (x',ty') r) (** orelse (isFreeType (x',ty') (typeofexpr r)) **)
  | U n => false
  | RAW e => (isFree (x',ty') e)
  (*isFreeType (x',ty') (computetype(RAW e)) it had error!*)
and isFreeVar (x',ty') (x,ty):bool =
    ((x'=x) andalso (ty'=ty)) 
    orelse
    (isFreeType (x',ty') (ty))
and isFree (x',ty')(e:Expr):bool =
  case e of
    var (x,ty) => isFreeVar (x',ty') (x,ty)
  | con va => (isFreeValue (x',ty') va)
  | abs ((x,ty),w) => if (x=x') andalso (ty=ty') then false else
  (
   (isFree (x',ty') w)  (** TODO: ! **)
   orelse
   (isFreeType (x',ty') ty)  
  )
  | app (e1, e2) => ((isFree (x',ty') e1) orelse (isFree (x',ty') e2))
and domain (e:Expr) : Type =
  case (compute e) of
    var (st,ty) => raise (excErr "Only functions have domain! (not variables)")
  | con va => domain (get_expr va) (** retrieving a value. It can raise an exc. **)
  | abs ((st,ty),w) => ty
  | app (e1, e2) => raise (excErr "The domain of the expression is not computed.")
and typeoftype (ty:Type) : Type =
  case ty of
    UNIT => U ze
  | BOOL => U ze
  | STRING => U ze
(**  | IMP (A,B) => U ze **)
  | PI r => (* the type of r must not be depended *) (
  let
    val (ty1,ty2) = get_nondepfuntype r
    val _ = (case ty2 of U _ => () | _ => raise (excErr "The range of a family of types must be a universe."))
  in 
    max_universe (typeoftype (domain r)) (ty2) (* todo: type of domain of r (minimal universe) *)
  end)
  | U n => U (su n)
  | RAW e => typeoftype(computetype(RAW e))(*evalexpr*)   
(**?  | _ => U ze **)
and typeofvalue (v:Value) : Type =
  case v of
    Unit => UNIT
  | Bool _ => BOOL
  | String _ => STRING
  | Fun e => typeofexpr e
  | Type ty => typeoftype ty 
  | User (st,ty) => ty 
(**?  | _ => U ze **)
and typeofapp (e1, e2) : Type =
  let 
    val tye1 = typeofexpr(e1)
    val tye2 = typeofexpr(e2)
  in
    case tye1 of
 PI r => (*if domain(r) = typeofexpr(e2) then*)(** TODO: add a check that a type is obtained **) (case (evalexpr (app (r,e1))) of
       Type ty => ty
     | _ => raise (excErr "Value of a family is not a type!")
    )
    (*else raise (excErr "Illegal function argument (PI)!")*)
 (**| IMP (X,Y) => if tye2=X then Y else raise (excErr "Illegal function argument!")**)
    | _ => raise (excErr "Expression is not a function!")
  end
and typeofexpr (e:Expr) : Type =
  case e of
    var (st,ty) => ty
  | con va => typeofvalue va
  | abs ((st,ty),w) => PI (abs ((st,ty), con (Type (typeofexpr w)))) 
  (** For non-dependent case: IMP (ty, typeofexpr w) **)
  | app (e1, e2) => typeofapp (e1, e2)
and evalexpr (e:Expr) : Value =
  case (compute e) of
    var (st,ty) =>
     (** TODO: lookup in the global context "user_consts" first to checjk if it is there **)
     (*user_consts*)
     (*
     raise (excErr "That value is just a variable!") (** ? **)
     *)
     User (st, ty) (** need fix?! **)
  | con va => va  (* retrieving value. ??? cheking its type??? todo *)
  | abs ((st,ty),w) => (Fun (abs ((st,ty),w)))
  | app (e1, e2) => (Fun (app (e1, e2)))  (* ? rename constructor Fun to Exp maybe *)
and compute (e:Expr) : Expr =
  case e of
    var (st,ty) => var (st,ty)
  | con va => con va
  | abs ((st,ty),w) => (* todo: try eta-reduction here *) 
          (abs ((st,ty), compute w)) (* going "in depth" will be more efficient *)
  | app (e1, e2) => 
     let
       val e1' = compute e1
       val e2' = compute e2
     in
       case e1' of
         abs ((st,ty),w) => substitute (st,ty) e2' w
       | con va => get_expr va (**!**)
       |  _ => raise (excErr "terra incognito")
     end
and substitute (w,ty) x u = (
  case u of 
    var (s,ty') => if (w=s) andalso (ty=ty') then x else var (s,ty')
  | con va => con va
  | abs ((s,ty'),e) => if (w=s) andalso (ty=ty') then abs((s,ty),e) else abs((s,ty),substitute (w,ty) x e)  (* todo: raise exception if variables of different type have the same name *)
  | app (e1,e2) => app (substitute (w,ty) x e1,substitute (w,ty) x e2)
)
and computetype (ty:Type) : Type =
  case ty of
    UNIT => UNIT
  | BOOL => BOOL
  | STRING => STRING
(*| IMP (A,B) => IMP (A,B) *)
  | PI r => PI (compute r)
  | U n => U n
  | RAW e => get_type (evalexpr e)  (** check for errors! **)
  (* *)
;

(**
The type "Value" is the main type. Every entity is in it.
**)
fun typeof (v:Value) : Value = Type (typeofvalue v);
fun eval (v:Value) : Value =
  case v of
    Unit => Unit
  | Bool x => Bool x
  | String s => String s
  | Fun e => evalexpr e
  | Type ty => Type (computetype ty)
  | User (st,ty) => User (st,ty) (** todo: add somewhere a lookup for a computation **)
;

fun APP (f:Value) (x:Value) : Value =
  case f of
    Fun fe => Fun (app (fe,(con x)))
  | _ => raise (excErr "error: application to non-function attempt")
; 


fun nat_toInt_acc (acc:int) (n : nat): int = 
case n of
  ze => acc
| su x => nat_toInt_acc (acc+1) x 
;

val nat_toInt = nat_toInt_acc 0;
val arrows_enabled: bool ref = ref true;

fun Expr_toString (e:Expr) : string =
  case e of
    var (st,ty) => st(**)
  | con va => Value_toString va
  | abs ((st,ty),w) => paren(paren(st^":"^(Type_toString ty))^sMaps^(Expr_toString w)) 
  | app (e1, e2) => paren((Expr_toString e1)^" "^(Expr_toString e2))

and Type_toString (ty:Type) : string =
  case ty of
    UNIT => "UNIT"
  | BOOL => "BOOL"
  | STRING => "STRING"
(*| IMP (A,B) => IMP (A,B) *)
  | RAW e => (Expr_toString e)
  | PI r => 
  (let 
    val opa = get_nondepfuntype_opt r
  in
    if (!arrows_enabled) andalso (isSome opa) then
      case opa of
        NONE => raise (excErr "Impossible exception.")
      | SOME (ty1,ty2) => paren((Type_toString ty1)^sImpl^(Type_toString ty2))
    else
      sPi^(Expr_toString r) (*compute r*)
  end)
  | U n => "U"^(Int.toString (nat_toInt n))

and Value_toString (v:Value) : string = (
case v of
  Unit => "()"
| Bool b => (if b then "true" else "false")
| String s => "\"s\""
| Fun e => Expr_toString e
| Type ty => Type_toString ty
| User (st,ty) => st (** todo: add later a notation **)
);

fun TypedValue_toString(v:Value) : string = (
  (Value_toString v)^":"^(Value_toString (typeof v))
);
PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(TypedValue_toString v));
fun enable_arrows () = (arrows_enabled:=true; print_endl "The arrow printing is now enabled.");
fun disable_arrows () = (arrows_enabled:=false; print_endl  "The arrow printing is now disabled.");
(**)




(**
Problem: not everything is of type "value". It must be uniform...

**)

(*fun IMP (A:Type) (B:Type) : Type = PI (abs (("_", A), con (Type B) ));*)

fun PI' (x:string) (A:Type) (Bx:Type) : Type = PI (abs ((x, A), con (Type Bx)));
fun IMP (A:Type) (B:Type) : Type = PI' "_" A B;



(** Sigma **)
(* con (Type (U ze)) *)



(** Formation **)
val res =
let 
  val s1 : Type = PI (abs (("F", (RAW (var ("A", U ze)))), con (Type (U ze)) )); (* a bit strange but ok*)
  val s2 : Type = PI (abs (("G", s1), con (Type (U ze)) ));
  val s3 : Type = PI (abs (("A", U ze), con (Type s2)))
  (*val Sigma : string ="Sigma"*)
  val res = (sSigma, s3);
in
  user_consts := res :: (!user_consts);
  res
end;

val Sigma : Value = User res;


(**
fun SIGMA (A:Type) (B:Expr): Value = APP (APP Sigma (Fun (con (Type A)))) (Fun (abs (("x", A), B) ) );

(** Introduction **)
let

  val s : Type = PI (abs (("B", (RAW (var ("A", U ze)))), con (Type (U ze)) ));
  val s : Type = PI (abs (("A", U ze), con (Type s)));
in
 ()
end;

val s4 = IMP (APP (var ("B", U ze)) (var ("x", U ze)))  ()
val s3 = PI' "x" (var ("A", U ze)) (s4)
val s2 = PI' "B" (IMP (var ("A", U ze)) (U ze)) (s3) 
val s1 = PI' "A" (U ze) (s2)

**)





val idX = abs (("x",STRING), var ("x",STRING));
val idX_type = typeofexpr idX; (* "X->X" , or sth like "Pi (x:X) X" *)
val res = evalexpr (app (idX,(con (String "test"))));

val idF = abs (("y",idX_type), var ("y",idX_type));

val res = evalexpr (app ((app (idF,idX)),(con (String "test"))));

val idF_type = typeofexpr idF;
val idF_type_type = typeoftype idF_type;
val idF_type_type_type = typeoftype idF_type_type;
(**)


val idX = Fun (abs (("x",STRING), var ("x",STRING)));
val idX_type = typeof idX;
val res = eval (APP idX (String "test"));

val vy = ("y",get_type (idX_type));
val idF = Fun (abs (vy, var vy));

val res0 = (APP idF idX);
val res1 = eval (APP idF idX);


val _ = print_endl "======================";
val () = disable_arrows ();
val idX = idX;
val idX_type = typeof idX;
val res = eval (APP idX (String "test"));

val res = eval (APP (APP idF idX) (String "test"));
val idF_type = typeof idF;
val idF_type_type = typeof idF_type;
val idF_type_type_type = typeof idF_type_type;

val sigma_form = Sigma;
val _ = print_endl "======================";
val _ = enable_arrows ();
val idX = idX;
val idX_type = typeof idX;
val res = eval (APP idX (String "test"));

val res = eval (APP (APP idF idX) (String "test"));
val idF_type = typeof idF;
val idF_type_type = typeof idF_type;
val idF_type_type_type = typeof idF_type_type;


val _ = print_endl "======================";
val _ = print_endl "Demonstration of a dependent type.";
val sigma_form = Sigma;

(*val f = *)

(*
fun compute : Value 
*)
(*
P: A -> U;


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



(** Working example of combining different datatypes:

structure FmImp =
struct
datatype 'b t =
  CAtom of string
| Neg1 of 'b
end;
structure FmAnd =
struct
datatype 'c t =
  Neg2 of 'c
end;


datatype collect = 
  Imp of collect FmImp.t
| And of collect FmAnd.t
;

fun atom s = Imp( FmImp.CAtom s);
fun neg1 x = Imp( FmImp.Neg1 (x));
fun neg2 x = And( FmAnd.Neg2 (x));

val rr = (neg1 o neg2 o neg1 o neg2 o neg2) (atom "q");

fun prn (x:collect) : string = 
case x of
  Imp (FmImp.CAtom s) => s
| Imp (FmImp.Neg1 x) => ("neg1(" ^ (prn x) ^")")
| And (FmAnd.Neg2 x) => ("neg2(" ^ (prn x) ^")")
;

prn rr;
**)



(*********************************

structure Fm =
struct

(**
Just a simple implicational part of propositional formulas.
I'm trying to make contexts derivable. And then add them in a "complexity-free" way. 
Also it is for development of theories mechanism.
**)
datatype t =
  CAtom of string
| CImpl of (t * t)
;

fun Atom s     = CAtom s;
fun Impl f1 f2 = CImpl (f1, f2);

fun   eq (f1:t  ) (f2:t  ) : bool = (f1 = f2)


fun toString (f:t) : string =
  case f of
    CAtom s => s
  | CImpl (f1, f2) => paren ((toString f1)^sImpl^(toString f2))
;

fun show (f:t) = print_endl (toString f);

infix -->
val op --> = CImpl


fun A1 ((A:t),(B:t)) : t = (
 A-->(B-->A)
);

fun A2 ((A:t),(B:t),(C:t)) : t = (
 (A-->(B-->C))-->((A-->B)-->(A-->C))
);

fun MP ((FA1:t),(FAtoB:t)) : t =
  case FAtoB of
    CImpl (FA2,FB) =>
        if ((*Fm.*)eq FA1 FA2) then
          FB (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print "FA1 := ";
          show FA1;
          print "FA2 := ";
          show FA2;
          ERROR ("MP: antecedental formula FA1 is different from FA2.")
          (*ERROR ("MP: antecedental formula "^Fm.toString(FA1)^" is different from "^Fm.toString(FA2)^".")*)
        )
  | _ => ERROR "MP: not even an implication."
;
end;

(*open Fm*)
infix -->; (** fixities are not importer automatically **)
val op --> = Fm.CImpl

(**
Now the pretty printer for formulas will be added, because the code
" A-->(B-->A);" 
gives te output
"val it = CImpl (CAtom "A", CImpl (CAtom "B", CAtom "A")): Fm".
**)

(** Idea: to do a structure that creates a pretty printer function for every structure with contains at least field toString **)


functor make_PP (M : sig type t; val toString: t -> string end) : sig val pp:unit->unit end = 
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(M.toString v));
end;


val A = Fm.Atom "A";
val B = Fm.Atom "B";
val C = Fm.Atom "C";
val D = Fm.Atom "D";

Fm.A2(A,B,C);
structure Tmp = make_PP(Fm);
Tmp.pp ();
Fm.A2(A,B,C);


(** IMPORTANT: The criterium that the signature "DERIVATION" has not too much fields is that 
the (opaque) structure "Prf" with datatype of proofs "t" satisfies it. But the signature may not have enough of them! This problem is solved later with metaprogramming aand functors. **)
signature DERIVATION (*where local type Fm = Fm.t*) = (*PRF_OPAQUE*)
sig
  eqtype t
  val A1 : Fm.t * Fm.t -> t
  val A2 : Fm.t * Fm.t * Fm.t -> t
  val MP : t * t -> t
  val use_axiom : Fm.t -> t
(*  val assume : Fm.t -> t*)
(** this signature must contain only types of constructors of the type PrfDataType: no more, no less **)
end;

(** this _structure_ with no elements except datypes is used to avoid namespace errors **)
(** It is important _NOT TO WRITE ANY SIGNATURE HERE_
(neither with ":" nor with ":>"), because its type will be used explicitlty for the pattern matching in general, and for printing or for the deduction theorem in particular. **)
structure PrfDataType (** DON'T WRITE ": DERIVATION" ! **) = 
struct
  local
    type Fm = Fm.t
  in 
  datatype t = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of t * t
  | use_axiom of Fm
(*  | assume of Fm *)
  end
end;

type Fm = Fm.t
(* experimetal *)
(*
structure Frege = 
struct
  datatype 'a t = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of 'a t * 'a t
  | Ext of 'a  (* Custom extension point *)
end;
structure UseAx = 
struct
  datatype 'b t =
    use_axiom of Fm
  | Ext of 'b
end;

type qq = unit Frege.t UseAx.t ;

  
  ;
(*  
  type t2 = add_ax t 
  
  datatype extra_expr =
    Neg of  extra_expr t  (* Extending the base expression *)
  ;
*)

(*
structure FregeAx = 
struct
end;
*)
*)
(*  | assume of Fm *)


(** and this is similar _signature_ **)
signature TRANSPARENT_PRF = 
sig
  datatype t = datatype PrfDataType.t
end;

(**
The following structure is used later, but its mere presence also TESTS that PrfDataType.t has a constructors for each field of DERIVATION at least.
**)
structure PrfOpaqueType : DERIVATION = PrfDataType;





(** Q: How to check that the signature has enough fields?
    A: It is possible to do it by running this intentionally erroneous code:

If there is an error containing "Structure: Not present", then we don't have enough fields in the signature.
(just comment out the "MP:..." field in "signature DERIVATION" and see what happens)
**)

(** The output of the doomed code is stored in file. **)
val outstreamfilename = "myoutstream.txt";

	val out_stream = TextIO.openOut(outstreamfilename);
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");
	
	(** saving the stream via:  getOutstream: outstream -> StreamIO.outstream)**)
	val sast = TextIO.getOutstream(TextIO.stdOut);

	print_endl "To SCREEN";	
	val _ = TextIO.setOutstream(TextIO.stdOut, TextIO.getOutstream(out_stream));
	print_endl "To FILE";

(** Futile attempt of compiling the file: **)
(
(PolyML.use "funk.ML");
()
) handle
  e => print ("The exception is successfully caught: " ^(PolyML.makestring e) ^"\n")
;	
	

	val _ = TextIO.setOutstream(TextIO.stdOut, sast); (** recovering the stream **)	
        val _ = TextIO.closeOut(out_stream);

(** Now checking that there is no "Not present" substring **)

fun file_contains_string filename search_string =
    let
        val inStream = TextIO.openIn filename
        fun search_lines () =
            case TextIO.inputLine inStream of
                NONE => (TextIO.closeIn inStream; false)
              | SOME line => if String.isSubstring search_string line
                             then (TextIO.closeIn inStream; true)
                             else search_lines ()
    in
        search_lines ()
    end;


val search_string = "Not present"; (** exactly this string is necessary **)

if file_contains_string outstreamfilename search_string then
    (print ("BAD: Found the string \"Not present\" in the file \""^outstreamfilename^"\"\n"); raise (excErr "Not enough fields in the signature DERIVATION! Cf. signature PrfDataType."))
    (** bad outcome **)
else
    print ("GOOD: It seems to be enough fields in the signature DERIVATION.\n");
    (** good outcome **)
;






(**

For the previous check of signatures it was better to keep methods separately.
The following functors are adding functionality.

**)

functor make_PRINTABLE (I : TRANSPARENT_PRF) =
struct
  open I 
  fun toString p = (case p of
    A1 (f1,f2) => "A1("^(Fm.toString f1)^","^(Fm.toString f2)^")"
  | A2 (f1,f2,f3) => "A2("^(Fm.toString f1)^","^(Fm.toString f2)^","^(Fm.toString f3)^")"
  | MP (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom f => "AX("^(Fm.toString f)^")"
  ); 
end;

signature PRINTABLE_DERIVATION =
sig
  include DERIVATION
  val toString : t -> string  (* For debugging purposes: it prints everything *)
  
  (*val make_pp : unit -> unit*)
end;

(**
A proof object (i.e. an object of typee Prf.t) is also needed for the proof transformation used by deduction theorem.
**)
structure Prf = make_PRINTABLE(PrfDataType);







(** cannot be used.
fun make_pp toStr =
let 
  fun prettyStruct _ _ v = PolyML.PrettyString(toStr v);
in 
 PolyML.addPrettyPrinter prettyStruct
end;
**)

(****** CONTEXT *******)
type Ctx = Fm.t list;
type Stmt = Ctx * Fm.t;

(** Structure for basic calculus without shelving axioms, without proof object etc **)
structure DerFm:PRINTABLE_DERIVATION =
struct
  type t = Fm.t

  val A1 = Fm.A1
  val A2 = Fm.A2
  val MP = Fm.MP
  

  fun use_axiom (f:Fm.t) : t = f
  
  fun toString (f:t) : string  = (Fm.toString f)

(*
fun make_pp () =
let 
  fun prettyStruct _ _ v = PolyML.PrettyString(toString v);
in 
 PolyML.addPrettyPrinter prettyStruct
end;
*)

end
;

(*val () = make_pp DerFm.toString;*)
(*DerFm.make_pp ();*)

(**
PolyML.PrettyString: string -> PolyML.pretty
PolyML.addPrettyPrinter: (int -> 'a -> 'b -> PolyML.pretty) -> unit
**)

(* good
fun prettyDerFm _ _ v = PolyML.PrettyString(DerFm.toString v);
val () = PolyML.addPrettyPrinter prettyDerFm;
*)

(*
val () =
let 
  fun prettyDerFm _ _ v = PolyML.PrettyString(DerFm.toString v);
in 
 PolyML.addPrettyPrinter prettyDerFm
end;
*)

PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(DerFm.toString v));





(*signature DERCTX =
sig
  include PRINTABLE_DERIVATION
end*)

(*
structure DerCtx =
struct
  
  type t = Stmt
end;


structure DerCtx = make_Ctx(DerFm);
*)
(******** Shelf ***********)


(** It should be a functor which bookshelves axioms, as a set. **)
signature SHELF =
sig
  include PRINTABLE_DERIVATION
  val axioms : (Fm.t Set.t) ref (* Reference to the list of used axioms *)
end;


(** common functions **)
val fst = (fn (x,_)=>x)
val snd = (fn (_,y)=>y)

functor make_SHELF (M : PRINTABLE_DERIVATION) : SHELF =
struct
  open M
(*  type Thm = M.Thm * unit *)

(* GOOD 
  val axioms = ref [];
  val use_axiom = (fn (f:Fm) => (axioms:= f::(!axioms); f) )
*)

  val axioms = ref (Set.empty : Fm.t Set.t);
  val use_axiom = (fn (f:Fm.t) => (axioms:= Set.insert ((!axioms), f); M.use_axiom f) );

  val toString = (fn (f:t) => 
  ( "{"^(String.concatWith "," (List.map Fm.toString (Set.toList (!axioms)))) ^"}"^sDerives^(M.toString f)));

end;

structure Shelf = make_SHELF(DerFm);








(*functor make_PP (M : DerFm) : SHELF =*)

(* it works
structure ThmAxms_pp =
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(ThmAxms.toString v));
end;

ThmAxms_pp.pp ();
*)
(*** no need yet
signature ThmAxmsPrf =
sig
  include ThmAxms
(*
  val prf : Thm -> Prf
  val derive : Prf -> Stmt
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
*)
end;
**)

signature CONTAINER =
sig
    type elem
    type collection
end

signature ITERABLE =
sig
    include CONTAINER
    val next : collection -> (elem * collection) option
end

signature FOLD =
sig
    include CONTAINER
    val fold : (elem * 'b -> 'b) -> 'b -> collection -> 'b
end

functor FoldFunctor(Iter : ITERABLE) :> FOLD =
struct
    type elem = Iter.elem
    type collection = Iter.collection

    fun fold f e xs =
        case Iter.next xs of
            NONE => e
          | SOME (x, xs') => fold f (f (x, e)) xs'
end



fun times (f:'a->'b) (g:'x->'y) : ('a * 'x) -> ('b * 'y) = (fn (a,x) => (f(a),g(x))); 
fun delta x = (x,x);
fun swap ((a,b),(c,d)) = ((a,c),(b,d));





(*functor Product (structure M1 : PRINTABLE_DERIVATION structure M2 : PRINTABLE_DERIVATION) : PRINTABLE_DERIVATION =*)

functor Product (structure M1 : PRINTABLE_DERIVATION structure M2 : PRINTABLE_DERIVATION) :> PRINTABLE_DERIVATION =
(*functor Product (structure M1 structure M2 ) =*)
struct
  type t = M1.t * M2.t

  val A1 = ((times M1.A1 M2.A1) o delta)
  val A2 = ((times M1.A2 M2.A2) o delta)
  val MP =  (times M1.MP M2.MP) o swap
  
(*  val use_axiom = (fn (f:Fm) => (axioms:= Set.insert ((!axioms), f); f) ) *)
  val use_axiom = ((times M1.use_axiom M2.use_axiom ) o delta)


  val axioms = ref (Set.empty : Fm.t Set.t); (*= M1.axioms = M2.axioms , it's the same in both structures, since it doesn't depend on Thm *)
  
  
  val toString = ( (fn (s1,s2) => (s1^":"^s2)) o (times M1.toString M2.toString) ) (*(op ^)*)
  
  (*val make_pp = M1.make_pp*)
end;


(*
structure ThmWithPrf:>ThmWithPrf =
struct
  type t = Fm * Prf

(*
  ...
  fun deduction : Thm -> Thm  = ...
*)
end;
*)


(*open ThmBase;*)
(*open ThmAxms;*)

(** ignore it:
structure Thm = struct end;
structure Thm = DerFm;
structure Thm = Shelf; (*axioms are "Shelve"d*)

(*experimental*)structure NewShelf = Product(structure M1 = Prf structure M2 = Shelf);
*)

structure Thm = Product(structure M1 = Prf structure M2 = Shelf);

(** Demonstration: **)
(*val step1 = (A1 C C);*)

structure RRR = make_PP(Thm); RRR.pp ();

(* Thm_
fun CtoC (C:Fm.t) = (
let
  val step1 = (Thm.A1 (C,C));
  val step2 = (Thm.A2 (C,(C-->C),C));
  val step3 = (Thm.A1 (C,(C-->C)));
  val step4 = (Thm.MP (step3,step2));
  val step5 = (Thm.MP (step1,step4));
in 
  step5
end);
*)

local 
  (*val C = Fm.C*)
in
  (*val _ = CtoC C;*)
end;
(*
  val step1 = (Thm.A1 (C,C));
  val step1 = Thm.use_axiom (Fm.A1 (C,C));
  val step2 = (Thm.A2 (C,(C-->C),C));
  val step3 = (Thm.A1 (C,(C-->C)));
  val step4 = (Thm.MP (step3,step2));
  val step5 = (Thm.MP (step1,step4));
*)


functor make_transform (structure X : TRANSPARENT_PRF structure Y : DERIVATION) =
struct
fun transform (p:X.t) : Y.t =
  case p of
    X.A1 (f1,f2) => Y.A1 (f1,f2)
  | X.A2 (f1,f2,f3) => Y.A2 (f1,f2,f3)
  | X.MP (p1,p2) => Y.MP (transform(p1),transform(p2))
  | X.use_axiom f => Y.use_axiom f
;
end;

structure checker = make_transform(structure X = PrfDataType structure Y = DerFm);
structure checker2 = make_transform(structure X = PrfDataType structure Y = Thm);
structure checker3 = make_transform(structure X = PrfDataType structure Y = Shelf);

print_endl "\n=================================\n";
(*local *)
  open PrfDataType
(* in *)
fun CtoC (C:Fm.t) :PrfDataType.t = (
let
  val step1 = (A1 (C,C));
  val step2 = (A2 (C,(C-->C),C));
  val step3 = (A1 (C,(C-->C)));
  val step4 = (MP (step3,step2));
  val step5 = (MP (step1,step4));
in 
  step5
end);


val _ = print_endl "\nOK1!\n";
  val step1 = use_axiom (Fm.A1 (C,C));
  val step2 = (A2 (C,(C-->C),C));
  val step3 = (A1 (C,(C-->C)));
  val step4 = (MP (step3,step2));
  val step5 = (MP (step1,step4));
val _ = print_endl "\nOK2!\n";
(*
fun Prf_to_Fm (p:PrfDataType.t) : DerFm.t = (* todo: generalise *)
  case p of
    A1 (f1,f2) => DerFm.A1 (f1,f2)
  | A2 (f1,f2,f3) => DerFm.A2 (f1,f2,f3)
  | MP (p1,p2) => DerFm.MP (Prf_to_Fm(p1),Prf_to_Fm(p2))
  | use_axiom f => DerFm.use_axiom f
;*)
(*DerFm:PRINTABLE_DERIVATION*)
val f_thm = checker2.transform step5;


(** TODO **)
fun helper (ax:Fm.t) (p:PrfDataType.t) : PrfDataType.t = 
  let
    val AAA = (checker.transform p)
    val BBB = ax
  in
    MP (p, A1 (AAA,BBB))
  end;
val Q= PrfDataType.A1 (A,B);
val Q_thm = checker.transform Q;
val test0 = helper D (PrfDataType.A1 (A,B));
val test0_thm = checker2.transform test0;
val _ = print_endl "\nOK3!\n";

fun MP_dep (dp1,dp2) : PrfDataType.t = 
  let
    (** dp1 proves  (phi--> psi) **)    
    (** dp2 proves  (phi--> (psi-->chi)) **)
    val dp2_fm = checker.transform dp2;
    val (Fm.CImpl (phi, Fm.CImpl (psi, chi))) = dp2_fm;
    (*val phi =
    val psi = 
    val chi =*)    
    val st3 = MP (dp2, A2 (phi,psi,chi))  (** proves ((psi-->phi) --> (psi-->chi)) **)
    val st4 = MP (dp1, st3)               (** proves (psi-->chi) **)
  in
    st4
  end;
val _ = print_endl "\nOK4!\n";
val test1 = MP_dep (CtoC B, PrfDataType.A1 (B,B));
val test1_fm = checker.transform test1;
val _ = print_endl "\nOK5!\n";

fun ded (ax:Fm.t) (p:PrfDataType.t) : PrfDataType.t =
  case p of
    A1 (f1,f2) => helper ax (A1 (f1,f2))
  | A2 (f1,f2,f3) => helper ax (A2 (f1,f2,f3))
  | MP (p1,p2) => MP_dep (ded ax p1, ded ax p2)
  | use_axiom f => if f = ax then (CtoC f) else (helper ax (use_axiom f))
;

val result = ded (Fm.A1 (C,C)) step5;
val result_thm = checker2.transform result;
(* end; *)
print_endl "\n=================================\n";



print_endl "Compilation was successful.";
(*
module type Monad = sig
  type 'a t
  val return : 'a -> 'a t
  val ( >>= ) : 'a t -> ('a -> 'b t) -> 'b t
end
*)
(** FOR DEBUG: **)
(** https://artemis.polyml.org/documentation/Reference/PolyMLNameSpace.html **)
fun mysigprint s = ( 
let
 val LI = (Option.valOf ((#lookupSig PolyML.globalNameSpace) s));
 val PP = PolyML.NameSpace.Signatures.print (LI,40,NONE);
in
 PolyML.prettyPrint (print, 40) PP
end
);


fun mystructprint s = ( 
let
 val li = (Option.valOf ((#lookupStruct PolyML.globalNameSpace) s));
 val pp = PolyML.NameSpace.Structures.print (li,40,NONE);
in
 PolyML.prettyPrint (print, 40) pp
end
);

(* mystructprint "PolyML"; *)


(** example of use:
mysigprint  "LIST"

(#allSig PolyML.globalNameSpace) ();
(#allType PolyML.globalNameSpace) ();
(#allFix PolyML.globalNameSpace) ();


I need any different Namespace other than global... 
(For example NameSpace that is called "PolyML.NameSpace"... I can Open it...)
Do I need to update it somehow?

PolyML.make "program.ML";

PolyML.Compiler.typeNames ();

https://github.com/polyml/polyml/blob/cebe545d2304d583f107d391fab41c270bd88d07/basis/FinalPolyML.sml#L1220

"
  structure Structures:
          sig
            val code = fn: structureVal -> CodeTree.codetree
            val contents = fn: structureVal -> nameSpace
           
"

contents

val PolyML_struct = (Option.valOf ((#lookupStruct PolyML.globalNameSpace) "PolyML"));
val PolyML_namespace = PolyML.NameSpace.Structures.contents PolyML_struct;


(#allStruct PolyML_namespace) ();

#1(ListPair.unzip ((#allStruct PolyML_namespace) ()));

    val foldl:
       ('a * 'b -> 'b) ->
         'b -> 'a list -> 'b

foldl (fn (a,b)=> (print_endl a; ()))
**)


fun myfor (f:'a->'b) (l:'a list) : unit = foldl (fn (a,b)=> (f a; ())) () l

fun showALL (prefix:string) (ns: PolyML.NameSpace.nameSpace) = (
let
  val lt = #1(ListPair.unzip ((#allType ns) ()));
  val l = #1(ListPair.unzip ((#allStruct ns) ())); (* mandatory *)
in
(*  print_endl (PolyML.makestring ns);*)
  print_endl (PolyML.makestring lt);
  myfor (
  fn a => (print_endl (prefix^a);
  (showALL (prefix^a^".") (PolyML.NameSpace.Structures.contents (Option.valOf ((#lookupStruct ns) a))  )); (* the recursive call*)
  
  ()
  )
  ) l
  (*PolyML.NameSpace.Structures.contents*)
end
);


(*
fun showALL (prefix:string) (ns: PolyML.NameSpace.nameSpace) = (
let
  val l = #1(ListPair.unzip ((#allStruct ns) ()));
in
  foldl (fn (a,b)=> (print_endl (prefix^a); ())) () l
  (*PolyML.NameSpace.Structures.contents*)
end
);
GOOD*)

(** GOOD!
showALL "|" (PolyML.globalNameSpace);
**)


(**  TASK: PRINT ALL CONTENT OF POLYML


(#allStruct PolyML.globalNameSpace) ();
("PolyML", ?),

mysigprint "PolyML";

**)

signature Monad =
sig
  type 'a t
  val return : 'a -> 'a t  (* eta *)
  val bind : 'a t -> ('a -> 'b t) -> 'b t
  (*
    id  ===  (fn x => (bind x return))
    
    
    'a := ('b t)
    bind : ('b t) t -> (('b t) -> 'b t) -> 'b t
    mu x = bind x id
  *)
end
;

signature MonadExtended =
sig
  include Monad
  val map : ('a -> 'b) -> ('a t -> 'b t)
  val join  : ('b t) t -> 'b t  (* mu *)
  (*
  
  map1 : ('a t -> 'b) -> ('a t t -> 'b t)
  map2 : ('a -> 'b t) -> ('a t -> 'b t t)
  bind at f := mu (map2 f at)
  
  
  return a := ...
  *)
end
;

functor Extend (M : Monad) : MonadExtended =
struct
  open M
  fun map f at = (bind at (return o f));
  fun join btt = (bind btt (fn bt => bt)); (* true? *)
end;


val optionreturn = SOME;
val optionbind = (fn v => fn f => case v of NONE => NONE | SOME x => f x);

(*val tt : bool option = SOME true;*)

structure optionMonad : Monad =
struct
  type 'a t = 'a option
  val return = optionreturn
  val bind = optionbind
end;

structure optionME = Extend(optionMonad);

(*structure optionME = Extend(structure M = optionMonad);

structure Combinator = COMBINATOR(structure L = List);
*)


val trueoo = (optionME.return (optionME.return true));

val test1 = optionME.join trueoo;

(**

val listreturn : 'a -> 'a list = (fn a => [a]);
val listbind : 'a list -> ('a -> 'b list) -> 'b list
 = (fn v => fn f => case v of NONE => NONE | SOME x => f x);

**)

val w = optionMonad.return 0;

(**)
*********************************)

fun main() = (
  print_endl "main_begin";
  (let
  in
    ()
  end) handle
    excErr msg => print ("Caught exception: " ^ msg ^ "\n");
  print_endl "main_end";
  ()
);

(*
signature ThmBase =
sig
  type Thm
  val stmt : Thm -> Stmt

  (* Inference rules' signatures: *)
  val cheat : Fm list -> Fm -> Thm
  val Weakening : Fm -> Thm -> Thm
  val Weak : Ctx -> Thm -> Thm
  val InCtx : Ctx -> Thm -> Thm
  val Ident : Fm -> Thm
  val Cut : Thm -> Thm -> Thm
  val ImplL : Thm -> Thm -> Thm
  val ImplR : Thm -> Thm
  val Or1R : Fm -> Thm -> Thm
  val Or2R : Fm -> Thm -> Thm
  val OrL : Thm -> Thm -> Thm
  val And1L : Fm -> Thm -> Thm
  val And2L : Fm -> Thm -> Thm
  val AndR : Thm -> Thm -> Thm
  val NegL : Fm -> Thm -> Thm
  val NegR : Thm -> Thm
  val ForaL : Fm -> Term -> Variable -> Thm -> Thm
  val ExisR : Fm -> Term -> Variable -> Thm -> Thm
  val ForaR : Fm -> Variable -> Variable -> Thm -> Thm
  val ExisL : Fm -> Variable -> Variable -> Thm -> Thm
  val SubDef : Variable -> Variable -> Variable -> Thm
  val SetDef : Variable -> Variable -> Thm

  val A0 : Variable -> Thm
  val MP : Thm -> Thm -> Thm
  val IffDef : Fm -> Fm -> Thm
  val EqDef : Variable -> Variable -> Thm
  val ComprAx : (Fm Bound) -> Thm
  val EpsIndAx : Term -> Thm
  val PowSetAx : Term -> Thm
  val PowDef : Variable -> Term -> Thm

  val show_proof : Thm -> unit; (* it shows IF it can *)
  val prf_show : Thm -> unit; (* it shows IF it can *)
end;

signature ThmWithPrf =
sig
  include ThmBase
  val prf : Thm -> Prf
  val derive : Prf -> Stmt
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
end;


signature THMS =
sig
  structure ThmBase:ThmBase
  structure ThmWithPrf:ThmWithPrf
end
  (*
  val q:Thm = (([],Top), Ccheat_prf ([],Bot));
  *)
(***
structure THMS:>THMS =
struct
...
end
; (*THMS*)
open THMS;
***)

*)

