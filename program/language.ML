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


