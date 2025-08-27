datatype Type =
  YVoid
| YUnit
| YBool
| YNat
| YChar
| YString
(*...*)
| YExpression of Type
| YList       of Type
(*| YFun        of Type*Type (*independent functiions*)*)
| YLBound     of Type
| YTyBound    of Type
(*=======*)
| YPi (*of Type makeDep*) of Family
| YSi (*of Type makeDep*) of Family
(*
and
  FamiliesOn =(*not good*)
    FamliesOn of Type (*type of type families??? "Fam YBool" is already very big! *)
*)
and
(*
  case ty of
  Family

datatype 
*)
(*
'Range makeDep =
   OnUnit of (unit -> 'Range)
|  OnBool of (bool -> 'Range)
(*...*)
|  OnPi   of ((*Type makeDep*) -> 'Range)
*)
DepFun =
   OnUnit of (unit -> Value)
|  OnBool of (bool -> Value)
(*...*)
|  OnPi   of Family * ((*Type makeDep*) -> Value)
and
Family =
   OnUnit of (unit -> Type)
|  OnBool of (bool -> Type)
(*...*)
|  OnPi   of Family -> ((*Type makeDep*) -> Type)
and
(*datatype*)
 Value =
  VStar
(*...*)
| depf of Value makeDep
(*| depp of ?*)
(*
| depf of ('a(*Reg.t*) -> Value)
*)
;
(*
type DepFun = Value makeDep;
type Family =  Type makeDep;
*)

(*
type 'A Fam = ((*'A Reg.t -> *)('A -> Type));
type 'A Fun = ('A -> Value);
fun ggg typeof : ('A Fun) -> ('A Fam) = (fn f => (fn a => typeof(f(a))));
(*(ggg typeof f)*)
*)



fun Fam_of_Fun (g:DepFun) : Family =
case g of
   OnUnit (f:unit -> Value) => OnUnit (fn x => typeof(f(x)))
|  OnBool (f:bool -> Value) => OnBool (fn x => typeof(f(x)))
(*...*)
|  OnPi  ((F:Family),(f:Pi_F -> Value)) => OnPi  (fn x => typeof(f(x)))
(*|  OnPi of Type makeDep*)
and
 typeof (va:Value) : Type =
  case va of
    VStar  => YUnit
  | depf f => YPi (Fam_of_Fun f)
and
  hj (F:Family) : ...
;

(*
"toType" can be implemented only via deep embedding, because of parametric polymorphism


*)


structure Pi 
struct
  add ()
  
end;




(*RegistredType*)

signature RegSig =
sig
  type 'a t
  val RChar  : Char t
  val RBool  : bool t (*temporarily bool, instead of Bool*)
(*val RNat   : Nat  t*)
  (*...*)
  (*
  val RFam   : 'a t -> ('a -> Type) t
  *)
  (*val RPi    :*)
  
  val toType : 'a t -> Type;
end;

structure Reg :> RegSig =
struct
  datatype 'a t =
    reg of Type;

  type 'a Reg_t = 'a t;(*local syntactic sugar*)

  val RChar : Char Reg_t = reg YChar;
  val RBool : bool Reg_t = reg YBool;
  (*...*)
  
  fun toType (rt : 'a t) : Type = (case rt of reg ty => ty)
  (*val RFam : *)  
  (*
  fun RFam (base:'a Reg_t) : ('a -> Type) Reg_t = reg (YFam (toType base));
  *)
end;
