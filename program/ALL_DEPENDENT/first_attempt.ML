
(*
datatype 'a Value =
   VUnit  of Unit
;

datatype SR =
  CC of SR Value
;
*)
datatype FirstTerms =
   HVUnit    of   Unit_Expression
|  HVBool    of   Bool_Expression
|  HVNat     of    Nat_Expression
|  HVChar    of   Char_Expression
|  HVString  of String_Expression
;

type LVariable = Variable;

datatype 'at LBound =
    LBind of LVariable * 'at
;
(**************
(*
Several "constructors of types" at work:
*)
(*
datatype ('f,'a) Terms =
(*   Unit0    of Unit
|*)
    Base of 'f
  | Current of 'a
  | StepExpression of ('f,'a Expression) Terms
  | StepLBound     of ('f,'a LBound    ) Terms
;
*)



datatype 'a Terms =
    Current of 'a
  | StepExpression of ('a Expression) Terms
  | StepLBound     of ('a LBound    ) Terms
;


(*
datatype Unit_Terms =
  UnitValue of Unit
| UnitTerms of Unit_Expression Terms
;
*)
(*  UnitValue of Unit *)
(*
datatype AllExp =
  First   of FirstTerms
| Higher  of AllExp Terms
;
*)
datatype AllExp = (* classified based on lowest type ; not cool at all*)
  lowUnit    of   Unit_Expression Terms
| lowBool    of   Bool_Expression Terms
| lowNat     of    Nat_Expression Terms
| lowChar    of   Char_Expression Terms
| lowString  of String_Expression Terms
;

(*

Not possible, since, will need type-parameter.

val Terms_depth_acc_ref : (int -> 'a Terms -> int) ref = ref (fn _ => (fn _ => 0)) ;
*)

(*
this is also not possible 

fun Terms_depth_acc (acc:int) (x:'a Terms) : int = (
  case x of
    Current        (qz:'a                 ) => acc
  | StepExpression (qz:'a Expression Terms) => (Terms_depth_acc_S1 (acc+1) qz)
  | StepLBound     (qz:'a LBound     Terms) => (Terms_depth_acc_S2 (acc+0) qz)
)
and
  Terms_depth_acc_S1 (acc:int) (x:'b Expression Terms) : int = (Terms_depth_acc acc x)
and
  Terms_depth_acc_S2 (acc:int) (x:'b LBound     Terms) : int = Terms_depth_acc acc x
;
*)

fun Terms_depth (x:'a Terms) : int = Terms_depth_acc 1 x;

fun AllExp_depth (q:AllExp) : int =
case q of
  lowUnit    (x:   Unit_Expression Terms) => Terms_depth x
| lowBool    (x:   Bool_Expression Terms) => Terms_depth x
| lowNat     (x:    Nat_Expression Terms) => Terms_depth x
| lowChar    (x:   Char_Expression Terms) => Terms_depth x
| lowString  (x: String_Expression Terms) => Terms_depth x
;

*************)

val    EEAsterisk = EQuote    EAsterisk;
val   EEEAsterisk = EQuote   EEAsterisk;
val  EEEEAsterisk = EQuote  EEEAsterisk;

(*
UnitValue Asterisk;
*)
(*
UnitTerms (Base EAsterisk);
UnitTerms (StepExpression (Base EEAsterisk));
UnitTerms (StepExpression (StepExpression (Base EEEAsterisk)));
*)
(****
datatype Value =
   VUnit    of Unit
|  VBool    of Bool
|  VNat     of Nat
|  VChar    of Char
|  VString  of String
|  VInject  of Value_Expre sion
****)


(*
datatype 'a Terms =
(*   Unit0    of Unit
|*)
    A of 'a  (*Injection, transparent*)
  | E of 'a Expression
and
  Unit_Terms =
    Unit1 of Unit_Expression
  | W     of Unit_Terms Terms (*must be transparent?*)
;
*)

(*
(EAsterisk:Unit_Expression);
(Unit1 EAsterisk:Unit_Terms);
(EEAsterisk:Unit_Expression_Expression);
(*(E EEAsterisk:Unit_Expression Terms);*)
*)
(*
datatype 'a BaseTerms =
   HVUnit    of   Unit_Expression
|  HVBool    of   Bool_Expression
|  HVNat     of    Nat_Expression
|  HVChar    of   Char_Expression
|  HVString  of String_Expression
|  hi of 'a
;

datatype Terms =
  CC of Terms BaseTerms
;
*)
(*
datatype Value =
   VUnit    of Unit
|  VBool    of Bool
|  VNat     of Nat
|  VChar    of Char
|  VString  of String
|  VInject  of Value_Expre sion
(*...*)
(*;*)
(*---*)

(** OK, but may be very misleading: *)
and Value_Expre =
   HVUnit    of   Unit_Expression 
|  HVBool    of   Bool_Expression
|  HVNat     of    Nat_Expression
|  HVChar    of   Char_Expression
|  HVString  of String_Expression
|  HVInject  of Value_Expre sion Expression
(*...*)
;

type Value_Expression = Value_Expre sion;
*)

(**)
(*| VValue   of Value*)
 
