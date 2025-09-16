(* Loading alphabet: *)
(*
PolyML.use "types/PreChar.ML";
*)

type pp_state =
{
  field_already_quoted   : bool,
  field_already_variable : bool,
  field_flag             : bool
};
val pp_init : pp_state = (*TEMPORARY HERE*)
{
  field_already_quoted   = false,
  field_already_variable = false,
  field_flag             = true
};



datatype 'a Id =
  id of 'a;

datatype ('a,'b) BinaryProduct_t =
  BinaryProduct_id of 'a * 'b;

 (*
     The amount of places reserved for arguments of a instructor is called a "valency".
     A constructor of zero valency is called a "constant constructor".
     An inductive type with only constant constructors is called a "scoped enumeration".
     (It is effectively the same as "enum class" from C++11.)
     It is called just "enumeration" or even "enum" for brevity.
     If a is an enumeration, then the type a_Expre of primitive expressions of 'a
     is equivalent to a. So to avoid the repetition of the code,
      the following polytype is introduced.
     The naming of the type variables:
     "'a_enum" means that it is expected to be an enumeration,
     "'a_expression" requires it to be an expression,
     "'a_expre"      requires it to be "semiexpression".
    *)

(*********************)



(*** DATATYPES ***)
(** 1) Enumerations **)

datatype 'a_enum Enumeration_Expre =
  numeral of 'a_enum
;
fun laremun (numeral x) = x;

(** 2) Unit **)

datatype Unit_t =
  Asterisk;

(* todo later: better(?) if
type Unit = unit;
*)

type Unit       = Unit_t;
type Unit_Expre = Unit Enumeration_Expre;


(** 3) Bool **)

type Bool_t = bool;


type Bool       = Bool_t;
type Bool_Expre = Bool Enumeration_Expre;


(*********************)
(** 4) Char **)
type Char_t     = char;

type Char       = Char_t;
type Char_Expre = Char_t Enumeration_Expre;

(*********************)

(** 5) Nat **)

datatype
  ('self) pNat =
    pZ
  | pS of 'self
;

datatype Nat_t =
  Nat_id of (Nat_t) pNat
;

(*********************)


(**** NO NEED ANYMORE, DUE TO EXTENSION OF THE STANDARD LIBRARY
structure Y =
struct
  open Y_Digit;
end
(* It is possible to import same-named structure: *)
structure Y =
struct
  open Y;
****)

(*  open Y_Digit;*)
(*  open PreChar;
*)
(******
  type Char       = MyChar.t
  type Char_Expre = MyChar.expre
******)
(*

This definition is different from others in the following sense:
constructors "Inject" are used trasparently: it is pretended that the type has all constructors
from the type which is being injected.
It is done in this way, because otherwise with each additional suffix "-Expression" the amount
of constructors would have grown parabolically: k, k+2, k+5, k+8, ... , k + (3m - 1), ... .

The idea is to pretend that code of this program is written a bit differently, without
actually writing lots of duplicating code for every possible amount of the suffix "-Expression".

There is no type xxxExpre in the theory of the proof assistant, it exists only in implementation.
Such invisible types and functions are called "transparent".
There are only simulated types in the theory: xxxExpression, xxxExpressionExpression, ... .
*)

(*
type 'Char_Expre erpxE_list_Expre =
  ('Char_Expre sion, 'Char_Expre erpxE_list_Expre sion) Pre_erpxE_list_Expre
;

type String   = Char_Expre erpxE_list_Expre sion;

type Variable_t = String Expression;
*)

(*****
========
SYNONYMS
========


******)


datatype ('AnyVariable, 'a_Expression) AnyBound_p =
    AnyBind of 'AnyVariable * 'a_Expression
;

(****)
(* TODO
datatype Small_Type_LBound_Expre =
   HSYLB
and
 'a_Expre erpxE_List_Expre =
  HL of ('a_Expre sion, 'a_Expre erpxE_List_Expre sion) List_p
and
  Family =
  Family_id of Class.Expression.TyBound
and
  ... | SYpPi of 'Family
;
*)
(****)
(*
For easier creation of datatypes' expressions, datatypes are given as polytypes
*)
datatype ('Col, 'Large_Col) Constructors =
  (**** Some basic programming-related constants of types: ****)
    U_WIP (** temporary "work in progress" type
              for debug purposes only **)
  (** storable: **)
  | UVoid (** It is implemented via structures. **)
  | UUnit
  | UBool
  | UNat
  | UChar
  | UString
  (*...*)
  | UCtx
  | UPrf
  | URestr
  (* etc... *)
  (** non-storable: **)
  | UStmt
  | UTheory (*?*)
  (*
  | SYpProp
  *)
  (* This is a type of variables, it will be obsolete(for the best) after implementation of De Bruijn indices.
  | SYVari of (*Small?*)Large_Type (* automatically labeled variables for each type. No implicit subtyping! *) (* [it will soon be obsolete!] *)
  *)

  (** NON-CONSTANT CONSTRUCTORS: **)
(* see above
  | SYpPi of 'Small_Type_LBound
  | SYpPi of 'Family
*)
  (** It is here instead of "Expr LBound", since range must be a small type, not a function. **)
  (**** Universes: (Assuming Tarski's axiom.) ****)
  | UUn of Nat_t (** A simple variant of implementation. ToDo: index type for universes. **)
  (** SYLarge_TypeTerms is a set-level type of terms of any particular conglomerate-level type. **)
(* LATER
  | SYpLarge_TypeTerms of Large_Col_Expre sion
*)

| UList          of 'Col
| UBinaryProduct of 'Col * 'Col
| UExpression    of 'Large_Col (** special case **)
;

(** for the "Set" universe, and for "Set.Expression" type **)
datatype ((*'Small_Type_LBound,*)
'Large_Col(*_Expression*), 'Small_Col(** ~'SELF **)
) Small_Col_p =
    SYpConstructor of ('Small_Col,'Large_Col) Constructors
  (** OBSOLETE
  | SYpList       of 'Small_Col
  | SYpExpression of 'Large_Col(*_Expression*)
  **)
  (** (1)
  There are TWO types for lists: one is for small collections, the other is for large collections.

  A type structure models a definable conglomerate.

  "SYpList of 'Small_Col" is because, for example, the list of proper classes is not a set?
  **)
  (** (2) "SYpExpression of 'Large_Col"
  is because, an expression is a syntactic object, so the collection of expressionsis at most countable, therefore definitely not a proper class.
  **)
  (**
  In order to avoid potential type duplications,
  like two lists for small and for large collections,
  there may be a function that determines at runtime,
  whether a type is small or large.
  **)
(*| SYFun        of Type*Type (*independent functiions*)*)
(*
  | SYpLBound     of Type
  | SYpTyBound    of Type
*)
;

datatype ('Large_Col, 'Small_Col(*,'LPredicate*)) Large_Col_p =
    (* no variables here! *)
    (* Terms of ? *)
  (** user-defined conglomerates: **)
(*todo
    ODef of 'LPredicate
*)
  (**  pre-defined conglomerates: **)
    OProp  (* (lam C, (C subset of { {} } ) ) , but may be better to keep underspecified *)
  (* size of OProp is unspecified *)
  | OSet (* contains all Small.Col if subtyping is enabled *)
  (* (lam C, (C set)), aka  ((lam C, exists Q, (C in Q) /\ (C nonempty))
  *)
  (* OSet has class size *)
  | OClass (* corresponds to predicate (lam C, Top) *)
  (* OClass has conglomerate size *)
  | OFamily (* OFamily has a big definition, see much later *)
  (* OFamily has conglomerate size *)
  (* OSubtype (TyBind (x,X) ) *)
  (*
  ('LPredicate, 'localPredicate) Large_Col_p
  | OSubtype of 'localPredicate
  *)
(*todo*)
  (**
  Any small coollection is (automatically) also a large collection:
  **)
  | OSmall of 'Small_Col (** OBSOLETE:
   it can be defined now.
  **)

  | OConstructor of ('Large_Col,'Large_Col) Constructors
(** OConstructor is used instead of repeating
small constructors.
"
  | OList        of 'Large_Col
  | OExpression  of 'Large_Col
  ...
"
This is done so the type of an expression
is immediately availible at any time and requires no
additional calculations.
**)
(**)
;



(* " PCheat_tree" *)
datatype
  ('Stmt, 'Prop_Expression, 'self, 'Ctx_Expression, 'Variable,'Theory_Expression,
  'Large_Obj_Expression,'Large_Type,'Class_Expression,'LVariable) Prf_p
 =
        PCheat_prf  of 'Stmt
  | PWeakening_prf  of 'Prop_Expression * 'self
  |      PWeak_prf  of    ('Ctx_Expression) * 'self
  |     PInCtx_prf  of    ('Ctx_Expression) * 'self
  |        PA0_prf  of 'Variable
  |        PS1_prf  of 'Theory_Expression * ('Ctx_Expression) * 'Prop_Expression * 'Large_Obj_Expression * 'Variable
  |     PCredo_prf  of 'self
  |     POmnis_prf  of 'self
  |    PHenkin_prf  of 'self

  |        PMP_prf  of        'self * 'self
  |     PIdent_prf  of 'Theory_Expression * 'Prop_Expression
  |       PCut_prf  of        'self * 'self

  |     PAnd1L_prf  of  'Prop_Expression * 'self
  |     PAnd2L_prf  of  'Prop_Expression * 'self
  |      PAndR_prf  of        'self * 'self

  |      POr1R_prf  of  'Prop_Expression * 'self
  |      POr2R_prf  of  'Prop_Expression * 'self
  |       POrL_prf  of        'self * 'self

  |     PImplL_prf  of        'self * 'self
  |     PImplR_prf  of        'self

  |      PNegL_prf  of  'Prop_Expression * 'self
  |      PNegR_prf  of        'self

  |     PForaL_prf  of  'Prop_Expression * 'Large_Obj_Expression    * 'Variable * 'self
  |     PExisR_prf  of  'Prop_Expression * 'Large_Obj_Expression    * 'Variable * 'self
  |     PForaR_prf  of  'Prop_Expression * 'Variable * 'Variable * 'Large_Type * 'self
  |     PExisL_prf  of  'Prop_Expression * 'Variable * 'Variable * 'Large_Type * 'self

  |   PComprAx_prf  of   ('LVariable, 'Prop_Expression) AnyBound_p
  |  PEpsIndAx_prf  of  'Class_Expression
  |  PPowSetAx_prf  of  'Class_Expression
  |     PEqDef_prf  of   'LVariable * 'LVariable
  |    PIffDef_prf  of  'Prop_Expression * 'Prop_Expression
  |    PSubDef_prf  of   'LVariable * 'LVariable  * 'LVariable
  |    PSetDef_prf  of   'LVariable * 'LVariable
  |    PPowDef_prf  of   'LVariable * 'Class_Expression
;


datatype ('Small_Col,'Class,'Ctx,'Theory,'Unit,'Bool,'String)  Small_Obj_p =
    SDpCtx        of    'Ctx
  | SDpTheory     of 'Theory
(* LATER
  | SDpPrf        of    'Prf
  | SDpRestr      of  'Restr
  | SDpStmt       of   'Stmt
*)
(* ?
  | SDpProp       of   'Prop
*)
  | SDpUnit       of    'Unit
  | SDpBool       of    'Bool
  | SDpString     of  'String

(**
Later, the universes will be added, but for now:
"SDpSmall_Col" just simply adds all small collections as small objects of type "OSet".
(because any small collections is required to be a set)
**)
  | SDpSmall_Col of 'Small_Col(* no modifictors *)
(*
  | SELarge_Type of 'Large_Type
*)
  (* Is SDpDec useful? *)
  | SDpDec       of 'Class * 'Small_Col
;
(**
(1)
  (smalltypeof (SDpSmall_Col so)) === OSet

(2)
  (typeof (VSmall (so:Small_Obj))) ===
    (OSmall (smalltypeof so))
**)

(************ OLDCODE , todo: update! *)
datatype
 ('Class, 'Prop, 'Family, 'Large_Col, 'Small_Obj) Large_Obj_p =
  (**** Arbitrary, potentially large objects: ****)
    VClass      of  'Class

  | VSmall_Obj  of  'Small_Obj
  | VProp       of  'Prop
  | VFamily     of  'Family
(* "Value" = "AnyTerm", except from itself and other either technical or paradox-risky things: conglomerates, simulations, encoder-decoders, quotations-antiquotations *)
(*
There are two typings:
1) Typing of a SetTerms with a SetTerms, such that their the valueation of judgment is set-theoretically true. ("(ta:tA)" |-> "for any (v:Variable->Class), F |- < v(ta) in v(tA) >" )

*)
  | VDec        of ('Class) * ('Large_Col)
(**
If a class "c" is indeed in the conglomerate "lo".
Then "VDec (c, li)" is a large object of a collection "li".
Otherwise, it is a default large object of a collection "li".
"VDec" "unmodels" "c" w.r.t. the model of a collection "li".
Therefore all large collections are required to be non-empty.

**)
;
(************)


(***)

datatype ((*'SetTerm, *)'Class, 'Class_Prop_Fn) Class_p =
  (** 'Class means 'self here **)
  (** An arbitrary class constant(for demo): **)
    Cpc
  (**===========TEMPORARY:=============**)(*it can be deleted later*)
  (** Class constructors, which are useful for formulating axioms, just built-in: **)
  | CpEmptySet
  (** The class of all sets: **)
  | CpSets
  (** Powerclass: **)
  | CpPower of 'Class
  (** Image of a functional class: **)
  | CpImage of ('Class * 'Class)
  (* etc *)
  (**===========PERMANENTLY:=============**)
  (** Class comprehension: **)
  | CpKappa of 'Class_Prop_Fn
  (* in this case, it is automatically assumed that type of the binding variable is OClass *)
(*CLam
  (** Lambda-abstraction: **)
  | CpLam   of Class_Expre sion LBound (* avoid using it, maybe delete it*)
*)
  (** Indefinite description: **)
  | CpEps   of 'Class_Prop_Fn
  (** Definite description: **)
  | CpIota  of 'Class_Prop_Fn
(*
  | CpEnc   of 'SetTerm
*)
;


(*
Large_Col            ===          Conglomerate
Large_Col_Expresaion === DefinableConglomerate
*)



datatype ('Large_Col,'Prop,'Stmt,'Class_Prop_Fn,'Class) Prop_p =
(** 'Prop means 'self here **)
  (**===========NECESSARY:=============**)
    PpBot
  | PpTop
  | PpNeg   of 'Prop
  | PpImpl  of 'Prop * 'Prop
  | PpIff   of 'Prop * 'Prop
  | PpAnd   of 'Prop * 'Prop
  | PpOr    of 'Prop * 'Prop
  (* Simple variant of quantifiers don't need a type.
     For them "Class" is assumed to be the type of the bound variable.
  | FSimpleFora of ('Class_Prop_Fn)
  | FSimpleExis of ('Class_Prop_Fn)
  *)
  | PpFora  of 'Large_Col * ('Class_Prop_Fn)
  | PpExis  of 'Large_Col * ('Class_Prop_Fn)
(** For quantifiers, "type of variable" must be stated explicitly for variable binding. **)
(*| FTruth   of ('Class * 'Class * 'Class) *)

  | PpIn    of 'Class * 'Class
  (** **)
  | PpIs    of 'Class * 'Class_Prop_Fn
  (**===========TEMPORARY:=============**)
  | PpEq    of 'Class * 'Class
  | PpSet   of 'Class
  | PpFunc  of 'Class
  | PpSub   of 'Class * 'Class
  (**==============META:================**)
  | PpTruth of 'Stmt  (** Other names: "Der", "True", etc **)
  (** Closure operator (it just bounds all variables as universal quantifier)**)
  | PpClosure of 'Prop
  | PpCF    of string (*temporary*)
;

datatype ('Theory, 'Ctx, 'Fm) Stmt_p =
    ApStmt  of 'Theory * 'Ctx * 'Fm
;

(* OBSOLETE?
datatype ('Fm_List) Ctx_p =
    XpCtx  of 'Fm_List
;
*)

datatype Theory_p =  (* todo: rename to (Theory_Expre sion)? *)
  (* Predefined constants: *)
    IpTau (** consistent, recursively axiomatizable foundational theory,
            it is being partially implemented, it is a metatheory of Fau  **)
  | IpFau (** completion of a foundational theory, not recursively axiomatizable **)
  | IpQau (** Robinson's arithmetic theory **)
  | IpWau (** arbitrary first order theory **)
;


datatype
  ('a,'self) List_p =
    LpNil
  | LpCons of 'a * 'self
;
(** For example, the usual list polytype can be defined this way:
"
datatype 'A List =
  L_tra of  ('A,'A List) List_p
;
"
**)
(*
datatype
  'Fm_List Ctx_p =
     Ctx_id  of 'Fm_List
;*)

(*
datatype Char_List =
  TCL of (Char, Char_List) List_p
and Char_List_Expre =
  HCL of (Char_Expre sion, Char_List_Expre sion) List_p
*)
(* Fm === Prop_Expression *)

(**
For the expression:
"Fm_LBound"            as "'Class_Prop_Fn"
"Large_Col_Expre sion" as "'Large_Col"
(i.e.  ==="Large_Type" as "'Large_Col")

"
Class_Prop_Fn_Expre =?= Fm_LBound
                    === (LVariable_t * Fm)
"
**)

type String_t = string; (* don't move it *)

datatype ('Class_Prop_Fn,'Large_Col) LPredicate_p =
  LPpDef of 'Class_Prop_Fn
| LPpEmb of 'Large_Col
;
(**

1)
type Class_Prop_Fn =
  (Class -> Prop);

2)
type Class_Prop_Fn_Expre =
  (Prop.Expression LBound);

3)
type Class_Prop_Fn_Expression_Expre =
  (Prop.Expression.Expre erpxE_LBound_Expre);

"predicate is a symbol that represents a property"

"proposition" === Prop
   "property" === Class_Prop_Fn
  "predicate" === Class_Prop_Fn_Expression

Inverse Polish notation is used for the naming of types.
**)

datatype
 'a_Expre erpxE_List_Expre =
  HL of
    ('a_Expre sion,
     'a_Expre erpxE_List_Expre sion) List_p
(* cut
and
  'a List =
  List_id of ('a, 'a List) List_p
*)
(*cut
and Char_List =
  Char_List_id of (Char.t,Char_List.t) List_p
*)
(* it creates problems
and Char_List_Expre =
  Char_List_Expre_id of Char_Expre erpxE_List_Expre
*)
(*
Is it needed?
and Char_List_Expression =
  Char_List_Expression_id of Char_Expre erpxE_List_Expre sion
*)
(*  HCL of Char_Expre erpxE_List_Expre *)
(**
    (LVariable_Expre sion) * (Prop_Expre sion)
**)
and 'a_Expression LBound_t =
  LBound_id of
    (LVariable_t, 'a_Expression) AnyBound_p
and 'a_Expression_Expre erpxE_LBound_Expre =
  HLB of
    (LVariable_Expre sion, 'a_Expression_Expre sion) AnyBound_p
and 'a_Expression TyBound_t =
  TyBound_id of
    (TyVariable_t, 'a_Expression) AnyBound_p
and 'a_Expression_Expre erpxE_TyBound_Expre =
  HTyB of
    (TyVariable_Expre sion, 'a_Expression_Expre sion) AnyBound_p
(*
and TyPredicate_Expre =
  HYD of
    (Prop_Expre sion Expre erpxE_LBound_Expre sion,
     Large_Col_Expre sion) TyPredicate_p
*)
(* STOP. Try "LPredicate_Expre". Why? *)
and LPredicate_t =
  LPredicate_id of
    (
       Prop_Expre sion LBound_t,
       Large_Col_Expre sion
    ) LPredicate_p
(**)
and LPredicate_Expre =
  HLD of
    (Prop_Expre sion expre erpxE_LBound_Expre sion,
                   Large_Col_Expre sion expre sion) LPredicate_p
  (** === ((Prop_Expre sion) LBound) **)
and Class_Expre =
  HC of
    (  (*SetTerm_Expre sion,*)
           Class_Expre sion,
      LPredicate_t (** LPredicate_Expre sion **)
    ) Class_p
(**
Ideologically,
"LPredicate_t === (Class_Prop_Fn_Expression)", but
"LPredicate_Expre" must be something different than
"Class_Prop_Fn_Expression expre", since the binding of a variable must be treated in a special way.


**)
and Prop_Expre =  (* Fm = Prop.Expression *)
  HP of
    (
       Large_Col_Expre sion,
            Prop_Expre sion,
            Stmt_Expre sion,
      LPredicate_t (** LPredicate_Expre sion **),
           Class_Expre sion
    ) Prop_p
(*
 ('Large_Col,'Prop,'Stmt,'Class_Prop_Fn,'Class) Prop_p
and Small_Type =
  Small_Type_id of (Small_Type LBound, Large_Type, Small_Type) Small_Col_p
and Large_Type =
  Large_Type_id of (LPredicate_t) Large_Col_p
and Large_Col =
  Large_Col_id of (LPredicate_t) Large_Col_p
*)
and Small_Col_Expre =
  HSI of
    ((*Small_Type_LBound_Expre sion,*)
       Large_Col_Expre sion,
       Small_Col_Expre sion) Small_Col_p
and Large_Col_Expre =
  HLI of (*(LPredicate_Expre sion)*)
      (*(Small_Col_Expre sion) Large_Col_p*)
      (Large_Col_Expre sion,
       Small_Col_Expre sion) Large_Col_p(*
and Small_Type =(*temp*)
and Fm =
  Fm_id of
and Fm_Expression = Prop_Expre sion expre sion
*)
(* The following cannot be defined without defining Theory.
and Stmt =
  (*HA of (Theory_Expre sion,Ctx_Expre sion,Fm_Expre sion) pStmt*)
  HA of (Theory,Ctx,Prop_Expre sion) pStmt
*)
(*
and SetTerm_Expre =
  HS of ((*Small_Type(*_Expre sion*),*)Class_Expre sion, Ctx_Expre sion, Theory_Expre sion) pSetTerm
*)
and Stmt_Expre =
  (*HA of (Theory_Expre sion,Ctx_Expre sion,Fm_Expre sion) pStmt*)
  HA of (Theory_Expre sion,Ctx_Expre sion,Prop_Expre sion expre sion) Stmt_p
and Theory_Expre =
  HI of Theory_p
and
  Prf =
  Prf_id  of (Stmt_Expre sion(*!*), Prop_Expre sion,
    Prf, Ctx_Expre sion, Variable_t, Theory_Expre sion,
    Large_Obj_Expre sion, (*Large_Type*)Large_Col_Expre sion, Class_Expre sion, LVariable_t) Prf_p
(* If neccessary:
and
  Prf_Expre
  Prf_Expre_id of (Stmt_Expre sion, Prop_Expre sion expre sion,
  Prf_Expre sion,
  Ctx_Expre sion expre sion, Variable_Expre sion, Theory_Expre sion expre sion,
   Large_Obj_Expre sion, Large_Col_Expre sion,
   Class_Expre sion expre sion, LVariable_Expre sion) Prf_p
*)
(*
???and Ctx_Expre =
  HX of pCtx
*)
(*------------------*)
(* LATER!
and 'q expressionT =
 Expn of 'q expre sion
*)
(*****************************  Fm = Prop_Expression
and Fm =
  Fm_id of Prop_Expre sion
and Fm_Expre =
  HF of Fm expre sion
******************************)
(*cut
and Ctx =
  Ctx_id of Fm List
*)
(*
and Ctx_Expre =
  HX of Fm_Expre erpxE_List_Expre sion
*)
(* OR better *)
and Ctx_Expre = (* transparent version *)
  Ctx_Expre_id of Prop_Expre sion expre erpxE_List_Expre (*= Fm_Expre erpxE_List_Expre *)
and Ctx =
  XCtx of Prop_Expre sion list
(*
and Ctx =
  XCtx of
*)
(**)
(*+++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++*)
(** good, but use the one which is is above.
datatype
  'A_expre erpxE_list_Expre = (*transparent*)
    HNil
  | HCons of ('A_expre sion) * ('A_expre erpxE_list_Expre sion)
*)
(*
and
  Char = char
and
  Char_Expre = char
*)
and
(*
Instead of it the one from the standard library is used:
  String =
    String_id of Char List
and
"type String = string;"
*)
  String_Expre  = (* transparent version *)
    SH_id of Char_Expre erpxE_List_Expre
(*
and
  String_Expre  = (* visible version *)
    HS of Char_Expre erpxE_List_Expre sion
*)
(*
type String_Expre = ?
local
  type String_Expre = Char_Expre erpxE_List_Expre
in
*)
(**
(wild) idea:
and
  El =
     El_id of Large_Col
and
  El_Expre =
    HEl of String * (Large_Col_Expre sion)
and
  El_Expression_Expre =
    HEEl of (String_Expre sion)
            * (Large_Col_Expre sion Expre sion)
**)
and
  Variable_t =
     Name of String_t(*String_Expre sion*)
and
  Variable_Expre =
    HName of String_Expre sion
    (*String_Expre sion expre sion*)
and
  LVariable_t =
    LVariable_id of Variable_t
and
  LVariable_Expre =
    LVariable_Expre_id of Variable_Expre
and
  TyVariable_t =
    TyVariable_id of Variable_t * (Large_Col_Expre sion)
and
  TyVariable_Expre =
    HTyV of (Variable_Expre sion) * (Large_Col_Expre sion expre sion)
and
  'a_expre sion = (** Type that adds variables and delayed computations. **)
  (*Variable: (EVar "х") represents (x:'a expression)*)
    EVar    of Variable_t(* Variables for expressions! (not for 'a). *)
  (* Transparent injection of expressions 'a *)
  | EInject of 'a_expre (* It injects all constants of the type 'a_Expre. *)
  | ELazy   of 'a_expre sion expre sion
  | EVal    of Large_Obj_Expre sion
and (* The type of semiexpression of the type of expressions of type 'a. *)
(** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_expression expre =
 (* This polytype must be a transformation of expre polytype, except for EVal. *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
    HVar    of  Variable_Expre sion
  | HInject of 'a_expression (*Expre sion*) (*transparent?*)
  | HLazy   of 'a_expression expre sion expre sion
  (* this is optional:
 "| newHVal       of Value_Expre sion", but is an overcomplication
  *)
and Large_Obj_Expre = (* = Half of Value*)
    HLR of
         (Class_Expre sion,
           Prop_Expre sion,
         Family_Expre sion,
      Large_Col_Expre sion,
      Small_Obj_Expre sion) Large_Obj_p
and
  Small_Obj_Expre =
    HSR of
      (Small_Col_Expre sion,
           Class_Expre sion,
             Ctx_Expre sion,
          Theory_Expre sion,
            Unit_Expre sion,
            Bool_Expre sion,
          String_Expre sion) Small_Obj_p
and Family_Expre =
    FE_Id (* example: the identity class-function *)
and
  (** Type of substitutions: (it is not part of the language) **)
  Restr_t =
     RSubst of Variable_t * Large_Obj_Expre sion
and
  Restr_Expre =
    HRSubst of (Variable_Expre sion)
               * (Large_Obj_Expre sion expre sion)
;
(*
  Value === Large.Obj.Expression

  (Variable_Expre sion) * (Value_Expre sion)
*)

(*
type 'at LBound_t = (LVariable, 'at) AnyBound_p;
*)

(************)

(* Formulas *)
type Fm       = Prop_Expre sion;
type Fm_Expre = Prop_Expre sion expre; (* Fm_Expre = Fm expre; *)
fun Fm_id f = f;

(*todo?
(* Contexts *)
type Ctx         = Fm list;
type Ctx_Expre   = Fm_Expre erpxE_List_Expre;
val XCtx l = l;
*)

(************)

(*
type TyVariable_t = Variable_t * ((*Large_Type*)Large_Col_Expre sion);

datatype 'at TyBound =
 TyBind of TyVariable_t * 'at;

type BOUND = TyVariable_t list;
type TYPEDVARLIST = BOUND;

(*open Y.common_Expre;*)
*)

(*-----------------------------*)
type   Variable = Variable_t;
type Large_Type_t = Large_Col_Expre sion;
(**0
type TyVariable_t = Variable * Large_Type_t;

datatype 'at TyBound =
  TyBind of TyVariable_t * 'at;
0**)
type TyVariable = TyVariable_t;
type 'a_Expression TyBound = 'a_Expression TyBound_t;


(*

and 'a_Expression TyBound_t =
  TyBound_id of
    (TyVariable_t, 'a_Expression) TyBound_p
and 'a_Expression_Expre erpxE_LBound_Expre =
  HLB of
    (TyVariable_Expre sion, 'a_Expression_Expre sion) TyBound_p
*)

type BOUND = TyVariable_t list;
type TYPEDVARLIST = BOUND;

(** Ideas:

"Large.Obj.Variable" ~~~
~~~ "Variable" or "TyVariable"? Neither!

"Class.Variable" ~~~ "LVariable"
A variable must remember its type.

**)

type ('s, 'a) lens = {
  field_get : 's -> 'a,
  field_set : 'a -> 's -> 's
}

(****
type pp_state =
{
  field_already_quoted   : bool,
  field_already_variable : bool
(*
  field_cur   : Nat.t,
  field_bound : BOUND,
  field_cnt   : int
  field_Value_dstr_st : (Value -> string) ref
*)
};
*****)



type isFree_state =
{
  field_bovar : BOUND,
  field_x:TyVariable_t,
  field_aqtcnt:Nat_t
};

type ss_state =
{
  field_acc   : TYPEDVARLIST,
  field_rl    : Restr_t list,
  field_aqtcnt: Nat_t
};

type 'a CongSpec =
{
  field_a        : (*Large_Type*)Large_Col_Expre sion,
  field_a_isFree : isFree_state -> 'a -> bool,
  field_conve    : Large_Obj_Expre sion        -> 'a,
  field_ko       : Variable_t     -> 'a
};

(*
   type String_Expression = String.Expression;
*)

(*
type Variable_t = String.Expression;
*)
(**

type Variable_Expression = Variable.Expression.t;

**)

(**********************************************************************)

(*** SIGNATURES ***)
(* obsolete *)

signature Type_Base_0 =
sig
  type t
  type Expre
  val small_type_opt : Small_Col_Expre sion option;
  val large_type     : Large_Col_Expre sion;
end;

signature Type_Base_1 =
sig
  include Type_Base_0
  val dstr_ref : (pp_state -> t -> string) ref
  val dstr     : (pp_state -> t -> string)
  val Expre_dstr_ref : (pp_state -> t -> string) ref
  val Expre_dstr     : (pp_state -> t -> string)
end;

signature Type_Base = Type_Base_1;

(*
signature Type_Base =
sig
  type t
  type Expre
  val dstr_ref : (pp_state -> t -> string) ref
  val dstr     : (pp_state -> t -> string)
end;
*)


(*** FUNCTORS ***)


(**
This functor means "add default display template".

Functor Display adds function of printing which calls the reference, later to be defined. (Not in this file.)
**)
(*
functor ExpreDisplay (A:Type_Base_0) (*: Type_Base*)  =
struct
  open A;
  val dstr_ref : (pp_state -> A.t -> string) ref = ref blank;
  fun dstr       pp a  = !dstr_ref pp a;
end;
*)
functor Display (A:Type_Base_0) (*: Type_Base*)  =
struct
  open A;

  val dstr_ref : (pp_state -> A.t -> string) ref = ref blank;
  fun dstr       pp a  = !dstr_ref pp a;
  
  val Expre_dstr_ref  : (pp_state -> A.Expre -> string) ref = ref blank;
  fun Expre_dstr pp ah = !Expre_dstr_ref pp ah;
  (* todo  *)
  fun show (*ppst*) x = print_endl (dstr pp_init x);
  (**)
end;

functor Enumeration (
    type E
    (*val tyconst : Small_Col_Expre sion*)
    val small_type_opt : Small_Col_Expre sion option;
    val large_type     : Large_Col_Expre sion;
  ) : Type_Base_0 = Display(
struct
  type t     = E;
  type Expre = E Enumeration_Expre;
(*obsolete
  val small_type_opt = SOME tyconst;
  val large_type     = (EInject (HLI (OSmall tyconst)));
*)
  val small_type_opt = small_type_opt;
  val large_type     = large_type;
end);

(* reminder
  val general_Char_Expression_dstr_ref : (pp_state->(Char.Expre sion)->string) ref =
  ref blank;
*)

functor List (A:Type_Base_0) (*: Type_Base*) = Display(
struct
  type t     = A.t list;
  type Expre = A.Expre erpxE_List_Expre;
  (** The following is problematic due to size issues:"
  val a1 : Small_Col_Expre sion =
    (EInject (HSI (SYpList A.typ)));
  val a2 : Large_Col_Expre sion =
    (EInject (HLI (OSmall a1)));
  val small_type = a2;
  "**)
  val small_type_opt =
    Option.map
      (fn x => (EInject (HSI (SYpConstructor (UList x)))))
      A.small_type_opt
    ;
  val large_type     =
    (EInject (HLI (OConstructor (UList A.large_type))));
end);

functor Expre (A:Type_Base_0) =
struct
  type t     = A.Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr       pp a  = !dstr_ref pp a;
end;

functor Expression (A:Type_Base_0) (*: Type_Base*) = Display(
struct
  type t     = A.Expre sion      ;
  type Expre = A.Expre sion expre;

  fun mktyp ty = (SYpConstructor (UExpression ty));


  val small_type = (** special case: A.large_type is used **)
    (EInject (HSI (SYpConstructor (UExpression A.large_type))));
  val small_type_opt = SOME small_type;


  val large_type =
    (EInject (HLI (OConstructor (UExpression A.large_type))));
  (** OR
  val large_type =
    (EInject (HLI (OSmall small_type)));
  **)
end);

(* no need in
type ('a, 'b) BinaryProduct_p = 'a * 'b;
*)

(** OK, but types may not be obvious: "
functor BinaryProduct
                      (
                       structure A:Type_Base_0
                       structure B:Type_Base_0
                      ) (*: Type_Base*) = Display(
struct
  type t     = A.t * B.t;
  type Expre = (A.Expre sion) * (B.Expre sion);
end);
"
Avoid using BinaryProduct for the types which are needed for the initial definitions.
**)
functor BinaryProduct
                      (
                       structure A:Type_Base_0
                       structure B:Type_Base_0
                      ) = Display(
struct
  type t     =  A.t           *  B.t;
  type Expre = (A.Expre sion) * (B.Expre sion);
  val small_type_opt =
    Option_map_pair
    (fn p =>
      (EInject
        (HSI (SYpConstructor (UBinaryProduct p)))
      )
    )
    (A.small_type_opt,B.small_type_opt);
  val large_type =
    (EInject (HLI (
      OConstructor (UBinaryProduct (A.large_type,B.large_type))
    )));
end);



functor Fn
                      (
                       structure A:Type_Base_0
                       structure B:Type_Base_0
                      ) (*: Type_Base*) = Display(
struct
  type t     = A.t -> B.t;
  type Expre = Variable * (B.Expre sion);
  val small_type_opt =
    SOME (EInject (HSI (SYpConstructor U_WIP)));(*TODO*)
  val large_type     =
         (EInject (HLI (  OConstructor U_WIP)));(*TODO*)
end);

(** see below. OLD CODE)
functor LBound
                      (
                       (*structure A:Type_Base_0*)
                       structure B_Expression:Type_Base_0
                      ) (*: Type_Base*) = Display(
struct
(*
  type t     = LVariable * (B.Expre sion);
  type Expre = (LVariable_Expre sion) * (B.Expre sion expre sion);
*)
  type t     = B_Expression.t           LBound_t;
  type Expre = B_Expression.Expre erpxE_LBound_Expre;
  val small_type_opt =
    SOME (EInject (HSI (SYpConstructor U_WIP)));(*TODO*)
  val large_type     =
         (EInject (HLI (  OConstructor U_WIP)));(*TODO*)
end);
*)
type 'B_Expression LBound = 'B_Expression LBound_t;

(**********
functor TyBound
                      (
                       structure A:Type_Base_0
                       structure B:Type_Base_0
                      ) (*: Type_Base*) = Display(
struct
  type t     =  TyVariable             * (B.Expre sion);
  type Expre = (TyVariable_Expre sion) * (B.Expre sion expre sion);
end);
**********)
(**)

(*
(*data*)
type ('a, 'b) Fn       = ('a->'b);
type ('a option, 'b) Fn_Expre = ('a->'b);
*)
(*datatype () Class_Prop_Fn_p =*)

(*** STRUCTURES ***)

(*********************)
(*
The following is _not_ a type structure:
*)
structure Empty = struct end;


(*** TYPE STRUCTURES ***)
(*********************)

signature VoidSig =
sig
  eqtype t
  (** unrelated:
  "val exfalso : t -> 'a"
  **)
end;

structure PreVoid :> VoidSig =
struct
  type t = unit;
end;

structure Void_Base =
  Enumeration(
    type E = PreVoid.t;
    val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UVoid)));
    val large_type     =
           (EInject (HLI (  OConstructor UVoid)));
  );

structure Void =
struct
  open Void_Base;
end;
type Void = Void.t;

(*********************)

structure Nonstorable =
struct
  open Void_Base;
end;
type Nonstorable = Nonstorable.t;


(*********************)

structure Unit_Base (*: Type_Base_0 *) =
  Enumeration(
    type E = Unit_t
    val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UUnit)));
    val large_type     =
           (EInject (HLI (  OConstructor UUnit)));
  );

structure Unit_Expression_Base            = Expression(Unit_Base);
structure Unit_Expression_Expression_Base = Expression(Unit_Expression_Base);
structure Unit_Expression_Expression_Expression_Base =
  Expression(Unit_Expression_Expression_Base);
structure Unit_Expression_Expression_Expression_Expression_Base =
  Expression(Unit_Expression_Expression_Expression_Base);
structure Unit =
struct
  (*open Unit;*) (* local library *)
  (*structure Q = Display(Unit_Base); open Q;*)
  open Unit_Base;
  structure Expression =
  struct
    open Unit_Expression_Base
    structure Expression =
    struct
      open Unit_Expression_Expression_Base

  structure Expression =
  struct
    open Unit_Expression_Expression_Expression_Base
    structure Expression =
    struct
      open Unit_Expression_Expression_Expression_Expression_Base
    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;

    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;
end;
type Unit = Unit.t;

(*********************)

structure Bool_Base (*: Type_Base_0 *) =
  Enumeration(
    type E = Bool_t
    val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UBool)));
    val large_type     =
           (EInject (HLI (  OConstructor UBool)));
  );

structure Bool_Expression_Base            = Expression(Bool_Base);
structure Bool_Expression_Expression_Base = Expression(Bool_Expression_Base);
structure Bool_Expression_Expression_Expression_Base =
  Expression(Bool_Expression_Expression_Base);
structure Bool_Expression_Expression_Expression_Expression_Base =
  Expression(Bool_Expression_Expression_Expression_Base);
structure Bool =
struct
  open Bool; (* from the standard library *)
  (*structure Q = Display(Bool_Base); open Q;*)
  open Bool_Base;
  structure Expression =
  struct
    open Bool_Expression_Base
    structure Expression =
    struct
      open Bool_Expression_Expression_Base
      structure Expression =
      struct
        open Bool_Expression_Expression_Expression_Base
        structure Expression =
        struct
          open Bool_Expression_Expression_Expression_Expression_Base
        end;
        type Expression = Expression.t;
      end;
      type Expression = Expression.t;
    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;
end;
type Bool = Bool.t;
(*  structure Expression = A.Expression;*)
type Bool_Expression = Bool.Expression.t

(*********************)
(* reminder:
datatype
  ('self) pNat =
    pZ
  | pS of 'self
;

datatype Nat_t =
  Nat_id of (Nat_t) pNat
;
*)

datatype Nat_Expre =
  HN of (Nat_Expre sion) pNat
;

structure Nat_Base (*: Type_Base_0 *) = Display(
struct
  type t     = Nat_t;
  type Expre = Nat_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UNat)));
  val large_type     =
           (EInject (HLI (  OConstructor UNat)));
end);

structure Nat_Expression_Base            = Expression(Nat_Base);
structure Nat_Expression_Expression_Base = Expression(Nat_Expression_Base);
structure Nat_Expression_Expression_Expression_Base =
  Expression(Nat_Expression_Expression_Base);
structure Nat_Expression_Expression_Expression_Expression_Base =
  Expression(Nat_Expression_Expression_Expression_Base);
structure Nat =
struct
  (*open Nat;*) (* local library *)
  (*structure Q = Display(Nat_Base); open Q;*)
  open Nat_Base;
  structure Expression =
  struct
    open Nat_Expression_Base
    structure Expression =
    struct
      open Nat_Expression_Expression_Base;
      structure Expression =
      struct
        open Nat_Expression_Expression_Expression_Base
        structure Expression =
        struct
          open Nat_Expression_Expression_Expression_Expression_Base
        end;
        type Expression = Expression.t;
      end;
      type Expression = Expression.t;
    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;
end;
type Nat = Nat.t;



(*********************)

structure Char_Base (*: Type_Base_0 *) = Display(
struct
  type t     = Char_t;
  type Expre = Char_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UChar)));
  val large_type     =
           (EInject (HLI (  OConstructor UChar)));
end);

structure Char_List_Base            = List(Char_Base);
structure Char_Expression_Base      = Expression(Char_Base);
structure Char_List_Expression_Base = Expression(Char_List_Base);
(*...*)

structure Char =
struct
  open Char; (* structure from the standard library *)
  (* structure Q = Display(Char_Base); open Q; *)
  open Char_Base;
  structure List =
  struct
    open Char_List_Base;
    structure Expression =
    struct
       open Char_List_Expression_Base
    end;
    type Expression = Expression.t;
  end;
  type List = List.t;
  structure Expression =
  struct
     open Char_Expression_Base
  end;
  type Expression = Expression.t;
end;
type Char = Char.t;

(*********************)

structure String_Base (*: Type_Base_0*) = Display(
struct
  type t     = String_t;
  type Expre = String_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UString)));
  val large_type     =
           (EInject (HLI (  OConstructor UString)));
end);

structure String_Expression_Base = Expression(String_Base);
structure String_Expression_Expression_Base = Expression(String_Expression_Base);

structure String =
struct
  open String; (* structure from the standard library *)
  open String_Base;
(*  structure Expression_Base = Expression(String_Base); *)
  structure Expression =
  struct
    open String_Expression_Base;
    structure Expression =
    struct
      open String_Expression_Expression_Base;
    end;
  end;
  type Expression = Expression.t;
end;
type String = String.t;

(*********************)

structure Variable_Base (*: Type_Base_0*) = Display(
struct
  type t     = Variable_t;
  type Expre = Variable_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);

structure Variable_Expression_Base = Expression(Variable_Base);
structure Variable_Expression_Expression_Base = Expression(Variable_Expression_Base);

structure Variable =
struct
  (* structure Q = Display(Variable_Base); open Q; *)
  open Variable_Base;
  structure Expression =
  struct
    open Variable_Expression_Base;
    structure Expression =
    struct
      open Variable_Expression_Expression_Base;
    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;
end;
type Variable = Variable.t;

(*********************)

structure LVariable_Base (*: Type_Base_0*) = Display(
struct
  type t     = LVariable_t;
  type Expre = LVariable_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);

structure LVariable_Expression_Base = Expression(LVariable_Base);
structure LVariable_Expression_Expression_Base = Expression(LVariable_Expression_Base);

structure LVariable =
struct
  open LVariable_Base;
  structure Expression =
  struct
    open LVariable_Expression_Base;
    structure Expression =
    struct
      open LVariable_Expression_Expression_Base;
    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;
end;
type LVariable = LVariable.t;


(*********************)

structure Small_Col_Base = Display(
struct
  type t     = Void.t(**todo: Small_Col_t**);
  type Expre = Small_Col_Expre;
  val small_type_opt = NONE;
  val large_type     =
           (EInject (HLI ( OSet ) ) );
end);

structure Small_Col_Expression_Base = Expression(Small_Col_Base);

structure Small_Col =
struct
  open Small_Col_Base;
  structure Expression =
  struct
    open Small_Col_Expression_Base;
  end;
  type Expression = Expression.t;
end;
(** it is a unit anyway
"type Small_Col = Small_Col.t;"
**)
(** Substructure: **)
structure Small_Type = Small_Col.Expression;
type Small_Type = Small_Type.t;

(*********************)

structure Large_Col_Base = Display(
struct
  type t     = Nonstorable;(** not possible to implement **)
  type Expre = Large_Col_Expre;
  val small_type_opt = NONE;
  val large_type     = (**SIC! must be "NONE"! *)
           (EInject (HLI (  OConstructor U_WIP)));
end);

structure Large_Col_Expression_Base = Expression(Large_Col_Base);

structure Large_Col =
struct
  open Large_Col_Base;
  structure Expression =
  struct
    open Large_Col_Expression_Base;
  end;
  type Expression = Expression.t;
end;
(* it is a unit anyway
type Large_Col = Large_Col.t;
*)
(** Substructure: **)
structure Large_Type = Large_Col.Expression;
(*DUB type Large_Type = Large_Type.t; *)

(*********************)

(** OBSOLETE
The following attempt of definition is probleatic:
1) it requires simultaneous definition of
   structures TyVariable and Large_Type,
   which is either impossible or diffucult.
2) The second downside is that it enforces the use
   of a BinaryProduct, instead of its synonyms.

Solution: make a structure on top of TyVariable_t instead.

"
structure TyVariable_Base = BinaryProduct(
  structure A = Variable
  structure B = Large_Type (**a.k.a."Large_Col.Expression"**)
);
"
**)
structure TyVariable_Base = Display(
struct
  type t     = TyVariable_t;
  type Expre = TyVariable_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);

structure TyVariable =
struct
  open TyVariable_Base;
end;
type TyVariable = TyVariable.t;


(*********************)

(** obsolete:
functor LBound_Base (B:Type_Base_0) =
  BinaryProduct(structure A = LVariable structure B = B);
**)
functor LBound_Base (B_Expression:Type_Base_0) = Display(
struct
  type t     = B_Expression.t LBound;
  type Expre = B_Expression.Expre erpxE_LBound_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);
type 'B_Expression LBound = 'B_Expression LBound_t;

functor LBound (B_Expression:Type_Base_0) =
struct
  structure B_LBound_Base = LBound_Base(B_Expression);
  open B_LBound_Base;

  (** The following must be done for structures individually:
  structure Expression =
  struct
    open B_LBound_Expression_Base;
  end;
  type Expression = Expression.t;
  **)
end;
(**
The foollowing definition is, unfortunately, impossible:
"type B.LBound = B.LBound.t;", because
LBound here is a functor, and not a structure.
**)

(*********************)
(** obsolete
functor TyBound_Base (B:Type_Base_0) =
  BinaryProduct(structure A = TyVariable structure B = B);
**)
functor TyBound_Base (B_Expression:Type_Base_0) = Display(
struct
  type t     = B_Expression.t TyBound;
  type Expre = B_Expression.Expre erpxE_TyBound_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);


functor TyBound (B_Expression:Type_Base_0) =
struct
  structure B_Expression_TyBound_Base = TyBound_Base(B_Expression);
  open B_Expression_TyBound_Base;
 end;

(*********************)
(*
structure Variable =
struct
  type t     = Variable;(*todo?*)
  type Expre = Large_Col_Expre;
  val
end;
*)
(*structure Unit_Expression_Base            = Expression(Unit_Base);*)

(*********************)


structure Prop_Base (*: Type_Base_0 *) = Display(
struct
  type     t = Void.t;(** todo? **)
  type Expre = Prop_Expre;
  val small_type_opt = NONE;
  val large_type     = (**NONE!?**)
           (EInject (HLI (  OConstructor U_WIP)));
end);


structure Prop_Expression_Base = Expression(Prop_Base);

structure Prop_Expression_Expression_Base = Expression(Prop_Expression_Base);

structure Prop_Expression_List_Base = List(Prop_Expression_Base);
structure Prop_Expression_List_Expression_Base = Expression(Prop_Expression_List_Base);

structure Prop_Expression_LBound_Base = LBound(Prop_Expression_Base);

structure Prop =
struct
  open Prop_Base;
  
  (** Experimental: **)
  (** LATER **
  structure Expre =
  struct
    (*open Prop_Expre_Base;*)
    structure Sion =
    struct
    (*...*)
    end;
  end;
  structure Expression' = Expre.Sion;
  ****)
  
  structure Expression =
  struct
    open Prop_Expression_Base;

    structure Expression =
    struct
      open Prop_Expression_Expression_Base;

    end;
    type Expression = Expression.t;


    structure List =
    struct
      open Prop_Expression_List_Base;

      structure Expression =
      struct
        open Prop_Expression_List_Expression_Base
      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

    structure LBound =
    struct
      open Prop_Expression_LBound_Base;
    end;
    type LBound = LBound.t;

  end;
  type Expression = Expression.t;

end;
type Prop = Prop.t;

type 'b expression = 'b expre sion;


(*********************)

structure Class_Base (*: Type_Base_0 *) = Display(
struct
  type     t = Nonstorable.t;(** not possible to implement **)
  type Expre = Class_Expre;
  val small_type_opt = NONE;
  val large_type     = (EInject (HLI OClass));
end);


structure Class_Expression_Base = Expression(Class_Base);
structure Class_Expression_Expression_Base = Expression(Class_Expression_Base);

structure Class_Expression_List_Base = List(Class_Expression_Base);
structure Class_Expression_List_Expression_Base = Expression(Class_Expression_List_Base);


structure Class_LBound  =  LBound(Class_Base);
structure Class_TyBound = TyBound(Class_Base);



structure Class =
struct
  open Class_Base;

  structure Expression =
  struct
    open Class_Expression_Base

    structure List =
    struct
      open Class_Expression_List_Base;
      structure Expression =
      struct
        open Class_Expression_List_Expression_Base
      end;
      type Expression = Expression.t;
    end;
    type List = List.t;

    structure Expression =
    struct
      open Class_Expression_Expression_Base
    end;
    type Expression = Expression.t;

  end;
  type Expression = Expression.t;
end;
type Class = Class.t;

(*********************)

structure Stmt_Base (*: Type_Base_0 *) = Display(
struct
  type     t = unit;(*? todo*)
  type Expre = Stmt_Expre;
  
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);


structure Stmt_Expression_Base = Expression(Stmt_Base);
structure Stmt_Expression_Expression_Base = Expression(Stmt_Expression_Base);
structure Stmt_Expression_List_Base = List(Stmt_Expression_Base);
structure Stmt_Expression_List_Expression_Base = Expression(Stmt_Expression_List_Base);

structure Stmt =
struct
  open Stmt_Base;

  structure Expression =
  struct
    open Stmt_Expression_Base;

    structure Expression =
    struct
      open Stmt_Expression_Expression_Base;

    end;
    type Expression = Expression.t;

    structure List =
    struct
      open Stmt_Expression_List_Base;

      structure Expression =
      struct
        open Stmt_Expression_List_Expression_Base

      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

  end;
  type Expression = Expression.t;
end;
type Stmt = Stmt.t;

(*********************)
type Theory_t = Nonstorable.t; (** not possible to implement **)

structure Theory_Base (*: Type_Base_0 *) = Display(
struct
  type     t = Theory_t;
  type Expre = Theory_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);


structure Theory_Expre_Base = Expre(Theory_Base);

structure Theory_Expression_Base = Expression(Theory_Base);
structure Theory_Expression_Expression_Base = Expression(Theory_Expression_Base);

structure Theory_Expression_List_Base = List(Theory_Expression_Base);
structure Theory_Expression_List_Expression_Base = Expression(Theory_Expression_List_Base);

structure Theory =
struct
  open Theory_Base;

  structure Expre =
  struct
    open Theory_Expre_Base;  
  end;
  type Expre = Expre.t;
    
  structure Expression =
  struct
    open Theory_Expression_Base

    structure Expression =
    struct
      open Theory_Expression_Expression_Base

    end;
    type Expression = Expression.t;

    structure List =
    struct
      open Theory_Expression_List_Base;

      structure Expression =
      struct
        open Theory_Expression_List_Expression_Base

      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

  end;
  type Expression = Expression.t;

end;
type Theory = Theory.t;
(*********************)

structure LPredicate_Base (*: Type_Base_0 *) = Display(
struct
  type     t = LPredicate_t;
  type Expre = LPredicate_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);


structure LPredicate_Expression_Base = Expression(LPredicate_Base);
structure LPredicate_Expression_List_Base = List(LPredicate_Expression_Base);
structure LPredicate_Expression_List_Expression_Base = Expression(LPredicate_Expression_List_Base);
(*a copy*)
structure LPredicate =
struct
  open LPredicate_Base;
  structure Expression =
  struct
    open LPredicate_Expression_Base
    structure List =
    struct
      open LPredicate_Expression_List_Base;
      structure Expression =
      struct
        open LPredicate_Expression_List_Expression_Base
      end;
      type Expression = Expression.t;
    end;
    type List = List.t;
  end;
  type Expression = Expression.t;
end;
type LPredicate = LPredicate.t;


(*********************)
(*new*)
(*
datatype Ctx =
  Ctx_id of Fm List;

Ctx = Prop.Expression.List;

or even

Ctx.Expre = Prop.Expression.List.Expre
*)

structure Ctx_Base (*: Type_Base_0 *) = Display(
struct
  type     t = Ctx(*Prop.Expression.List*)(*Fm List*);(*? todo*)
  type Expre = Ctx_Expre;(*Prop.Expression.List.Expre*);
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);


structure Ctx_Expression_Base = Expression(Ctx_Base);
structure Ctx_Expression_Expression_Base = Expression(Ctx_Expression_Base);
structure Ctx_Expression_List_Base = List(Ctx_Expression_Base);
structure Ctx_Expression_List_Expression_Base = Expression(Ctx_Expression_List_Base);

structure Ctx =
struct
  open Ctx_Base;

  structure Expression =
  struct
    open Ctx_Expression_Base

    structure Expression =
    struct
      open Ctx_Expression_Expression_Base
    
    end;
    type Expression = Expression.t;

    structure List =
    struct
      open Ctx_Expression_List_Base;

      structure Expression =
      struct
        open Ctx_Expression_List_Expression_Base

      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

  end;
  type Expression = Expression.t;

end;
type Ctx = Ctx.t;

(*** Restr ***)
structure Restr_Base (*: Type_Base_0 *) = Display(
struct
  type     t = Restr_t(*Prop.Expression.List*)(*Fm List*);(*? todo*)
  type Expre = Restr_Expre;(*Prop.Expression.List.Expre*);
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor U_WIP)));
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);


structure Restr_Expression_Base = Expression(Restr_Base);
structure Restr_Expression_Expression_Base = Expression(Restr_Expression_Base);

structure Restr_Expression_List_Base = List(Restr_Expression_Base);
structure Restr_Expression_List_Expression_Base = Expression(Restr_Expression_List_Base);

structure Restr =
struct
  open Restr_Base;

  structure Expression =
  struct
    open Restr_Expression_Base

    structure Expression =
    struct
      open Restr_Expression_Expression_Base

    end;
    type Expression = Expression.t;


    structure List =
    struct
      open Restr_Expression_List_Base;

      structure Expression =
      struct
        open Restr_Expression_List_Expression_Base

      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

  end;
  type Expression = Expression.t;

end;
type Restr = Restr.t;




type 'b expression = 'b expre sion;

(*** OUTDATED a bit *)
(*
structure MyList =
struct
(*
  type 'a t = 'a list; (*todo more?*)

  fun to_list l = l;
  fun of_list l = l;
*)

  fun to_list ((List_id l):'a List) : 'a list = (
    case l of
      pLNil           => []
    | pLCons (he, ta) => he::(to_list ta)  (*todo: optimize*)
  );

  fun of_list (l:'a list) : 'a List = (List_id (
    case l of
      []      => pLNil
    | he::ta  => pLCons (he, (of_list ta)) (*todo: optimize*)
  ));

end;


  structure MyChar_List =
  struct
    (*
    type t = t MyList.t;
    *)
    fun of_string s = MyList.of_list (List.map MyChar.of_char (String.explode s));
    fun to_string l = String.implode (List.map MyChar.to_char (MyList.to_list l));
  end


structure MyChar =
struct
(*  open PreChar;*)
  open MyChar;
  type expression = MyChar.expre sion;

  structure List = MyChar_List;
end



structure MyString =
struct
(*
  datatype t  =
    stri of MyChar.List.t
  ;
*)
  type t = Y.String;
  local
    type String = t
  in
    fun of_string (s              : string) : String = String_id (MyChar_List.of_string s);
    fun to_string ((String_id cl) : String) : string = MyChar_List.to_string cl      ;
  end

end;
*)



(*****************************************************)
(**        TWO TYPE THEORIES: SMALL AND LARGE       **)
(*****************************************************)

(* Again, datatypes can be defined mutually above,
  but then they should be added to structures. *)
(**
1) ANY SMALL OBJECT IS ALSO A LARGE OBJECT

"Small" means a set in a certain defined collection,
which must also be a set.
"Large" means not necessarily small.

"Small" < "Set" < "Large" < "Class"
**)
(*
There are two groups of terms:
1) "Value"/"Large_TypedObj" (~"Class.Expression"), arbitrary class-level terms, which types are conglomerates.
2) "SetTypedObj" (which is good for the modeling of depended types)

SetSizeTypedValue
"InSet"    vs. "InCong"
"InDefSet" vs. "InDefCong"

(TinyValue) ~ (InDefSet.Expression)
(TinyType) ~ (DefSet.Expression)

(Value) ~ (InDefCong.Expression)
(Large_Type) ~ (DefCong.Expression)

SetSem ~ DefSet   ~ SetDomain
SetSyn ~ InDefSet ~ IInSetDomain

CongSem ~ DefCong
CongSyn ~ InDefCong

ClassSizeValue


Term ---> Object  ---> Object
Type ---> Domain  ---> Collection

Obj.Tiny
Domain.Tiny

Small_Term = Small_Obj.Expression
Small_Type = Small_Col.Expression

Small_Type C SmallTerm

SmallTT.Type2Term : SmallTT.Type -> SmallTT.Term
SmallTT.typeOf : SmallTT.Term -> SmallTT.Type
Large.Type2Term : Large.Type -> Large.Term
Large.typeOf : Large.Term -> Large.Type


Value = Large_Obj
"An Expression is just one of constructors of the small terms' types."
*)
(** it is impossible to use it, due to innate open-endedness
signature TypeSig =
sig

end;

signature TypeTheorySig =
sig
  structure Obj:TypeSig;
  type Obj;
  structure Col:TypeSig;
  type Col;

  type Term;
  type Type;
(*todo: add

  val typeOf : Term -> Type;
*)
end;

signature DependentTypeTheorySig =
sig
  include TypeTheorySig;
(*todo: add
  val Type2Term : Type -> Term;
*)
end;
**)

(**
todo: add to datatypes
**)
(*DEL
type Small_Obj_Expre =
  (Small_Col_Expre sion,
        Class_Expre sion,
          Ctx_Expre sion,
       Theory_Expre sion,
         Unit.Expre sion,
         Bool.Expre sion,
       String_Expre sion)  Small_Obj_p;
*)

(**
type SmallTT_Term = Small_Obj_Expre sion;
**)

(**
Small Obj Term

"Small_Obj_Term === Small_Obj.Expression"

**)
structure Small_Obj_Base (*: Type_Base_0*) = Display(
struct
  type t     = unit;
  type Expre = Small_Obj_Expre;
  (*SIC!?*)
  val small_type_opt = NONE;
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);

structure Small_Obj_Expression_Base = Expression(Small_Obj_Base);
structure Small_Obj_Expression_List_Base = List(Small_Obj_Expression_Base);
structure Small_Obj_Expression_List_Expression_Base = Expression(Small_Obj_Expression_List_Base);

structure Small_Obj =
struct
  open Small_Obj_Base;
  structure Expression =
  struct
    open Small_Obj_Expression_Base;
    structure List =
    struct
      open Small_Obj_Expression_List_Base;
      structure Expression =
      struct
        open Small_Obj_Expression_List_Expression_Base
      end;
      type Expression = Expression.t;
    end;
    type List = List.t;
  end;
  type Expression = Expression.t;
end;
type Small_Obj = Small_Obj.t;

(**
Small Type Theory
**)
structure Small (*: DependentTypeTheorySig*) =
struct
  structure Obj = Small_Obj;
  type Obj = Small_Obj.t;(* useless? *)

  structure Col = Small_Col;
  type Col = Small_Col.t;

  type Term  = Small_Obj.Expression;
  type Type  = Small_Col.Expression;

(*
Either
  "type Type = Small_Type;"
or better
  "type Type_Expression = Small_Col_Expression;"
.
Also
"SmallTT."

*)


end

;


structure Large_Obj_Base (*: Type_Base_0*) = Display(
struct
  type t     = unit;
  type Expre = Large_Obj_Expre;
  val small_type_opt = NONE;
  val large_type     =
           (EInject (HLI (  OConstructor U_WIP)));
end);

structure Large_Obj_Expression_Base = Expression(Large_Obj_Base);

structure Large_Obj_Expression_List_Base = List(Large_Obj_Expression_Base);
structure Large_Obj_Expression_List_Expression_Base = Expression(Large_Obj_Expression_List_Base);

structure Large_Obj_Expression_Expression_Base = Expression(Large_Obj_Expression_Base);

structure Large_Obj =
struct
  open Large_Obj_Base;
  structure Expression =
  struct
    open Large_Obj_Expression_Base;


    structure List =
    struct
      open Large_Obj_Expression_List_Base;
      structure Expression =
      struct
        open Large_Obj_Expression_List_Expression_Base
      end;
      type Expression = Expression.t;
    end;
    type List = List.t;

    structure Expression =
    struct
      open Large_Obj_Expression_Expression_Base;
    end;
    type Expression = Expression.t;

  end;
  type Expression = Expression.t;
end;
(** GOOD
type Large_Obj_Expression = Large_Obj_Expre sion;
*)

(** GOOD
type Large_Term = Large_Obj_Expre sion;

type Large_Type = Large_Col.Expre sion;
*)


structure Large (*: TypeTheorySig*) =
struct
  structure Obj = Large_Obj;
  type Obj = Large_Obj.t;(* useless? *)

  structure Col = Large_Col;
  type Col = Large_Col.t;

  type Term  = Large_Obj.Expression;
  type Type  = Large_Col.Expression;
end;
(*
Todo(?):
type Large = Large.Obj; (*= Large.t*)
*)
(*****
type Value = Large.Obj.Expression;
******)
(*****************************************************)


