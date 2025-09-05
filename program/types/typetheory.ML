(* Loading alphabet: *)
(*
PolyML.use "types/PreChar.ML";
*)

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
datatype 'a_enum Enumeration_Expre =
  numeral of 'a_enum
;
fun laremun (numeral x) = x;

(* Manually defined types: *)
type Char_t     = char;
type Char_Expre = Char_t Enumeration_Expre;

(**** NO NEED ANYMORE, DUE TO EXTENSION OF STANDARD LIBRARY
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

type Variable = String Expression;
*)


datatype ('LVariable, 'at) pLBound =
    LBind of 'LVariable * 'at
;

(**-----*)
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
(*
| YLBound     of Type
| YTyBound    of Type
*)
| SYCtx (* not only a list of formulas, but also variables for it! *)
| SYPrf
| SYRestr
| SYStmt
(* etc... *)
(* non-storable: *)
| SYTheory (*?*)
;
(*-----**)
(*
For easier creation of datatypes' expressions, datatypes are given as polytypes
*)



(* " PCheat_tree" *)
datatype 
  ('Stmt, 'Prop_Expression, 'self, 'Ctx_Expression, 'Variable,'Theory_Expression,
  'Value,'CongType,'Class_Expression,'LVariable) pPrf
 =
        PCheat_prf  of 'Stmt
  | PWeakening_prf  of 'Prop_Expression * 'self
  |      PWeak_prf  of    ('Ctx_Expression) * 'self
  |     PInCtx_prf  of    ('Ctx_Expression) * 'self
  |        PA0_prf  of 'Variable
  |        PS1_prf  of 'Theory_Expression * ('Ctx_Expression) * 'Prop_Expression * 'Value * 'Variable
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

  |     PForaL_prf  of  'Prop_Expression * 'Value    * 'Variable * 'self
  |     PExisR_prf  of  'Prop_Expression * 'Value    * 'Variable * 'self
  |     PForaR_prf  of  'Prop_Expression * 'Variable * 'Variable * 'CongType * 'self
  |     PExisL_prf  of  'Prop_Expression * 'Variable * 'Variable * 'CongType * 'self

  |   PComprAx_prf  of   ('LVariable, 'Prop_Expression) pLBound
  |  PEpsIndAx_prf  of  'Class_Expression
  |  PPowSetAx_prf  of  'Class_Expression
  |     PEqDef_prf  of   'LVariable * 'LVariable
  |    PIffDef_prf  of  'Prop_Expression * 'Prop_Expression
  |    PSubDef_prf  of   'LVariable * 'LVariable  * 'LVariable
  |    PSetDef_prf  of   'LVariable * 'LVariable
  |    PPowDef_prf  of   'LVariable * 'Class_Expression
;


datatype ((*'SetType,*)'Predicate) pCongType =
    (* no variables here! *)
    (* Terms of ? *)
  (** user-defined conglomerates: **)
    CongDef of 'Predicate
  (**  pre-defined conglomerates: **)
  | OProp  (* (lam C, (C subset of { {} } ) ) , but may be better to keep underspecified *)
  (* size of OProp is unspecified *)
  | OSet   (* (lam C, (C set)), aka  ((lam C, exists Q, C in Q) *)
  (* OSet has class size *)
  | OClass (* corresponds to predicate (lam C, Top) *)
  (* OClass has conglomerate size *)
  | OFamily (* OFamily has a big definition, see much later *)
  (* OFamily has conglomerate size *)
  (* OSubtype (TyBind (x,X) ) *)
  (*
  ('Predicate, 'localPredicate) pCongType
  | OSubtype of 'localPredicate
  *)
(*
  | OSmallType of 'SetType
*)
;
  
datatype ((*'SetTerm, *)'Class, 'Class_to_Prop) pClass =
  (** 'Class means 'self here **)
  (** An arbitrary class constant(for demo): **)
    pCc
  (**===========TEMPORARY:=============**)(*it can be deleted later*)
  (** Class constructors, which are useful for formulating axioms, just built-in: **)
  | pCEmptySet
  (** The class of all sets: **)
  | pCSets
  (** Powerclass: **)
  | pCPower of 'Class
  (** Image of a functional class: **)
  | pCImage of ('Class * 'Class)
  (* etc *)
  (**===========PERMANENTLY:=============**)
  (** Class comprehension: **)
  | pCKappa of 'Class_to_Prop
  (* in this case, it is automatically assumed that type of the binding variable is OClass *)
(*CLam
  (** Lambda-abstraction: **)
  | pCLam   of Class_Expre sion LBound (* avoid using it, maybe delete it*)
*)
  (** Indefinite description: **)
  | pCEps   of 'Class_to_Prop
  (** Definite description: **)
  | pCIota  of 'Class_to_Prop
(*
  | pCEnc   of 'SetTerm
*)
;

datatype ('SetType,'Class,'Ctx,'Theory)  pSetTerm = 
    SECtx        of    'Ctx
  | SETheory     of 'Theory
(* LATER
  | SEPrf        of    'Prf
  | SERestr      of  'Restr
  | SEStmt       of   'Stmt
*)
(* ?
  | SEProp       of   'Prop
*)  
(****TEMPORARY COMMENTED
  (** (inheritance of some standard SML types as small objects...) **)
  | SEUnit
  | SEBool      of    'Bool
  | SEString    of  'String
****)
  | SESetType   of 'SetType(* no modifictors *)
(*
  | SECongType of 'CongType
*)

  (* Is SEDec useful? *)
  | SEDec       of 'Class * 'SetType
;
(***)

(*
datatype ('SetType) pSetType =
*)
datatype SetType = 
    SYCtx
  | SYPrf
  | SYRestr
  | SYStmt
  (* etc... *)
  (* non-storable: *)
  | SYTheory (*?*)
  (*
  | SYProp
  *)
  (* This is a type of variables, it will be obsolete(for the best) after implementation of De Bruijn indices.
  | SYVari of (*Small?*)CongType (* automatically labeled variables for each type. No implicit subtyping! *) (* [it will soon be obsolete!] *)
  *)
  (**** Some basic programming-related constants of types: ****)
  | SYVoid (** It is implemented via structures. **)
  | SYUnit
  | SYBool
  | SYString

  (*** NON-CONSTANTS ***)
  | SYPi of SetType LBound (* todo: move to CongType *)
  (** It is here instead of "Expr LBound", since range must be a small type, not a function. **)
  (**** Universes: (Assuming Tarski's axiom.) ****)
  | SYUn of Nat.t (** A simple variant of implementation. ToDo: index type for universes. **)
  (** SYCongTypeTerms is a set-level type of terms of any particular conglomerate-level type. **)
(* LATER
  | SYCongTypeTerms of CongType_Expre sion
*)  
;

*)
datatype ('CongType,'Prop,'Stmt,'Class_to_Prop,'Class) pProp =
(** 'Prop means 'self here **)
  (**===========NECESSARY:=============**)
    pPBot
  | pPTop
  | pPNeg   of 'Prop
  | pPImpl  of 'Prop * 'Prop
  | pPIff   of 'Prop * 'Prop
  | pPAnd   of 'Prop * 'Prop
  | pPOr    of 'Prop * 'Prop
  (* Simple variant of quantifiers don't need a type.
     For them "Class" is assumed to be the type of the bound variable.
  | FSimpleFora of ('Class_to_Prop)
  | FSimpleExis of ('Class_to_Prop)
  *)
  | pPFora  of 'CongType * ('Class_to_Prop)
  | pPExis  of 'CongType * ('Class_to_Prop)
(** For quantifiers, "a type of variable" must be stated explicitly for variable binding. **)
(*| FTruth   of ('Class * 'Class * 'Class) *)

  | pPIn    of 'Class * 'Class
  (** **)
  | pPIs    of 'Class * 'Class_to_Prop
  (**===========TEMPORARY:=============**)
  | pPEq    of 'Class * 'Class
  | pPSet   of 'Class
  | pPFunc  of 'Class
  | pPSub   of 'Class * 'Class
  (**==============META:================**)
  | pPTruth of 'Stmt  (** Other names: "Der", "True", etc **)
  (** Closure operator (it just bounds all variables as universal quantifier)**)
  | pPClosure of 'Prop
  | pPCF    of string (*temporary*)
;

datatype ('Theory, 'Ctx, 'Fm) pStmt = 
    pAStmt  of 'Theory * 'Ctx * 'Fm
;

(* OBSOLETE?
datatype ('Fm_List) pCtx = 
    pXCtx  of 'Fm_List
;
*)

datatype pTheory =  (* todo: rename to (Theory_Expre sion)? *)
  (* Predefined constants: *)
    pITau (** consistent, recursively axiomatizable foundational theory,
            it is being partially implemented, it is a metatheory of Fau  **)
  | pIFau (** completion of a foundational theory, not recursively axiomatizable **)
  | pIQau (** Robinson's arithmetic theory **)
  | pIWau (** arbitrary first order theory **)
;


datatype 
  ('a,'self) pList =
    pLNil
  | pLCons of 'a * 'self
;
(** For example, the usual list polytype can be defined this way:
"
datatype 'A List =
  L_tra of  ('A,'A List) pList
;
"


**)
(*
datatype 
  'Fm_List pCtx =
     Ctx_id  of 'Fm_List 
;*)

(*
datatype Char_List =
  TCL of (Char, Char_List) pList
and Char_List_Expre = 
  HCL of (Char_Expre sion, Char_List_Expre sion) pList
*)
(* problems
  Unit_Expre =
  Unit_Expre_id of Enumeration_Expre
*)
datatype
 qqqwwweee = unit
(* cut
and
  'a List =
  List_id of ('a, 'a List) pList
*)
and
 'a_Expre erpxE_List_Expre = 
  HL of ('a_Expre sion, 'a_Expre erpxE_List_Expre sion) pList
(*cut
and Char_List =
  Char_List_id of (Char.t,Char_List.t) pList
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
and Predicate_Expre =
  HD of ((Prop_Expre sion) LBound)
and CongType_Expre = 
  HY of ((*SetType(*_Expre sion*),*) Predicate_Expre sion) pCongType
and Class_Expre =
  HC of ((*SetTerm_Expre sion,*) Class_Expre sion, Predicate_Expre sion) pClass
and Prop_Expre =
  HP of (CongType_Expre sion,Prop_Expre sion,Stmt_Expre sion,Predicate_Expre sion,Class_Expre sion) pProp
(*
and SetType_Expre =
  HSY of (SetType_Expre sion) pSetType
*)
(*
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
  HS of ((*SetType(*_Expre sion*),*)Class_Expre sion, Ctx_Expre sion, Theory_Expre sion) pSetTerm
*)
and Stmt_Expre =
  (*HA of (Theory_Expre sion,Ctx_Expre sion,Fm_Expre sion) pStmt*)
  HA of (Theory_Expre sion,Ctx_Expre sion,Prop_Expre sion expre sion) pStmt
and Theory_Expre = 
  HI of pTheory
and
  Prf =
  Prf_id  of (Stmt_Expre sion(*!*), Prop_Expre sion,
    Prf, Ctx_Expre sion, Variable, Theory_Expre sion,
    Value, CongType, Class_Expre sion, LVariable) pPrf
(* If neccessary:
and
  Prf_Expre
  Prf_Expre_id of (Stmt_Expre sion, Prop_Expre sion expre sion, 
  Prf_Expre sion, 
  Ctx_Expre sion expre sion, Variable_Expre sion, Theory_Expre sion expre sion,
   Value_Expre sion, CongType_Expre sion,
   Class_Expre sion expre sion, LVariable_Expre sion) pPrf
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
and Fm =
  Fm_id of Prop_Expre sion
and Fm_Expre =
  HF of Fm expre sion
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
  Ctx_Expre_id of Fm_Expre erpxE_List_Expre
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
(* cut
  String =
    String_id of Char List
and
*)
  String_Expre  = (* transparent version *)
    SE_id of Char_Expre erpxE_List_Expre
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
and
  Variable =
    Variable_id  of String_Expre sion
and
  Variable_Expre =
    HVariable of String_Expre sion expre sion
and
  LVariable =
    LVariable_id of Variable
and
  'a_expre sion = (** Type that adds variables and delayed computations. **)
  (*Variable: (EVar "х") represents (x:'a expression)*)
    EVar    of Variable (* Variables for expressions! (not for 'a). *)
  (* Transparent injection of expressions 'a *)
  | EInject of 'a_expre (* It injects all constants of the type 'a_Expre. *)
  | ELazy   of 'a_expre sion expre sion
  | EVal    of Value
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
and

  Value = (* THERE IS A TYPE SHIFT HERE! *) (* the most general sml-type of terms*)
  (**** Arbitrary, potentially large objects: ****)
    VClass      of   Class_Expre sion
(*
  | VSet        of  SetTerm_Expre sion
*)
  | VProp       of    Prop_Expre sion
  | VFamily     of  Family_Expre sion
(* "Value" = "AnyTerm", except from itself and other either technical or paradox-risky things: conglomerates, simulations, encoder-decoders, quotations-antiquotations *)
(*
There are two typings:
1) Typing of a SetTerms with a SetTerms, such that their the valueation of judgment is set-theoretically true. ("(ta:tA)" |-> "for any (v:Variable->Class), F |- < v(ta) in v(tA) >" )

*)
  | VDec        of (Class_Expre sion) * CongType
and Family_Expre =
    FE_Id (* example *)
and
  (** Type of substitutions: (it is not part of the language) **)
  Restr =
    RSubst of Variable * Value
(* LATER
and
  Restr_Expre =
    HRSubst of (Variable_Expre sion) * (Value_Expre sion)
*)
and
  CongType =
    CongType_id of ((*SetType, *)Predicate_Expre sion) pCongType
(* LATER
and
  CongType_Expre =
    CongType_Expre_id of (Predicate_Expre sion) pCongType
*)
and 'at LBound =
  LBound_id of (Variable, 'at) pLBound
;



type TyVariable = Variable * CongType;
datatype 'at TyBound =
 TyBind of TyVariable * 'at;

type BOUND = TyVariable list;
type TYPEDVARLIST = BOUND;

(*open Y.common_Expre;*)


(*****************************************************)
(**        TWO TYPE THEORIES: SMALL AND LARGE       **)
(*****************************************************)

(* Again, datatypes can be defined mutually above,
  but then they should be added to structures. *)

(*
There are two groups of terms:
1) "Value"/"CongTypedTerm" (~"Class.Expression"), arbitrary class-level terms, which types are conglomerates.
2) "SetTypedTerm" (which is good for the modeling of depended types)

SetSizeTypedValue
"InSet"    vs. "InCong"
"InDefSet" vs. "InDefCong"

(TinyValue) ~ (InDefSet.Expression)
(TinyType) ~ (DefSet.Expression)

(Value) ~ (InDefCong.Expression)
(CongType) ~ (DefCong.Expression)

SetSem ~ DefSet   ~ SetDomain
SetSyn ~ InDefSet ~ IInSetDomain

CongSem ~ DefCong
CongSyn ~ InDefCong

ClassSizeValue


Term ---> Obj
Type ---> Domain

Obj.Tiny
Domain.Tiny

SmallTerm = SmallObj.Expression
SmallType = SmallDomain.Expression

SmallType C SmallTerm

Small.Type2Term : Small.Type -> Small.Term
Small.typeOf : Small.Term -> Small.Type
Big.Type2Term : Big.Type -> Big.Term
Big.typeOf : Big.Term -> Big.Type

"An Expression is just one of constructors of the small terms' types."
*)

signature TypeTheorySig =
sig
  type Term;
  type Type;
  val typeOf : Term -> Type;
end;

signature DependentTypeTheorySig =
sig
  include TypeTheory;
  val Type2Term : Type -> Term;
end;

structure Small : DependentTypeTheorySig =
struct
  datatype Small_Type = 
    SYCtx
  | SYPrf
  | SYRestr
  | SYStmt
  (* etc... *)
  (* non-storable: *)
  | SYTheory
  (**** Some basic programming-related constants of types: ****)
  | SYVoid (** It is implemented via structures. **)
  | SYUnit
  | SYBool
  | SYString
  ;
  
  (*** NON-CONSTANTS ***)
  | SYPi of Small_Type LBound (* todo: move to CongType *)
  (** It is here instead of "Expr LBound", since range must be a small type, not a function. **)
  (**** Universes: (Assuming Tarski's axiom.) ****)
  | SYUn of Nat.t (** A simple variant of implementation. ToDo: index type for universes. **)
  (** SYCongTypeTerms is a set-level type of terms of any particular conglomerate-level type. **)
(* LATER
  | SYCongTypeTerms of CongType_Expre sion
*)  
;


  type Term = Small_Term;
  type Type = Small_Type;
end

structure Large : TypeTheorySig =
struct

  datatype Large_Type =
    YClass
  | YSet
  | YInject of Small.Type
  | YProp
  | YFamily
  ;

  datatype ('Class,'Set,'Prop,'Family) Data = 
    DClass      of  'Class
  | DSet        of  'Set
  | DProp       of  'Prop
  | DFamily     of  'Family
  ;
  
  type Big_Value = (Class,Set,Prop,Family) Data;
  datatype Large_Value =
    LV of (Class,Set,Prop,Family) Data;

  datatype Large_Term =
    LH of (Class_Expre sion,Set_Expre sion,Prop_Expre sion,Family_Expre sion) Data;
  
  
  type Value = Big_Value; 
  type Term  = Big_Term;
  type Type  = Big_Type;
end
(*
*)

(*****************************************************)

type pp_state =
{
  field_already_quoted   : bool,
  field_already_variable : bool
};


signature Type_Base =
sig
  type t
  type Expre
  val dstr_ref : (pp_state -> t -> string) ref
  val dstr     : (pp_state -> t -> string)
end;

functor Enumeration (type E) (*: Type_Base*)  =
struct
  type t     = E;
  type Expre = E Enumeration_Expre;

  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;  
end;

(*
  val general_Char_Expression_dstr_ref : (pp_state->(Char.Expre sion)->string) ref =
  ref blank;
*)

functor List (A:Type_Base) (*: Type_Base*) =
struct
  type t     = A.t list;
  type Expre = A.Expre erpxE_List_Expre;

  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;  
end;

functor Expression (A:Type_Base) (*: Type_Base*) =
struct  
  type t     = A.Expre sion      ;
  type Expre = A.Expre sion expre;
  
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end;


(*********************)
structure Empty = struct end;

(*********************)
datatype Unit =
  Asterisk;

structure Unit_Base = Enumeration(type E = Unit);


structure Unit_Expression_Base            = Expression(Unit_Base);
structure Unit_Expression_Expression_Base = Expression(Unit_Expression_Base);
structure Unit_Expression_Expression_Expression_Base =
  Expression(Unit_Expression_Expression_Base);
structure Unit_Expression_Expression_Expression_Expression_Base =
  Expression(Unit_Expression_Expression_Expression_Base);
structure Unit =
struct
  (*open Unit;*) (* local library *)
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

datatype
  ('self) pNat =
    pZ
  | pS of 'self
;

datatype Nat_t =
  Nat_id of (Nat_t) pNat
;

datatype Nat_Expre =
  HN of (Nat_Expre sion) pNat
;

structure Nat_Base : Type_Base =
struct
  type t     = Nat_t;
  type Expre = Nat_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end

structure Nat_Expression_Base            = Expression(Nat_Base);
structure Nat_Expression_Expression_Base = Expression(Nat_Expression_Base);
structure Nat_Expression_Expression_Expression_Base =
  Expression(Nat_Expression_Expression_Base);
structure Nat_Expression_Expression_Expression_Expression_Base =
  Expression(Nat_Expression_Expression_Expression_Base);
structure Nat =
struct
  (*open Nat;*) (* local library *)
  open Nat_Base;
  structure Expression =
  struct
    open Nat_Expression_Base
    structure Expression =
    struct
      open Nat_Expression_Expression_Base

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

val  Zero : Nat            = Nat_id pZ;
fun  Succ (n:Nat) : Nat    = Nat_id (pS (n));
val HZero : Nat.Expre      = HN pZ;
val EZero : Nat.Expression = EInject HZero;
fun ESucc (ne : Nat.Expression) : Nat.Expression = EInject (HN (pS ne));


(*********************)

structure Char_Base : Type_Base =
struct
  type t     = Char_t;
  type Expre = Char_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end

structure Char_List_Base            = List(Char_Base);
structure Char_Expression_Base      = Expression(Char_Base);
structure Char_List_Expression_Base = Expression(Char_List_Base);
(*...*)

structure Char =
struct
  open Char; (* structure from the standard library *)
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

type String_t = string;

structure String_Base : Type_Base =
struct
  type t     = String_t;
  type Expre = String_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end

structure String_Expression_Base = Expression(String_Base);

structure String =
struct
  open String; (* structure from the standard library *)
  open String_Base;
  structure Expression = 
  struct
    open String_Expression_Base
  end;
  type Expression = Expression.t;
end;
type String = String.t;

   type String_Expression = String.Expression;

(*********************)

(*
type Variable_t = String.Expression;
*)
type Variable_t = Variable;

structure Variable_Base : Type_Base =
struct
  type t     = Variable_t;
  type Expre = Variable_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end

structure Variable_Expression_Base = Expression(Variable_Base);
structure Variable_Expression_Expression_Base = Expression(Variable_Expression_Base);

structure Variable =
struct
  open Variable_Base;
  structure Expression = 
  struct
    open Variable_Expression_Base
    structure Expression = 
    struct
      open Variable_Expression_Expression_Base
    end;
    type Expression = Expression.t;
  end;
  type Expression = Expression.t;
end;
type Variable = Variable.t;

   type Variable_Expression = Variable.Expression.t;

(*********************)

structure Prop_Base : Type_Base = 
struct
  type     t = unit;(*? todo*)
  type Expre = Prop_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end;


structure Prop_Expression_Base = Expression(Prop_Base);
structure Prop_Expression_List_Base = List(Prop_Expression_Base);
structure Prop_Expression_List_Expression_Base = Expression(Prop_Expression_List_Base);

structure Prop =
struct
  open Prop_Base;
  structure Expression = 
  struct
    open Prop_Expression_Base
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
  end;
  type Expression = Expression.t;
end;
type Prop = Prop.t;

type 'b expression = 'b expre sion;


(*********************)

structure Class_Base : Type_Base = 
struct
  type     t = unit;(*? todo*)
  type Expre = Class_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end;


structure Class_Expression_Base = Expression(Class_Base);
structure Class_Expression_List_Base = List(Class_Expression_Base);
structure Class_Expression_List_Expression_Base = Expression(Class_Expression_List_Base);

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
  end;
  type Expression = Expression.t;
end;
type Class = Class.t;

(*********************)

structure Stmt_Base : Type_Base = 
struct
  type     t = unit;(*? todo*)
  type Expre = Stmt_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end;


structure Stmt_Expression_Base = Expression(Stmt_Base);
structure Stmt_Expression_List_Base = List(Stmt_Expression_Base);
structure Stmt_Expression_List_Expression_Base = Expression(Stmt_Expression_List_Base);

structure Stmt =
struct
  open Stmt_Base;
  structure Expression = 
  struct
    open Stmt_Expression_Base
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

structure Theory_Base : Type_Base = 
struct
  type     t = unit;(*? todo*)
  type Expre = Theory_Expre;
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end;


structure Theory_Expression_Base = Expression(Theory_Base);
structure Theory_Expression_List_Base = List(Theory_Expression_Base);
structure Theory_Expression_List_Expression_Base = Expression(Theory_Expression_List_Base);

structure Theory =
struct
  open Theory_Base;
  structure Expression = 
  struct
    open Theory_Expression_Base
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
(*new*)
(*
datatype Ctx = 
  Ctx_id of Fm List;

Ctx = Prop.Expression.List;

or even

Ctx.Expre = Prop.Expression.List.Expre
*)

structure Ctx_Base : Type_Base = 
struct
  type     t = Ctx(*Prop.Expression.List*)(*Fm List*);(*? todo*)
  type Expre = Ctx_Expre;(*Prop.Expression.List.Expre*);
  val dstr_ref : (pp_state -> t -> string) ref = ref blank;
  fun dstr pp ce = !dstr_ref pp ce;
end;


structure Ctx_Expression_Base = Expression(Ctx_Base);
structure Ctx_Expression_List_Base = List(Ctx_Expression_Base);
structure Ctx_Expression_List_Expression_Base = Expression(Ctx_Expression_List_Base);

structure Ctx =
struct
  open Ctx_Base;
  structure Expression = 
  struct
    open Ctx_Expression_Base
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

(*-----------------------------*)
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
  field_x:TyVariable,
  field_aqtcnt:Nat.t
};

type ss_state =
{
  field_acc   : TYPEDVARLIST,
  field_rl    : Restr list,
  field_aqtcnt: Nat.t
};

type 'a CongSpec =
{
  field_a        : CongType,
  field_a_isFree : isFree_state -> 'a -> bool,
  field_conve    : Value        -> 'a,
  field_ko       : Variable     -> 'a
};


