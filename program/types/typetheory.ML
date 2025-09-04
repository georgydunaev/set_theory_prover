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

(**-----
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
;
-----**)
(*
For easier creation of datatypes' expressions, datatypes are given as polytypes
*)




datatype 
  ('Stmt, 'Prop_Expression, 'self, 'Ctx_Expression, 'Variable,'Theory_Expression,
  'Value,'CongType,'Class_Expression,'LVariable) pPrf
 =
        PCheat_tree  of 'Stmt
  | PWeakening_tree  of 'Prop_Expression * 'self
  |      PWeak_tree  of    ('Ctx_Expression) * 'self
  |     PInCtx_tree  of    ('Ctx_Expression) * 'self
  |        PA0_tree  of 'Variable
  |        PS1_tree  of 'Theory_Expression * ('Ctx_Expression) * 'Prop_Expression * 'Value * 'Variable
  |     PCredo_tree  of 'self
  |     POmnis_tree  of 'self
  |    PHenkin_tree  of 'self

  |        PMP_tree  of        'self * 'self
  |     PIdent_tree  of 'Theory_Expression * 'Prop_Expression
  |       PCut_tree  of        'self * 'self

  |     PAnd1L_tree  of  'Prop_Expression * 'self
  |     PAnd2L_tree  of  'Prop_Expression * 'self
  |      PAndR_tree  of        'self * 'self

  |      POr1R_tree  of  'Prop_Expression * 'self
  |      POr2R_tree  of  'Prop_Expression * 'self
  |       POrL_tree  of        'self * 'self

  |     PImplL_tree  of        'self * 'self
  |     PImplR_tree  of        'self

  |      PNegL_tree  of  'Prop_Expression * 'self
  |      PNegR_tree  of        'self

  |     PForaL_tree  of  'Prop_Expression * 'Value    * 'Variable * 'self
  |     PExisR_tree  of  'Prop_Expression * 'Value    * 'Variable * 'self
  |     PForaR_tree  of  'Prop_Expression * 'Variable * 'Variable * 'CongType * 'self
  |     PExisL_tree  of  'Prop_Expression * 'Variable * 'Variable * 'CongType * 'self

  |   PComprAx_tree  of   ('LVariable, 'Prop_Expression) pLBound
  |  PEpsIndAx_tree  of  'Class_Expression
  |  PPowSetAx_tree  of  'Class_Expression
  |     PEqDef_tree  of   'LVariable * 'LVariable
  |    PIffDef_tree  of  'Prop_Expression * 'Prop_Expression
  |    PSubDef_tree  of   'LVariable * 'LVariable  * 'LVariable
  |    PSetDef_tree  of   'LVariable * 'LVariable
  |    PPowDef_tree  of   'LVariable * 'Class_Expression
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
  
datatype ((*'Syntax, *)'Class, 'Class_to_Prop) pClass =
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
  | pCEnc   of 'Syntax
*)
;
(*
datatype ('SetType,'Class,'Ctx,'Theory)  pSyntax = 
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
;

datatype ('Theory, 'Ctx, 'Fm) pStmt = 
    pAStmt  of 'Theory * 'Ctx * 'Fm
;


datatype ('Fm_List) pCtx = 
    pXCtx  of 'Fm_List
;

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
  HC of ((*Syntax_Expre sion,*) Class_Expre sion, Predicate_Expre sion) pClass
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
and Syntax_Expre =
  HS of ((*SetType(*_Expre sion*),*)Class_Expre sion, Ctx_Expre sion, Theory_Expre sion) pSyntax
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
and Ctx_Expre = 
  HX of Fm_Expre erpxE_List_Expre sion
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
  | VSet        of  Syntax_Expre sion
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


signature Type_Germ =
sig
  type t
  type Expre
(*no need anymore
  type 'a_Expre sion
  type 'a_Expression expre  
*)
end;

functor Germinate ((*structure Base:sig end *)(*structure *)A:Type_Germ) =
struct
  (*open Base;*)
  open A;
  type 'b expression = 'b expre sion;
  
  type Expression                       =                       A.Expre sion;
  type Expression_Expression            =              Expression expression;
  type Expression_Expression_Expression =   Expression_Expression expression;
  (*...*)
end;

structure Empty = struct end;

type Class_Expression = Class_Expre sion;



(**
Apply the following polytype only on expressions.
**)

type 'a_Expression expression = 'a_Expression expre sion; (* two steps to make a type of expressions *)

(* Note:
Variable is not just an expression, (partially?) because it is better if it has different printer than it would have if it was an alias for a String_Expression type, which printer would give `<"v">` for EVERY variable.
*)

(*
Maybe introduce a "Enumeration" type, so there is no need in duplication of, e.g. Char and Char_Expre, Digit and Digit_Expre, etc. The enumeration type is just more primite variant of an expression type.)
*)


type   String_Expression =   String_Expre sion;

type Variable_Expression = Variable_Expre sion;



datatype Bool =
  False
| True
;

type Bool_Expre = Bool Enumeration_Expre;
 
(*
  structure Y_Bool = 
  struct
    datatype t =
      False
    | True
    ;

    datatype expre =
      HFalse
    | HTrue
    ;
  end;
*)






(*delete: structure Prop = 
struct
type   Prop_Expression =   Prop_Expre sion;
type   Prop_Expression_Expression =  Prop_Expression expression;
end;*)



(*type BoolExpr = (Bool, Bool_Expre) Expr;*)
type Bool_Expression                       = Bool_Expre sion                      ;
type Bool_Expression_Expression            = Bool_Expression expression           ;
type Bool_Expression_Expression_Expression = Bool_Expression_Expression expression;
(*...*)


type   Stmt_Expression =   Stmt_Expre sion;
type   Stmt_Expression_Expression = Stmt_Expression expression;

type Theory_Expression = Theory_Expre sion;
type  Class_Expression =  Class_Expre sion;

(*cut
type Char_List_Expre = Char_Expre erpxE_List_Expre; (*avoid it*)
type Char_List_Expression = Char_List_Expre sion;

type Char_Expression = Char_Expre sion;
*)
(*--------------*)

type 'a_expression expression = 'a_expression expre sion;

(*
type       Ctx_Expression =       Ctx_Expre sion;
type       Prf_Expression =       Prf_Expre sion;
type     Restr_Expression =     Restr_Expre sion;
*)
(*--------------*)

  (*
  structure Void = Y_Void;
  structure Unit = Y_Unit;
  *)
(*  
  structure Bool = Y_Bool;
  structure Char = Y_Char;
  structure Nat  = Y_Nat ;
  structure List = Y_List;
*)
(** NO NEED
end; (* end of structure Y *)

(*
type Variable = Y.Variable;
type CongType = Y.CongType;
type Restr = Y.Restr;
type Value = Y.Value;
*)
open Y;
**)

(*
type 'CongType GTyVariable = Variable * 'CongType;

datatype ('CongType,'at) GTyBound =
    TyBind of ('CongType GTyVariable) * 'at
;

type TyVariable  = CongType GTyVariable;
type 'b TyBound = (CongType,'b) GTyBound;
*)
type TyVariable = Variable * CongType;
datatype 'at TyBound =
 TyBind of TyVariable * 'at;

type BOUND = TyVariable list;
type TYPEDVARLIST = BOUND;

(*open Y.common_Expre;*)


(*-----------------------------*)
type ('s, 'a) lens = {
  field_get : 's -> 'a,
  field_set : 'a -> 's -> 's
}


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
(*
  field_cur   : Nat.t,
  field_bound : BOUND,
  field_cnt   : int
*)
};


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


(*************)
(** SML-type of bindings: **)
(* 1) for cases when the type is known automatically to be a "Class": *)


(* 2) for cases when the type is not known: *)
(*
type 'CongType GTyVariable = Variable * 'CongType;

datatype ('CongType,'at) GTyBound =
    TyBind of ('CongType GTyVariable) * 'at
;
*)

(*********************)
(*
structure Generic_Type_Germ = 
struct
  type 'a_expre sion            = 'a_expre sion
  type 'a_expression expre      = 'a_expression expre
end;
*)

(*********************)

functor make_list_type (A:Type_Germ) = Germinate ((*structure A =*)
  struct
    (*open Generic_Type_Germ;*)
    type t     = A.t list;
    type Expre = A.Expre erpxE_List_Expre;
  end
);

(*********************)
(*
signature CharSig =
sig
  include CHAR;
  eqtype t;
  eqtype Expre;
end
*)

structure Char_Germ =
struct
  type t     = Char_t;
  type Expre = Char_Expre;
end

structure Char =
struct
  open Char;

  structure tmp = Germinate(Char_Germ);
  open tmp;
  
  structure List = make_list_type(Char_Germ);
end;

(*********************)
(*del
struct Char_List_Germ
  type t
end
*)
(*
structure Char_List = Germinate(structure Base = struct open List end 
                                structure A    = make_list_type(Char_Germ));
*)
(*********************)
(*
structure String_Germ (*todo: : StringSig *) =
struct
  open Char.List;
  (*type Expre = Char.List.Expre;*)
end;

structure String =
struct
  open String;
  structure tmp = Germinate(String_Germ);
  open tmp;
    type t     = string;
end;
*)
type String_t = string;

structure String =
struct
  open String;
  type t     = String_t;
  type Expre = String_Expre;
end

(*********************)

structure Prop_Germ : Type_Germ = 
struct
  type     t = unit;
  type Expre = Prop_Expre;
end;

structure Prop : Type_Germ = 
struct
  structure tmp = Germinate(Prop_Germ);
  open tmp;
end;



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



