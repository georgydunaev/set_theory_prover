(**
This file contains datatypes of the type theory of the proof assistant. 

It is not self-contained and it's inteded to be use by both half.ML and newchecker.ML
**)


type nat = Nat.t;

(**
A variable is free in two cases: when it has no binding level, and
when its binding level exceeds the amount of binders above it.
So technically, it is an unnamed unbound variable.
(Processing it must be stopped in most cases via the error message.)
**)

type Name      = string;
type MetaLevel = nat;
type BindLevel = (nat option);

datatype Variable =
  namelvl     of string (* * nat * (nat option) *) (* actual variable *)
(*
| VariableVar of Variable                    (* variable of a variable *)
*)
;

type LVariable = Variable; (* specifically for the case when the variable is of type TClass *)

(*
fun LVar (x:Variable) : LVariable = x;

datatype LVariable =
  LVar of Variable
;
*)

(** SML-type of bindings: **)
(* 1) for cases when the type is known automatically to be a "Class": *)
datatype 'at LBound =
    LBind of LVariable * 'at
;

(* 2) for cases when the type is not known: *)

type 'CongType GTyVariable = Variable * 'CongType;

datatype ('CongType,'at) GTyBound =
    TyBind of ('CongType GTyVariable) * 'at
;



(*+++++++++++++++++++++++++++++++++++++++++++++++++++++++*)

(* Loading alphabet: *)
PolyML.use "types/PreChar.ML";



(* Preparation for defining lists: *)
datatype ('Char_Expre___sion, 'Char_Expre___erpxE_list_Expre___sion)
  Pre_erpxE_list_Expre =
  HNil
| HCons of ('Char_Expre___sion) * ('Char_Expre___erpxE_list_Expre___sion)
;

(*** Intended type: it is defined later. ***)
(**

datatype 'Char_Expre erpxE_list_Expre =
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_list_Expre sion)
;

type 'Char_Expre erpxE_list_Expre =
  ('Char_Expre sion, 'Char_Expre___erpxE_list_Expre___sion) Pre_erpxE_list_Expre
;

**)

(*-----------------------------*)
(*
Expre |-> T
sion |-> rm
Expression |-> T_rm
*)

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
Есть у типа A какие-то конструкторы.
Консттрукторы типа A_Expre -- такие же, только принимают на вход экспрешены.
Осталось к ним только добавить переменные и антиквотации. Для этого есть политип sion.
Канструкторы типа
*)

(*
====
*)
(*
type 'Char_Expre erpxE_list_Expre =
  ('Char_Expre sion, 'Char_Expre erpxE_list_Expre sion) Pre_erpxE_list_Expre
;

type String   = Char_Expre erpxE_list_Expre sion;

type Variable = String Expression;
*)
(*
Variable =
String Expression =
String Expre sion =
(Char_Expre erpxE_list_Expre) sion Expre sion =

(('Char_Expre sion, 'Char_Expre erpxE_list_Expre sion) Pre_erpxE_list_Expre) sion Expre sion

*)
(*
====
*)
(*

String_Expre === 'Char list_Expre  === 'Char_Expre erpxE_list_Expre

*)
(*
type String = Char list;
*)

type 'a List = 'a list; (*todo more?*)
fun List2list l = l;
fun list2List l = l;

type Char_List            = Char List;

datatype String  =
  stri of Char_List
;

fun string2Char_List s = List.map char2Char (String.explode s);
fun Char_List2string l = String.implode (List.map Char2char l);

fun string2String (s         : string) : String = stri (string2Char_List s);
fun String2string ((stri cl) : String) : string = Char_List2string cl      ;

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

datatype ('Predicate, 'localPredicate) pCongType =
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
  | OSubtype of (CongType,(Prop_Expre sion)) GTyBound
;
  
datatype ('Class, 'Class_to_Prop) pClass =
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
  | CpLam   of Class_Expre sion LBound (* avoid using it, maybe delete it*)
*)
  (** Indefinite description: **)
  | pCEps   of 'Class_to_Prop
  (** Definite description: **)
  | pCIota  of 'Class_to_Prop
;

datatype ('CongType,'Prop,'Stmt,'Class_to_Prop,'Class) pProp = (*it's main usage is to store some of Props *)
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
(**L(* a boring first-order version of $\vdash$ *)L**)
  | pPIn    of 'Class * 'Class
  (** **)
  | pPIs    of 'Class * 'Class_to_Prop
  (*NEW; FIs means that a predicate on classes is true on a class. *)
  (**===========TEMPORARY:=============**)
  (*| FSubst of*)
  | pPEq    of 'Class * 'Class
  | pPSet   of 'Class
  | pPFunc  of 'Class
  | pPSub   of 'Class * 'Class
(*  | pPCF    of string   (* closed formulas *) *)
  (**==============META:================**)
  | pPTruth of 'Stmt  (** Other names: "Der", "True", etc **)
(**L\ \\
Set/Class--theoretic part of the definition:\\
Some necessary propositional symbols of class theory, which are built--in for the time being.
L**)
  (** Closure operator (it just bounds all variables as universal quantifier)**)
  | pPClosure of 'Prop
;

datatype ('Theory, 'Ctx, 'Fm) pStmt = 
    pAStmt  of 'Theory * 'Ctx * 'Fm
;

datatype
  ('a,'b) Fun_Obj =
  UO of ('a -> 'b)
and Predicate_Obj =
  PeO of (Class_Obj,Prop_Obj) Fun_Obj
and Class_Obj =
  CO of (Class_Obj, Predicate_Obj ) pClass
and Prop_Obj =
  PO of (CongType_Obj,Prop_Obj,Stmt_Obj,Predicate_Obj,Class_Obj) pProp

;

(*
datatype 
  ('a_expression,'b_expression) Fun_Expre =
  UO of ((Prop_Expre sion) LBound )
and
  Predicate_Expre =
  (Prop_Expre sion,Class_Expre sion) Fun_Expre sion
*)
datatype 
    Predicate_Expre =
 PeH of ((Prop_Expre sion) LBound)
and LocalPredicate_Expre =
 LeH of (CongType_Expre,(Prop_Expre sion)) GTyBound
and Class_Expre =
  CH of (Class_Expre sion, Predicate_Expre sion) pClass
and Prop_Expre =
  PH of (CongType_Expre sion,Prop_Expre sion,Stmt_Expre sion,Predicate_Expre sion,Class_Expre sion) pProp
 ;
*)

(*+++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++*)

datatype 'A_expre erpxE_list_Expre = (*transparent*)
    HNil
  | HCons of ('A_expre sion) * ('A_expre erpxE_list_Expre sion)
and
  String_Expre  = (*transparent?*)
    strih of Char_Expre erpxE_list_Expre sion (*transparent?*)
and
  Variable =
    vari  of String
and
  Variable_Expre =
    Hvari of String_Expre sion
and
  'a_expre sion = (** Type that adds variables and delayed computations. **)
  (*Variable: (EVar "х") represents (x:'a Expression)*)
    EVar    of Variable(* Variables for expressions! (not for 'a). *)
  (* Transparent injection of expressions 'a *)
  | EInject of 'a_expre (* It injects all constants of the type 'a_Expre. *)
  | ELazy   of 'a_expre sion Expre sion
  | EVal       of Value
and (* The type of semiexpression of the type of expressions of type 'a. *)
(** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_expression Expre =
 (* This polytype must be a transformation of Expre polytype, except for EVal. *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
    HVar    of  Variable_Expre sion
  | HInject of 'a_expression (*Expre sion*) (*transparent?*)
  | HLazy   of 'a_expression Expre sion Expre sion
  (* this is optional: "| newHVal       of Value_Expre sion", but is an overcomplication *)
and (*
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
  'a_enum Enumeration_Expre =
    numeral of 'a_enum (**) (* Injectit is kinda "H of 'a" *)
and
(*+++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++*)
 Class_Expre =
  (** An arbitrary class constant(for demo): **)
    HCc
  (**===========TEMPORARY:=============**)(*it can be deleted later*)
  (** Class constructors, which are useful for formulating axioms, just built-in: **)
  | HCEmptySet
  (** The class of all sets: **)
  | HCSets
  (** Powerclass: **)
  | HCPower of (Class_Expre sion)
  (** Image of a functional class: **) (* It is of the first-order. *)
  | HCImage of ((Class_Expre sion) * (Class_Expre sion))  (* It can be defined. *)
  (* etc *)
  (**===========NECESSARY:=============**)
  (** Class comprehension: **)
  | HCKappa of (Prop_Expre sion) LBound
  (* in this case, it is automatically assumed that type of the binding variable is OClass *)
(*CLam
  (** Lambda-abstraction: **)
  | CLam   of (Class_Expre sion) LBound (* avoid using it, maybe delete it*)
*)
  (** Indefinite description: **)
  | HCEps   of (Prop_Expre sion) LBound
  (** Definite description: **)
  | HCIota  of (Prop_Expre sion) LBound
  (**==============META:================**)
(*META-*)
  (** Quotation and antiquotation for classes: **)
(* OLDSHIFT
  | CShift of (Class_Expre sion) Shift
*)
(**)
  (** Class variable: **)
  (** DELETEITAFTER | CHVar   of LVariable **)
(*
  (*new: remark  CEVar NOT EQUAL TO CEAntiquote o EVar *)
*)
  (** DELETEITAFTER | CHAntiquote of (Value,(Class_Expre sion)) GTerm*) (*todo: move it *)
(*
  (** New alternative quotation: (two constructors) **)
  | CUse of (Class_Expre sion)      (* import and interprete the term in the current environment *)
  | CRef of (Class_Expre sion) Obj  (* antiquotation: open locally outer context *)
*)
(*
  (** no need in CObj -- broken! **)
  | CObj of (Class_Expre sion) (* a model of a code *)
*)
  (********** Encoding the syntactic entities: **********)
  (**
  Basically, if (t:A), then (Enc(t) \in Emb(A)).
  Is "Emb" a good name? It is a class of certain type's terms.
  It is an embedding of some of SML-types.
  It may be called an "almost inner model", because
  it interpretes terms with classes, so
  it can't send "Type" anywhere inside the conglomerate of all classes.
  (Moreover, the requirement "Emb(A) = Enc(A)" may not hold too.)
  **)
  (**
  A constructor "CEnc" simulates the encoding function "Enc".
  The output of such function Enc is a class,
  which is a class-theoretic model of syntactic entity's code.
  Note, that a value can have free variables, and then the encoding
  will also depend on these variables.
  (because for "shortness" and "flatness" of the formulas, all variables
  are considered as metavaribles by default, and one needs to use Quotation,
  to actually produce a purely symbolic formula/variable/term/etc.)

  const(x) = Antiquote(x) =

  "the standard numeral of the code of phi"
  In diagonal lemma:
  Numbering is a function that takes a QUOTED formula and produces a natural number out of it.
  Numeral is a

  "standard" refers to the idea that phi was implicitly quoted;
   and the assumption that it doesn't have zero level antiquotations.
  So the term that is produces is closed.

  7 9 = Quote o Enc?

  Numeration is a function, that produces a number.
  **)
  (*Variants:
  1) (using the membership relation)

  (in case of term-type pair)
  "low-level"
  CEnc of Syntax
  CEmb of SetType

  2) (also using the membership relation)

  (in case of type-typeclass pair)
  "middle-level"
  CEmb of SetType
  ( )  of (Class_Expre sion)


  2a) Any interesting examples?...
  Functions(in sense of "class of functions")
  Universes
  SetTypes

  2b)  But it all can be done with using predicates on classes! What for?
  IDK

  2c)
  SetType are valuated as sets anyway.
  So in MK, there is no need for this "middle-level" type theory!
  SetType are sets, and a class is availible for _any_ formula.

  2d) Why do I need it?
  In MK, the only thing that is special about "middle-level type theory"
  is that it's types are guarantied to be classes,
  but also it restricts its terms to necessarily be sets.

  In NBG it is weaker that (3), because it has less types and because it has less terms.
  In MK it is weaker that (3), because it has less types("\phi(x)" vs. "\phi(x)/\(x set)") and because it has less terms.


  3) (using the unary predicates on conglomerate of all classes)  "high-level"
    () of (Class_Expre sion)
  app  of CongType  ?

  Not possible to include...
  *)
  | HCEnc of Syntax_Expre sion (* the output here is a term of a model of a syntactic entity *)
  (** Embedding of types: **)
  (**
   For every (fixed) interpretation of variables, all encodings of terms
   are memebers of the embedding class of the corresponding type.
  **)
(* CEmb is DEPRECATED; "| CSetEmb of SetType" is possible, but it seems unnecessary.
  | CEmb of (*TODO: SetType-not enough?Enough...  (Class_Expre sion) is also enough! DEPRECATED *)
  (*CURRENTLY WRONG:*)CongType(*SetType*) (* the output here is a small set of syntactic things/expressions/terms *)
*)
  (********** Embedding of the semantic entities: **********)
  (**
     "CVal"
     Simulacrum of the function which converts any Value to (Class_Expre sion).
     It helps to abstract from particular implementation of a value.
     Since it is implemented in SML, then there is such class,
     because SML has a model. No need to redo its construction.
     Example:
       CVal(VNatTerm(max(x,y))) = union({CVal(VNatTerm(x)),CVal(VNatTerm(y))})
  **)
(*
  | CHVal       of Value (* semantic; it is both interpretation and "type conversion". *)
*)
(*| CSetType of SetType  ( CSetType === (CVal o SESetType) ) *)
(*
  | CInterpr of Value ( * semantic * )
( **
 A constructor CInterpr simulates the interpretation function from Value to Class.
Let's call this function "Val2Class".
It is not implemented but it should exist. (And it does exist.)
     Everything is a class in the class theory, so CVal simulates building of a class.
** )
  | CVal of Value ( * semantic * )
( ** TYPE CONVERSION  ("(Class_Expre sion)" works very much like "void*" from C++)
[Technical]
 A constructor "CVal" simulates a partially defined function
 of type conversion from Value to Class.
     If CVal is given a class as an argument, then it simply returns the same class.
If the argument(a value) of Val2Class is a class of my theory, then it returns that class.
Otherwise, it is an unspecified default Class, e.g. the empty class.
It is implemented as a constructor, and not as a function,
because Value has a constructor of form (VDec t), which makes
it impossible to know the value, e.g. in case if the class t is just a class--variable.
** )
*)
(*-META*)
(*
and PropTermListTerm =
    PELEVar       of Variable
  | PELEConst     of ((Prop_Expre sion) list)
  | PELEAntiquote of PropTermListTerm Expre sion
*)
(*!!!
and 'a ExpressionTra =
  Expression_id of (Value,'a) GTerm
*)
(*
and VoidTerm =
    VoidVar of Variable
(*| VoidQuote of Void.t (It both is useless and complicates the theory with SML-related things, so it is certainly forbidden.) *)
  | VoidAntiquote of VoidTerm Expre sion (*(Value,VoidTerm) GTerm*)
(*| VoidDefault  (This is forbidden since there are no constants of type Void: that creates
necessity of variable use, e.g. sth like "default void variable", so it is also forbidden) *)

type VoidExpre = Void Enumeration_Expre;
*)
(*
In general, there is no need in "default xxx term", because
the type which semantics contains undefinable objects, usually have constants.
Also a quote of a constant term is also a constant term,
so there is no need for it to be in 'a Term definition too.
*)
(*
and
  'a TermTerm =
    EEyVar       of Variable
  | EEQuote     of 'a Term
(*
| EEAntiquote of 'a TermTermTerm
*)
  | EEVal       of Value
and
(* outdated implementation*)
'a Term =
    EyVar       of Variable     (* variables for terms, like x t phi *)
  | EQuote     of 'a           (* "quote" *) (* constants*)
  | EAntiquote of 'a TermTerm  (* "antiquote"/"cite" *)
  | EVal       of Value
*)
(* new implementation?
and
'a_expression Term =
    Enos       of 'a_expression   (* The expression which is not simulated. *)
  | EVal       of Value           (* The expression which is simulated.     *)
*)
(*
and
  Class_ExpressionTra = (* "Tra" means "transparent". It is not YET Class_ExpressionTra in fact. *)
    CEVar       of Variable
  | CEInject    of Class_Expre  (*temporary, transparent*)
  | CEAntiquote of Class_ExpressionTra Term  (*|->(Class_ExpressionTra ExpressionTra)*)
*)
(*
and
  Class_Expression =
    CE_id of Class_Expre sion
*)
(*
and
  ClassTerm =
    CEnos       of Class_Expre sion
  | CEVal       of Value  (* then i will have to do it for every type ... *)
*)
(*
1) move CHVar  to  Class_ExpressionTra type as CEVar
2) do similarly with CHAntiquote
3) do similarly with CHVal
4)
"Class_ExpressionTra |-> Class_Expre sion"
"CEInject |-> EInject"

*)
(* The last step is:
and
  Class_ExpressionTra =
    CE_id of Class_Expre sion (* transparent *)
*)
and (** Type of contexts: **)
  Ctx =
    XCtx of ((Prop_Expre sion) list)
and
  CtxExpre = 
    XHCtx of ((Prop_Expre sion Expre sion) list)
(* Type Ctx already consists of terms, so no need to make it a term artificially:
  (Ctx Expre sion) works as intended. *)

(* NO NEED FOR
and (** Type of contexts' terms: **)
  CtxTerm =
    XECtx of ((Prop_Expre sion) list)
  | XEVar of Variable
  | XEAntiquote of CtxTerm Expre sion
( *| CVal2Ctx of Value
PropGround
* )
*)
and
  Stmt = (* it is actually a Quote part of StmtTerm ... "StmtHalfterm" *)
    AStmt  of Theory * Ctx * (Prop_Expre sion)
and
  (** Type of statements: **)
  Stmt_Expre = (* it is actually a Quote part of StmtTerm ... "StmtHalfterm" *)
    AStmt  of (Theory_Expre sion) * (Ctx_Expre sion) * ((Prop_Expre sion) Expre sion)
  (* Type Stmt already consists of terms, so no need to make it a term artificially:
  (Stmt Expre sion) works as intended. *)
(*
Originally it is: "AStmt  of (Theory_Expre sion)* (Ctx Expre sion) * (Prop_Expre sion)".
But due to metalevel type-to-term shift, so it needs to be changed.
*)
and
 (** Type of theories: ("au" is a postfix for a theory names) **)
  Theory_Expre =  (* todo: rename to (Theory_Expre sion)? *)
  (* Predefined constants: *)
    HITau (** consistent, recursively axiomatizable foundational theory,
            it is being partially implemented, it is a metatheory of Fau  **)
  | HIFau (** completion of a foundational theory, not recursively axiomatizable **)
  | HIQau (** Robinson's arithmetic theory **)
  | HIWau (** arbitrary first order theory **)
and
(* probably it doesn't fit into the concept. (But maybe ok.) *)
  Prop = (* (underdefined) *)
    Prop_Antiquote of (Prop_Expre sion)   (* either "Trueprop" or "totype" meaning. No. Just "totype". *)
 (* no 
 "| PropVar   of Variable", since assignment is defined on variables for syntactic entities only*)
and
  'a_expre erpxE_Object =
     Object_Antiquote of 'a_expre sion
type Class = Class_Expre erpxE_Object
and
  Class = (* (underdefined?) *)
     Class_Antiquote of (Class_Expre sion)
(* no
 "|  ClassVar       of Variable", because the variables of this very _program_ are variables for classes. *)
and
  (** Definition: a formula is a term of a proposition. **)
  (** Type of formulas: **)
 Prop_Expre = (*it's main usage is to store some of Props *)
  (**===========NECESSARY:=============**)
    HPBot
  | HPTop
  | HPNeg   of (Prop_Expre sion)
  | HPImpl  of (Prop_Expre sion) * (Prop_Expre sion)
  | HPIff   of (Prop_Expre sion) * (Prop_Expre sion)
  | HPAnd   of (Prop_Expre sion) * (Prop_Expre sion)
  | HPOr    of (Prop_Expre sion) * (Prop_Expre sion)
  (* Simple variant of quantifiers don't need a type.
     For them "Class" is assumed to be the type of the bound variable.
  | FSimpleFora of ((Prop_Expre sion) LBound)
  | FSimpleExis of ((Prop_Expre sion) LBound)
  *)
  | HPFora  of CongType * ((Prop_Expre sion) LBound)
  | HPExis  of CongType * ((Prop_Expre sion) LBound)
(** For quantifiers, "a type of variable" must be stated explicitly for variable binding. **)
(*| FTruth   of ((Class_Expre sion) * (Class_Expre sion) * (Class_Expre sion)) *)
(**L(* a boring first-order version of $\vdash$ *)L**)
  | HPIn    of (Class_Expre sion) * (Class_Expre sion)
  (** **)
  | HPIs    of (Class_Expre sion) * Predicate (*(Prop_Expre sion) LBound*)
  (*NEW; FIs means that a predicate on classes is true on a class. *)
  (**===========TEMPORARY:=============**)
  (*| FSubst of*)
  | HPEq    of (Class_Expre sion) * (Class_Expre sion)
  | HPSet   of (Class_Expre sion)
  | HPFunc  of (Class_Expre sion)
  | HPSub   of (Class_Expre sion) * (Class_Expre sion)
  | HPCF    of string   (* closed formulas *)
  (**==============META:================**)
  | HPTruth of Stmt  (** Other names: "Der", "True", etc **)
(**L\ \\
Set/Class--theoretic part of the definition:\\
Some necessary propositional symbols of class theory, which are built--in for the time being.
L**)
  (** Closure operator (it just bounds all variables as universal quantifier)**)
  | HPClosure of (Prop_Expre sion) (* no need?, since "$\Wau \vdash \phi$" works, so todo: remove*)
(*META-*)

(**L\ \\
  If one gets rid of Val, then it will be necessary to add DecPropTerm here, DecClass in Class, etc.
\ But also I will be able to get rid of FVal2PropTerm.
\ Why Value may be useful? Since Enc and Dec are declared,
\ but not computed anyway, I will have to try to call a procedure which attempts a "normalisation"
\ whenever it is needed and hope that it will do the job. Since the task is futile, it can stay,
\ because it creates a setting for developing a better type theory. (with functions, etc)
\ A Greek letter $\phi$ with a dot is just a notation for Antiquote (FVar $\phi$).
\ Antiquote is more useful than just a variables metalevel, because it allows to include
\ structures, bigger than just a variable.\\

 It it useful for example, in the context of the Diagonal Lemma:\\
 Upper corner brackets: "(AntiquoteProp o EncProp)" , so $\ulcorner \varphi \urcorner$ is by definition $\overline{\alpha(\varphi)}$.
\ Lower corner brackets "(DecProp o QuoteProp)" are usually necessary in the proof assistant on the right side of the "|-" symbol($\vdash$), but they are
\ not usually written in the standard mathematical notation
(see \url{ https://en.wikipedia.org/wiki/Diagonal_lemma }).
L**)
  (** Variables AND Quotation and antiquotation for formulas: **)
  (*
  | FShift of (Prop_Expre sion) Shift (** this is for expressive meta **)
  *)
  (*
  FVar is a constructor of proposition
  which argument is a variable for PROPOSITIONS e.g.: p1, p2, p3, ...
  Do not confuse it with variables for FORMULAS : phi1, phi2, phi3, ...,
  which are implemented as EVar, a part of the sml-type 'Term'.
  *)
(*
  | FVal  of Value (** this is here because VDec is one of constructors of Value **)
  | FVar   of Variable
  | FAntiquote of (Prop_Expre sion) Expre sion
*)
(*-META*)
(**      Theory  **)
(***** =================================BORDER================================= *****)
(**  Metatheory  **)
and
  (** Type of substitutions: (it is not part of the language) **)
  Restr =
    RSubst of Variable * Value
and
(*
Types on classes are modelled as unary predicates.
So all of the dependent types, etc, may be done in CongType, because it is also about classes.
The idea of small types is in saving the information that a type itself is also a set.

It may be possible to track this. (But also, why it is important for my tasks?..)

*)
  (** Type of small types (of the kind named "Set"): **)
  SetType = (* IT IS RATHER AN SML-TYPE OF BASIC TYPES OF CONSTANTS! *)
  (* SYVar of Variable ( ** Variables for small types. ** ) *)
  (** Q: Must they be (lazy-)typed?                                   A: Not here.   **)
  (** Q: "Cumulative hierarchy" OR "Universes don't share variables"? A: The second. **)

  (*** CONSTANTS: ***)
  (**** Theory-related constants of types: ****)
  (* storable: *)
    SYCtx (* not only a list of formulas, but also variables for it! *)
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
  | SYUn of nat (** A simple variant of implementation. ToDo: index type for universes. **)
  (** SYCongTypeTerms is a set-level type of terms of any particular conglomerate-level type. **)
  | SYCongTypeTerms of CongType Expre sion (*(Value,CongType) GTerm*) (** a set of ALL terms of...; (SYCongTypeTerms OClass)=("SYCongType OClass") **)
  (*| SYTermsOf of ... no need, it is via conglmerates: (SYCongTypeTerms o OSmallType) *)
  (*| SYTypeTerm*)
  (*
    A quote of a proposition is a formula.
    A quote of a formula is "(Prop_Expre sion) Expre sion".
    TODO: There is a need for notation agreement in order to distinguish SML-types and MK-types.
    TODO: be more careful with use of quotations in comments, they mean something...
  *)
and Sort = (* it is not used. just for understanding *)
    sets
  | classes
  | conglomerates
(** SML-type of conglomerate-level types(i.e. types of classes): **)
and CongType = (* NAMES ARE AS IN THEORY *)
    (* no variables here! *)
    (* Terms of ? *)
  (** user-defined conglomerates: **)
    CongDef of (Prop_Expre sion) LBound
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
  | OSubtype of (CongType,(Prop_Expre sion)) GTyBound
(*
(OSubtype OClass P)  === (CongDef P)
*)  
  
(**** Rocq-related things (* TODO: MOVE IT*)
  | OSetTypei
  (* OTypei has set size for each i *)
  | OSetType (* in Rocq sense of "TypeInfinity" *)
  (* OType has class size *)
  | OSetTypeclass (* in Rocq sense*)
  (* OTypeclass has conglomerate size *)
****)

  (* the following is unnecessary:
  (** Subconglomerates of OSet:
  (no need! just inherit it from Syntax )
  **)
  | OType of Nat.t (* denotes the universes *)
  (** Subconglomerates of OClass:
  (no need! just inherit it from Syntax )
  **)
  | OType  (* (denotes a complex subconglomerate OSet) *)
  *)
  | OSmallType of SetType  (* a kind of a constructor OSmallType is (SetType -> CongType) *)
(*
and Type = (*it's not a type, it's a CongType! *)
    OProp
  | OClass (* a model of this type is a conglomerate of all classes *)
  | OSmallType of SetType  (* a kind of a constructor OSmallType is (SetType -> Type) *)
*)
  (* not sure if it is "small" or not *)
(* NEW:
It is not possible to store a class, only a class term.
It is not possible to stora a proposition, only a formula. ((formula) = (proposion term))

Values and their types:

(* values with a quotation-induced shift of type: *)
to_string (typeof (VProp      (f:(Prop_Expre sion))       )) = "Prop"
to_string (typeof (VClass     (c:(Class_Expre sion)))) = "Class"

(* values without a quotation-induced shift of type: *)
to_string (typeof (V(Prop_Expre sion)  (f:(Prop_Expre sion))       )) = "OProp"
to_string (typeof (V(Class_Expre sion) (c:(Class_Expre sion)))) = "O(Class_Expre sion)"

Idea: "Syntactic objects coincide (or almost coincide in case of bindings) with their terms."
(if De Bruijn's index is used, then it seems to coincide, but the display of formmulas is more old-fashioned, with named variables. But it still needs to be of different type i suppose, otherewise confusion on the lower level(on a quote-level).)

*)
and Syntax_Expre = (*
(not the whole)
NO TYPE SHIFT HERE, because elements are already terms. Is it a SML-level subtype? *)
  (**** Tiny syntactic objects: ****)
    (*SETypedVariable  of Variable*)
(*
PREFIX "E" MEANS IT IS A TERM
...
*)
    SECtx        of Ctx Expre sion (*(Value,  Ctx) GTerm*) (* (Prop_Expre sion) list & variables of type "Ctx"*)
  | SETheory     of (Theory_Expre sion) (*todo: add variables and antiquotation *)
  | SEPrf        of Prf Expre sion (*(Value,  Prf) GTerm*) (* Prf = ThmTerm (maybe)*)
  | SERestr      of Restr Expre sion (*(Value,Restr) GTerm*)
  | SEStmt       of Stmt Expre sion (*(Value, Stmt) GTerm*)
(*?  | SEProp       of   (Prop_Expre sion) *)
  (*
     Idea: ALL: Stmt and 'CtxTerm' and TheoryTherm must have variables!
     Answer: NO, WRONG! Only something that is not "storable".
        So, only (Prop_Expre sion), (Class_Expre sion), (Theory_Expre sion). (And, MAYBE, CongType, or maybe not.)
        Also RealTerm, ComplexTerm, etc. (anything that is uncountable is stored as terms)
        (also something that is countable, but that is hard or impossible to define.)
  *)
  (* HOPEFULLY OBSOLETE
  | SEVari      of Variable
  *)
  (** (inheritance of some standard SML types as small objects...) **)
  | SEUnit
  | SEBool      of  bool Expre sion (*(Value,  bool) GTerm*)
  | SEString    of  string  Expre sion (*(Value,string) GTerm*)

  | SESetType   of SetType(* no modifictors *)
(*
  | SECongType of CongType
*)
  (* Is SEDec useful? *)
  | SEDec       of (Class_Expre sion) * SetType (* What is a default value if cannot decode emptyset or better V and move it to Value?*)
and Predicate = (* this SMLtype is given only for demonstration purposes of "type unfolding" *)
    PDef        of (Prop_Expre sion) LBound
  | PEmb        of CongType
(* PEmb is optional; It allows avoiding implementing all of the semantics immediately. *)
and FamilyTerm =
    FEId    (*just a constant, identity class-functions, as a family. Not in use. *)
and Value = (* THERE IS A TYPE SHIFT HERE! *) (* the most general sml-type of terms*)
  (**** Arbitrary, potentially large objects: ****)
    VClass      of    (Class_Expre sion)
  | VSet        of Syntax
  | VProp       of    (Prop_Expre sion)
  | VFamily     of  FamilyTerm
(* "Value" = "AnyTerm", except from itself and other either technical or paradox-risky things: conglomerates, simulations, encoder-decoders, quotations-antiquotations *)
(*
There are two typings:
1) Typing of a Syntax with a Syntax, such that their the valueation of judgment is set-theoretically true. ("(ta:tA)" |-> "for any (v:Variable->Class), F |- < v(ta) in v(tA) >" )

*)
  | VDec        of (Class_Expre sion) * CongType
  (** VDec is here because implementing a decoder for an arbitrary class is too hard **)
(**
partial [almost-]impossible-to-implement function as a constructor
it considers a class as code of a value, and decode it as an actual value (non-specified one).
It is very non-constructive: we just assume that there is such a function.

What is guaranteed is that Dec(Enc(va)) === va.
I simulate that this function is implimented.
The expressions "(Dec t)" for arbitrary class "t" should be understood
 and treated as if it is a value, which is obtained by one of the
 previously written constructors.
It is useful to convert it to an explicit value, when it is possible,
 and to leave it ambiguous, when it is not possible.
**)
(* LATER
and Expr = ( ** to be developed... Make it abstract ('E, 'Y) Expr. ** )
  ( **** Lambda-calculus: **** )
  ( ** General ** )
    var of Variable     ( ** variables   ** )  ( *it used to be Variable * )
  | con of Value        ( ** constants   ** )
  | abs of CongType * (Expr LBound)   ( ** abstraction ** ) ( *it used to be SetType* )
  | app of Expr * Expr  ( ** application ** )
*)
(*
and 'a Tree =
        PCheat_cmd  of Stmt
  | PWeakening_cmd  of  (Prop_Expre sion) * ('a Tree)
  |      PWeak_cmd  of    (Ctx Expre sion) * ('a Tree)
  |     PInCtx_cmd  of    (Ctx Expre sion) * ('a Tree)
  |        PA0_cmd  of Variable
  |        PS1_cmd  of (Theory_Expre sion) * (Ctx Expre sion) * (Prop_Expre sion) * Value * Variable
  |     PCredo_cmd  of ('a Tree)
  |     POmnis_cmd  of ('a Tree)
  |    PHenkin_cmd  of ('a Tree)

  |        PMP_cmd  of        ('a Tree) * ('a Tree)
  |     PIdent_cmd  of (Theory_Expre sion) * (Prop_Expre sion)
  |       PCut_cmd  of        ('a Tree) * ('a Tree)

  |     PAnd1L_cmd  of  (Prop_Expre sion) * ('a Tree)
  |     PAnd2L_cmd  of  (Prop_Expre sion) * ('a Tree)
  |      PAndR_cmd  of        ('a Tree) * ('a Tree)

  |      POr1R_cmd  of  (Prop_Expre sion) * ('a Tree)
  |      POr2R_cmd  of  (Prop_Expre sion) * ('a Tree)
  |       POrL_cmd  of        ('a Tree) * ('a Tree)

  |     PImplL_cmd  of        ('a Tree) * ('a Tree)
  |     PImplR_cmd  of        ('a Tree)

  |      PNegL_cmd  of  (Prop_Expre sion) * ('a Tree)
  |      PNegR_cmd  of        ('a Tree)

  |     PForaL_cmd  of  (Prop_Expre sion) * Value    * Variable * ('a Tree)
  |     PExisR_cmd  of  (Prop_Expre sion) * Value    * Variable * ('a Tree)
  |     PForaR_cmd  of  (Prop_Expre sion) * Variable * Variable * CongType * ('a Tree)
  |     PExisL_cmd  of  (Prop_Expre sion) * Variable * Variable * CongType * ('a Tree)

  |   PComprAx_cmd  of  (Prop_Expre sion) LBound
  |  PEpsIndAx_cmd  of  (Class_Expre sion)
  |  PPowSetAx_cmd  of  (Class_Expre sion)
  |     PEqDef_cmd  of   LVariable * LVariable
  |    PIffDef_cmd  of  (Prop_Expre sion) * (Prop_Expre sion)
  |    PSubDef_cmd  of   LVariable * LVariable  * LVariable
  |    PSetDef_cmd  of   LVariable * LVariable
  |    PPowDef_cmd  of   LVariable * (Class_Expre sion)
*)
(*
and
  Cmd = (* one-level tree of commands, without underlying proof objects *)
            RawStmt     of Stmt
  (*====================================================================*)
  |     PCheat_cmd  of Stmt
  | PWeakening_cmd  of  (Prop_Expre sion) * Cmd
  |      PWeak_cmd  of    (Ctx Expre sion) * Cmd
  |     PInCtx_cmd  of    (Ctx Expre sion) * Cmd
  |        PA0_cmd  of Variable
  |        PS1_cmd  of (Theory_Expre sion) * (Ctx Expre sion) * (Prop_Expre sion) * Value * Variable
  |     PCredo_cmd  of Cmd
  |     POmnis_cmd  of Cmd
  |    PHenkin_cmd  of Cmd

  |        PMP_cmd  of        Cmd * Cmd
  |     PIdent_cmd  of (Theory_Expre sion) * (Prop_Expre sion)
  |       PCut_cmd  of        Cmd * Cmd

  |     PAnd1L_cmd  of  (Prop_Expre sion) * Cmd
  |     PAnd2L_cmd  of  (Prop_Expre sion) * Cmd
  |      PAndR_cmd  of        Cmd * Cmd

  |      POr1R_cmd  of  (Prop_Expre sion) * Cmd
  |      POr2R_cmd  of  (Prop_Expre sion) * Cmd
  |       POrL_cmd  of        Cmd * Cmd

  |     PImplL_cmd  of        Cmd * Cmd
  |     PImplR_cmd  of        Cmd

  |      PNegL_cmd  of  (Prop_Expre sion) * Cmd
  |      PNegR_cmd  of        Cmd

  |     PForaL_cmd  of  (Prop_Expre sion) * Value    * Variable * Cmd
  |     PExisR_cmd  of  (Prop_Expre sion) * Value    * Variable * Cmd
  |     PForaR_cmd  of  (Prop_Expre sion) * Variable * Variable * CongType * Cmd
  |     PExisL_cmd  of  (Prop_Expre sion) * Variable * Variable * CongType * Cmd

  |   PComprAx_cmd  of  (Prop_Expre sion) LBound
  |  PEpsIndAx_cmd  of  (Class_Expre sion)
  |  PPowSetAx_cmd  of  (Class_Expre sion)
  |     PEqDef_cmd  of   LVariable * LVariable
  |    PIffDef_cmd  of  (Prop_Expre sion) * (Prop_Expre sion)
  |    PSubDef_cmd  of   LVariable * LVariable  * LVariable
  |    PSetDef_cmd  of   LVariable * LVariable
  |    PPowDef_cmd  of   LVariable * (Class_Expre sion)
*)
and
  PrfExpre = (* Prf = ThmTerm *)
        PCheat_prf of Stmt
  | PWeakening_prf of ((Prop_Expre sion) Expre sion) * Prf
  |      PWeak_prf of (Ctx Expre sion) * Prf
  |     PInCtx_prf of (Ctx Expre sion) * Prf
  |        PA0_prf of (* (Ctx Expre sion) * *) Variable  (** The variable here is intended for classs **)
  (*
  |        CA1_prf of (Ctx Expre sion) * (Prop_Expre sion) * (Prop_Expre sion)
  |        CA2_prf of (Ctx Expre sion) * (Prop_Expre sion) * (Prop_Expre sion) * (Prop_Expre sion)
  Todo: just write all axioms from the PDF here.
  *)
  | PS1_prf of (Theory_Expre sion) * (Ctx Expre sion) * ((Prop_Expre sion) Expre sion) * Value * Variable
 (* during the checking it must confirm, that a value has a type(i.e. CongType),
 which is the same as a variable type(i.e. CongType) *)
  | PCredo_prf  of Prf
  | POmnis_prf  of Prf
  | PHenkin_prf of Prf (* (Variable) * (Prop_Expre sion) *)
(**
      Fau, Gamma |- exists x, phi
      ---------------------------
      Fau, Gamma |- phi[Witness("exists x, phi")/x]
**)
(**L
\ \\
In general:
\[
 \text{Witness}(\Wau, \Gamma, f) := (\varepsilon (t: \Class_Expression), \exists p\in \Prf, (p:(\Wau, \Gamma \vdash f))))
\]
\noindent In particular:
\[
\text{Witness}(\Wau, \Gamma, \exists x, \phi) := \text{HenkinConst}(\exists x, \phi)
\]
But it already encodes proofs...
L**)

  |        PMP_prf of Prf * Prf
  |     PIdent_prf of (Theory_Expre sion) * ((Prop_Expre sion) Expre sion)
  |       PCut_prf of Prf * Prf

  |     PAnd1L_prf of ((Prop_Expre sion) Expre sion) * Prf
  |     PAnd2L_prf of ((Prop_Expre sion) Expre sion) * Prf
  |      PAndR_prf of Prf * Prf

  |      POr1R_prf of ((Prop_Expre sion) Expre sion) * Prf
  |      POr2R_prf of ((Prop_Expre sion) Expre sion) * Prf
  |       POrL_prf of Prf * Prf

  |     PImplL_prf of Prf * Prf
  |     PImplR_prf of Prf

  |      PNegL_prf of ((Prop_Expre sion) Expre sion) * Prf
  |      PNegR_prf of       Prf

  |     PForaL_prf of ((Prop_Expre sion) Expre sion) * Value    * Variable * Prf
  |     PExisR_prf of ((Prop_Expre sion) Expre sion) * Value    * Variable * Prf
  |     PForaR_prf of ((Prop_Expre sion) Expre sion) * Variable * Variable * CongType * Prf
  |     PExisL_prf of ((Prop_Expre sion) Expre sion) * Variable * Variable * CongType * Prf
  (*
  |     PSaved_prf of string
  |     PSaved_prf of Prf ref
  *)
  (*
  |   PWSelect_prf of Prf * (Prop_Expre sion)
  |    PDouble_prf of Prf
  |    PReduct_prf of Prf
  *)
  (** Built-in Axioms: **)
  |   PComprAx_prf of (Prop_Expre sion) LBound (* (W:(Class_Expre sion)).phi *)
  (**L(* Epsilon induction: $((\power K \subseteq K) \implies (\V \subseteq K))$ *)L**)
  |  PEpsIndAx_prf of (Class_Expre sion)(*K*)
  (* it is ok to use Class here, since no side conditions required. *)
  |  PPowSetAx_prf of (Class_Expre sion) (* (A set) -> (Pow(A) set) *)
  (** Built-in Definitions: **)
  (* forall A: forall B: ((A = B) <-> ((A $\subseteq$ B) $\land$ (A $\supseteq$ B)) ) *)
  |     PEqDef_prf of (LVariable) * (LVariable)
  |    PIffDef_prf of      (Prop_Expre sion) * (Prop_Expre sion)
  (* forall A: forall B: ((A $\subseteq$ B) <-> forall x, x in A -> x in B) *)
  |    PSubDef_prf of (LVariable) * (LVariable) * (LVariable)
  (* forall B: ( (B set) <-> exists x, x in B) *)
  |    PSetDef_prf of (LVariable) * (LVariable)
  (* Pow K = CKappa v (Sub v K) *) (* if v is not free in K *)
  |    PPowDef_prf of LVariable(*(v:(Class_Expre sion))*) * (Class_Expre sion)(*K*)
;

type Class_Expression = Class_Expre sion;


(**
Apply the following polytype only on Expressions.
**)
(*
type 'a_Expression Expre =  (Value, a_Expression) gExpre 

-- too bad, since it need Value to be defined or as a parammeter.
Better if EVal appear in "more advanced expression". ViExpression

*)
type 'a_Expression Expression = 'a_Expression Expre sion; (* two steps to make a type of expressions *)

(* Note:
Variable is not just an expression, (partially?) because it is better if it has different printer than it would have if it was an alias for a String_Expression type, which printer would give `<"v">` for EVERY variable.
*)

(*
Maybe introduce a "Enumeration" type, so there is no need in duplication of, e.g. Char and Char_Expre, Digit and Digit_Expre, etc. The enumeration type is just more primite variant of an expression type.)
*)
type Char_Expression = Char_Expre sion;
PolyML.use "types/PreString.ML";



(* TRUE BUT OUTDATED
type Variable_Expression = Variable_Expre sion; (* special case (repeat for every basic type)*)
*)

type   String_Expression =   String_Expre sion;

(*
type Variable_Expre      = Variable Expre; (*??? no!*)
*)


type Variable_Expression = Variable_Expre sion;

(*
TODO:
WHAT: forbid the use of function HInject and type Expre.
 HOW: via Opaque signature
 WHY: the type 'a_Expression must be an expression for real.
*)
fun EQuote (x:'a_Expre sion) : 'a_Expre sion Expression = EInject (HInject x); (*suspicious! -_-*)


