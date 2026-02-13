(* Loading alphabet: *)
(*
PolyML.use "types/PreChar.ML";
*)
(** Attempt of more standard notation:

https://en.wikipedia.org/wiki/Diagonal_lemma

"alpha :  Fm -> Nat"

"numer : Nat -> Nat.Term"

"S : Nat.Term -> Nat.Term"

"((false andalso b) orelse b2):Bool"

"( _ , _ |- _ ) : Theory * Ctx * Fm -> (Fm?) "


" phi implies psi " (natural language, not best for displaying)

"((psi->phi):Fm)"

"((phi->(psi->phi)):Fm)"

"((True((phi->(psi->phi)))):Prop)"
True:Fm->Prop

'True phi'



\bot = code(false)

"Fox any class x, the empty set is a subclass of x."
(x:Variable)


"Fox any class x, the empty set is a subclass of x."


**)


(***
======
Tasks:
======

[ ] Show "new symbols of the definion/axiom". (For the theorem it is an error.)



[ ] instead of flags, previous constructoras parameter


[ ] Fm_p?

[ ] For texts: "base color" so it is possible to return to it after a special symbol.


[ ]
Add the only metarule which violates levels, because 
1) it is believed to be true
2) it cannot be expressed via other rules like MP while preserving the "levels agreement".(which is "There are no references to the same term from, different levels" or sth like that)

F |- < F |- \phi >
-----------------
F |- \phi


[ ]

typeof(<dependent_if b then [|t1|] else [|t2|] fi>)
:=
[| simple_if b then typeof(t1) else typeof(t2) fi |]


[ ] Is the following true? 
"
class_if b then c1 else c2
=
simple_if b then (VClass c1) else (VClass c2) fi
"

[ ] "isFree" is just a simplified version of a three-valued function "statusof"(to be implemented)

datatype VarStatus =
  FREE
| BOUND  (* maybe add "of Huge.Col.Expression" ? *)
| UNKNOWN
;

[ ] (Maybe) Add "W, [] |- < ... >" after "\forall A:Type, " in the instantiation rule.

[Done] Get rid of AnyBound abstraction completely: it obscures the meaning.
[ ] Get rid of TyVariable_WEXPRESSION abstraction completely: it obscures the meaning. Because everything must be an expression, even variables. So actually, a "Type" must be displayed an understood as "Huge.Col" and stored as Huge.Col.Expression.



[ ] Instead of Variable_WEXPRESSION from AnyBound, use Variable.Expression together with a panic mode: raise an exception if a type is needed, but it is impossible to deduct it. Maybe also a special color for variables for displaying of unknown type?
Such approach may be called "hidden expressions", when some aeguments are expressions, but are in a sppecial way displayed as objectes.
(
This is specifically for the diplay of binders, substitution, and maybe even derivability! (and contexts!)
)
Meanwhile WISIWIG must be respected:
what is displayed as an output must also be parsable.

Moreover, Variables in that case must be treated even more nuanced: since they are typed in display, let's say with type Class, in order to avoid confusion, it should use different "escape brackets": "{| |}" instead of the usual "[| |]".

Displayed:
if
(v:Variable) = <c> = <[|Name "c"|]> = (Name "c")
then the following is the same:
(c:Class)
({|v|}:Class)
({|(v:Variable)|}:Class)

That's why the quantification over the variables must be the outermost: otherwise when it is specified, the substitution function will raise exceptions.

(------------------------------
Probably, the change of the variables must really start working on quantifiers, when the quantifier being changed is "one level deeper"(i.e. there is exactly one(sure?) HQuote somewhere between the quantifier and outer quantifier over variables).

The field_aqtcnt of simSubst_state is responsible for keeping the track of the level.

[ ] related advanced feature:
=============================

If 
1) the substitution function meet an occurence of  avariable for a formula, and
2) the difference of levels is exactly plus one (field_aqtcnt==1),
then simSubst may, instead of panic, replace it with a term: a lexical simultaneous substitution of that formula. (not yet implemented)


NONONONO: BETTER IDEA:
Actually, the level difference should be ZERO.
"hidden expressions" are not just hidden, they also don't increase a metalevel! (i.e. field_aqtcnt)


How to protect the following dumm statetement from specification?

forall (x:Class), (T |- <x in {x}>)
(
it is "dumm", because the binder "x" of the quantifier doesn't capture a variable occurence with the same name "x". The more meaningful "smart" one is

forall (x:Variable), (T |- < {| x |} in { {| x |} } >)
)

( Note:
Also do not confuse { |x| } with {| x |}:

  related: ( {| (     x       : Variable ) |} : 'a    )
unrelated: ( {  ( |(x:Class)| : Class    )  } : Class ) 

)

But it seems quite unnecessary to change all variables regardless of their type.
Therefore the "trimming technique" of specifying a typed Variable may be useful:

for "smart2":

forall (x:Class.Variable), (T |- < {| x |} in { {| x |} } >)


How the substitution function is supposed to behave then?
What is the type of x inside {| x |}?


----------------------------)



[Done] Simplify type system.
(too much "_Expression" in Kappa.)

[ ] Remove redundant "Truth" printings

[ ] ???

[ ] variable in substitution

[ ] revert changes of "!" quantifier

[ ] Make "IF" with VALUE as a stored type after "THEN" and "ELSE". It will add possibility of creating a "dependent IF".


***)


(**** Currently:
"
forall (x:A), phi
"

(x:A) # TyVariable

, but more recent:
"
!(x:A), phi
"

(x:A) # TyVariable.Expression
phi # Fm.Expression

       (EInject (HTyB (
       AnyBind
       (
         evty
       ,
         ef
       )
       )))     


  TyVariable_Expre =
    HTyV of (Variable_Expre sion) * (Huge_Col_Expre sion expre sion)

x # Variable_Expre sion
A # Huge_Col_Expre sion expre sion


Also low priority todo: "TyVariable_p".


****)

(**
Q: Is "Predicate" syntactic or semantic?
A: Semantic. There are notions like "Functional symbol", "Predicate symbol", therefore "predicate"="domain property".

Def. "Property" is a function from something to Bool.
Def. "Predicate" is a property (defined) on the domain of discourse.


Idea 1:
=======
Large types(a.k.a. large collection expression) are just terms(i.e. expressions) for predicates on the conglomerate of all classes. (Syntactic sugar?)

So a large collection is a predicate on the conglomerate of all classes.

(forall (x:A), phi) 
<->
(forall (c:Class), [|A|](x) -> phi[Dec(A)(c)/x])


"Class ~~~~~~ (fn _ => true)"

Idea 2:
=======

Dependent type in the following sense:
"(if b then 'a' else 0 fi) : (IF b THEN Char ELSE Nat FI)"

Then if-then-else operator must be defined not only on large expressions, but also on large types.


(IF b THEN Char ELSE Nat FI)
===
(fn x => (if b then isChar(x) else isNat(x) fi))


Idea 3:
=======

"Independent superlarge IF":
IF : bool * 'a * 'a -> 'a

"Dependent large if":
if : bool * Value * Value -> Value


**)

fun id x = x;

datatype VarStatus =
  FREE
| BOUND
| UNKNOWN
;

datatype IsBinder =
  IsBinder of bool
;


datatype 'a MyId =
  myid of 'a;

datatype ('a,'b) MyBinaryProduct_t =
  MyBinaryProduct_id of 'a * 'b;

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




(*** SIMPLE DATATYPES ***)
(** 1) Enumerations **)

datatype 'a_enum Enumeration_Expre =
  numeral of 'a_enum  (** = "Const of 'a_enum" **)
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
  ('self) Nat_p =
    pZ
  | pS of 'self
;

datatype Nat_t =
  Nat_id of (Nat_t) Nat_p
;


(** 6) String **)
type String_t = string;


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

type Name_Expre sion = String Expression;
*)

(*****
========
SYNONYMS
========


******)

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
  ... | SYpPi of 'Family_EXPRESSION
;
*)
(****)
(**
For easier creation of datatypes' expressions, datatypes are given as polytypes
**)
datatype
  (
    'Col,
    'Huge_Col_EXPRESSION
  ) Constructors =
  (**** Some basic programming-related constants of types: ****)
    U_WIP of string (** temporary "work in progress" type
              for debug purposes only **)
  (** stored: **)
  | UVoid (** It is implemented via structures. **)
  | UUnit
  | UBool
  | UTruth (**A synonym of UBool, since two-valued logic.**)
(**
  | UFm    (** Fm ~ Truth.Expression ~ Bool.Expression **)
**)
  | UNat
  | UChar
  | UString
  | UName (* ok, but no need *)
  (*...*)
  | UCtx
  | UPrf
  | URestr
  (* etc... *)
  (** non-stored: **)
  | UStmt
  | UTheory (*?*)
  (*
  | SYpTruth
  *)
  (* This is a type of variables, it will be obsolete(for the best) after implementation of De Bruijn indices.
  | SYVari of (*Small?*)Large_Type (* automatically labeled variables for each type. No implicit subtyping! *) (* [it will soon be obsolete!] *)
  *)

  (** NON-CONSTANT CONSTRUCTORS: **)
(* see above
  | SYpPi of 'Small_Type_LBound
  | SYpPi of 'Family_EXPRESSION
*)
  (** It is here instead of "Expr LBound", since range must be a small type, not a function. **)
  (**** Universes: (Assuming Tarski's axiom.) ****)
  | UUn of Nat_t (** A simple variant of implementation. ToDo: index type for universes. **)
  (** SYLarge_TypeTerms is a set-level type of terms of any particular conglomerate-level type. **)
(* LATER
  | SYpLarge_TypeTerms of Huge_Col_Expre sion
*)

  | UList          of 'Col
  | UBinaryProduct of 'Col * 'Col
  | UExpression    of 'Huge_Col_EXPRESSION (** special case **)
  | UVariable
  | UTyVariable
  | Us_Variable      of 'Huge_Col_EXPRESSION (** special case **)
  | UType (** the stored type of all availible large collections' expressions **)
  | UTerm (** the stored type of all availible large terms' expressions **)
  | ULOE (** the stored type of all availible large objects' expressions **)
;

(** for the "Set" universe, and for "Set.Expression" type **)
datatype
  (
    (*'Small_Type_LBound,*)
    'Huge_Col_EXPRESSION(*_Expression*),
    'Small_Col(** ~'SELF **)
  ) Small_Col_p =
    SYpConstructor of ('Small_Col,'Huge_Col_EXPRESSION) Constructors
  (** OBSOLETE
  | SYpList       of 'Small_Col
  | SYpExpression of 'Huge_Col_EXPRESSION(*_Expression*)
  **)
  (** (1)
  There are TWO types for lists: one is for small collections, the other is for large collections.

  A type structure models a definable conglomerate.

  "SYpList of 'Small_Col" is because, for example, the list of proper classes is not a set?
  **)
  (** (2) "SYpExpression of 'Huge_Col_EXPRESSION"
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

datatype
  (
    'Huge_Col_EXPRESSION,
    'Small_Col(*,
    'LPredicate*)
  ) Huge_Col_p =
    (**** Pre-defined conglomerates: ****)
    OpWoInPr (** temporary **)
  | OpLOST (** for debug purposes **)
  
(**** DELETED, KEPT FOR INFO
  | OpTruth (** corresponds to
      "(lam C, (C subset of { {} } ) )", 
      but may be better to keep underspecified
    **)
    (***** TODO?: REMOVE  
    use "Bool.Expression" instead
    *********)
    (** size of OpTruth is unspecified **)
  | OpFm (** TODO: move OpFm to small types **)
****)
  | OpSet 
    (** corresponds to "(lam C, (C set))",
     a.k.a. "((lam C, exists Q, (C in Q) /\ (C nonempty))"
     **)
    (*? contains all Small.Col if subtyping is enabled *)
    (** OpSet has class size **)
  | OpClass
    (** corresponds to predicate "(lam C, \Top)" **)
    (** OpClass has conglomerate size **)
  | OpFamily
    (** OpFamily has a big definition (cf. the book),
        it will be added later
     **)
  (* OpFamily has conglomerate size *)
  (* OSubtype (TyBind (x,X) ) *)
  (*
  ('LPredicate, 'localPredicate) Huge_Col_p
  | OSubtype of 'localPredicate
  *)
  (*todo?*)
  (**
  Any small coollection is (automatically) also a large collection:
  **)
  | OpSmall of 'Small_Col (** OBSOLETE?:
   it can be defined now.
  **)
  | OpConstructor of ('Huge_Col_EXPRESSION,'Huge_Col_EXPRESSION) Constructors
(** OpConstructor is used instead of repeating
small constructors.
"
  | OpList        of 'Huge_Col_EXPRESSION
  | OpExpression  of 'Huge_Col_EXPRESSION
  ...
"
This is done so the type of an expression
is immediately availible at any time and requires no
additional calculations.
**)
(**todo?
  | ODef of 'LPredicate (** user-defined conglomerates **)
**)
;



(* " PCheat_tree" *)
datatype
  (
    'Stmt_EXPRESSION,
    'Truth_EXPRESSION,
    'Prf_EXPRESSION,
    'Ctx_Expression_EXPRESSION,
    'VARIABLE,
    'Theory_Expression_EXPRESSION,
    'Large_Obj_Expression_EXPRESSION,
    'Large_Type,
    'Class_Expression_EXPRESSION,
    'LVariable,
    'Truth_Expression_EXPRESSION,
    'Truth_Expression_LBound
  ) Prf_p
 =
        PCheat_prf  of 'Stmt_EXPRESSION
  | PWeakening_prf  of 
  
  'Truth_EXPRESSION(*_Expression*) * 'Prf_EXPRESSION
  |      PWeak_prf  of    ('Ctx_Expression_EXPRESSION) * 'Prf_EXPRESSION
  |     PInCtx_prf  of    ('Ctx_Expression_EXPRESSION) * 'Prf_EXPRESSION
  |        PA0_prf  of 'VARIABLE
  |        PS1_prf  of 'Theory_Expression_EXPRESSION * ('Ctx_Expression_EXPRESSION) * 'Truth_EXPRESSION * 'Large_Obj_Expression_EXPRESSION * 'VARIABLE
  |     PCredo_prf  of 'Prf_EXPRESSION
  |     POmnis_prf  of 'Prf_EXPRESSION
  |    PHenkin_prf  of 'Prf_EXPRESSION

  |        PMP_prf  of        'Prf_EXPRESSION * 'Prf_EXPRESSION
  |     PIdent_prf  of 'Theory_Expression_EXPRESSION * 'Truth_EXPRESSION
  |       PCut_prf  of        'Prf_EXPRESSION * 'Prf_EXPRESSION

  |     PAnd1L_prf  of  'Truth_Expression_EXPRESSION * 'Prf_EXPRESSION
  |     PAnd2L_prf  of  'Truth_Expression_EXPRESSION * 'Prf_EXPRESSION
  |      PAndR_prf  of        'Prf_EXPRESSION * 'Prf_EXPRESSION

  |      POr1R_prf  of  'Truth_Expression_EXPRESSION * 'Prf_EXPRESSION
  |      POr2R_prf  of  'Truth_Expression_EXPRESSION * 'Prf_EXPRESSION
  |       POrL_prf  of        'Prf_EXPRESSION * 'Prf_EXPRESSION

  |     PImplL_prf  of        'Prf_EXPRESSION * 'Prf_EXPRESSION
  |     PImplR_prf  of        'Prf_EXPRESSION

  |      PNegL_prf  of  'Truth_Expression_EXPRESSION * 'Prf_EXPRESSION
  |      PNegR_prf  of        'Prf_EXPRESSION

  |     PForaL_prf  of  'Truth_Expression_EXPRESSION * 'Large_Obj_Expression_EXPRESSION    * 'VARIABLE * 'Prf_EXPRESSION
  |     PExisR_prf  of  'Truth_Expression_EXPRESSION * 'Large_Obj_Expression_EXPRESSION    * 'VARIABLE * 'Prf_EXPRESSION
  |     PForaR_prf  of  'Truth_Expression_EXPRESSION * 'VARIABLE * 'VARIABLE * 'Large_Type * 'Prf_EXPRESSION
  |     PExisL_prf  of  'Truth_Expression_EXPRESSION * 'VARIABLE * 'VARIABLE * 'Large_Type * 'Prf_EXPRESSION

  |   PComprAx_prf  of
    'Truth_Expression_LBound
(*    ('LVariable * 'Truth_EXPRESSION)  *)

  |  PEpsIndAx_prf  of  'Class_Expression_EXPRESSION
  |  PPowSetAx_prf  of  'Class_Expression_EXPRESSION
  |     PEqDef_prf  of   'LVariable * 'LVariable
  |    PIffDef_prf  of  'Truth_EXPRESSION * 'Truth_EXPRESSION
  |    PSubDef_prf  of   'LVariable * 'LVariable  * 'LVariable
  |    PSetDef_prf  of   'LVariable * 'LVariable
  |    PPowDef_prf  of   'LVariable * 'Class_Expression_EXPRESSION
;


datatype
  (
    'Small_Col_EXPRESSION,
    'Class_EXPRESSION,
    'Ctx_EXPRESSION,
    'Theory_EXPRESSION,
    'Unit_EXPRESSION,
    'Bool_EXPRESSION,
    'String_EXPRESSION,
    'Prf_EXPRESSION,
    'Restr_EXPRESSION,
    'Stmt_EXPRESSION,
    'Large_Obj_EXPRESSION,
    'Large_Obj_Expression_EXPRESSION
  )  Small_Obj_p =
  (**    SDp_WIP       of    unit  **)
  (**  | SDpVoid       of    Void  **)
    SDpUnit       of    'Unit_EXPRESSION
  | SDpBool       of    'Bool_EXPRESSION
  (**  | SDpNat       of    'Nat  **)
  (**  | SDpChar      of    'Char **)
  | SDpString     of  'String_EXPRESSION
  
  | SDpCtx        of    'Ctx_EXPRESSION
  | SDpPrf        of    'Prf_EXPRESSION
  | SDpRestr      of  'Restr_EXPRESSION

  | SDpStmt       of   'Stmt_EXPRESSION
  | SDpTheory     of 'Theory_EXPRESSION
(* ?
  | SDpTruth       of   'Truth_EXPRESSION
*) 

(**
Later, the universes will be added, but for now:
"SDpSmall_Col" just simply adds all small collections as small objects of type "OpSet".
(because any small collections is required to be a set)
**)
  | SDpSmall_Col of 'Small_Col_EXPRESSION(* no modifictors *)
  
  | SDpExpression of 'Large_Obj_EXPRESSION(*_Expression*)
(* ?
  | SELarge_Type of 'Large_Type
*)
  (* Is SDpDec useful? *)
  | SDpDec       of 'Class_EXPRESSION * 'Small_Col_EXPRESSION
;
(**
(1)
  (smalltypeof (SDpSmall_Col so)) === OpSet

(2)
  (typeof (VSmall (so:Small_Obj))) ===
    (OpSmall (smalltypeof so))
**)
(**********************************************TODO

    U_WIP of string
  | UVoid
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
  (** non-stored: **)HTyB
  | UStmt
  | UTheory (*?*)
  (*
  | SYpTruth
  *)
  (* This is a type of variables, it will be obsolete(for the best) after implementation of De Bruijn indices.
  | SYVari of (*Small?*)Large_Type (* automatically labeled variables for each type. No implicit subtyping! *) (* [it will soon be obsolete!] *)
  *)

  (** NON-CONSTANT CONSTRUCTORS: **)
(* see above
  | SYpPi of 'Small_Type_LBound
  | SYpPi of 'Family_EXPRESSION
*)
  (** It is here instead of "Expr LBound", since range must be a small type, not a function. **)
  (**** Universes: (Assuming Tarski's axiom.) ****)
  | UUn of Nat_t (** A simple variant of implementation. ToDo: index type for universes. **)
  (** SYLarge_TypeTerms is a set-level type of terms of any particular conglomerate-level type. **)
(* LATER
  | SYpLarge_TypeTerms of Huge_Col_Expre sion
*)

  | UList          of 'Col
  | UBinaryProduct of 'Col * 'Col
  | UExpression    of 'Huge_Col_EXPRESSION (** special case **)
  | Us_Variable      of 'Huge_Col_EXPRESSION (** special case **)
  | UType (** the stored type of all availible large collections' expressions **)

****************************************************)

(**

This type is for the storage 
of any large object's expression.

What for:
1. Pretty printing
2. Enc
3. For the construction
  (let x = t in ... end)
(because e may be an expression of any type. 

"(t @ Large.Obj.Expression)"
"(t : 'a)"
[|e|]
"(e @ Large.Obj.Expression.Expression)"
"(e : 'a.Expression)"


)

Constructors must NOT be displayed.
**)

datatype
  (
    'Class_EXPRESSION,
    'Truth_EXPRESSION,
    'Family_EXPRESSION,
    'Huge_Col_EXPRESSION,
    'Small_Obj_EXPRESSION
(***)
  , 'Class_Expression_EXPRESSION
(***)
  ) Large_Obj_p =  (** it is used twice **)
  (**** Arbitrary, potentially large objects: ****)
  (** Large types: **)
    VFamily     of  'Family_EXPRESSION
  | VClass      of  'Class_EXPRESSION
(** commented, because it has two expressions(?) **)
  | VClass_Expression      
                of  'Class_Expression_EXPRESSION
(** **)
(** TODO
  | VClass_Term      
                of  'Class_Term_EXPRESSION
or even
  | VTerm      
                of  'Term_EXPRESSION
**)

  (** Small types: **)
  | VSmall_Obj  of  'Small_Obj_EXPRESSION
  (** Note:
  VSmall_Obj is a transparent extension in case of Large_Obj_Expre, and
  VSmall_Obj is a constructor in case of Large_Term_Expre
  **)
  (**! idea
  | VTyVa      of  'VARIABLE * 'Huge_Col_EXPRESSION
  or better:
  | VTyVa      of  'Variable_EXPRESSION * 'Huge_Col_EXPRESSION
  !**)
  (**
  (**)
  VLet IS INTERPRETED AS THE EMPTY SET 
  (
  it is used only for updating/changing
  of the assignment function
  "a:Variable -> Term"
  where Term = Large.Obj.Expression
  )
  (*RSubst of Name_Expre sion * Large_Obj_Expre sion*)
  "| ULet of Name_Expre sion * Large_Obj_Expre sion"
  "| ELet of Restr_t * Large_Obj_Expre sion"
  "| VLet of 'VARIABLE * 'Large_Obj_EXPRESSION * 'Large_Obj_EXPRESSION"
  "| VUpd of 'VARIABLE * 'Large_Obj_EXPRESSION"
  "| VSeq of 'Large_Obj_EXPRESSION list"
  Basically, VSeq is a program which is used to define something. The idea is that it consists of VLet and other operatins, which make the definition simpler: it changes the local assignmen function or assignment table or assignment stack.
  
  It seems like computationally, VLet is just a combination of VUpd and VSeq.
  **)
  | VTruth      of  'Truth_EXPRESSION
(*| VTruth_Expression       of  'Truth_EXPRESSION expre sion*)
(* "Value" = "AnyTerm", except from itself and other either technical or paradox-risky things: conglomerates, simulations, encoder-decoders, quotations-antiquotations *)
(*
There are two typings:
1) Typing of a SetTerms with a SetTerms, such that their the valueation of judgment is set-theoretically true. ("(ta:tA)" |-> "for any (v:Variable->Class), F |- < v(ta) in v(tA) >" )

*)
  | VDec        of ('Class_EXPRESSION) * ('Huge_Col_EXPRESSION)
  (**? No. Via expr. 
  | VValue of
  **)
(**
If a class "c" is indeed in the conglomerate "lo".
Then "VDec (c, li)" is a large object of a collection "li".
Otherwise, it is a default large object of a collection "li".
"VDec" "unmodels" "c" w.r.t. the model of a collection "li".
Therefore all large collections are required to be non-empty.

**)
;
(************)


(**
Notation agreements:

1) It is allowed to use "'self" only for storable types.
(Unit, Bool, Nat, etc)
Yes, even Nat.
All finite types are storable, but not vice versa.

2) If the last "_EXPRESSION" is capitalised in the name, then it means that it is a storable type. (I.e. it is exactly what is supposed to be sent there as a type parameter.)
"A_EXPRESSION" therefore "A" is displayed, and "A_EXPRESSION" is stored.

3) 'VALUE = 'Large_Object_EXPRESSION

4) "FUNEX" ~ "expression of a function"



**)

datatype
  (
    'Small_Obj_EXPRESSION(*no _Expression*),
    'Large_Obj_EXPRESSION,
    'Large_Obj_Expression_EXPRESSION,
    'Class_EXPRESSION,
    'Class_Truth_FUNEX,
    'Class_Truth_Fn_Expression_EXPRESSION,(*DEPR*)
    'VALUE,
    'Truth_EXPRESSION,
    'Class_Truth_Fn_Expression_EXPRESSION_new,(*DEPR*)
    'Truth_Expression_EXPRESSION,
    'Ctx_EXPRESSION,
    'Large_Obj_Term_EXPRESSION (**sic! new naming *)
  ) Class_p =
  (** An arbitrary class constant(for demo): **)
    Cpc
  (**===========TEMPORARY:=============**)(*it can be deleted later*)
  (** Class constructors, which are useful for formulating axioms, just built-in: **)
  | CpEmptySet
  (** The class of all sets: **)
  | CpSets
  (** The class of all ordinals: **)
  | CpOn
  (** The class of all finite ordinals: **)
  | CpOmega
  (** Powerclass: **)
  | CpPower of 'Class_EXPRESSION
  (** Dom: **)
  | CpDom of 'Class_EXPRESSION
  (** Singleton: **)
  | CpSingleton of 'Class_EXPRESSION
  (** IF-THEN-ELSE: **)
  | CpIf of ('Truth_EXPRESSION(*_Expression*) * 'Class_EXPRESSION * 'Class_EXPRESSION)
  (** Image of a functional class: **)
  | CpImage of ('Class_EXPRESSION * 'Class_EXPRESSION)
  (** Unordered pair **)
  | CpUPair of ('Class_EXPRESSION * 'Class_EXPRESSION)
  (** Ordered pair **)
  | CpOPair of ('Class_EXPRESSION * 'Class_EXPRESSION)
  (** Value of a class-function/family: **)
  | CpValOf of ('Class_EXPRESSION * 'Class_EXPRESSION)
  (** Binary intersection of a pair of classes: **)
  | CpBinInter of ('Class_EXPRESSION * 'Class_EXPRESSION)
  (** Binary intersection of a pair of classes: **)
  | CpBinUnion of ('Class_EXPRESSION * 'Class_EXPRESSION)
  (** Intersection of a class: **)
  | CpInter of 'Class_EXPRESSION
  (** Union of a class: **)
  | CpUnion of 'Class_EXPRESSION
  (** Cardinality of a class: **)
  | CpCard  of 'Class_EXPRESSION
  (* etc *)
  (**===========PERMANENTLY:=============**)
  (** Class comprehension: **)
(**
  | CpKappa of 'Class_Truth_Fn_Expression_EXPRESSION
  | CpKappa_new of 'Class_Truth_Fn_Expression_EXPRESSION_new
  | CpKappa of 'Class_Truth_FUNEX_deprecated (*bad choice, since implemented via "LPredicat"*)
**)
  | CpKappa of 'Class_Truth_FUNEX
  (**
  In the following "CpKappa" types are _stored_ ones.
  i.e. 'stored_Class_Expression = 'Class_EXPRESSION = 'displayed_Class
  **)
(**
  | CpKappa of 
       'stored_Variable (** === 'stored_String_Expression **)
     * 'stored_Huge_Col_Expression
     * 'stored_Bool_Expression_Expression
**)

  (* in this case, it is automatically assumed that type of the binding variable is OpClass *)
(*CLam
  (** Lambda-abstraction: **)
  | CpLam   of Class_Expre sion LBound (* avoid using it, maybe delete it*)
*)
  (** Indefinite description: **)
  | CpEps   of 'Class_Truth_FUNEX
  (** Definite description: **)
  | CpIota  of 'Class_Truth_FUNEX
(************)
  (** Modelling of an expression (simulation) **)
  | CpEnc   of 'Large_Obj_EXPRESSION(*no _Expression*) (* === 'SetTerm *)
  (** REJECTED:
"use only "Small.Obj.Expression" for this polytype"
 **)
(************)
  (** free variables of a large object expression **)
  (* no
  | CpFV    of 'VALUE
  *)
  | CpFV    of 'Large_Obj_Term_EXPRESSION (* 'Large_Obj_Expression_EXPRESSION *)
  | CpCtxFV of 'Ctx_EXPRESSION
;


(*
is in Huge_Col            === is a         Conglomerate
is in Huge_Col_Expresaion === is an expression of a DefinableConglomerate
*)

(** (syntactic sugar)
Printing style of a predicate symbol:
**)
datatype style =
  StylePrefix
| StyleApplication
| StyleInfix
| StylePostfix
;

type 'Type signa = 
{
  field_symbol_name : string,
  field_style : style,
  field_args : 'Type list
  (*
  field_resu : 'Type
  *)
};


type ('VALUE,'Type) struc = 
{
  field_sign : 'Type signa,
  field_args : 'VALUE list
};

(*
val types = ref []; 

ERROR "end";
*)

datatype
  (
    'Huge_Col_EXPRESSION,
    'Truth_EXPRESSION,
    'Stmt_EXPRESSION,
    'Class_Truth_FUNEX_deprecated,
    'Class_EXPRESSION,
    'K_Truth_FUNEX,
    'VALUE,
    'TERM,
    'Truth_Expression_EXPRESSION,
    'Variable_EXPRESSION,
(*    'VALUE_Expression,del? *)
 (** "'K_Truth_FUNEX" is a (huge) collection of functions with from an arbitrary collection (which must be at most large) to Truth **)
    'K_Truth_FUNEX_new
  ) Truth_p =
  (**===========NECESSARY:=============**)
    TpBot
  | TpTop
  | TpNeg   of 'Truth_EXPRESSION
  | TpImpl  of 'Truth_EXPRESSION * 'Truth_EXPRESSION
  | TpIff   of 'Truth_EXPRESSION * 'Truth_EXPRESSION
  | TpAnd   of 'Truth_EXPRESSION * 'Truth_EXPRESSION
  | TpOr    of 'Truth_EXPRESSION * 'Truth_EXPRESSION
  (* Simple variant of quantifiers don't need a type.
     For them "Class" is assumed to be the type of the bound variable.
  | FSimpleFora of 'Class_Truth_FUNEX_deprecated
  | FSimpleExis of 'Class_Truth_FUNEX_deprecated
  *)
(**
  | TpFora  of 'Huge_Col_EXPRESSION * 'Class_Truth_FUNEX_deprecated
  | TpExis  of 'Huge_Col_EXPRESSION * 'Class_Truth_FUNEX_deprecated
**)
(* TODO: *)
  | TpFora  of 'K_Truth_FUNEX
  | TpExis  of 'K_Truth_FUNEX

(*  | TpUniq  of 'String_EXPRESSION * 'Huge_Col_EXPRESSION * 'Truth_EXPRESSION*)
  (** a line
  | TpUniq  of 'String_EXPRESSION * 'Huge_Col_EXPRESSION * 'Truth_EXPRESSION
  is stored as
  String.Expression
  Huge_Col.Expression
  Truth.Expression
  **)
  (**REJ
  | TpUniq(*OLD*)  of 'K_Truth_FUNEX_new (*same*)
  **)
  | TpUniq     of 'K_Truth_FUNEX
    (**

TpUniqOLD of(TyVariable.Expression * Truth.Expression.Expression) 
    **)
  | TpExisUniq of 'K_Truth_FUNEX
(* ----- *)
(** For quantifiers, "type of variable" must be stated explicitly for variable binding. **)
(*| FHolds  of 'Class_EXPRESSION * 'Class_EXPRESSION * 'Class_EXPRESSION *)

  | TpIn       of 'Class_EXPRESSION * 'Class_EXPRESSION
  (** **)
  | TpIs       of 'Class_EXPRESSION * 'Class_Truth_FUNEX_deprecated
  | TpSymbol   of (string * bool * 'VALUE list)
  (**===========TEMPORARY:==============**)
  | TpEq       of 'Class_EXPRESSION * 'Class_EXPRESSION
  | TpSet      of 'Class_EXPRESSION
  | TpProper   of 'Class_EXPRESSION
  | TpUniverse of 'Class_EXPRESSION
  | TpTrans    of 'Class_EXPRESSION
  
  | TpHereditary of 'Class_EXPRESSION
  | TpPowerful   of 'Class_EXPRESSION
  | TpPairful    of 'Class_EXPRESSION
  | TpTight      of 'Class_EXPRESSION
    
  | TpInd        of 'Class_EXPRESSION
  | TpOrd        of 'Class_EXPRESSION
  | TpCard       of 'Class_EXPRESSION
  | TpSingleton  of 'Class_EXPRESSION
  | TpFlat       of 'Class_EXPRESSION
  | TpConcentrated  of 'Class_EXPRESSION
  | TpFamily     of 'Class_EXPRESSION
  | TpSetValued  of 'Class_EXPRESSION
  | TpInjective  of 'Class_EXPRESSION
  | TpClassFunc  of 'Class_EXPRESSION
  | TpFunc       of 'Class_EXPRESSION 
  | TpSub        of 'Class_EXPRESSION * 'Class_EXPRESSION
  | TpLess       of 'Class_EXPRESSION * 'Class_EXPRESSION
  | TpLessEq     of 'Class_EXPRESSION * 'Class_EXPRESSION  
  (**==============META:================**)
  | TpHolds      of 'Stmt_EXPRESSION
  (** Other names: "Der", "True", etc **)
  (** Closure operator (it just bounds all variables as universal quantifier)**)
  | TpClosure    of 'Truth_EXPRESSION
  | TpCF         of string (*temporary*)
  (* 
  No good, since it mixes syntax and semantics!
  (** Experimental: **)
  (**========(Subst, Variant 1)=========**)
  | TpSubst of 'Truth_EXPRESSION * 'Class_EXPRESSION * Variable
  (**========(Subst, Variant 2)=========**)
  | TpSubst of 'Truth.Expression * 'Class.Expression * Variable
  *)
  (**========(Explicit Substituion, Variant 3)=========
  | TpSubst3 of 'K_Truth_FUNEX * 'VALUE
  **)
  (**
  A composition of substitution and evaluation of the result.
  **)
  (** SEE ESubst
  | TpSubst of 'Truth_Expression_EXPRESSION * 'VALUE * 'VARIABLE
  **)
  (***
  Displayed:
  FFI : forall 'a, Fm * 'a * Variable -> Bool
  ***)
  | TpFFI    of 
      (**OK:'Truth_Expression_EXPRESSION , but there is better*)
      'TERM (** SUBSTITUTE WHERE? **)  
    (** * 'VALUE(*_Expression*)**) (**'TERM **)
    * 'TERM (** SUBSTITUTION WITH WHAT? **)
    * 'Variable_EXPRESSION (** SUBSTITUTION OF WHAT? **)
  (**| TpFFI    of ('w_expression expre sion) * (Large_Obj_Expre sion expre sion) * (Variable_Expre sion)**)
  (* todo?: rename K_Truth_FUNEX into Value_Truth_FUNEX? *)
;

datatype (
     'Theory_EXPRESSION,
        'Ctx_EXPRESSION,
         'Fm_EXPRESSION
    ) Stmt_p =
  ApStmt  of 'Theory_EXPRESSION * 'Ctx_EXPRESSION * 'Fm_EXPRESSION
;

(* OBSOLETE?
datatype ('Fm_List) Ctx_p =
    XpCtx  of 'Fm_List
;
*)

datatype Theory_p =
  (** Predefined constants: **)
    IpTau (** consistent, recursively axiomatizable foundational theory,
            it is being partially implemented, it is a metatheory of Fau  **)
  | IpFau (** completion of a foundational theory, not recursively axiomatizable **)
  | IpQau (** Robinson's arithmetic theory **)
  | IpWau (** arbitrary first order theory **)
;

datatype
  (
    'a,
    'self
  ) List_p =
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
(* Fm === Truth_Expression *)

(**
For the expression:
"Fm_LBound"            as "'Class_Truth_FUNEX"
"Huge_Col_Expre sion" as "'Huge_Col_EXPRESSION"
(i.e.  ==="Large_Type" as "'Huge_Col_EXPRESSION")

"
Class_Truth_Fn_Expre =?= Fm_LBound
                    === (LName_Expre sion * Fm)
"
**)



(*new:*)
datatype (
    'K_Truth_FUNEX,
    'Huge_Col_EXPRESSION
  ) TyPredicate_p =
  TyTpDef of 'K_Truth_FUNEX
| TyTpEmb of 'Huge_Col_EXPRESSION
;

datatype
  (
    'Class_Truth_FUNEX,
    'Huge_Col_EXPRESSION
  ) LPredicate_p =
  LTpDef of 'Class_Truth_FUNEX
| LTpEmb of 'Huge_Col_EXPRESSION
;
(**

1)
type Class_Truth_Fn =
  (Class -> Truth);

2)
type Class_Truth_Fn_Expre =
  (Truth.Expression LBound);

3)
type Class_Truth_Fn_Expression_Expre =
  (Truth.Expression.Expre erpxE_LBound_Expre);

"predicate is a symbol that represents a property"

"proposition" === Truth
   "property" === Class_Truth_Fn
  "predicate" === Class_Truth_Fn_Expression

Inverse Polish notation is used for the naming of types.
**)

datatype
 'a_Expre erpxE_List_Expre =
  HL of
    (
      'a_Expre sion,
      'a_Expre erpxE_List_Expre sion
    ) List_p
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
    (LVariable_Expre sion) * (Truth_Expre sion)
**)
(**1**)
and 'a_Expression LBound_t =
  LBound_id of
    (
        LVariable_WEXPRESSION *
      'a_Expression
    )
(*DEL
and 'a_Expression_Expression LBound_Expre =
  LBound_Expre_id of
    (
        LVariable_Expression *
      'a_Expression_Expression
    ) *)
and 'a_Expression_Expre erpxE_LBound_Expre = (**Del*)
  HLB of
    (
          LVariable_Expre sion *
      'a_Expression_Expre sion
    )
and LPredicate_t =
  LPredicate_id of
    (
       Truth_Expre sion LBound_t,
       Huge_Col_Expre sion
    ) LPredicate_p
(************ DISCONTINUED*)
and LPredicate_Expre = (** OVERCOMPLICATED, REMOVE
Reason: Since LPredicate is already consists of expressions, it is possible to use "EAnti". If necessary, it's use can be hidden via the "display trick", like in Kappa, Descriptors, Quantifiers and other binders.
 **)
  HLD of
    (
      Truth_Expre sion expre erpxE_LBound_Expre sion,
                    Huge_Col_Expre sion expre sion
    ) LPredicate_p
  (** === ((Truth_Expre sion) LBound) **)
(**2**)    
(*DISCONTINUED **************)
and 'a_Expression TyBound_t =
  TyBound_id of
    (
       TyVariable_WEXPRESSION * (** make this expression different: separately Variable, separately Type *)
      'a_Expression
    )
and 'a_Expression_Expre erpxE_TyBound_Expre = (**OBSOLETE**)
  HTyB of
    (
         TyVariable_Expre sion *
      'a_Expression_Expre sion
    )
and 'a_Expre erpxE_TB_Expre =
(** both: a variable and a type are stored as expressions **)
  HTB of
    (
         TV_Expre sion *
         'a_Expre sion
    )
and TyPredicate_t =
  TyPredicate_id of
    (
       Truth_Expre sion TyBound_t,
       Huge_Col_Expre sion
    ) TyPredicate_p
(*
and TyPredicate_Expre =
  HYD of
    (
      Truth_Expre sion Expre erpxE_LBound_Expre sion,
       Huge_Col_Expre sion
    ) TyPredicate_p
*)
and Fm_TyBound_t =
  Fm_TyBound_id of Truth_Expre sion TyBound_t
(** the idea:*)
and Fm_TyBound_Expre = (** OBSOLETE **)
  H_Fm_TyBound of Truth_Expre sion expre erpxE_TyBound_Expre sion
(*but it is too dependent on other definitions...*)
(**)
and Fm_TB_Expre = (** NEWEST **) (** NO -- use metavariables **)
  H_Fm_TB of Truth_Expre sion expre erpxE_TB_Expre 
(** <NEW> **)
(*
and TyVar_Expre =
  HBFm of (Variable_Expre sion) * (Huge_Col_Expre sion)
and BFm_Expre =
  HBFm of (TyVar_Expre sion) * (Fm_Expre sion)
*)
(** </NEW> **)
(*** REJECTED3
and Truth_LBound_t = (* not "Fm_LBound_t" *)(** TODO: delete it, because it is actually(i.e. in a theory of a proof assistant) an SML type representing propositions ("Truth"), which depends on a variable. (And it has a different meaning from what was intended.) **)
  Truth_LBound_id of Truth_Expre sion LBound_t
***)
(* REJECTED 4 (LAST)
and Fm_LBound_t = (* not "Fm_LBound_Expression_t"*)
  Fm_LBound_id of Truth_Expre sion expre sion LBound_t
*)
and Fm_LBound_t = (* not "Fm_LBound_Expression_t"*)
  Fm_LBound_id of Truth_Expre sion LBound_t

and Class_Expre =
  HC of
    (
      Small_Obj_Expre sion, (** as "'Small_Obj_EXPRESSION"**)
      Large_Obj_Expre sion, (** as "'Large_Obj_EXPRESSION"**)
      (*****
      Large_Obj_Expression_Expre sion, (** as "'Large_Obj_Expression_EXPRESSION"* *)
      *****)
      Large_Obj_Expre sion expre sion, (** as "'Large_Obj_Expression_EXPRESSION"**)
      
          Class_Expre sion, (** as "'Class_EXPRESSION" **)
(**
    MAYBE BETTER TO KEEP LPredicate?
Kappa works not only for classes.
It's better to Move it to "Value", so out of any type a subtype may be created.
But then  it is not a memebership relation, bFm_TyBound_tut rather a typing relation. So keep LPredicate?
**)
      (*
      LPredicate_t, (** as "'Class_Truth_FUNEX_deprecated" **)
      *)
      (* or better
      (LPredicate_Expre sion), (** as "'Class_Truth_FUNEX_deprecated" **)?
      *)
      (* or better
      Fm_TyBound_t, (** as "'Class_Truth_FUNEX" **)
      *)
      (* or better *)
      Fm_LBound_t, (** as "'Class_Truth_FUNEX" **)
      (**)
      
      Fm_LBound_t expre sion, (** DEPRECATED. FIX HERE(DELETE) ***)
        (** as "'Class_Truth_Fn_Expression_EXPRESSION" **)
      
      Large_Obj_Expre sion, (** as "'VALUE" **)
      Truth_Expre sion, (** as "'Truth_EXPRESSION" **)
      
      Truth_Expre sion expre erpxE_LBound_Expre sion,(*DEPR*)
        (** as "'Class_Truth_Fn_Expression_EXPRESSION_new" **)
      
      Truth_Expre sion expre sion, (** as "'Truth_Expression_EXPRESSION" **)
      Ctx_Expre sion, (** as "'Ctx_EXPRESSION" **)
      Large_Term_Expre sion (** as "'Large_Obj_Term_EXPRESSION" **)
      (** the name "Large_Obj_Term_Expre sion" may be much better, because term is not large, the object is! **)
    ) Class_p

(**
Ideologically,
"LPredicate_t === (Class_Truth_Fn_Expression_EXPRESSION)", but
"LPredicate_Expre" must be something different than
"Class_Truth_Fn_Expression expre", since the binding of a variable must be treated in a special way.
**)

and Truth_Expre =
  (** Meaning: 
    "Fm = Truth.Expression" 
     FM = Truth_EXPRESSION
     Fm_EXPRESSION = Truth_Expression_EXPRESSION
  **)
  (**
    Q: Why not "Fm = Bool.Expression"?
    A: Maybe because it may cause later in case one requires impredicative of both Truth and Set universes.
    Confer to the following: https://proofassistants.stackexchange.com/questions/1551/why-not-have-prop-set-in-coq
  **)
  HP of
    (
       Huge_Col_Expre sion, (** as 'Huge_Col_EXPRESSION **)
           Truth_Expre sion, (** as 'Truth_EXPRESSION      **)
            Stmt_Expre sion, (** as 'Stmt_EXPRESSION      **)
      LPredicate_t,          (** as 'Class_Truth_FUNEX_deprecated **)
      (* Variants:
      LPredicate_Expre sion 
      (Or change to LBound_t?)
      *)
           Class_Expre sion, (** as 'Class_EXPRESSION     **)
   (* Implementation: *)
   (*(0) unit *)
   (*(1) (TyPredicate_t) *)
   (*(2) Truth_Expre sion TyBound_t *)
   (*(3)*) Fm_TyBound_t,         (** as 'K_Truth_FUNEX **)
           Large_Obj_Expre sion, (** as 'VALUE     **)
          Large_Term_Expre sion, (** as 'TERM     **)
(** consider some renamings using
"Quot tion"
 "Pro ram"
"Ter inal"
or something else. Because of the problem: .
**)          
    Truth_Expre sion expre sion, (** as 'Truth_Expression_EXPRESSION **)
            Variable_Expre sion, (** as 'Variable_EXPRESSION **)
(*Large_Obj_Expre sion expre sion,*) (** DEL? as 'VALUE_Expression **)
          Fm_TyBound_Expre sion  (** as 'K_Truth_FUNEX_new **)
(*
               Fm_TB_Expre sion  (** as 'K_Truth_FUNEX_new **)
*)
    ) Truth_p

(***
The idea:
==============
"
and Truth_Expression_Expre =  (* Fm = Truth.Expression *)
  HEPVar of Variable_Expre sion
| HEP of
    (
       Huge_Col_Expression_Expre sion,
           Truth_Expression_Expre sion,
            Stmt_Expression_Expre sion,
LPredicate_Expression_t(* it may be wrong here, but it doesn't matter here*),
           Class_Expression_Expre sion,
           unit
    ) Truth_p
(*optional or not?*)
| HLazy   of Truth_Expression_Expression_Expre sion
| ...
"
***)

(*
 ('Huge_Col_EXPRESSION,'Truth_EXPRESSION,'Stmt_EXPRESSION,'Class_Truth_FUNEX,'Class_EXPRESSION) Truth_p
and Small_Type =
  Small_Type_id of
    (
      Small_Type LBound,
      Large_Type,
      Small_Type
    ) Small_Col_p
and Large_Type =
  Large_Type_id of
    (
      LPredicate_t
    ) Huge_Col_p
and Huge_Col =
  Huge_Col_id of
    (
      LPredicate_t
    ) Huge_Col_p
*)
and Small_Col_Expre =
  HSI of
    (
       (*Small_Type_LBound_Expre sion,*)
       Huge_Col_Expre sion,
       Small_Col_Expre sion
    ) Small_Col_p
and Huge_Col_Expre =
  HHI of
    (*(LPredicate_Expre sion)*)
    (*(Small_Col_Expre sion) Huge_Col_p*)
    (
      Huge_Col_Expre sion,
      Small_Col_Expre sion
    ) Huge_Col_p(*
and Small_Type =(*temp*)
and Fm =
  Fm_id of
and Fm_Expression =
     Truth_Expre sion expre sion
*)
(* The following cannot be defined without defining Theory.
and Stmt =
  HA of
    (
      Theory,
      Ctx,
      Truth_Expre sion
    ) pStmt
*)
(*
and SetTerm_Expre =
  HS of ((*Small_Type(*_Expre sion*),*)Class_Expre sion, Ctx_Expre sion, Theory_Expre sion) pSetTerm
*)

(*

Truth : Un
Type : Un


Type =?= Huge.Col.Expression
but
Huge.Col.Expression : Type 
!!! (So Type:Type??)
Notation: 
(Type <= Type)
(Huge.Col.Expression <= Huge.Col.Expression)

Truth <= Type

Q:
(if b then Nat else String) : Type
or
(if b then Nat else String) : Type.Expression
? 
A: 
Informally,
(if b then Nat else String) : Type
.
Formally,
<(if b then Nat else String)> : Type_Expression
.
(Since there is no type "Type".)
-------------------
(-:-) : Term * Type -> Bool.Expression

Term = Large.Obj.Expression
Type = Huge.Col.Expression

(Class : ?)

(V : Class)

-------------------
Informally, (String:Type).
(<String> : Type.Expression)

Informally, [|A|]:Type.
A:Type.Expression

-------------------
After the operation
A := String
the state is
A = <String>
. 

(i.e. a pair of type Variable * Type 
("A", Type_Expression)
(because (A:Type.Expression))
 is associated with <String> in memory)
(it works very much like references in PolyML)
-------------------

Informally, (String:Type).
Formally, <String> : Type_Expression
Informally, (Type_Expression : Type).
Formally, <Type_Expression> : Type_Expression

"Type is not a Type"
"Type is an expression of a transfinite universe W_\omega"
-------------------

Def.1:  Evaluation assignment "as(-)" is a function that maps each pair (v,A) of type Variable * Type to A.Expression.
"as : Pi(A:Type), ((A.Variable) -> A)"
(it looks like how bindings work)

Def.2:  Evaluation map "ev(-)" or "[|-|]" is a function that maps each expression to its meaning in the current assignment.
"ev_A : (([|eA|].Expression) -> I(A))"

(** it is not "Pi(A:Type),...", because though true, it is not imlementable by own means   **)
-------------------

A.Variable is a subset of (String * Type), such that

<(if b then String else )> : Type_Expression


I don't want to have indexed type universe: there is only Type, which has meaning of all: Type0, Type1, etc.

(Nat:Type0) and (String:Type0), therefore, if (if b then Nat else String) is allowed as a type then it should be of Type0 too.

<(if b then Nat else String)> : Type_Expression


(Nat:Set) and (String:Set)
(Nat:Class) and (String:Class)
(<Nat>:Type_Expression) and (<String>:Type_Expression)

(<Type_Expression>:Type_Expression)

Type0 =  
Type1 = 

Maybe
Type =?= Huge.Col
So a type Class has no type itself.

NonThm:=Void : Truth
   Thm:=Unit : Truth

Void : Type
Unit : Type
Bool : Type
Class : Type
or
Class : Huge_Collection
?
In a sentence "(a:A)", a type "A" is a variable of a collection.

(if b then 3 else 6) : Nat

(fn b => (if b then 3 else 6)) : Bool -> Nat


===========================
(x:Class), (y:Class)
(x \in y) : Bool

*)


(** there is no Stmt_t, since it's not stored **)
and Stmt_Expre =
  (*HA of (Theory_Expre sion,Ctx_Expre sion,Fm_Expre sion) pStmt*)
  HA of
    (
      Theory_Expre sion,
         Ctx_Expre sion,
       Truth_Expre sion expre sion
    ) Stmt_p
(** there is no Theory_t, since it's not stored **)
and Theory_Expre =
  HI of Theory_p
and
  Prf =
  Prf_id of
    (
      Stmt_Expre sion(*!*),
      Truth_Expre sion,
      Prf,
      Ctx_Expre sion,
      Variable_t,
      Theory_Expre sion,
      Large_Obj_Expre sion,
      Huge_Col_Expre sion,
      Class_Expre sion,
      LVariable_WEXPRESSION, (**double check!**)
      Truth_Expre sion expre sion,
      Truth_Expre sion LBound_t
    ) Prf_p
and
  Prf_Expre =
  Prf_Expre_id of
    (
      Stmt_Expre sion,
      Truth_Expre sion expre sion,
      Prf_Expre sion,
      Ctx_Expre sion expre sion,
      Variable_Expre sion,
      Theory_Expre sion expre sion,
      Large_Obj_Expre sion,
      Huge_Col_Expre sion,
      Class_Expre sion expre sion,
      LVariable_Expre sion,
      Truth_Expre sion expre sion expre sion,
      Truth_Expre sion expre sion expre erpxE_LBound_Expre sion
    ) Prf_p
(**)
(*
???and Ctx_Expre =
  HX of pCtx
*)
(*------------------*)
(* LATER!
and 'q expressionT =
 Expn of 'q expre sion
*)
(*****************************  Fm = Truth_Expression
and Fm =
  Fm_id of Truth_Expre sion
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
  Ctx_Expre_id of Truth_Expre sion expre erpxE_List_Expre (*= Fm_Expre erpxE_List_Expre *)
| Ctx_t2Expre_tmp of Ctx (** temporary **)
(** NEW!
"XCtx of Truth_Expre sion list"
or
"EQuote of Ctx"
**)
and Ctx =
  XCtx of Truth_Expre sion list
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

(*
Instead of it the one from the standard library is used:
  String =
    String_id of Char List
and
"type String = string;"
*)
and
  Nat_Expre =
  HN of (Nat_Expre sion) Nat_p
and
  String_Expre =
  HS of string
(** 1) transparent version **)
(**********************BEST?
  String_Expre  =
    SH_id of Char_Expre erpxE_List_Expre
*************************)
(** 2) simpler version:
  where all the string terms are just constants
  rename to "String_ConstExpre" or "String_Const"? 
  (or even "CString"? No.)
**)
(******** CURRENT VERSION, ABOVE
  String_Expre  =
    HS of string
*********)
(****
TODO: unify, use common approach:

type  String_Expre  = string Enumeration_Expre;

HS ~ numeral
(but for strings only)
****)

(*** Const of string ***)
(*** Or, in general, 
"
and
  A_Expre =
    AConst of A
" ("of A" here is in "stored" sense! )
in case if A is storable    
*)
(**
type String_Expre = String_t Enumeration_Expre
**)
(* Notions/Concepts:
"literal string"
"numeric string"
"bit string"
*)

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
     El_id of Huge_Col
and
  El_Expre =
    HEl of String * (Huge_Col_Expre sion)
and
  El_Expression_Expre =
    HEEl of (String_Expre sion)
            * (Huge_Col_Expre sion Expre sion)
**)
(****** USUAL **)
(**
and
  Variable_t =
     Name of String_t
and



   Variable   ~ String Enumeration_Expre sion
   Name_Expre ~ String Enumeration_Expre
   true but not good: Name_Expre ~ String
   Name_t     ~ String
   Variable_t = Name_Expre sion; 
  
  Name_t = String_t
**)
(** DEL
  Name_Expre (*sion*) =
     Name of String_t
**)


(**
A type of "simple strings"(expressions: vars & consts only)
==========================
Here it is decided that all strings are stored as constants and it is not possible to do manipulation with strings for variable names, because it would be an antipattern.
**)
(**
"
type SimpleString_t     = string;
type SimpleString_Expre = string Enumeration_Expre;

type String_t     = SimpleString_t;
type String_Expre = SimpleString_Expre;
"
(it is commented, because it may be interesting to use richer string expressions than currently, such that absolutely everythng is an expression)
**)

(**
A type of variables' names.
===========================
Here it is decided negatively, whether it is possible to use variable of type string for names. (simpler, byt any choice may be okay)
**)

and Name_t     = IName       of String_t
and Name_Expre = IName_Expre of String_Expre

(*
type Name_t     ~ String_t;
type Name_Expre ~ String_t Enumeration_Expre;
*)
(**
The naming of constructors is unusual, because Variable_t pretends to be a basic type, while it is actually an expression, which is hidden.
Here it is decided positively, whether it is possible to antiquote variables.
("anti-?")
**)

and Variable_t     = IVariable_t     of Name_Expre sion
and Variable_Expre = IVariable_Expre of Name_Expre sion expre
(**
Alternative:

Variable_t     =
  VarName of String_t
| VarRef  of Variable_Expre sion
Variable_Expre =
  HVarName of   String_Expre sion (* overcomplification? *)
| HVarRef  of Variable_Expre sion expre sion
**)







(*DEL
and
  Variable_Expre =
      HName of String_Expre sion
   |  tmp_Name_EXPRESSION of Name_Expre sion
*)
(** ******)

(***** UNUSUAL
and
  Variable_WEXPRESSION =
     Name of String_Expre sion
and
  Variable_Expre =
      HName of String_Expre sion expre sion (** TODO: RM **)
    (*String_Expre sion expre sion*)
   |  tmp_Variable_WEXPRESSION of Variable_WEXPRESSION
******)
and
  LVariable_WEXPRESSION =
    LVariable_id of Variable_t
and
  LVariable_Expre =
    LVariable_Expre_id of Variable_Expre

and
(***
DO NOT USE THIS:
(
Переменная должна быть тоже выражением, для выразительности.

)
***)
  TyVariable_WEXPRESSION(*_old*) =
    TyVariable_id of (Variable_t) * (Huge_Col_Expre sion)
and
(**
  TyVariable_Expre = (**OK but no need**)
    TyVariable_id of (Variable_Expre sion) * (Huge_Col_Expre sion)
and
**)
  TyVariable_Expre = (**REMOVE**)
    HTyV of (Variable_Expre sion) * (Huge_Col_Expre sion expre sion)
and
  TV_Expre =
    HTV of (Variable_Expre sion) * (Huge_Col_Expre sion)
and
  (*
  The following type finalises the production of a type, by adding variables and lazy references.
  *)
  'a_expre sion = (** Type that adds variables and delayed computations. **)
  (** Constructor "EVar":
  Variable: (EVar "х") represents (x:'a expression)
  **)
    EVar    of Variable_t(* Variables for expressions! (not for 'a). NO! for 'a*)
(**
    The displayed type of such variables must be "'a",
    because otherwise it is not in unison with a displayed
    type of other expressions, e.g. from EInject.
    The stored type is "'a_expre sion".
**)
  (** Constructor "EInject":
  Transparent injection of the other datatype
  which has constructors of the "'a"-typed expressions.
  **)
  | EInject of ('a_expre) (* transparent *)
  (** It injects all constants of the type 'a_Expre. **)
  (** Constructor "EAnti" **)
  | EAnti   of 'a_expre sion expre sion
  | EEval   of 'a_expre sion expre sion (** evaluates the expression under the current (local) assignement **)
  (** Constructor "ELOS":
  simulates
  **)
  | ELOS    of Large_Obj_Expre sion (** ELOD "large object simulates"**)
  (** Constructor "ESubst": **)
  (** 
  EXPLICIT SUBSTITUTION (weird one)
  a.k.a. "let"!
  **)
  (*  round brackets: "phi(t/x)" TODO?: REMOVE? no *)
  (** "capture-avoiding substitution" **)
  | ESubst  of
        (       'a_expre sion)
      * (Large_Obj_Expre sion)
      * ( Variable_t         )(**TODO**)
 (**
 Technically "Variable_WEXPRESSION" is the appropriate type here. 
 (TODO?: 
 separate JUST formulas from the formulas where variables
 can be expressions. 
 Q: Why? A: For clarity.
 
 Q: What is the difference between "Expression" and "Term".
 A:?
 
 There is a need for some kind of quotation, so the formulas with placeholders can be printed "very similar to the real ones".
 
 Maybe one should think that each Term has no fancy things like [|-|], and it particular it cannot be abstract? I.e. it is just basic predicate logic's formula or classterm, or etc. 

 So "(x in y)" is a term, but just "\phi" isn't?
 
 )
 But it is not an expression type.
 It prevents it from having anything metatheoretical.
 Therefore "Variable_Expre sion" is used here instead
 together with the "hidden expression technique".
 Basically, it is for the expressiveness:
 Variables are expressions too, but displayed as if not,
 except where it matters:
 there the special brackets "{| |}" are used.
 It may be the case, that
 "Everything is an expression."
 here.
 It is still good to keep Name_Expression as a type
 even if it will be unused, so the meaning is preserved.
 **)
 (* 
 The following type is for results of functions which output is an expression.
 *)
and 
  'w_expression expre =
    HCode  of 'w_expression (** HCode codes an expression as an expression of an expression. **)
  | HQuote of 'w_expression (** HQuote just indicates a shift in syntax **)
  (**! (HQuote must be treated in a special way) !**)

  (**
  SUBSTITUTION
  EXPLICIT(?)
  (unfinished better(?) one)
  "capture-non-avoiding substitution"(?)

  Notation: square brackets? "\phi[t/v]" NO!
  Notation: Rather "Subst(\phi,t,v)"!
  where (v:Variable)
  and
  "
  [|\phi|][b/c] === [| Subst(\phi,<b>,<c>) |]
  "?
  https://ncatlab.org/nlab/show/explicit+substitution
  **)
  
  | HSubst  of
        ('w_expression expre sion)
      * (Large_Obj_Expre sion expre sion)
      * (Variable_Expre sion)
(***************************************
and (* The type of semiexpression of the type of expressions of type 'a. *)
(**
An auxillary subtype; the type of the primitive expressions of expressions:
(reflection-related)
**)
  'w_expression expre =
 (* This polytype must be a transformation of expre polytype, except for ELOS. *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
    HVar    of  Variable_Expre sion
  | HQuote of 'w_expression (*Expre sion*) (*transparent?*)
  (** of 'b ? **)
  | HLazy   of 'w_expression expre sion expre sion
  (** IMPLICIT? SUBSTITUTION **)
  (* square brackets: "phi[t/x]" *)
  | HSubst  of ('w_expression expre sion) * (Large_Obj_Expre sion expre sion) * (Variable_Expre sion)

  (**
  !!!???
  Let
  'a_expre      := 'q_expre sion expre
  'w_expression := 'q_expre sion
  So in
  'q_expre sion expre sion
  there is the following:
    EInject (HLazy _) of 'q_expre sion expre sion expre sion
    AND
    EAnti             of 'q_expre sion expre sion expre sion
  The same!??
  **)
  (* this is optional:
 "| newHVal       of Value_Expre sion", but is an overcomplication
  *)
*************************)
and Large_Obj_Expre = (* = Half of Value*)
    HLO of (** Transparent **)
(**
Maybe since it is transparent, it is not allowed
to have variables?
So later it may be redefined as Large_Obj_Expression.
(or "Large_Obj_NoVarExpression")
**)
      (
            Class_Expre sion,
            Truth_Expre sion,
           Family_Expre sion,
        Huge_Col_Expre sion,
        Small_Obj_Expre sion
(***)
          , Class_Expre sion expre sion
(***)
      ) Large_Obj_p 
(**** No need!? ("EAnti" works instead? NO) 
and Large_Obj_Expression_Expre = (* = Half of Value_Expression*) (** VERY NEW **)
    HELR of
      (
            Class_Expre sion expre sion,
            Truth_Expre sion expre sion,
           Family_Expre sion expre sion,
        Huge_Col_Expre sion expre sion,
        Small_Obj_Expre sion expre sion
(** Class_Expre sion expre sion expre sion **)
      ) Large_Obj_p
****)
(** 
Expressions of type "Large_Term" are more rich than Expressions of type "Large_Obj_Expression".

(Maybe also a little bit different interpretation!)
**)
and Large_Term_Expre = 
    HLT of
      (
            Class_Expre sion expre sion,
            Truth_Expre sion expre sion,
           Family_Expre sion expre sion,
        Huge_Col_Expre sion expre sion,
(*PREVIOUS
        Small_Obj_Expre sion expre sion
*)
        Small_Term_Expre sion (*EXTENSION*)
(***)
, Class_Expre sion expre sion expre sion
(***)
      ) Large_Obj_p
and
  Small_Obj_Expre =
    HSO of
      (
       Small_Col_Expre sion,
           Class_Expre sion,
             Ctx_Expre sion,
          Theory_Expre sion,
            Unit_Expre sion,
            Bool_Expre sion,
          String_Expre sion,
             Prf_Expre sion,
           Restr_Expre sion,
            Stmt_Expre sion,
       Large_Obj_Expre sion,
       Large_Obj_Expre sion expre sion
      ) Small_Obj_p
(**** No need? ("EAnti" works instead?) NO, see Term.
and
  Small_Obj_Expression_Expre = (** never used **)
    HSOE of
      (
       Small_Col_Expre sion expre sion,
           Class_Expre sion expre sion,
             Ctx_Expre sion expre sion,
          Theory_Expre sion expre sion,
            Unit_Expre sion expre sion,
            Bool_Expre sion expre sion,
          String_Expre sion expre sion,
             Prf_Expre sion expre sion,
           Restr_Expre sion expre sion,
            Stmt_Expre sion expre sion,
       Large_Obj_Expre sion expre sion,
       Large_Obj_Expre sion expre sion expre sion
      ) Small_Obj_p
****)
and
  Small_Term_Expre =
    HST of
      (
       Small_Col_Expre sion expre sion,
           Class_Expre sion expre sion,
             Ctx_Expre sion expre sion,
          Theory_Expre sion expre sion,
            Unit_Expre sion expre sion,
            Bool_Expre sion expre sion,
          String_Expre sion expre sion,
             Prf_Expre sion expre sion,
           Restr_Expre sion expre sion,
            Stmt_Expre sion expre sion,
       Large_Obj_Expre sion expre sion,
       Large_Obj_Expre sion expre sion expre sion
      ) Small_Obj_p
and Family_Expre =
    FE_Id (* example: the identity class-function *)
and
  (** Type of substitutions: (it is not part of the language) **)
  Restr_t =
     RSubst of Variable_t * Large_Obj_Expre sion
and
  Restr_Expre =
    HRSubst of (            Variable_Expre sion)
             * (Large_Obj_Expre sion expre sion)
;
(*
  Value === Large.Obj.Expression

  (Variable_Expre sion) * (Value_Expre sion)
*)

(************)
(*** TODO RM ***)
(* Formulas *)
type Fm       = Truth_Expre sion;
type Fm_Expre = Truth_Expre sion expre; (* Fm_Expre = Fm expre; *)
fun Fm_id f = f;

(*todo?
(* Contexts *)
type Ctx         = Fm list;
type Ctx_Expre   = Fm_Expre erpxE_List_Expre;
val XCtx l = l;
*)

(************)

(*
type TyVariable_WEXPRESSION = Name_Expression * ((*Large_Type*)Huge_Col_Expre sion);

datatype 'at TyBound =
 TyBind of TyVariable_WEXPRESSION * 'at;

type BoundVars = TyVariable_WEXPRESSION list;
type TyVarList = BoundVars;

(*open Y.common_Expre;*)
*)

(*-----------------------------*)
type   Variable   =      Variable_t;
type Large_Type_t = Huge_Col_Expre sion;

type TyVariable = TyVariable_WEXPRESSION;
type 'a_Expression TyBound = 'a_Expression TyBound_t;


(*

and 'a_Expression TyBound_t =
  TyBound_id of
    (TyVariable_WEXPRESSION, 'a_Expression) TyBound_p
and 'a_Expression_Expre erpxE_LBound_Expre =
  HLB of
    (TyVariable_Expre sion, 'a_Expression_Expre sion) TyBound_p
*)

type BoundVars = TyVariable_WEXPRESSION list;
type TyVarList = BoundVars;

(** Ideas:

"Large.Obj.Variable" ~~~
~~~ "Variable" or "TyVariable"? Neither!

"Class.Variable" ~~~ "LVariable"
A variable must remember its type.

**)

(*** Types of programms ***)
PolyML.use "types/termtypes.ML";

(*** Type Constants ***)

fun smaf smty = (EInject (HSI (SYpConstructor smty)));
fun hugf laty = (EInject (HHI ( OpConstructor laty)));

val SYpVoid   = smaf UVoid;
val SYpUnit   = smaf UUnit;
val SYpBool   = smaf UBool;
val SYpNat    = smaf UNat;
val SYpChar   = smaf UChar;
val SYpString = smaf UString;
  (*...*)
val SYpCtx    = smaf UCtx;
val SYpPrf    = smaf UPrf;
val SYpRestr  = smaf URestr;
  (* etc... *)
  (** non-stored: **)
val SYpStmt   = smaf UStmt;


val SYpTheory = smaf UTheory;
(**)
val SYpTruth  = smaf UTruth;
(**)
(**
val SYpFm  = smaf UFm;
**)

val SYpUn         = smaf o UUn;
val SYpExpression = smaf o UExpression;

val TWoInPr  = (EInject (HHI OpWoInPr));
val TLOST    = (EInject (HHI OpLOST  ));
val TSet     = (EInject (HHI OpSet   ));(**MV to HSI? No.**)
val TClass   = (EInject (HHI OpClass ));
val TFamily  = (EInject (HHI OpFamily));

(**DEL
val TTruth      = (EInject (HHI OpTruth));
**)
(**todo!? --> Bool**)
(* ====
val TTruth      = EInject (HHI UTruth);
**)
val TTruth      = hugf UTruth;
(**TODO
val TFm         = hugf UFm;
**)
(**
val THuge_Col_Expression = TType;
**)


(***
val OpTruth_Expression = OpSmallType (SYpLarge_TypeTerms (Fm_EQuote OpTruth));
val PTruth_Expression = PEmb OpTruth_Expression;
val PTruth     = PEmb OpTruth;
***)

fun addvari ty = (
  hugf (Us_Variable ty)
);

fun addexpr ty = (
  hugf (UExpression ty)
);

val TSmall_Obj_Expression = (
  addexpr
  (EInject (HHI (
    OpSet
  )))
);


(**
The following type is for type expressions.
(Huge) Types themselves do not have (huge) types.

huge type :== huge collection expression
**)


val TType = (hugf UType);

(**
Generic large object expression type:
TLOE  === TLarge_Obj_Expression
TTerm
**)
val siTerm = (smaf UTerm);

val  TTerm = (hugf UTerm);
val  TTerm_Expression = (addexpr TTerm);

val  TLOE  = (hugf ULOE );

val TTruth_Expression = (addexpr TTruth);

val TTruth_Expression_Expression = addexpr TTruth_Expression;

(**** TODO: soon not anymore*)
val TFm = TTruth_Expression;


(*****)
(***
val TFm =
   (EInject (HHI (OpConstructor (UFm))));
***)
val TTheory = (hugf UTheory);

val TTheory_Expression = addexpr TTheory;

val TCtx = (hugf UCtx);
val TCtx_Expression = addexpr TCtx;

val TStmt = (hugf UStmt);
val TStmt_Expression = addexpr TStmt;

val TRestr = (hugf URestr);
val TRestr_Expression = addexpr TRestr;


val TSet_Expression = addexpr TSet;

val TClass_Variable = (hugf (Us_Variable TClass));
val TClass_Variable_Expression = addexpr TClass_Variable;

val TClass_Expression = addexpr TClass;
val TClass_Expression_Expression = addexpr TClass_Expression;

val TCtx_Expression = addexpr TCtx;
val TCtx_Expression_Expression = addexpr TCtx_Expression;
  
val TVariable = (hugf UVariable);
val TVariable_Expression = addexpr TVariable;

val TName = (hugf UName);
val TName_Expression = addexpr TName;
val TName_Expression_Expression = addexpr TName_Expression;

val TString = (hugf UString);
val TString_Expression = addexpr TString;

(** wrong?
val TTyVariable =
   (EInject (HHI (OpConstructor (Us_Variable))));
**)
val TTyVariable = (hugf UTyVariable);

val TTyVariable_Expression = addexpr TTyVariable;

(** wrong:
"
val THuge_Col = TWoInPr;
"
or
"
val THuge_Col =
   (EInject (HHI (OpConstructor (UTheory))));
"
Variables for an arbitrary huge object (in particular a huge collection) may not have at most huge type due to Russel's paradox.

(TODO: double check it)

*)
(***)





type ('s, 'a) lens = {
  field_get : 's -> 'a,
  field_set : 'a -> 's -> 's
}

(**
field_stored_typ used to have meaning of the _displayed_ type,
but it turns out that it is better to store _stored_ type
and (seemingly) cut off part of it for displaying purposes.

It is so, because otherwise the type can be lost if used as a large value which has no large type. (Large value expressions have large type.)
**)
type dStr_state =
{
(**
Actually it is "field_stored_typ_opt"!
But there is no need in this option anymore.
**)
  field_stored_typ        : Huge_Col_Expre sion (*option*),

  field_already_quoted    : bool,
  (*field_already_variable  : bool,*)
  field_flag              : bool,
  field_innerflag         : bool,(*not yet used*)
  (* DEL:
  DEPR:If "field_flag" is set to be "true", then it means
  that an expression that is currently being printed with such state needs to have parentheses printed.  
  old_meaning is:
  field_parentheses_suppressing_required
  *)
  (**
  the new meaning of "field_flag" is
    "field_parentheses_suppressing_not_allowed : bool,"
    
    default flag state =  true (*better safe than sorry*)
  desirable flag state = false (*so printing as less as possible"()"*)
  flag is true, when it NOT ALLOWED to ommit "(...)"
  WHY(GOALS): 
  (1) to avoid the outermost "(...)"
  (2) to avoid "(...)" or even ",(...)" when quantifiers are repeated.
  (** low priority TODO later: add a memory of what a previous quanitier was, so they can be ommited too if desirable **)
  (3) to avoid "(...)" of the class construction's internal formula. "{x|(x<y)}" |-> "{x|x<y}"
  MAIN GOAL: (#2)
  **)
  field_bound             : TyVarList, (* BoundVars*)
  field_isBinder          : bool, (**DEPRECATED**)
  field_suppress_typ_once : bool  (**REMOVE!*)
  (* field_isInQuantifier    : bool  (** **) *)
(*
  field_cur   : Nat.t,
  field_bound : BoundVars,
  field_cnt   : int
  field_Value_dStr_st : (Value -> string) ref
*)
};

(**
Notation types:
===============
 Prefix: ⋂ _ , ...
 Suffix: (_ + _), ...
Postfix: (F family)

Complex:
"" a1 "(" a2 ")", no


Either  "if" "then" "else" "fi",
    or "(if" "then" "else" "fi)",
    or "(if" "then" "else" ")".

btw "<" ">" is also a notation. It allows parsup inside.

Which groups DON'T need "(...)" outside of them:
1) Variables,
2) Constants,
3) Prefix predicate symbols "Tr(X)",
4) Prefix functional symbols "⋂X",
5) ...
(Which group is for "F(X)"?)

Which groups definitely need "(...)" outside of them:
"Wordy" predicate symbols. "(_ set)"
"Wordy" functional symbols. (none is present yet)

Some notations require outer parenthesis, some -- don't.




TODO: function makes uppercase out of the text.

**)

val dStr_init : dStr_state =
{
  field_stored_typ               = (**NONE**)(*SOME*) TWoInPr(*TClass*),
  field_already_quoted    = false,
  (*field_already_variable  = false,*)
  field_flag              = true, (*100%*)
  field_innerflag         = true (**actually, false, but for the beauty **), 
  field_bound             = [],
  field_isBinder          = false,
  field_suppress_typ_once = false
(*
  field_cur   = Nat.zero,
  field_bound = [],
  field_cnt   = 0  (*quotecnt*)
*)
};

type isFree_state =
{
  field_bovar : BoundVars,
  field_x     : TyVariable_WEXPRESSION,
  field_aqtcnt: Nat_t
};

type simSubst_state =
{
  field_acc   : TyVarList,
  field_rl    : Restr_t list,
  field_aqtcnt: Nat_t
};

type 'a CongSpec =
{
  field_a        : (*Large_Type*)Huge_Col_Expre sion,
  field_a_isFree : isFree_state -> 'a -> bool,
  field_conve    : Large_Obj_Expre sion -> 'a,
  field_ko       :        Variable_t -> 'a
};

(*
val cntLens : (dStr.state, int) lens = {
  field_get = fn p => #field_cnt p,
  field_set = fn new_cnt => fn p => {
    field_cur   = #field_cur   p,
    field_bound = #field_bound p,
    field_cnt   = new_cnt
  }
}

val boundLens : (dStr.state, BoundVars) lens = {
  field_get = fn p => #field_bound p,
  field_set = fn new_bound => fn p => {
    field_cur   = #field_cur p,
    field_bound = new_bound,
    field_cnt   = #field_cnt p
  }
}

fun cntinc dsz = (#field_set cntLens) ((#field_cnt dsz)+1) dsz;
fun cntdec dsz = (#field_set cntLens) ((#field_cnt dsz)-1) dsz;
*)

fun cntinc dsz = dsz;
fun cntdec dsz = dsz;


(**********************************************************************)

(*** SIGNATURES ***)
(* obsolete *)

signature Type_Base_0 =
sig
  val sName : string;
  eqtype t
  eqtype Expre
  val small_type_opt : Small_Col_Expre sion option;
  val  huge_type_opt :  Huge_Col_Expre sion option;
  (**** TODO!!! *)
  val storing_huge_type : Huge_Col_Expre sion;
  (**
  idea:
  storing_huge_type should be the main source of info 
  **)
  (*****)
end;

signature Type_Base_1 =
sig
  include Type_Base_0
  val dStr_ref : (dStr_state -> t -> string) ref
  val dStr     : (dStr_state -> t -> string)
  val show     : ((*dStr_state ->*) t -> string)
  val Expre_dStr_ref : (dStr_state -> Expre -> string) ref
  val Expre_dStr     : (dStr_state -> Expre -> string)
(*val Expre_show     : ((*dStr_state ->*) t -> string)*)
end;

signature Type_Base = Type_Base_1;

(*
signature Type_Base =
sig
  type t
  type Expre
  val dStr_ref : (dStr_state -> t -> string) ref
  val dStr     : (dStr_state -> t -> string)
end;
*)


(*** FUNCTORS ***)

(** blank type functions **)

fun blank_dStr (nm:string) : 'dStr_state -> 'a -> string =
  (fn _ => (fn _ => "(todo: assign dStr for "^nm^")"));

fun blank_isFree (_:isFree_state) (e:'s) : bool =
  false;

fun blank_simSubst (_:simSubst_state) (e:'s) : 's option =
  SOME e;

(**
This functor means "add default display template".

Functor Display adds function of printing which calls the reference, later to be defined. (Not in this file.)
**)
functor AddBlanks
   (
     val sName : string
     eqtype t
   ) =
struct
  type t = t;

  val dStr_ref : (dStr_state -> t -> string) ref =
    ref (blank_dStr sName);
  fun dStr dsz ah = !dStr_ref dsz ah;

  val isFree_ref : (isFree_state -> t -> bool) ref =
    ref blank_isFree;
  fun isFree ifz ah = !isFree_ref ifz ah;

  val simSubst_ref : (simSubst_state -> t -> t option) ref =
    ref blank_simSubst;
  fun simSubst ssz ah = !simSubst_ref ssz ah;

  (*Truth_Expression_Expression_subst va Nat.zero x tA*)

  val eq_ref : ((*dStr_state ->*) t -> t -> bool) ref =
    ref (fn a1 => (fn a2 => (a1=a2)));
  fun eq (*dsz*) a1 a2 = !eq_ref (*dsz*) a1 a2;

  (*(A_simSubst : simSubst_state -> ''a -> ''a option)*)

  fun show (*dszst*) x = print_endl (dStr dStr_init x); (*temp*)
end;

functor Display (A:Type_Base_0) (*: Type_Base*)  =
struct
  structure Expre =
    AddBlanks(
      val sName = (A.sName^".Expre")
      type t    = A.Expre
    );
  structure This =
    AddBlanks(
      val sName = (A.sName^".This")
      type t = A.t
    );
  open This;
  open A;
end;

functor Enumeration (
    val sName : string;
    eqtype E
    (*val tyconst : Small_Col_Expre sion*)
    val small_type_opt : Small_Col_Expre sion option;
    val  huge_type_opt : Huge_Col_Expre sion option;
    val storing_huge_type : Huge_Col_Expre sion;
  ) : Type_Base_0 =
struct
  val sName  = sName;
  type t     = E;
  type Expre = E Enumeration_Expre;
  val small_type_opt = small_type_opt;
  val  huge_type_opt =  huge_type_opt;
  val storing_huge_type : Huge_Col_Expre sion = storing_huge_type;
end;

(* reminder
  val general_Char_Expression_dStr_ref : (dStr_state->(Char.Expre sion)->string) ref =
  ref blank_dStr;
*)

functor List (A:Type_Base_0) (*: Type_Base*) = Display(
struct
  val sName  = (A.sName ^" "^"List");
  type t     = A.t list;
  type Expre = A.Expre erpxE_List_Expre;
  (** The following is problematic due to size issues:"
  val a1 : Small_Col_Expre sion =
    (EInject (HSI (SYpList A.typ)));
  val a2 : Huge_Col_Expre sion =
    (EInject (HHI (OpSmall a1)));
  val small_type = a2;
  "**)
  val small_type_opt =
    Option.map
      (fn x => (EInject (HSI (SYpConstructor (UList x)))))
      A.small_type_opt
    ;

  val  huge_type_opt =
    Option.map (fn lt => (EInject (HHI (OpConstructor (UList lt))))) A.huge_type_opt;

  val storing_huge_type : Huge_Col_Expre sion =
    (fn lt => (EInject (HHI (OpConstructor (UList lt))))) A.storing_huge_type;

end);
type 'a List_t = 'a list;

functor Expre (A:Type_Base_0) =
struct
  val sName  = (A.sName ^"."^"Expre");
  type t     = A.Expre;
  val dStr_ref : (dStr_state -> t -> string) ref =
        ref (blank_dStr sName);
  fun dStr       dsz a  = !dStr_ref dsz a;
end;

(*** Avoid synonyms!

(** Approximately this may be done later in checker:
"
fun apply_synonym s :=
  case s of
    "Truth.Expression" => "Fm"
  | _ => s;
"(pseudocode)
**)

fun blank_apply_synonym (s:string) = s;
val apply_synonym_ref = ref blank_apply_synonym;
fun apply_synonym s = !apply_synonym_ref s;
val text_apply_synonym = blank_apply_synonym;

***)


functor Expression (A:Type_Base_0) (*: Type_Base*) = Display(
struct
  val sName =
    (*
    if A.sName = "Truth" then
      "Fm" (*Special Case*)
    else
    *)
    (*text_apply_synonym*) (A.sName ^"."^"Expression");

  type t     = A.Expre sion      ;
  type Expre = A.Expre sion expre;

  fun mktyp ty = (SYpConstructor (UExpression ty));


  val small_type_opt = (** special case: A.large_type is used **)
    Option.map (fn lt =>
    (EInject (HSI (SYpConstructor (UExpression lt))))) A.huge_type_opt;
    

  val  huge_type_opt =
    Option.map (fn lt => (EInject (HHI (OpConstructor (UExpression lt))))) A.huge_type_opt;

  val storing_huge_type : Huge_Col_Expre sion =
    (fn lt => (EInject (HHI (OpConstructor (UExpression lt))))) A.storing_huge_type;


  (** OR
  val large_type =
    (EInject (HHI (OpSmall small_type)));
  **)
  (*del
  structure Expre =
  struct
    type t = Expre;
    (*open A_Expre_Base;*)
  end;
  type Expre = Expre.t;
  *)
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
  val sName  = (A.sName ^ "*" ^ B.sName);
  type t     =  A.t           *  B.t;
  type Expre = (A.Expre sion) * (B.Expre sion);
  val small_type_opt =
    Option.map_pair
    (fn p =>
      (EInject
        (HSI (SYpConstructor (UBinaryProduct p)))
      )
    )
    (A.small_type_opt,B.small_type_opt);

  val  huge_type_opt =
    Option.map_pair (fn (ltA,ltB) => (EInject (HHI (
      OpConstructor (UBinaryProduct (ltA,ltB)))
    )))
    (A.huge_type_opt,B.huge_type_opt)
    ;

  val storing_huge_type : Huge_Col_Expre sion =
    (fn (ltA,ltB) => (EInject (HHI (
      OpConstructor (UBinaryProduct (ltA,ltB)))
    )))
    (A.storing_huge_type,B.storing_huge_type)
    ;

end);


(** deprecated
functor Fn
                      (
                       structure A:Type_Base_0
                       structure B:Type_Base_0
                      ) (*: Type_Base*) = Display(
struct
  type t     = A.t -> B.t; (** !!! NOT AN EQTYPE !!! **)
  type Expre = Variable * (B.Expre sion);
  val small_type_opt =
    SOME (EInject (HSI (SYpConstructor (U_WIP "Fn"))));(*TODO*)
  val  huge_type_opt =
    SOME (EInject (HHI (  OpConstructor (U_WIP "Fn"))));(*TODO*)
end);
**)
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
    SOME (EInject (HSI (SYpConstructor (U_WIP "LBound"))));(*TODO*)
  val  huge_type_opt =
    SOME (EInject (HHI (  OpConstructor (U_WIP "LBound"))));(*TODO*)
end);
*)
type 'B_Expression LBound = 'B_Expression LBound_t;

(** obsolete:
functor LBound_Base (B:Type_Base_0) =
  BinaryProduct(structure A = LVariable structure B = B);
**)
functor LBound_Base (B_Expression:Type_Base_0) = Display(
struct
  val sName  = (B_Expression.sName ^" "^"LBound");
  type t     = B_Expression.t LBound;
  type Expre = B_Expression.Expre erpxE_LBound_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor (U_WIP "LBound_Base"))));
  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor (U_WIP "LBound_Base"))));
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor (U_WIP "LBound_Base"))));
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
functor TyBound_Base (B_Expression:Type_Base_0) = (*Display*)
struct
  val sName  = (B_Expression.sName ^" "^"TyBound");
  type t     = B_Expression.t TyBound;
  type Expre = B_Expression.Expre erpxE_TyBound_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor (U_WIP "TyBound_Base"))));

  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor (U_WIP "TyBound_Base"))));

  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor (U_WIP "TyBound_Base"))));

end;


functor TyBound (B_Expression:Type_Base_0) =
struct
  structure B_Expression_TyBound_Base = TyBound_Base(B_Expression);
  open B_Expression_TyBound_Base;
end;

(*
structure TyBound = MAKE(structure A_Base_0 = TyBound_0);
type TyBound = TyBound_t;
*)

(*********************)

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

(**
(*data*)
type ('a, 'b) Fn       = ('a->'b);
type ('a option, 'b) Fn_Expre = ('a->'b);
**)
(*datatype () Class_Truth_Fn_p =*)

(*********************)

  (** Experimental: **)
  (** LATER **
  structure Expre =
  struct
    (*open Truth_Expre_Base;*)
    structure Sion =
    struct
    (*...*)
    end;
  end;
  structure Expression' = Expre.Sion;
  ****)

(*********************)

functor MAKE (structure A_Base_0:Type_Base_0) =
struct

structure A_Base = Display(A_Base_0);

structure A_Expression_Base = Expression(A_Base);
structure A_Expression_Expression_Base = Expression(A_Expression_Base);
structure A_Expression_Expression_Expression_Base = Expression(A_Expression_Expression_Base);
structure A_Expression_Expression_Expression_Expression_Base = Expression(A_Expression_Expression_Expression_Base);

structure A_Expression_List_Base = List(A_Expression_Base);
structure A_Expression_List_Expression_Base = Expression(A_Expression_List_Base);

structure A_Expression_LBound_Base = LBound(A_Expression_Base);
(*
structure A =
struct
  open A_Base;
*)
  open A_Base;
(*
  structure A_Display = Display(A_Base);
  open A_Display;
*)
  structure Expression =
  struct
    open A_Expression_Base;

    structure Expression =
    struct
      open A_Expression_Expression_Base;

      structure Expression =
      struct
        open A_Expression_Expression_Expression_Base;

        structure Expression =
        struct
          open A_Expression_Expression_Expression_Expression_Base;

        end;
        type Expression = Expression.t;


      end;
      type Expression = Expression.t;

    end;
    type Expression = Expression.t;

    structure List =
    struct
      open A_Expression_List_Base;

      structure Expression =
      struct
        open A_Expression_List_Expression_Base

      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

    structure LBound =
    struct
      open A_Expression_LBound_Base;

    end;
    type LBound = LBound.t;

  end;
  type Expression = Expression.t;

(*
end;
type A = A.t;
*)
end;

type 'b expression = 'b expre sion;



(***    STRUCTURES   ***)
(***********************)
mute ();

(**
The following is _not_ a type structure:
**)
structure Empty = struct end;


(*** TYPE STRUCTURES ***)
(***********************)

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
    val sName  = ("Void");
    type E = PreVoid.t;
    val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UVoid)));
    val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor UVoid)));
    val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor UVoid)));
  );

structure Void =
struct
  open Void_Base;
end;
type Void = Void.t;

(*********************)

structure Nonstored =
struct
  open Void_Base;
end;
type Nonstored = Nonstored.t;

(*********************)

structure Unit_Base_0 (*: Type_Base_0 *) =
  Enumeration(
    val sName  = ("Unit");
    type E = Unit_t
    val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UUnit)));
    val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor UUnit)));
    val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor UUnit)));
  );

structure Unit = MAKE(structure A_Base_0 = Unit_Base_0);
type Unit = Unit.t;

(*********************)

structure Bool_Base_0 (*: Type_Base_0 *) =
  Enumeration(
    val sName  = ("Bool");
    type E = Bool_t
    val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UBool)));
    val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor UBool)));
    val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor UBool)));
  );
structure Bool = MAKE(structure A_Base_0 = Bool_Base_0);
type Bool = Bool.t;
(*  structure Expression = A.Expression;*)
type Bool_Expression = Bool.Expression.t

(*********************)
(* reminder:
datatype
  ('self) Nat_p =
    pZ
  | pS of 'self
;

datatype Nat_t =
  Nat_id of (Nat_t) Nat_p
;


*)

structure Nat_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Nat");
  type t     = Nat_t;
  type Expre = Nat_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UNat)));
  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor UNat)));
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor UNat)));
end;

structure Nat =
struct
  structure Q = MAKE(structure A_Base_0 = Nat_Base_0);
  open Q;

  val zero = Nat_id(pZ);
  val succ = Nat_id o pS;
end;
type Nat = Nat.t;



(*********************)

structure Char_Base (*: Type_Base_0 *) = Display(
struct
  val sName  = ("Char");
  type t     = Char_t;
  type Expre = Char_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UChar)));
  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor UChar)));
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor UChar)));
end);
(*
structure Char =
struct
  open Char;
  structure Q = MAKE(structure A_Base_0 = Char_Base_0);
  open Q;
end;
*)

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

structure String_Base_0 (*: Type_Base_0*) = (* Display( *)
struct
  val sName  = ("String");
  type t     = String_t;
  type Expre = String_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UString)));
  val  huge_type_opt = SOME TString
      (*SOME (EInject (HHI (  OpConstructor UString)));*)
  val storing_huge_type : Huge_Col_Expre sion = TString;
      (*(EInject (HHI (  OpConstructor UString)));*)
end(* ) *);

structure StringMy = MAKE(structure A_Base_0 = String_Base_0);

structure String = 
struct
  open String
  open StringMy
end;

(***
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
***)
type String = String.t;

(*********************)

structure Name_Base_0 (*: Type_Base_0*) = (* Display( *)
struct
  val sName  = ("Name");
  type t     = unit(*Name_t*);
  type Expre = Name_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor UName)));
  val  huge_type_opt = SOME TName;
      (*SOME (EInject (HHI (  OpConstructor UName)));*)
  val storing_huge_type : Huge_Col_Expre sion = TName;
      (*(EInject (HHI (  OpConstructor UName)));*)
end(* ) *);

structure Name = MAKE(structure A_Base_0 = Name_Base_0);
type Namw = Name.t;

(*********************)

structure Variable_Base (*: Type_Base_0*) = Display(
struct
  val sName  = ("Variable");
  type t     = Variable_t;
  type Expre = Variable_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor (U_WIP "Variable_Base"))));
  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor (U_WIP "Variable_Base"))));
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor UVariable)));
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
  val sName  = ("LVariable");
  type t     = LVariable_WEXPRESSION;
  type Expre = LVariable_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor (U_WIP "LVariable_Base"))));

  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor (U_WIP "LVariable_Base"))));
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor (U_WIP "LVariable_Base"))));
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

(** OBSOLETE
The following attempt of definition is probleatic:
(1) it requires simultaneous definition of
   structures TyVariable and Large_Type,
   which is either impossible or diffucult.
(2) The second downside is that it enforces the use
   of a BinaryProduct, instead of its synonyms.

Solution: make a structure on top of TyVariable_WEXPRESSION instead.

"
structure TyVariable_Base = BinaryProduct(
  structure A = Variable
  structure B = Large_Type (**a.k.a."Huge_Col.Expression"**)
);
"
**)
structure TyVariable_Base_0 = 
(**Display**)
struct
  val sName  = ("TyVariable");
  type t     = TyVariable_WEXPRESSION;
  type Expre = TyVariable_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor (U_WIP "TyVariable_Base"))));

  val  huge_type_opt =
      SOME (EInject (HHI ( OpConstructor (U_WIP "TyVariable_Base"))));

  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI ( OpConstructor (U_WIP "TyVariable_Base"))));
end;

(**OLD
structure TyVariable =
struct
  open TyVariable_Base;
end;
type TyVariable = TyVariable.t;
**)

structure TyVariable = MAKE(structure A_Base_0 = TyVariable_Base_0);
type TyVariable = TyVariable.t;


(*********************)

(**
datatype Truth_t = 
  Bot
| Top
;
**)

structure Truth_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Truth");
  type     t = Void.t;(** todo? **)
  type Expre = Truth_Expre;
  val        small_type_opt = SOME SYpTruth;

  val         huge_type_opt = SOME   TTruth;
  val storing_huge_type 
  (** OF 
  type .t 
  OR 
  type .Expre sion?

Since some of the structures are HUGE (and they don't even have a large type), ... .


The idea was to preserve type even when Large.Obj.Expression.
Todo: Check that it is necessary indeed.

"let (x:?) = lo in ... end"

A) LARGE OBJECT
           In source:  (elo:Large.Obj.Expression).
Therefore, in theory: "( lo@Large.Obj.Expression)".
Therefore, in theory: "( lo:Large.Obj           )".

It seems okay, since all large objects are modelled as classes.

For example, in the source code:
"
val (elo:Large.Obj.Expression) = (
    (EInject (HLO (
       VClass (
         (EInject (HC (
           CpEmptySet
         )))
       )
     )))
);
" is the definition of the expression corresponding to "lo".


What is "Large.Obj" ? 
See Large_Obj_p.
What is "Large.Obj.Expression" ? 
A type of expressions which meaning is at most of class size.

Therefore the abstract "Large.Obj" is of a conglomerate size.

Important:
":" is used instead of "\in", because it is a relation between a class and a conglomerate, and that class can be a proper class.



B) HUGE COLLECTION
           In source:  (elc:Huge.Col.Expression).
Therefore, in theory: "( lc@Huge.Col.Expression)"FORBIDDEN?
Therefore, in theory: "( lc:Huge.Col           )"FORBIDDEN!

Is there a type "Huge.Col" in the theory? No.

What is Huge.Col ?
See Huge_Col_p.
What is Huge.Col.Expression ?
A type of expressions which meaning is at most of conglomerate size.

Therefore the abstract "Huge.Col" is of a hyper-conglomerate size.
(do not confuse it with a concrete Huge_Col structure in the source code, which is just an implementation
)
Therefore the abstract "Huge.Col" is neither a large object, nor a "huge collection"().
(NOTE! "huge collection" here has a meaning "a collection of all objects of large size", so it is actually "huge",
so it has a name "Huge.Col"(SML type and SML structure which term can represent an _arbitrary_ collection of large objects).

Done:
"
Small.
Large.
 Huge.
"

"
Small.Obj -- terms which are sets    (is used)
Small.Col -- types which are sets    (is used)
Large.Obj -- terms which are classes (is used)
Large.Col -- types which are classes (not in use currently)
 Huge.Obj -- terms which are conglomerates (not in use)
 Huge.Col -- types which are conglomerates (is used)
"

"let (x:Class) = [|t|] in ... end"


  !!! **)
     : Huge_Col_Expre sion = TTruth_Expression (**
     *)
     (***
     IF BAD,then delete
     ?_Expression
     everywhere
     ***);
(*(EInject (HHI (  OpTruth(*OpConstructor (U_WIP "")*))));*)

end;

structure Truth = MAKE(structure A_Base_0 = Truth_Base_0);
type Truth = Truth.t;


(*****TODO
datatype Fm = 
  IFm       of Truth_Expre sion
;

datatype Fm_Expre =
  IFm_Expre of Truth_Expre sion expre
;

structure Fm =
struct
  val sName  = ("Fm");
  type     t = Fm;
  type Expre = Fm_Expre;
  val small_type_opt = NONE;(**todo SOME TFm **)
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpTruth(*OpConstructor (U_WIP "")*))))
end
*****)

(**
functor MAKE (structure A_Base_0:Type_Base_0) =
struct

structure A_Base = Display(A_Base_0);

structure A_Expression_Base = Expression(A_Base);
structure A_Expression_Expression_Base = Expression(A_Expression_Base);
structure A_Expression_Expression_Expression_Base = Expression(A_Expression_Expression_Base);
structure A_Expression_Expression_Expression_Expression_Base = Expression(A_Expression_Expression_Expression_Base);

structure A_Expression_List_Base = List(A_Expression_Base);
structure A_Expression_List_Expression_Base = Expression(A_Expression_List_Base);

structure A_Expression_LBound_Base = LBound(A_Expression_Base);
(*
structure A =
struct
  open A_Base;
*)
  open A_Base;
(*
  structure A_Display = Display(A_Base);
  open A_Display;
*)
  structure Expression =
  struct
    open A_Expression_Base;

    structure Expression =
    struct
      open A_Expression_Expression_Base;

      structure Expression =
      struct
        open A_Expression_Expression_Expression_Base;

        structure Expression =
        struct
          open A_Expression_Expression_Expression_Expression_Base;

        end;
        type Expression = Expression.t;


      end;
      type Expression = Expression.t;

    end;
    type Expression = Expression.t;

    structure List =
    struct
      open A_Expression_List_Base;

      structure Expression =
      struct
        open A_Expression_List_Expression_Base

      end;
      type Expression = Expression.t;

    end;
    type List = List.t;

    structure LBound =
    struct
      open A_Expression_LBound_Base;

    end;
    type LBound = LBound.t;

  end;
  type Expression = Expression.t;

(*
end;
type A = A.t;
*)
end;

type 'b expression = 'b expre sion;
**)

(*********************)

structure Class_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Class");
  type     t = Nonstored.t;
  type Expre = Class_Expre;
  val small_type_opt = NONE;
  val  huge_type_opt = SOME TClass; (** = SOME (EInject (HHI OpClass)); *)
  
  val storing_huge_type : Huge_Col_Expre sion = (
    (*(EInject (HHI OpClass))*)
    TClass_Expression
    );

end;

structure Class = MAKE(structure A_Base_0 = Class_Base_0);
type Class = Class.t;

(*********************)

structure Small_Term_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Small_Term");
  type     t = Nonstored.t; (** Large.Obj.Expression **)
  type Expre = Small_Term_Expre;
  val small_type_opt = NONE;(**TODO SOME SYpSmall_Term**)
  val  huge_type_opt = SOME TTerm;(**???  SOME SYpSmall_Term**)
  val storing_huge_type : Huge_Col_Expre sion = TTerm_Expression;(*???*)

end;

structure Small_Term = MAKE(structure A_Base_0 = Small_Term_Base_0);
type Small_Term = Small_Term.t;

(*********************)

structure Large_Term_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Large_Term");
  type     t = Nonstored.t; (** Large.Obj.Expression **)
  type Expre = Large_Term_Expre;
  val small_type_opt = NONE;
  val  huge_type_opt = SOME TTerm;
  val storing_huge_type : Huge_Col_Expre sion = TTerm_Expression;
end;

structure Large_Term = MAKE(structure A_Base_0 = Large_Term_Base_0);
type Large_Term = Large_Term.t;

(**
Large term
**)


(*********************)
type Theory_t = Nonstored.t;
(** because it's not possible to implement **)

structure Theory_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Theory");
  type     t = Theory_t;
  type Expre = Theory_Expre;
  val small_type_opt = SOME SYpTheory;
      (*SOME (EInject (HSI (SYpConstructor (UTheory))));*)
  val  huge_type_opt = SOME   TTheory;
      (*SOME (EInject (HHI (  OpConstructor (UTheory))));*)
  val storing_huge_type : Huge_Col_Expre sion = TTheory_Expression;
      (*EInject (HHI (  OpConstructor (UTheory)));*)
end;

structure Theory = MAKE(structure A_Base_0 = Theory_Base_0);
type Theory = Theory.t;

(*********************)

structure LPredicate_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("LPredicate");
  type     t = LPredicate_t;
  type Expre = LPredicate_Expre;
  val small_type_opt =
      SOME (EInject (HSI (SYpConstructor (U_WIP "LPredicate_Base_0"))));
  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor (U_WIP "LPredicate_Base_0"))));
  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor (U_WIP "LPredicate_Base_0"))));
end;

structure LPredicate = MAKE(structure A_Base_0 = LPredicate_Base_0);
type LPredicate = LPredicate.t;

(*********************)
(*new*)
(*
datatype Ctx =
  Ctx_id of Fm List;

Ctx = Truth.Expression.List;

or even

Ctx.Expre = Truth.Expression.List.Expre
*)

structure Ctx_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Ctx");
  type     t = Ctx(*Truth.Expression.List*)(*Fm List*);(*? todo*)
  type Expre = Ctx_Expre;(*Truth.Expression.List.Expre*);
  val small_type_opt = SOME SYpCtx;
      (*SOME (EInject (HSI (SYpConstructor UCtx(*U_WIP "Ctx_Base_0"*))));*)
  val  huge_type_opt = SOME   TCtx;
      (*SOME (EInject (HHI (  OpConstructor UCtx(*U_WIP "Ctx_Base_0"*))));*)
  val storing_huge_type : Huge_Col_Expre sion = TCtx_Expression;
      (*(EInject (HHI (  OpConstructor UCtx(*U_WIP "Ctx_Base_0"*))));*)
end;

structure Ctx = MAKE(structure A_Base_0 = Ctx_Base_0);
type Ctx = Ctx.t;

(*********************)

(*** Restr ***)
structure Restr_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Restr");
  type     t = Restr_t(*Truth.Expression.List*)(*Fm List*);(*? todo*)
  type Expre = Restr_Expre;(*Truth.Expression.List.Expre*);
  val small_type_opt = SOME SYpRestr;
      (*SOME (EInject (HSI (SYpConstructor (U_WIP "Restr_Base_0"))));*)
  val  huge_type_opt = SOME   TRestr;
      (*SOME (EInject (HHI (  OpConstructor (U_WIP "Restr_Base_0"))));*)
  val storing_huge_type : Huge_Col_Expre sion = TRestr_Expression;
      (*(EInject (HHI (  OpConstructor (U_WIP "Restr_Base_0"))));*)
end;

structure Restr = MAKE(structure A_Base_0 = Restr_Base_0);
type Restr = Restr.t;

(*********************)

structure Stmt_Base_0 (*: Type_Base_0 *) =
struct
  val sName  = ("Stmt");
  type     t = Nonstored;
  type Expre = Stmt_Expre;

  val small_type_opt = SOME SYpStmt;
      (*SOME (EInject (HSI (SYpConstructor (U_WIP "Stmt_Base_0"))));*)

  val  huge_type_opt = SOME   TStmt;
      (*SOME (EInject (HHI (  OpConstructor (U_WIP "Stmt_Base_0"))));*)

  val storing_huge_type : Huge_Col_Expre sion = TStmt_Expression;
      (*(EInject (HHI (  OpConstructor (U_WIP "Stmt_Base_0"))));*)
end;

structure Stmt = MAKE(structure A_Base_0 = Stmt_Base_0);
type Stmt = Stmt.t;


(*********************)

structure Small_Col_Base = Display(
struct
  val sName  = ("Small_Col");
  type t     = Void.t(**todo: Small_Col_t**);
  type Expre = Small_Col_Expre;
  val small_type_opt = NONE;
  (** idea: 
  val large_type_opt = SOME LTSet;
  val  huge_type_opt = SOME HTSet;  
  *)
  val  huge_type_opt = SOME TSet;
      (*SOME (EInject (HHI ( OpSet ) ) );*)
  val storing_huge_type : Huge_Col_Expre sion = TSet_Expression
      (*(addexpr (EInject (HHI ( OpSet ) ) ));*)
end);

structure Small_Col_Expression_Base = Expression(Small_Col_Base);
structure Small_Col_Expression_Expression_Base = Expression(Small_Col_Expression_Base);
structure Small_Col_Expression_Expression_Expression_Base = Expression(Small_Col_Expression_Expression_Base);

structure Small_Col =
struct
  open Small_Col_Base;

  structure Expression =
  struct
    open Small_Col_Expression_Base;

    structure Expression =
    struct
      open Small_Col_Expression_Expression_Base;

      structure Expression =
      struct
        open Small_Col_Expression_Expression_Expression_Base;

      end;
      type Expression = Expression.t;

    end;
    type Expression = Expression.t;


  end;

  type Expression = Expression.t;

end;
(** it is nonstored anyway
"type Small_Col = Small_Col.t;"
**)
(** Substructure: **)
structure Small_Type = Small_Col.Expression;
type Small_Type = Small_Type.t;

(*********************)

structure Huge_Col_Base = Display(
struct
  val sName  = ("Huge_Col");
  type t     = Nonstored;(** not possible to implement **)
  type Expre = Huge_Col_Expre;
  val small_type_opt = NONE;
  val  huge_type_opt = NONE;
  val storing_huge_type : Huge_Col_Expre sion =
      (addexpr (EInject (HHI (  OpConstructor (UType)))));
(** 
THuge_Col_Expression = (EInject (HHI (  OpConstructor (UType))))
THuge_Col_Expression = hugf UType
TType =  THuge_Col_Expression


Here: storing_huge_type = TType
In general: storing_huge_type === "TExpre sion"

" huge_type_opt = NONE" ,  because "Huge_Col" is huge.

This is the reason why it should be fixed everewhere similarl as in structure "Truth".


1) There should be +1 difference beween (...)

2) a function that produces  huge_type_opt  out of storing_huge_type must be implemented

fun calcLargeType (a :Huge.Col.Expression) = (
  (EVar _) => (ERROR "???") (CONTINUE HERE)
| (EInject (HHI (OpConstructor (UExpression ty)))) => SOME ty
| (EInject (HHI (OpConstructor (UType         )))) => NONE
);

3) fix "__" functions accrdingly, get rid of "orig_typ", 
use only "storing" or "displaying".

**)



end);

structure Huge_Col_Expression_Base = Expression(Huge_Col_Base);
structure Huge_Col_Expression_Expression_Base = Expression(Huge_Col_Expression_Base);
structure Huge_Col_Expression_Expression_Expression_Base = Expression(Huge_Col_Expression_Expression_Base);


structure Huge_Col =
struct
  open Huge_Col_Base;

  structure Expression =
  struct
    open Huge_Col_Expression_Base;

    structure Expression =
    struct
      open Huge_Col_Expression_Expression_Base;

      structure Expression =
      struct
        open Huge_Col_Expression_Expression_Expression_Base;

      end;
      type Expression = Expression.t;

    end;
    type Expression = Expression.t;

  end;
  type Expression = Expression.t;

end;
(** it is nonstored anyway
type Huge_Col = Huge_Col.t;
**)
(** Substructure: **)
structure Large_Type = Huge_Col.Expression;
(*DUB type Large_Type = Large_Type.t; *)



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


(*
structure Variable =
struct
  type t     = Variable;(*todo?*)
  type Expre = Huge_Col_Expre;
  val
end;
*)
(*structure Unit_Expression_Base            = Expression(Unit_Base);*)

(*********************)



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
       String_Expre sion
       
       )  Small_Obj_p;
*)

(**
type SmallTT_Term = Small_Obj_Expre sion;
**)

(**
Small Obj Term

"Small_Obj_Term === Small_Obj.Expression"

**)
structure Small_Obj_Base_0 (*: Type_Base_0*) =
struct
  val sName  = ("Small_Obj");
  type t     = Nonstored;
  type Expre = Small_Obj_Expre;
  (*SIC!?*)
  val small_type_opt = NONE;
  val  huge_type_opt =
      SOME (EInject (HHI (  OpConstructor (U_WIP "Small_Obj_Base_0"))));
  val storing_huge_type : Huge_Col_Expre sion =
      (addexpr (EInject (HHI (  OpConstructor (U_WIP "Small_Obj_Base_0")))));
end;

structure Small_Obj = MAKE(structure A_Base_0 = Small_Obj_Base_0);
type Small_Obj = Small_Obj.t;


(**
Small Type Theory
**)
structure Small (*: DependentTypeTheorySig*) =
struct
  val sName  = ("Small");
  structure Obj = Small_Obj;
  type Obj = Small_Obj.t;(* useless? *)

  structure Col = Small_Col;
  type Col = Small_Col.t;

(*
DEL

  structure Term = Small_Obj.Expression;
  type Term  = Small_Obj.Expression;

  structure Type = Small_Col.Expression;
  type Type  = Small_Col.Expression;
*)
  structure Term = Small_Term;
  type Term  = Small_Term;

(**
  structure Type = Small_Type.Expression;
  type Type  = Small_Col.Expression;

**)
(**
Either
  "type Type = Small_Type;"
or better
  "type Type_Expression = Small_Col_Expression;"
.
Also
"SmallTT."
**)
end;

structure Large_Obj_Base_0 (*: Type_Base_0*) =
struct
  val sName  = ("Large_Obj");
  type t     = Nonstored;
  type Expre = Large_Obj_Expre;
  val small_type_opt = NONE;
  val  huge_type_opt = (** not NONE: it is kinda TClass**)
      SOME (EInject (HHI (  OpConstructor (U_WIP "Large_Obj_Base_0"))));

  val storing_huge_type : Huge_Col_Expre sion =
      (EInject (HHI (  OpConstructor (ULOE)))); (**ULOE**)

end;

structure Large_Obj = MAKE(structure A_Base_0 = Large_Obj_Base_0);
type Large_Obj = Large_Obj.t;


structure Large (*: TypeTheorySig*) =
struct
  val sName  = ("Large");
  structure Obj = Large_Obj;
  type Obj = Large_Obj.t;

  structure Col = Huge_Col;
  type Col = Huge_Col.t;
(*DEL
  structure Term = Large_Obj.Expression;
  type Term  = Large_Obj.Expression;

  structure Type = Huge_Col.Expression;
  type Type  = Huge_Col.Expression;
*)
  structure Term = Large_Term;
  type Term  = Large_Term;
end;
(**
Todo(?):
type Large = Large.Obj; (*= Large.t*)
**)
(*****
type Value = Large.Obj.Expression;
******)


structure Huge_Obj = Void;


structure Huge (*: TypeTheorySig*) =
struct
  val sName  = ("Huge");
  structure Obj = Huge_Obj; (** not (yet?) implemented **)
  type Obj = Huge_Obj.t;    (** = Void.t **)

  structure Col = Huge_Col; (** **)
  type Col = Huge_Col.t;

end

(** RECURSIVE FUNCTIONS' PARAFERNALIA **)

structure dStr =
struct
  type state = dStr_state;
end;

structure isFree =
struct
  type state = isFree_state;
end;

structure simSubst =
struct
  type state = simSubst_state;
end;
(*****************************************************)
unmute ();

