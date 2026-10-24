datatype Variable = 
  name of string
;


datatype
  (
         'Col_EXPRESSION,
    'Huge_Col_EXPRESSION
  ) Constructors =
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
  | UTheory
  | UUn of Nat_t

  | UList          of
        'Col_EXPRESSION
  | UBinaryProduct of
        'Col_EXPRESSION
      * 'Col_EXPRESSION
  | UExpression    of
        'Huge_Col_EXPRESSION 
        (** special case **)
  | UVariable
  | UTyVariable
  | Us_Variable    of
        'Huge_Col_EXPRESSION
        (** special case **)
  | UType (** the stored type of all availible large collections' expressions **)
  | UTerm (** the stored type of all availible large terms' expressions **)
  | ULOE (** the stored type of all availible large objects' expressions **)
;

(** for the "Set" universe, and for "Set.Expression" type **)
datatype
  (
     'Huge_Col_EXPRESSION,
    'Small_Col_EXPRESSION
  ) Small_Col_p =
  SYpConstructor of 
  (
    'Small_Col_EXPRESSION,
     'Huge_Col_EXPRESSION
  ) Constructors
;

datatype
  (
    'Huge_Col_EXPRESSION,
    'Small_Col_EXPRESSION
  ) Huge_Col_p =
    OpWoInPr
  | OpSet 
  | OpClass
  | OpFamily
  | OpSmall of 'Small_Col_EXPRESSION
  | OpConstructor of
    (
      'Huge_Col_EXPRESSION,
      'Huge_Col_EXPRESSION
    ) Constructors
;

datatype Huge_Col = 
  UO of 
  (
     Huge_Col,
    Small_Col
  ) Huge_Col_p
and Small_Col = 
  MO of
  (
     Huge_Col,
    Small_Col
  ) Small_Col_p 
;



datatype 'Y_Expression noisserpxE_FunTo =
  FT of
        Variable
      * Large_Col (*sic!*)
      * 'Y_Expression
;


datatype Huge_Col = 
  UO of 
  (
     Huge_Col,
    Small_Col
  ) Huge_Col_p
and Small_Col = 
  MO of
  (
     Huge_Col,
    Small_Col
  ) Small_Col_p 
;

(*
"
'Y FunTo === 'Y_Expression noisserpxE_FunTo
"
*)
datatype 'Y_Expression noisserpxE_FunTo =
  FT of
        Variable
      * Huge_Col (*or Large_Col (*sic?*)*)
      * 'Y_Expression
;
(*
typeof (FT (v,uo,ye)) = (uo -> Y)
*)
(*
"
'Y FunTo_Expre === 'Y_Expression noisserpxE_FunTo
"
*)

datatype 'Y_Term_Expre erpxE_FunTo_Expre =
  FT of 
        Variable_Expre sion
      * Huge_Col_Expre sion
      *  'Y_Term_Expre sion
;


"
datatype Form =
  FORALL of Form noisserpxE_FunTo
";
(**************

Ideas:
1)
[|-|] can only be used for "A.Term"
moreover, 
([|(a:A)|]:A.Term)
!!!

(``_'':B.Term -> B) (displayed)
(``_'':B.Term.Expression -> B.Expression) (displayed)


<...>:B.Term -> B

|- E (x:Class), 


``(x in ''()`` ''

|- (Exists(((x:Variable)#(Class:Type)),(phi:Fm)):Fm)

Class_Term_Expre
 Bool_Term_Expre
Truth_Term_Expre


const : A -> A_Term

'A_Expre erpxE_Term_Expre

L( _ , _ |- _ ) : (LTheory) * (LCtx) * (LFm) -> (MFm)

Переменных для форул для логики первого порядка не должно быть дано.
Т.к. они не даёт понимания, о свободности переменных.

Program vs Datatype
___________________________

Попробовать "без сдвига на один экспрешн".

Fm не должно содержать переменных тогда. 

Fm.Expression должен их содержать.

Cm := ClassTerm должен содержать перменные, но особым образом, не будучи Expression и не содержа [|-|].


datatype Variable = 
  Name of Stirng
;

datatype Cm = 
  Var of Variable  (** ONLY here, not in Cm *)
| ...
;

datatype Fm = 
(** NO Var HERE **)
  Bot
| Top
...
| Element of 
;

Fora (v:Variable) (y:Type) ((In (cx:Cm) (cy:Cm)):Fm)

Agreement: 
in the formula
"∀(𝛗:Fm), ... "
"(𝛗:Fm)" is just a NOTATION (that's why it has a distinct color and maybe shape)
the real types are
"([𝛗:Fm]:[Fm:Huge.Col])"
"([𝛗:Fm]:[Fm:DHC])", where DHC = "Defined_Huge_Collectction"




type Stru = Class * Signature * InterprFunc


datatype Variable =
  VName of string
;

datatype Class =
  CV
| CKappa of Variable * Fm
| CEps   of Variable * Fm
| CIota  of Variable * Fm
;

datatype Fm =
  FBot
| FTop
| FImpl of    Fm * Fm
| FIn   of Class * Class
| FDef  of unit -> Fm
;

val FTop : Fm = FDef (fn () => FImpl (FBot, FBot));


val vx : Variable = VName "x";

val CV : Class    = CKappa (vx, FTop);





**************)


