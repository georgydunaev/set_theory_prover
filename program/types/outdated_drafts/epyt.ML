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

\208\159\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\209\133 \208\180\208\187\209\143 \209\132\208\190\209\128\209\131\208\187 \208\180\208\187\209\143 \208\187\208\190\208\179\208\184\208\186\208\184 \208\191\208\181\209\128\208\178\208\190\208\179\208\190 \208\191\208\190\209\128\209\143\208\180\208\186\208\176 \208\189\208\181 \208\180\208\190\208\187\208\182\208\189\208\190 \208\177\209\139\209\130\209\140 \208\180\208\176\208\189\208\190.
\208\162.\208\186. \208\190\208\189\208\184 \208\189\208\181 \208\180\208\176\209\145\209\130 \208\191\208\190\208\189\208\184\208\188\208\176\208\189\208\184\209\143, \208\190 \209\129\208\178\208\190\208\177\208\190\208\180\208\189\208\190\209\129\209\130\208\184 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\209\133.

Program vs Datatype
___________________________

\208\159\208\190\208\191\209\128\208\190\208\177\208\190\208\178\208\176\209\130\209\140 "\208\177\208\181\208\183 \209\129\208\180\208\178\208\184\208\179\208\176 \208\189\208\176 \208\190\208\180\208\184\208\189 \209\141\208\186\209\129\208\191\209\128\208\181\209\136\208\189".

Fm \208\189\208\181 \208\180\208\190\208\187\208\182\208\189\208\190 \209\129\208\190\208\180\208\181\209\128\208\182\208\176\209\130\209\140 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\209\133 \209\130\208\190\208\179\208\180\208\176. 

Fm.Expression \208\180\208\190\208\187\208\182\208\181\208\189 \208\184\209\133 \209\129\208\190\208\180\208\181\209\128\208\182\208\176\209\130\209\140.

Cm := ClassTerm \208\180\208\190\208\187\208\182\208\181\208\189 \209\129\208\190\208\180\208\181\209\128\208\182\208\176\209\130\209\140 \208\191\208\181\209\128\208\188\208\181\208\189\208\189\209\139\208\181, \208\189\208\190 \208\190\209\129\208\190\208\177\209\139\208\188 \208\190\208\177\209\128\208\176\208\183\208\190\208\188, \208\189\208\181 \208\177\209\131\208\180\209\131\209\135\208\184 Expression \208\184 \208\189\208\181 \209\129\208\190\208\180\208\181\209\128\208\182\208\176 [|-|].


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
"\226\136\128(\240\157\155\151:Fm), ... "
"(\240\157\155\151:Fm)" is just a NOTATION (that's why it has a distinct color and maybe shape)
the real types are
"([\240\157\155\151:Fm]:[Fm:Huge.Col])"
"([\240\157\155\151:Fm]:[Fm:DHC])", where DHC = "Defined_Huge_Collectction"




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


