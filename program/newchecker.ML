(** rlwrap poly --use newchecker.ML **)
(** sed -i 's/[[:space:]]\+$//' *.ML **)
PolyML.use "libs/000_use_all_libs.ML";

(* Experimental section *)
(*
Notation in comments to the code: (actually it is not used much yet)
Typing in code is written with unary quotation marks: '(a:A)'.
Typing in theory is written with binary quotation marks: "(a:A)".
*)

(*
TODO:

Value |-> ValueTerm
Stmt_Expression |-> Stmt_Expression_Expression (kinda)

*)

(*
Idea "Shift-to-Term":
=====================
If something has type 'a in theory, then it should have type 'a Expression in the implementation.
(Basically it is something like virtualisation or interpretation.)

1) Why it is necessary?
Certain types cannot be implemented as datatypes, only as data structures.
It, if not prevents them from depending on other types, but makes it very verbose and with lots of type parameters, which are hard to deal with.

2) Also it allows to avoid "partially implemented types".
(It is good, because naively making a (forbidden) structural induction
on them leads to contradictions.)

3) if "(⟦𝛗⟧:Prop)" is in theory, then '((FAntiquote (EyVar vphi)):Prop_Expression)' is in memory/implementation/sml-code/here.

Compare it with: (everything in TheoryTerm)
   Inference of the judgement "(𝛗:Prop_Expression)" allows to infere "(⟦𝛗⟧:Prop)".
   Inference of the judgement "(t:Class_Expression)" allows to infere "(⟦t⟧:Class)".
*)
(**  DEPRECATED IMPLEMENTATION OF PROP. (see above. No need for any implementation of it anymore.)
signature PROP =
sig
  type t (* not "eqtype". *)
  val top:t
  val bot:t
end;

structure Prop :> PROP =
struct
  type t = bool; (* or Prop_Expression ? *)
  val top = true;
  val bot = false;
  (*
  Variant 1:
  fun eq t1 t2 = false;
  Variant 2:
  fun eq t1 t2 = raise excErr "Equality for PROP, SET, CLASS is forbidden.";
  Variant 3:
           (* nothing *)
  Variant 4:
  "lookup in the base, fail if not found"
  *)
end;
(** TESTS
val (q1:bool) = (Prop.top = Prop.top);
val (q2:bool) = (Prop.top = Prop.bot);
exit();
**)
**)

PolyML.Compiler.reportUnreferencedIds := true;
PolyML.Compiler.reportDiscardFunction := true;
PolyML.Compiler.reportDiscardNonUnit  := true;

val eClassSubst  = "Variables in the class are bounded by a quantifier.";
val eProp_ExpressionNotFound  = "Formula not found in ctx.";
val eBadSimSubst = "Bad simultaneous substitution.";

val show_tests = false;
PolyML.print_depth 1000;
fun print_endl s = print (s^"\n");

(*
PolyML.use "half.ML";
*)

(*
in De Brujin, "LBind" is just is "Lam"
*)

(**
All comments with two stars and letter 'L' ("**L" and "L**") from "TO PDF PART" are converted to the LaTeX code between listings. Comments with "*" are ignored. It is important to start and ti end comment on a separate line, otherwise it doesn't work. It also reqires addin a whitespace in the beginning of each line for unknown reasons.
**)

(*How to avoid Enc (x:TheoryTerm) =?= Enc (x:Ctx) ?! *)
(*it IS Prop_Expression, which is related via relation ":" with CongType.*)
(** DEL
  | QuoteProp_Expressionof Prop_Expression Quote
  | AntiquoteProp_Expression of Prop_Expression
**)
(*
It is a name of a function which maps values of type "formula" to formula, if a value is of
different type, then it maps value to some unspecified default formula(for example, $\bot$).
Actually, MetaProp_Expression = FVal o VDec . Note that FVal and generated functions a a bit different.
This is rather thechnical thing , just for the programmer's convenience: it allows having one
constructor Dec instead of many: DecProp_Expression, DecClass, DecCtx, etc. It is ommited in printing.
*)
(** ANTIQUOTATION: Meta **)
  (**
  Type Theory:
  Keep it simple, small and mostly elementary.
  But also maybe later, the whole PolyML can be embedded inside of it?
  (Too much of work, and it doesn't even have a full polymorphism.
  Or embedding of the dependent lambda calculus!)
  **)
(** todo: return Type = here **)
(** Types:
They are useful for restricting the quantifiers, to avoid ill-formed/ill-typed/senseless
statements, which moreover might otherwise depend on the chosen encoding of syntactic
entities(which is quite counterproductive).
 **)


(*
Idea:
If I have De Bruijn index, then I don't need to quantify over variables.

DEL?
forall (v1 v2:Var), forall(var(v1) var(v2):Class), (F |- (var(v1)=var(v2))) -> (v1=v2)

forall (v:Var), forall(var(v):Class), var(v) not in var(v)

forall (v:Var), forall(var(v):Var), forall(var(var(v)):Var),

datatype Behaviour =
  Concrete
| Abstract
;
*)

(*

Inclusion relations between types:
==================================

Syntax ⊆ Class_Expression ⊆ ConglomeateTerm

    SetType ⊆   Syntax ⊊        Class_Expression =
= ClassType ⊆ Class_Expression ⊊ CongType

(in general, "xxxType" is implementd as a SML-"subtype" of "xxf_Expression")

Correspondence with Rocq system's naming:
=========================================

1) without the flag "-impredicative-set": (  common usage)
Rocq's "Set"       is           U0Type (not present)
Rocq's "Type1"     is           U1Type (not present)
Rocq's "Type2"     is           U2Type (not present)
...
Rocq's "Type"      is          SetType
Rocq's "Typeclass"  ⊆        Class_Expression               (for both MK and NBG)

2)    with the flag "-impredicative-set": (uncommon usage)
Rocq's "Set"       is          SetType
Rocq's "Type1"     is        Class_Expression               (case for NBG)
Rocq's "Type1"     is        (no name) (not present) (case for MK)
Rocq's "Type2"     is        (no name) (not present) (for both MK and NBG)
...
Rocq's "Type"      is        Class_Expression               (for MK)
Rocq's "Typeclass" ~~ CongType               (for MK) (not sure)

Typing relations:
=================

 (:) :   Syntax *        Class_Expression ->   SetJudgement

(⊑) : Class_Expression * CongType -> ClassJudgement

*)

(*** TO PDF PART BEGIN ***)


(**

The Standard ML, and PolyML don't support general polymorphic recursion.
Due this limitation, even though it is possible to define the following type,"
datatype 'a Expression =
    EyVar       of Variable
  | EQuote     of 'a
  | EAntiquote of 'a Expression Expression
;
", but the implementation of nested functions on it is signinficantly complicated
by neccessity to have the maximal number of steps for ANY each such function,
what in its turn will lead to change of all infrastructure of the proof assistant.

Using METAPROGAMMING allows to implement similar functions up to arbitrary finite
number of level.
(currently even metaprogramming is not needed due to 3 levels, and the small amount of code)

The best use is to instantiate 'a with some primitive type.
**)


PolyML.use "types/typetheory.ML";




(**
Principle:
++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++
+Metatheory of the class theory should not say anything about itself.+
++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++
(otherwise the complexity of the system grows infinitely during the implentation)
**)


type TyVariable  = CongType GTyVariable;
type 'b TyBound = (CongType,'b) GTyBound;

type BOUND = TyVariable list;

(*--------------*)

type 'a_expression Expression = 'a_expression Expre sion;

type       Ctf_Expression =       Ctx Expression;
type       Prf_Expression =       Prf Expression;
type      Stmt_Expression_Expression =      Stmt_Expression Expression;
type     Restr_Expression =     Restr Expression;
type  Prop_Expression_Expression =  Prop_Expression Expression;
(*--------------*)




(*#$#$%$#$%$#$%*)
val CEInject = EInject;
val CEAntiquote = ELazy;
(*val PEQuote = EInject o HInject;*)
(*val EQuote = EInject o HInject;*)


val Cc = CEInject ( CHc );
val CKappa = CEInject o CHKappa ;
val CEps = CEInject o CHEps ;
val CIota = CEInject o CHIota ;
val CEmptySet = CEInject ( CHEmptySet );
val CPower = CEInject o CHPower ;
val CImage = CEInject o CHImage ;
val CSets = CEInject ( CHSets );
val CEnc = CEInject o CHEnc ;
(*DEL
val CEVar       = CEInject o CHVar;
val CEAntiquote = CEInject o CHAntiquote;
*)
val CVal       = CEInject o CHVal;
(*
val OClass      = TLarge LClass;
*)

(*val TyVariable = OSmallType SYTypedVariable;*)
(*
val TProp       = OSmallType SYProp      ;
*)

val TProp       = OProp ; (*?*)
val TClass      = OClass;

val TCtx        = OSmallType SYCtx       ;
val TTheory     = OSmallType SYTheory    ;
val TPrf        = OSmallType SYPrf       ;
val TRestr      = OSmallType SYRestr     ;
val TStmt_Expression       = OSmallType SYStmt_Expression      ;

(*val VVariable = VSet o SETypedVariable;*)
(*
val VProp       = VSet o SEProp      ;
*)
val VCtx        = VSet o SECtx       ;
val VTheory     = VSet o SETheory    ;
val VPrf        = VSet o SEPrf       ;
val VRestr      = VSet o SERestr     ;
val VStmt_Expression       = VSet o SEStmt_Expression      ;

(*???
val VSetType    = VSet o SESetType   ;
*)
(*
    SEVariable  of Variable
  | SEProp      of Prop_Expression
  | SECtx       of Ctf_Expression
  | SETheory    of TheoryTerm
  | SEPrf       of Prf_Expression
  | SERestr     of Restr_Expression
  | SEStmt_Expression      of Stmt_Expression_Expression
  (** (inheritance of some standard SML types as small objects...) **)
  | SEUnit
  | SEBool      of bool
  | SEString    of string
  (**** All types up to medium are also values. ****)
  (*| VTinyType  of TinyType *)
  | SESetType of SetType
*)




(*META-*)
(*
datatype 'a Expression =
  EVar       of Variable (* variables for terms, like x t phi *)
| EQuote     of 'a
| EAntiquote of 'a Expression Expression
;
| CEAntiquote of Class_Expression Expression

*)

(* CEInject : Class_Expre sion -> Class_Expression *)
(*
fun newwwCEAntiquote (q:Class_Expre sion Expression) : Class_Expre sion =
  ELazy q
;*)
(*
fun newCEAntiquote (q:Class_Expression Expression) : Class_Expression =
  CEInject (ELazy q)
;*)


val     QuoteClass : Class_Expression      -> Class_Expression Expression      = (fn t => (EQuote     t));
val AntiquoteClass : Class_Expression Expression -> Class_Expression           =
  (fn t => (CEAntiquote t))
;

val     QuoteProp_Expression : Prop_Expression-> Prop_Expression Expression  = (fn f => (    EQuote f));
val AntiquoteProp_Expression : Prop_Expression Expression -> Prop_Expression = (fn f => (FAntiquote f));

(* BEFORE
val     QuoteClass : Class_Expression -> Class_Expression = (fn t => (CShift (Quote     t)));
val AntiquoteClass : Class_Expression -> Class_Expression = (fn t => (CShift (Antiquote t)));

val     QuoteProp_Expression : Prop_Expression -> Prop_Expression = (fn f => (FShift   (    Quote f)));
val AntiquoteProp_Expression : Prop_Expression -> Prop_Expression = (fn f => (FShift   (Antiquote f)));
*)
(*-META*)

(*** Structure Thm ***)
signature ThmWithoutPrf =
sig
  type Thm
  val Stmt_Expression : Thm -> Stmt_Expression

  (** Inference rules' signatures: **)
  val cheat : TheoryTerm -> (Ctx Expression) -> Prop_Expression Expression -> Thm
  val Weakening : Prop_Expression Expression -> Thm -> Thm
  val Weak : (Ctx Expression) -> Thm -> Thm
  val InCtx : (Ctx Expression) -> Thm -> Thm

  val Omnis : Thm -> Thm
  val Credo : Thm -> Thm

  val Ident : TheoryTerm -> Prop_Expression Expression -> Thm
  val Cut : Thm -> Thm -> Thm
  val ImplL : Thm -> Thm -> Thm
  val ImplR : Thm -> Thm
  val Or1R : Prop_Expression Expression -> Thm -> Thm
  val Or2R : Prop_Expression Expression -> Thm -> Thm
  val OrL : Thm -> Thm -> Thm
  val And1L : Prop_Expression Expression -> Thm -> Thm
  val And2L : Prop_Expression Expression -> Thm -> Thm
  val AndR : Thm -> Thm -> Thm
  val NegL : Prop_Expression Expression -> Thm -> Thm
  val NegR : Thm -> Thm
  val ForaL : Prop_Expression Expression -> Value -> Variable -> Thm -> Thm
  val ExisR : Prop_Expression Expression -> Value -> Variable -> Thm -> Thm
  val ForaR : Prop_Expression Expression -> Variable -> Variable -> CongType -> Thm -> Thm
  val ExisL : Prop_Expression Expression -> Variable -> Variable -> CongType -> Thm -> Thm
  val SubDef : LVariable -> LVariable -> LVariable -> Thm
  val SetDef : LVariable -> LVariable -> Thm

  val A0 : Variable -> Thm
  val MP : Thm -> Thm -> Thm
  val IffDef : Prop_Expression -> Prop_Expression -> Thm
  val EqDef : LVariable -> LVariable -> Thm
  val ComprAx : (Prop_Expression LBound) -> Thm
  val EpsIndAx : Class_Expression -> Thm
  val PowSetAx : Class_Expression -> Thm
  val PowDef : LVariable -> Class_Expression -> Thm

  val show_proof : Thm -> unit; (* it shows IF it can *)
  val prf_show   : Thm -> unit; (* it shows IF it can, different presenttation *)
end;

signature ThmWithPrf =
sig
  include ThmWithoutPrf
  val prf : Thm -> Prf
  val derive : Prf -> Stmt_Expression
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
end;

(** Tactics **)
(*
The definition of Validation and Tactic are commented here,
because the definition of them requires type Thm, which requires
definition of all inference rules, and also depend on
whether kernel should or should not store proof objects, so all of that
is defined later in code.
*)
type Goal         = Stmt_Expression;
(**
type Validation   = Thm list -> Thm;
type Tactic       = Goal -> Goal list * Validation;
**)

(** ==== Variables ===== **)
fun zero_name  (v:string) : Variable = (namelvl (v, Nat.zero, SOME Nat.zero));

(*META-*)

(** Encoding **)
(*?
val EncProp:   Prop_Expression -> Class_Expression = CEnc o SEProp;
*)
(*val EncClass : Class_Expression -> Class_Expression = CEnc o SEClass; DEPRECATED*)

val EncCtx   :   Ctx Expression -> Class_Expression = CEnc o SECtx  ;
(* ... *)

(** Decoding **)
val DecProp_Expression: Class_Expression -> Prop_Expression = (fn x => FVal (VDec (x, TProp)));
(*val DecClass : Class_Expression -> Class_Expression = (fn x => CVal (VDec (x,OClass)));*)
(*
fun DecCtx   : Class_Expression -> Ctf_Expression   = (fn x => CVal2Ctx   (VDec (x,TCtx  )));
...*)

(** Bold notation **)
(*?
val BoldProp_Expression:   Prop_Expression -> Class_Expression = EncProp_Expression;
*)
(*val BoldClass : Class_Expression -> Class_Expression = EncClass;*)
val BoldCtx   :   Ctx Expression -> Class_Expression = EncCtx  ;
(*...*)

(** Dot notation **)
(***
val Dot : Class_Expression -> Class_Expression = AntiquoteClass;


(** Lower corner **)
val LCornerProp_Expression= DecProp_Expressiono QuoteClass;
(*val LCornerClass = DecClass o QuoteClass;*)
(*
val LCornerCtx   = DecCtx   o QuoteClass;
...*)

(** Upper corner **)
val UCornerProp_Expression= AntiquoteClass o EncProp_Expression;
(*val UCornerClass = AntiquoteClass o EncClass;*)
val UCornerCtx   = AntiquoteClass o EncCtx  ;
(*...*)
***)
(*-META*)

structure GlobalNames =
struct
(** Default names **)

(** (1) Untyped variables: **)

(** Greek lower-case variables for formulas **)
val vphi:Variable = zero_name sphi;
val vpsi:Variable = zero_name spsi;
val vchi:Variable = zero_name schi;
(* ... *)

(** Latin lower-case variables for sets **)
val va:LVariable = zero_name "a";
val vb:LVariable = zero_name "b";
val vc:LVariable = zero_name "c";
(* ... *)

(** Latin higher-case variables for classes **)
val vA:LVariable = zero_name "A";
val vB:LVariable = zero_name "B";
val vC:LVariable = zero_name "C";
(* ... *)

(** (2) Default classes: **)

(** Sets **)
val cta : Class_Expression = (CEVar va);
val ctb : Class_Expression = (CEVar vb);
val ctc : Class_Expression = (CEVar vc);

(* term of a set: *)
val ctta : Class_Expression Expression = EyVar (zero_name "a");
(* ... *)

(** Classes **)
val ctA : Class_Expression = (CEVar vA);
val ctB : Class_Expression = (CEVar vB);
val ctC : Class_Expression = (CEVar vC);
(* ... *)

(** Formulas **)
val fphi : Prop_Expression = (FVar vphi);(*???p1,p2,p3?*)
val fpsi : Prop_Expression = (FVar vpsi);
val fchi : Prop_Expression = (FVar vchi);
(* ... *)

(** ==== Bold symbols ==== **)
(*
(* Due to "Bold = Encode o Quote", every type is Class here. *)

(** Sets **)
val ab : Class_Expression = BoldClass ta;
val bb : Class_Expression = BoldClass tb;
val cb : Class_Expression = BoldClass tc;
(* ... *)

(** Classes **)
val Ab : Class_Expression = BoldClass tA;
val Bb : Class_Expression = BoldClass tB;
val Cb : Class_Expression = BoldClass tC;
(* ... *)
*)
(** Formulas **)
(*?
val phib : Class_Expression = BoldProp fphi;
val psib : Class_Expression = BoldProp fpsi;
val chib : Class_Expression = BoldProp fchi;
*)
(* ... *)

end; (*GlobalNames*)

(*** TO PDF PART END ***)

(* No need anymore:
\ Nevertheless, it is necessary for  to be present there: it is just invisible.
\ The proof assistant's notation is slightly different: it writes Quote if it is necessary.
\ (low-priority todo: change it to the traditional one)

(* No subtyping. *)

  (* Syntactic types: (i.e. they consist of syntactic objects)

     Its purpose is to avoid annoying Encoding-Decoding procedures,
     and state metatheoretical statements in a significantly simpler way.
     Prefix "T" is written only for better visual distinction between,
     for example, SML-type Prop_Expression and SML-class TProp of SML-type "Typ".
  *)


val BoldClass : Class_Expression -> Class_Expression = EncClass o QuoteClass;(*
val BoldCtx   :   Ctf_Expression -> Class_Expression = CEncCtx o QuoteCtx;*)

val DotProp  : Class_Expression -> Prop_Expression= AntiquoteProp_Expressiono DecProp_Expression;
val DotClass : Class_Expression -> Class_Expression = AntiquoteClass o DecClass;(*
val DotCtx   : Class_Expression -> Ctf_Expression   = AntiquoteCtx   o DecCtx  ;
...*)
*)
(*
val xb : Class_Expression = (EncClass (QuoteClass (CEVar (namelvl ("x",ze)))))
val yb : Class_Expression = (EncClass (QuoteClass (CEVar (namelvl ("y",ze)))))

val phib : Class_Expression = (EncProp_Expression (QuoteProp_Expression (FVar vphi)))
val psib : Class_Expression = (EncProp_Expression (QuoteProp_Expression (FVar vpsi)))
*)

(*
fun class_name (v:string) : TyVariable     = ((zero_name v),OClass);
fun fm_name    (v:string) : TyVariable     = ((zero_name v),TProp); (* both funs are unnecessary *)
*)

structure GlobVar =
struct
  open GlobalNames
val vd = zero_name "d";
val ve = zero_name "e";
val vf = zero_name "f";
val vg = zero_name "g";
val vh = zero_name "h";
val vi = zero_name "i";
val vj = zero_name "j";
val vk = zero_name "k";
val vl = zero_name "l";
val vm = zero_name "m";
val vn = zero_name "n";
val vo = zero_name "o";
val vp = zero_name "p";
val vq = zero_name "q";
val vr = zero_name "r";
val vs = zero_name "s";
val vt = zero_name "t";
val vu = zero_name "u";
val vv = zero_name "v";
val vw = zero_name "w";
val vx = zero_name "x";
val vy = zero_name "y";
val vz = zero_name "z";

val vD = zero_name "D";
val vE = zero_name "E";
val vF = zero_name "F";
val vG = zero_name "G";
val vH = zero_name "H";
val vI = zero_name "I";
val vJ = zero_name "J";
val vK = zero_name "K";
val vL = zero_name "L";
val vM = zero_name "M";
val vN = zero_name "N";
val vO = zero_name "O";
val vP = zero_name "P";
val vQ = zero_name "Q";
val vR = zero_name "R";
val vS = zero_name "S";
val vT = zero_name "T";
val vU = zero_name "U";
val vV = zero_name "V";
val vW = zero_name "W";
val vX = zero_name "X";
val vY = zero_name "Y";
val vZ = zero_name "Z";

val ctd = CEVar vd;
val cte = CEVar ve;
val ctf = CEVar vf;
val ctg = CEVar vg;
val cth = CEVar vh;
val cti = CEVar vi;
val ctj = CEVar vj;
val ctk = CEVar vk;
val ctl = CEVar vl;
val ctm = CEVar vm;
val ctn = CEVar vn;
(*val cto = CEVar vo;*)
val ctp = CEVar vp;
val ctq = CEVar vq;
val ctr = CEVar vr;
val cts = CEVar vs;
val ctt = CEVar vt;
val ctu = CEVar vu;
val ctv = CEVar vv;
val ctw = CEVar vw;
val ctx = CEVar vx;
val cty = CEVar vy;
val ctz = CEVar vz;

val ctD = CEVar vD;
val ctE = CEVar vE;
val ctF = CEVar vF;
val ctG = CEVar vG;
val ctH = CEVar vH;
val ctI = CEVar vI;
val ctJ = CEVar vJ;
val ctK = CEVar vK;
val ctL = CEVar vL;
val ctM = CEVar vM;
val ctN = CEVar vN;
val ctO = CEVar vO;
val ctP = CEVar vP;
val ctQ = CEVar vQ;
val ctR = CEVar vR;
val ctS = CEVar vS;
val ctT = CEVar vT;
val ctU = CEVar vU;
val ctV = CEVar vV;
val ctW = CEVar vW;
val ctX = CEVar vX;
val ctY = CEVar vY;
val ctZ = CEVar vZ;



(** Mono
val tphi = CEVar vphi;
*)



(** CLOSED FORMULAS (temporarily) **)

fun CF n = FCF n;
val AA = (CF "AA");
val BB = (CF "BB");
val CC = (CF "CC");
val DD = (CF "DD");
val EE = (CF "EE");
val FF = (CF "FF");
val GG = (CF "GG");
val HH = (CF "HH");
val II = (CF "II");
val JJ = (CF "JJ");
val KK = (CF "KK");
val LL = (CF "LL");
val MM = (CF "MM");
val NN = (CF "NN");
val OO = (CF "OO");
val PP = (CF "PP");
val RR = (CF "RR");
val SS = (CF "SS");
val TT = (CF "TT");
val UU = (CF "UU");
val VV = (CF "VV");
val WW = (CF "WW");
val XX = (CF "XX");
val YY = (CF "YY");
val ZZ = (CF "ZZ");
end;

  (** User definitions: **)
  (**
1) all bound variables are required to be different from all other variables?
2) distinct variables groups?
3) all variables are distinct?
Pro: easier to implement
Cons:
Sometimes not necessary. When?
only for example: X=Y and Y=Z -> X=Z

I need to restrict somehow check of distinctness.
Because I don't want
Here proofs are good only if conditions.

Distinctness is weird.
We don't need to keep it with us.
If theorem is proven, then no questions about distinctness can be asked.
Distinctness of variables is only required for schemes of statements.
Our definitions are not schemes.
Only axioms are scchematic.
That's why they are build-in.
But what if I want to define some quantifier-like entity? HERE IS THE PROBLEM.


Pair : Class_Expression * Class_Expression -> Class_Expression
{x,y} := {b | (b=x) or (b=y) }

Variable b is fixed in the proof-class.
(Class b (Or (Eq b x) (Eq b y)))
Class b

(lam x: t) := {(x,t)| Top }
lam : (Variable * Class) -> Class


Since there are no variables, the is no

**)
(*type (''mty) Vari = (Typ, ''mty) Variable;*)
(**
fun semantics (va:Value):Class_Expression =
  case va of
  | VClass t => t
  | va => Enc va
; (* Maybe it need to be better defined. *)
**)


(**
fun all_variables (f:Prop_Expression) : Variable list
  = ...

f
**)
(*val cheat_prf = PCheat_prf;*)

fun Ctx_isEmpty ((XCtx l):Ctx) : bool = (List.null l);

fun Ctf_Expression_isEmpty (gt:Ctf_Expression) : bool =
  case gt of
    EyVar    v => raise (excErr "CONTEXT IS A VARIABLE")
  | EQuote  q => Ctx_isEmpty q
  | _         => raise (excErr "NOT YET DEVELOPED")
(** Curried constructors for classs **)
fun Bind  v f =  LBind (v, f);

fun Fora  ((v,ty):TyVariable) f =  FFora (ty,(Bind v f));
fun Exis  ((v,ty):TyVariable) f =  FExis (ty,(Bind v f));


(*
val C = CEInject o CH ;
val C = CEInject o CH ;
val C = CEInject o CH ;
val C = CEInject o CH ;
val C = CEInject o CH ;
*)
fun Class v f = CKappa (Bind v f);

fun Eps   v f =   CEps (Bind v f);
fun Iota  v f =  CIota (Bind v f);

val EmptySet    = CEmptySet   ;
fun Power t     = CPower t    ;
fun Image t1 t2 = CImage (t1, t2);
val Sets        = CSets       ;

fun  Class_Expression_eq (t1: Class_Expression) (t2: Class_Expression) : bool = (t1 = t2)
fun   Prop_Expression_eq (f1:  Prop_Expression) (f2:  Prop_Expression) : bool = (f1 = f2)
fun TheoryTerm_eq (h1:TheoryTerm) (h2:TheoryTerm) : bool = (h1 = h2)

(* Rest_toValue is better
fun Restr_toClass r = case r of CSubst (v,t) => t;
*)
(*val None = CNone;*)
(*val Any  = CAny ;*)

(*fun Truth t1 t2 t3 = FTruth (t1, t2, t3);*)
fun Truth s = FTruth s;

val Bot = FBot;
val Top = FTop;

fun Neg  f     = FNeg  f;
fun Eq   t1 t2 = FEq   (t1, t2);
fun Impl t1 t2 = FImpl (t1, t2);
fun Iff  t1 t2 = FIff  (t1, t2);
fun And  t1 t2 = FAnd  (t1, t2);
fun Or   t1 t2 = FOr   (t1, t2);

fun In   t1 t2 = FIn   (t1, t2);
fun Is   t  p  = FIs   (t , p );
fun Sub  t1 t2 = FSub  (t1, t2);

fun Set  t     = FSet  t;
fun Func t     = FFunc t;

val EmptySet = CEmptySet;
fun Power t  = (CPower (t));
val Sets     = CSets    ;
val EmptySetSingletone = (Power (EmptySet));




infix -->
val op --> = FImpl

infix /\
val op /\ = FAnd

infix \/
val op \/ = FOr

infix <->
val op <-> = FIff

(* Unfortunately, Unicode is not supported:
infix ⊆
val op ⊆ = CSub
*)

(* Ловить исключения при исполнении для разрешения *)
(*
type Ctf_Expression  = Prop_Expression list (* Context *)
type Stmt_Expression = TheoryTerm * Ctf_Expression * Prop_Expression (* Statement *)
*)

fun Prop_Expression_in (x:Prop_Expression) (l:Prop_Expression list) : bool =
  case l of
    [] => false
  | he::ta => if (Prop_Expression_eq he x) then true else (Prop_Expression_in x ta)
;


val ctx_map = List.map

(*datatype Thm =
(*  AXIOM of Prop_Expression *)
(*  CCHEATED
|*) of Stmt_Expression * Prf
and *)
(*
structure Prf =
struct
datatype t =
  CA1 of Ctf_Expression * Prop_Expression * Prop_Expression
| CA2 of Ctf_Expression * Prop_Expression * Prop_Expression * Prop_Expression
| CGen of  t * (Variable)
| CMP  of  t * t
| CCredo of  t
| COmnis of  t
;
end;
*)

(** Carried versions of proof constructers **)

fun     cheat_prf wau l tA = PCheat_prf (AStmt_Expression (wau, l, tA));
(*val          A0_prf =    PA0_prf       ; *)
fun Weakening_prf A p = PWeakening_prf (A,p);
fun      Weak_prf l p =      PWeak_prf (l,p);
fun     InCtx_prf l p =     PInCtx_prf (l,p);
fun        A0_prf v   =        PA0_prf (v);

fun        Credo_prf p   =     PCredo_prf (p);
fun        Omnis_prf p   =     POmnis_prf (p);
(*
fun      A1_prf l a b = CA1_prf (l,a,b);
fun    A2_prf l a b c = CA2_prf (l,a,b,c);
*)
fun        MP_prf a b  =    PMP_prf (a,b);
fun     Ident_prf th f = PIdent_prf (th,f);
fun     Cut_prf p1 p2  =   PCut_prf (p1, p2);
fun   ImplL_prf p1 p2  = PImplL_prf (p1, p2);
fun   ImplR_prf     p  = PImplR_prf p;

fun     And1L_prf f p  = PAnd1L_prf (f,p);
fun     And2L_prf f p  = PAnd2L_prf (f,p);
fun    AndR_prf p1 p2  =  PAndR_prf (p1,p2);

fun    Or1R_prf f p    =  POr1R_prf (f,p);
fun    Or2R_prf f p    =  POr2R_prf (f,p);
fun     OrL_prf p1 p2  =   POrL_prf (p1,p2);

fun    NegR_prf p      =  PNegR_prf p; (*Delta = Bot*)
fun    NegL_prf f p    =  PNegL_prf (f,p); (*Delta = (Any Prop_Expression)*)

fun ForaL_prf A va x p   = PForaL_prf (A,va,x,p);
fun ExisR_prf A va x p   = PExisR_prf (A,va,x,p);
fun ForaR_prf A y x ty p = PForaR_prf (A,y,x,ty,p);
fun ExisL_prf A y x ty p = PExisL_prf (A,y,x,ty,p);

(*
fun WSelect_prf p f   = PWSelect_prf (p,f);
fun  Double_prf p     =  PDouble_prf p;
fun  Reduct_prf p     =  PReduct_prf p;
*)

(** Axioms **)
(*fun  ComprAx_prf W' phi =  PComprAx_prf (W',phi);*)
fun  ComprAx_prf bphi =  PComprAx_prf bphi;
fun EpsIndAx_prf K      = PEpsIndAx_prf (K)     ;
fun PowSetAx_prf K      = PPowSetAx_prf (K)     ;

(** Definitions **)
fun  EqDef_prf x y   =  PEqDef_prf (x,y);
fun IffDef_prf A B   = PIffDef_prf (A,B);
fun SubDef_prf A B x = PSubDef_prf (A,B,x);
fun SetDef_prf B x   = PSetDef_prf (B,x);
(* x.B should be a "constant function from Class_Expression to Class_Expression" *)
fun PowDef_prf x B   = PPowDef_prf (x,B);
(*
Write a proof
*)
(* NOT OBSOLETE DERIVATION *******************)





(**  Fresh variable finding **)
fun Prop_Expression_fresh (f:Prop_Expression) : Variable =
  raise(excErr "implement DeBruijn indeces instead");

fun take_fresh (freshv:Variable list ref) : Variable =
  case (!freshv) of
    [] =>  raise(excErr "Not enough fresh variables given!")
  | he::ta => ((freshv:=ta); he)
;
(*
  let
    val he = List.hd freshv;
    val ta = List.tl freshv;
*)

val TCongTypeTerms = OSmallType o SYCongTypeTerms o EQuote;
(* val SYFm = SYCongTypeTerms OProp; no need for it *)
val TFm = TCongTypeTerms OProp;

(**  Semantics of CongType **)
fun sem (cy:CongType) (freshv:Variable list ref) : Prop_Expression LBound =
let
(*
  val (v:Variable) = Prop_Expression_fresh ...
*)
  val v = take_fresh freshv
  val v2 = take_fresh freshv
  (*...*)
in
  case cy of
  (** user-defined conglomerates: **)
    CongDef (a:Prop_Expression LBound) => a
  (**  pre-defined conglomerates: **)
  | OProp => (Bind v (Sub (CEVar v) EmptySetSingletone))
  | OSet =>  (Bind v (Exis (v2,OClass) ((In (CEVar v) (CEVar v2)))))
   (* or: (Bind v (FSet (CEVar v)) *)
  | OClass => (Bind v Top)
  | OFamily =>  raise(excErr "not yet implemented (OFamily)")
  | OSmallType (sety:SetType)  => raise(excErr "not yet implemented (OSmallType)")
  | _  => raise(excErr "not yet implemented (unknown)")
end
;
(*
fun semTerm (cy:CongType Expression) (freshv:Variable list ref) : (Prop_Expression LBound) Expression =
  case cy of
    EVar   v => EVar ("Emb v")
  | EQuote q => EQuote (sem q freshv)
  | _  => raise(excErr "semTerm: not yet implemented")
;
*)
(*
fun app (P:Prop_Expression LBound) (t:Class_Expression) =
  case P of
    Bind v f =>  Prop_Expression_subst (v,t) f
*)






(**** PRETTY PRINTERS ****)
(*
https://stackoverflow.com/questions/5947742/how-to-change-the-output-color-of-echo-in-linux
https://askubuntu.com/questions/1190003/convert-string-to-utf-8-with-terminal-only
Example:
echo "\\\\033[31m RED \\\\033[0m NORMAL \\\\n" | xargs echo -e
print "\027[33;1m\u@\h: \027[31m\W\e[0m\$ ";
print "\n"
print "\027[38;5;004m";
print "\n"
print "\027[0;33;42mI am a Banana.\027[0m\n";
print '\\u2200';
*)

(** common functions **)

val fst = (fn (x,_)=>x);
val snd = (fn (_,y)=>y);

(* coloring constants *)
val         USUAL_COLOR = ref "";
val BOUND_OBJ_VAR_COLOR = ref "";
val  FREE_OBJ_VAR_COLOR = ref "";
val  BOUND_FM_VAR_COLOR = ref "";
val   FREE_FM_VAR_COLOR = ref "";

val        FM_VAR_COLOR = ref ""; (*?*)

val  SMALL_TYPE_COLOR = ref "";
val        TYPE_COLOR = ref "";

val                ENDL = ref "\n";

fun print_endl s = print (s^(!ENDL));
(*
fun paren s = "("^s^")";
*)
fun parenf s flag = if flag then string_paren s else s;

fun display_metalevel (s:string) (l:nat) : string =
  s ^ (String.concat (List.tabulate ((Nat.toInt l), fn _ => "'")))
;

(** comment: There are two levels: "metalevel" and "binding level".
Metalevel "vertically" chooses the "etage" of the variable.
Binding level "horizontally" specifies how many quantifiers "to the left" is the binding quantifier for
the variable.
(Metalevel is inaccessible for the "horizontal" De Bruijn index, because
 the same variable has different type on different levels.)

"(cur:Nat.t)" is the current "binding level", for displaying purposes.
**)

fun Variable_toString (cur:Nat.t) (v:Variable) : string =
  case v  of
    namelvl (s,l,ho) => (display_metalevel (s^(
  case ho of
    NONE   => ""
  | SOME h => (if true then "" else (Nat.toString h))
  )) l)
;
(*  | IVar v        => ("var("^(Variable_toString v)^")") *)
(*  | meta w => Variable_toString s *)
(*
fun class_name (s:string) : Variable = name(s, OClass);
fun fm_name (s:string) : (Typ,Mono.Prop_Expression) Variable = name(s, TProp);
*)




(** terminal codes **)
(* https://github.com/torch/sys/blob/master/colors.lua *)
(*
val NORMAL="\027[0m"
val RED="\027[31m"
val GREEN="\027[0;32m"
val LGREEN="\027[1;32m"
val BLUE="\027[0;34m"
val LBLUE="\027[1;34m" (*! something wrong with coloring! *)
val YELLOW="\027[0;33m"
(*val GRAY=? *)

val BACKwhite = "\027[47m"
*)

val s48="\027(0\106\027(B"
val s24="\027(0\107\027(B"
val s68="\027(0\108\027(B"
val s26="\027(0\109\027(B"
val s2468="\027(0\110\027(B"
val s46="\027(0\113\027(B"
val s268="\027(0\116\027(B"
val s248="\027(0\117\027(B"
val s468="\027(0\118\027(B"
val s246="\027(0\119\027(B"
val s28="\027(0\120\027(B"

(* (* https://en.wikipedia.org/wiki/Box-drawing_character#Unix,_CP/M,_BBS *)
    print_endl s48;
    print_endl s24;
    print_endl s68;
    print_endl s26;
    print_endl s2468;
    print_endl s46;
    print_endl s268;
    print_endl s248;
    print_endl s468;
    print_endl s246;
    print_endl s28;
*)
(*
todo:
*)

fun String_toColoredString (s:string) (COLOR:string ref) : string =
  (!COLOR) ^ (s) ^ (!USUAL_COLOR)

fun Variable_toColoredString (cur:Nat.t) (v:Variable) (COLOR:string ref) : string =
  String_toColoredString (Variable_toString cur v) COLOR;

(* Maybe later it will be better to make it independent from Variable_toString.
  case v of
    namelvl (s,l) => (!COLOR)^Variable_toString s^(!USUAL_COLOR)
(*  | meta v => ((Variable_toColoredString v COLOR) ^ "'")*)
*)
;
(**
fun Prop_ExpressionVariable_toString (v:Prop_Expression Variable) : string = Variable_toColoredString v FM_VAR_COLOR;
**)
(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(*the space bars below are intentional*)
(*
val sIn = "\226\136\136 "
val sBot = "\226\138\165 "
val sTop = "\226\138\164 "
val sNeg = "\194\172"
val sFora = "\226\136\128"
val sExis = "\226\136\131"
val sImpl = "\226\134\146 " (*→*)
val sIff = "\226\159\183  " (*⟷*)
val sAnd = " \226\136\167 "
val sOr = "\226\136\168 "
val sSub1 = "\226\130\129"
val sDefEqv = "\226\137\161 "
val sDefEq = "\226\137\148 "
val sEmptySet = "\226\136\133"
val sDerives = "\226\138\162 "
val sPi = "\226\136\143" (*∏*)
val sMaps = "\226\134\166 " (*↦*)

val sEps = "\201\155" (*small epsilon: https://symbl.cc/en/025B/ *)
val sSub = "\226\138\134 "
val sPow="\240\157\146\171 "; (*https://symbl.cc/en/1D4AB/*)

val sPhi = "\240\157\155\151";

*)


(* print_endl sPhi; *)

(* For non-standar syntax & semantics
val sExists = " exists"
val sUnique = " unique"
*)
val sDefined = "\226\134\147" (*downward arrow: https://symbl.cc/en/2193/ *)

(*
CEInject (CHVar v) 
|->
CEVar v
*)

fun Class_Expression_to_Variable (t:Class_Expression) : LVariable option =
  case t of
    CEVar v => SOME v
  | _       => NONE

(*
(* todo: get rid of option *)
fun Class_Expression_to_Variable (t:Class_Expression) : LVariable option =
  case t of
    CFS (v,li) => SOME v
    | _ => NONE (*todo:check*)
*)

fun Option_map2 (f:'a->'b->'c) (ao:'a option) (bo:'b option) : 'c option =
  case (ao,bo) of
    (SOME a, SOME b) => SOME (f a b)
  | _ => NONE
;

fun Option_map3 (f:'a->'b->'c->'d) (ao:'a option) (bo:'b option) (co:'c option) : 'd option =
  case (ao,bo,co) of
    (SOME a, SOME b, SOME c) => SOME (f a b c)
  | _ => NONE
;

fun sequenceOptions (l : 'a option list) : 'a list option =
  case l of
    []           => SOME []
  | (NONE :: _ ) => NONE
  | (SOME x :: xs) =>
      case sequenceOptions xs of
        NONE    => NONE
      | SOME ys => SOME (x :: ys)
;

fun opt_lift (f:'a->'b->bool) (a:'a option) (b:'b option) : bool =
  let
    val q = (Option_map2 f a b)
  in
    (isSome q) andalso (valOf q)
  end
;

fun curry f x y = f (x, y);

fun Variable_eq x y = (x=y);

fun List_in (x:TyVariable) (l : BOUND) : bool =
  case x of (v,ty) =>
  case l of
    [] => false
  | he::ta => if (he = x) then true else (List_in x ta)
;

(*
Do not confuse Mono.Value and Value !
*)

fun SetType_color_freevar (smty:SetType) =
  case smty of
    SYCtx        => FREE_OBJ_VAR_COLOR (*todo*)
  | SYTheory     => FREE_OBJ_VAR_COLOR
  | SYPrf        => FREE_OBJ_VAR_COLOR
  | SYRestr      => FREE_OBJ_VAR_COLOR
  | SYStmt_Expression       => FREE_OBJ_VAR_COLOR
(*
  | SYProp       => FREE_FM_VAR_COLOR
*)
  | _            => FREE_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
;

fun CongType_color_freevar (ty:CongType) =
  case ty of
    OSmallType smty => SetType_color_freevar smty
  | OClass          => FREE_OBJ_VAR_COLOR
  | OSet            => FREE_OBJ_VAR_COLOR
  | OFamily         => FREE_OBJ_VAR_COLOR
  | OProp           => FREE_FM_VAR_COLOR
  | _               => FREE_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
;

fun SetType_color_boundvar (smty:SetType) =
  case smty of
    SYCtx        => BOUND_OBJ_VAR_COLOR (*todo*)
  | SYTheory     => BOUND_OBJ_VAR_COLOR
  | SYPrf        => BOUND_OBJ_VAR_COLOR
  | SYRestr      => BOUND_OBJ_VAR_COLOR
  | SYStmt_Expression       => BOUND_OBJ_VAR_COLOR
(*
  | SYProp       => BOUND_FM_VAR_COLOR
*)
  | _            => BOUND_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
;

fun CongType_color_boundvar (ty:CongType) =
  case ty of
    OSmallType smty     => SetType_color_boundvar smty
  | OClass          => BOUND_OBJ_VAR_COLOR
  | OSet            => BOUND_OBJ_VAR_COLOR
  | OFamily         => BOUND_OBJ_VAR_COLOR
  | OProp           => BOUND_FM_VAR_COLOR
  | _               => BOUND_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
;

(*-----------------------------*)

type ('s, 'a) lens = {
  field_get : 's -> 'a,
  field_set : 'a -> 's -> 's
}

type pp_state =
{
  field_cur   : Nat.t,
  field_bound : BOUND,
  field_cnt   : int
(*  field_Value_upp_st : (Value -> string) ref*)
};

val pp_init : pp_state =
{
  field_cur   = Nat.zero,
  field_bound = [],
  field_cnt   = 0  (*quotecnt*)
}

val cntLens : (pp_state, int) lens = {
  field_get = fn p => #field_cnt p,
  field_set = fn new_cnt => fn p => {
    field_cur   = #field_cur   p,
    field_bound = #field_bound p,
    field_cnt   = new_cnt
  }
}

val boundLens : (pp_state, BOUND) lens = {
  field_get = fn p => #field_bound p,
  field_set = fn new_bound => fn p => {
    field_cur   = #field_cur p,
    field_bound = new_bound,
    field_cnt   = #field_cnt p}
}

fun cntinc st = (#field_set cntLens) ((#field_cnt st)+1) st;
fun cntdec st = (#field_set cntLens) ((#field_cnt st)-1) st;


fun addbind ar(*(v,ty)*) st = (#field_set boundLens) ((ar::(#field_bound st))) st;

(*-----------------------------*)

val Value_upp_ref : (pp_state -> Value -> string) ref =
  ref (fn _ => (fn _ => "(Value_upp is not yet declared)"))
;


val CongType_upp_ref  =
  ref (fn (st:pp_state) => fn (ty:CongType) => "[CongType_pp is defined later in the code]");


fun VariabOc_toString (st:pp_state) ((w,ty):TyVariable) : string =
  case w of (namelvl (na,lvl,h)) =>
  (
    Variable_toColoredString ((#field_cur st):Nat.t) w

    (if false (*GOOD: (Nat.toInt lvl) - (#field_cnt st) < 0 *) then
      (ref BWhite)
     else
      (
       if List_in (w,ty) (#field_bound st) then
         CongType_color_boundvar ty
       else
         CongType_color_freevar ty
      )
    )
    (*(case oc of CFree => FREE_OBJ_VAR_COLOR | CBound => BOUND_OBJ_VAR_COLOR) *)
    (*^(case oc of CFree => "" | CBound => "$")*)
  )
;

fun TyVariable_toString (st:pp_state) ((w,ty):TyVariable): string =
  case w of (namelvl (na,lvl,h)) =>
  string_paren (
  (
  VariabOc_toString (st:pp_state) ((w,ty):TyVariable)
  )
  ^ (*type printing section*)
  (
  ":" ^ (!CongType_upp_ref st ty)
  )
  )
;

(*
type Judgement = TyVariable;
val Judgement_toString = TyVariable_toString;
*)

val show_types : bool ref = ref false;

(*
fun VarOc_toString (ty:CongType) (suppress:bool) (st:pp_state) (w:Variable) : string =
  if suppress then
    ( VariabOc_toString (ty:CongType) (st:pp_state) (w:Variable))
  else
    (TyVariable_toString (st:pp_state) (w:Variable) (ty:CongType))
;
*)

fun TyVariableCond_toString (st:pp_state) ((v,ty):TyVariable) : string =
  if !show_types then
    (TyVariable_toString (st:pp_state) ((v,ty):TyVariable))
  else
    (  VariabOc_toString (st:pp_state) ((v,ty):TyVariable))
;

(*
val Class_ExpressionVarOc_toString = VarOc_toString TClass;
val  Prop_ExpressionVarOc_toString = VarOc_toString TProp;
*)

(*
(** SYNTAX: Embedding types as constants **)
| CProp_Expression (* the Prop_Expression set *)   (** CEncProp_Expression f \in CProp_Expression **)
| CTheoryTerm (* the _set_ of TheoryTerms *)
| CKappa (* the Class set itself *)
(* the general form is too abstract: | CEmb of Syntax*)
(** ANTIQUOTATION: Meta **)
| CMetaClass of Class_Expression
(** QUOTATION: Encoding the syntactic entities **)
| CEncClass of Class_Expression
(* returns the object inside theory, describing the class.
 For example, V is not a set, but (CEncClass V) is an element of Syntax set.
 (Syntax set is a disjoint union of Class_Expression,Prop_Expression,...)
*)
| CEncProp_Expression of Prop_Expression
| CEncCtx of (Prop_Expression list)
(** Encoded Theories (as syntactic objects) **)
| CEncTau
| CEncFau (* CEncFau in CTheoryTerm *)
*)


(*
fun Shift_upp (pp:pp_state->'a->string) (st:pp_state) (sh:'a Shift) : string =
  case sh of
    Quote     a =>  string_termquote     (pp (cntinc st)(*(cur:Nat.t) bound (cnt+1)*) a)
  | Antiquote a =>  string_termantiq (pp (cntdec st)(*(cur:Nat.t) bound (cnt-1)*) a)
;
*)

val Class_Expression_upp_ref =
  ref (fn (st:pp_state) => fn (t:Class_Expression) => "[CMetaType case is not yet defined]");


(* ORIGINALLY:
fun SetType_pp (st:pp_state) (smty:SetType) : string =
  case smty of
    SYProp_Expression   => "Prop_Expression"
  | SYCtf_Expression    => "Ctx Expression"
  | SYTheoryTerm => "Theory"
  | SYPrf_Expression    => "Prf"
  | SYRestr_Expression  => "Restr"
  | SYStmt_Expression_Expression   => "Stmt_Expression"
  | _       => "?"
(* ------- *)
(*
  | TValue => "Value"
  | OType => "CongType"
*)
(* del, use variable instead
  | CMetaType t => !Class_Expression_upp_ref bound t
*)
(* todo | CVal2Type => *)
;
*)

(*
val TCongTypeTerms = OSmallType o SYCongTypeTerms;
(* val SYFm = SYCongTypeTerms OProp; no need for it *)
val TFm = TCongTypeTerms OProp;
*)

(****)

(*
(* the difference is only in amount of "Term" *)
fun ExpressionTerm_pp (ty:CongType) (a_pp:pp_state -> 'a Expression -> string)
(st:pp_state) (at:'a ExpressionTerm) : string = (
let
  (*
  val tty = (OSmallType (SYCongTypeTerms (EQuote ty))) (*MAYBE need attention*)
  val att_upp = ExpressionTerm_upp tty a_upp
  *)
in
  case at of
    EEVar       v   => (VarOc_toString ty false) (st:pp_state) v
  | EEQuote     a   => string_termquote (a_pp (cntinc st) a )
(*
| EEAntiquote att => string_termantiq (TermTermTerm_upp tty att_upp (cntdec st) att )
*)
end
);


fun Expression_pp (ty:CongType) (a_pp:pp_state -> 'a -> string)
(st:pp_state) (at:'a Expression) : string = (
let
  val tty = (OSmallType (SYCongTypeTerms (EQuote ty)))
  val att_upp = Expression_upp tty a_upp
in
  case at of
    EVar       v   => (VarOc_toString ty false) (st:pp_state) v
  | EQuote     a   => string_termquote     (a_pp (cntinc st) a )
  | EAntiquote att => string_termantiq (TermTerm_upp tty att_pp (cntdec st) att )
end
);
*)
(****)

fun isSmall (ty:CongType) : bool =
  case ty of
    OSmallType smty    => true
  | (*TLarge _*) _     => false
;

fun type2color (ty:CongType) = if (isSmall ty) then SMALL_TYPE_COLOR else TYPE_COLOR;

(*
Printing the application of a syntactic functional symbol or of a semantical function-like entity:
*)
fun fofx (f:string) (x:string) : string =
  f ^ "(" ^ x ^ ")"
;

fun colfofx col (f:string) (x:string) : string =
  fofx (String_toColoredString (f) (col)) x
;

(** with term-to-type shift: **)
fun SetType_pp (st:pp_state) (smty:SetType) : string =
  case smty of
    SYCtx        => "Ctx"
  | SYTheory     => "Theory"
  | SYPrf        => "Prf"
  | SYRestr      => "Restr"
  | SYStmt_Expression       => "Stmt_Expression"
  (*
  | SYProp       => "Prop" (* It is displayed as "Prop", but it should be stored as 'Prop_Expression'.*)
  *)
  | SYCongTypeTerms tty => CongTypeTerm_pp st tty
  | _       => "(SetType?)"

(** with term-to-type shift: **)
(* TODO: check that everything is okay with encoding-decoding of large types *)
and
  CongType_pp (st:pp_state) (ty:CongType) : string =
  case ty of
    OSmallType smty => (SetType_pp (st:pp_state) smty) (* silent SML-subtyping *)
  | OProp   => "Prop"
  | OClass  => "Class"
  | OSet    => "Set" (*this type has b*)
  | OFamily => "Family"
  | _       => "(CongType?)"
and
  CongTypeTerm_pp st tty = (*overcomplication?*)
    case tty of
    EyVar       v   => (Variable_toColoredString ((#field_cur st):Nat.t) v (TYPE_COLOR))
  | EQuote     a   =>
    if true then
      (CongType_pp (cntinc st) a)^""^"Term"
    else
      colfofx TYPE_COLOR "Term" (!CongType_upp_ref (cntinc st) a)
  (*
  ( * string_termquote * ) (CongType_pp (cntinc st) a ) ^ "Term"
  *)
  | EAntiquote att => (ERROR "WIP: CongTypeTerm_pp: EAntiquote")
  | EVal       va  => (ERROR "WIP: CongTypeTerm_pp: EVal")
  (*string_termantiq (TermTerm_upp tty att_pp (cntdec st) att )*)
;
(*
and CongType =
    CongDef of Prop_Expression LBound
  (**  pre-defined conglomerates: **)
  | OProp  (* (lam C, (C subset of { {} } ) ) , but may be better to keep unspecified *)
  (* size of OProp is unspecified *)
  | OSet   (* (lam C, (C set)), aka  ((lam C, exists Q, C in Q) *)
  (* OSet has class size *)
  | OClass (* corresponds to predicate (lam C, Top) *)
  (* OClass has conglomerate size *)
  | OFamily
  (* OFamily has conglomerate size *)
  | OTypei
  (* OTypei has set size for each i *)
  | OType (* in Rocq sense of "TypeInfinity" *)
  (* OType has class size *)
  | OTypeclass (* in Rocq sense*)
  (* OTypeclass has conglomerate size *)
*)

(*(s:upp_state)*)


fun CongType_upp (st:pp_state) (ty:CongType) : string =
let
  val s = (CongType_pp (st:pp_state) ty)
in
  String_toColoredString s (type2color ty)
end

(*
fun CongType_upp (st:pp_state) (ty:CongType) : string =
let
  val s = (CongType_pp (st:pp_state) ty)
in
  case ty of
    OSmallType smty    => String_toColoredString s SMALL_TYPE_COLOR
  | (*TLarge _*) _     => String_toColoredString s       TYPE_COLOR
end
;
*)
(*
fun CongType_upp (st:pp_state) (ty:CongType) : string =
  case ty of
    OSmallType smty    => String_toColoredString (SetType_pp (st:pp_state) smty) SMALL_TYPE_COLOR
  | (*TLarge _*) _ => String_toColoredString ("(Class?)"                      )       TYPE_COLOR
;
*)
(*
fun smalltypeof (sva:Syntax) : SetType =
  case sva of
 (* SEVariable v i => SYVariable *)
    SEProp_Expression    f => SYProp_Expression
  | SECtf_Expression     c => SYCtf_Expression
  | SETheoryTerm th => SYTheoryTerm
  | SEPrf_Expression     p => SYPrf_Expression
  | SERestr_Expression   r => SYRestr_Expression
  | SEStmt_Expression_Expression    s => SYStmt_Expression_Expression
;
*)

fun smalltypeof (sva:Syntax) : SetType =
  case sva of
 (* SEVariable v i => SYVariable *)
    SECtx     c => SYCtx
  | SETheory th => SYTheory
  | SEPrf     p => SYPrf
  | SERestr   r => SYRestr
  | SEStmt_Expression    s => SYStmt_Expression
(*
  | SEProp    f => SYProp
*)
(*
  | VClass_Expression    t => OClass_Expression
the next is better
*)
(*
  | VQuote va' => TTermsOf (typeof va')
*)

  | _       => (ERROR "typeof: unknown SetType")
and
 typeof (va:Value) : CongType =
  case va of
  (* Large types: *)
    VClass    t => OClass
  (* Small types: *)
  | VSet      s => OSmallType (smalltypeof s)
  (*
  | VVariable v => TVariable (*obsolete*)
  *)
(*    OSmallType smty => (SetType_pp (st:pp_state) smty) (*silent including*)*)
  | VProp     _ => OProp
  | VFamily   _ => OFamily
  | VDec (t,ty) => ty (* is colored as an expected type *)
  | _       => (ERROR "typeof: unknown CongType")
;

val flag_print_code_decode : bool ref = ref false;

(*
flag_print_code_decode := true;
*)


(*fun value_to_string (v:Value) Later!*)
fun make_err (st:pp_state)(*(cur:Nat.t) bound*) sy v =
  ("The argument has type " ^ (CongType_upp (st:pp_state) (typeof v)) ^ ", while it is expected to be " ^ sy)
;

(* USE METAPROGRAMMING HERE! *)
(*("^prefix^ty2)^" f)*)
(*(prefix^ty2) is actually a constructor name*)
fun entry ty1 prefix ty2 = (
let
val functna = ty1^"2"^prefix^ty2
val functargs = "(st:pp_state)(*(cur:Nat.t) bound*) (sva:"^ty1^")"
in
"\
\fun "^functna^" "^functargs^" : "^ty2^"Term"^" =\n\
\  case sva of\n\
\    "^(prefix^ty2)^" f => f\n\
\  | "^prefix^"Dec ((CEInject (CHEnc ((*VSet*) sva))), T"^ty2^") => "^functna^" "^functargs^"\n\
\  | _ => raise(excErr (make_err (st:pp_state) \""^ty2^"\" (VSet sva)) )\n\
\(**)\n\
\;\n"
(*\fun Value2VClass TODO*)
(*
(*(cur:Nat.t) bound*)
\ \n\
\fun Value2V"^ty2^" bound (va:Value) : "^ty2^" =\n\
\  \n\
\;
*)
end);


val smalltypes = [(*"Prop",*)(*"Class",*)
"Ctx","Theory","Prf","Restr","Stmt_Expression"(*,"Value","CongType"*)];


val outstreamfilename = "tmp/generated_getters.ML";

	val out_stream = TextIO.openOut(outstreamfilename);
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");
	(*
	(** saving the stream via:  getOutstream: outstream -> StreamIO.outstream)**)
	val sast = TextIO.getOutstream(TextIO.stdOut);

	(*print_endl "To SCREEN";*)
	val _ = TextIO.setOutstream(TextIO.stdOut, TextIO.getOutstream(out_stream));
	(*print_endl "To FILE";*)
	*)
(*
        val _ = (List.map (fun s => TextIO.output(out_stream, (entry ty1 prefix s)) types);
*)
        val tmpl = (List.map (fn s => (entry "Syntax" "SE" s)) smalltypes);
        val tmps = (String.concatWith "\n" tmpl);

        val _ = TextIO.output(out_stream, tmps);

        (*
	val _ = TextIO.setOutstream(TextIO.stdOut, sast); (** recovering the stream **)
	*)
        val _ = TextIO.closeOut(out_stream);
(* global search: grep -rni "text" /path/to/folder/  *)

use "tmp/generated_getters.ML";
(*PolyML.use "tmp/generated_getters.ML";*)

(*
fun get_Prop_Expression bound (v:Value) : Prop_Expression =
  case v of
    VProp_Expression f => f
  | _ => raise(excErr (make_err bound "Prop_Expression" v) )
;
fun get_Class bound (v:Value) : Class_Expression =
  case v of
    VClass f => f
  | _ => raise(excErr (make_err bound "Class" v) )
;
fun get_Ctx bound (v:Value) : Ctf_Expression =
  case v of
    VCtx f => f
  | _ => raise(excErr (make_err bound "Ctx" v) )
;
fun get_TheoryTerm bound (v:Value) : TheoryTerm =
  case v of
    VTheoryTerm th => th
  | _ => raise(excErr (make_err bound "Theory" v) )
;
(* ------- *)
fun get_CongType bound (v:Value) : CongType =
  case v of
    VCongType f => f
  | _ => raise(excErr (make_err bound "Typ" v) )
;
*)
(* ======== *)

(**** DEPRECATED

fun Class2CEnc bound (t:Class_Expression) : Value =   (*Class2CEnc*)
  case t of
    CEInject (CHEnc va) => va
  | _ => raise(excErr ("Can't retrieve Value out of Class") )
;


fun FTruthToStmt_Expression (cur:Nat.t) bound (eTh, eG, eF) : Stmt_Expression =
    let
      val th' = Value2VTheoryTerm (cur:Nat.t) bound (Class2CEnc bound eTh)
      val  g' = Value2VCtx    (cur:Nat.t) bound (Class2CEnc bound eG )
      val  f' = Value2VProp_Expression(cur:Nat.t) bound (Class2CEnc bound eF )
    in
      AStmt_Expression (th', g', f')
    end
;

DEPRECATED ****)

(* fun Stmt_ExpressionToFTruth (s:Stmt_Expression) : Prop_Expression = CMetaProp_Expression (CEnc (VStmt_Expression s)); (* type mismatch! *) *)

(*
fun Stmt_ExpressionToFTruth (AStmt_Expression (th', g', f')) : Prop_Expression =
    let
      val eTh = (CEnc (VTheoryTerm th'))
      val eG  = (CEnc (VCtx g'))
      val eF  = (CEnc (VProp_Expression f'))
    in
      FTruth (eTh, eG, eF)
    end
;

*)
(**

(phi : Prop_Expression)
((Encode (VProp_Expression $\phi$)) $\in$ (Encode (VCongType $\phi$)) )
**)

(* For encoding functions *)
fun makestr (st:pp_state) (*(cur:Nat.t) (bound:BOUND)*) (v:Value) : string =
  let
    val ty = (typeof v) (*get_Theory*)
    val sty = CongType_upp (st:pp_state) (*(cur:Nat.t) bound 0*) ty
  in
    (sty ^ "To" ^ sty ^ "Code")
  end
;

fun optbegin (s:string) : string =
  (if !flag_print_code_decode then (s ^ "(") else "")
;

fun optend (s:string) : string =
  (if !flag_print_code_decode then (")" ^ s) else "")
;


(*
(if !flag_print_code_decode then ((makestr bound v) ^ "(") else "")
  (if !flag_print_code_decode then ")" else "")
*)
(*
val specify_class : (Typ, Mono.Unspecified) Variable -> (Typ, Mono.Class) Variable
 = Mono.specify_hlp OClass;
*)
(*
datatype 'a Expression =
  EyVar       of Variable
| EQuote     of 'a
| EAntiquote of 'a ExpressionTerm
;
*)

(* extension
fun ExpressionTermTerm_upp (ty:CongType) (a_upp:pp_state -> 'a ExpressionTerm -> string)
(st:pp_state) (at:'a ExpressionTermTerm) : string = (
let
  (*
  val tty = (OSmallType (SYCongTypeTerms ty))
  val att_upp = ExpressionTermTerm_upp tty a_upp
  *)
in
  case at of
    EEyVar       v   => (VarOc_toString ty false) (st:pp_state) v
  | EEQuote     a   => string_termquote (a_upp (cntinc st) a )
(*
| EEAntiquote att => string_termantiq (TermTermTermTerm_upp tty att_upp (cntdec st) att )
*)
end
);
*)

(* the difference is only in amount of "Term" *)
fun ExpressionTerm_upp (ty:CongType) (a_upp:pp_state -> 'a Expression -> string)
(st:pp_state) (at:'a ExpressionTerm) : string = (
let
  (*
  val tty = (OSmallType (SYCongTypeTerms (EQuote ty))) (*MAYBE need attention*)
  val att_upp = ExpressionTerm_upp tty a_upp
  *)
in
  case at of
    EEyVar       v   => TyVariableCond_toString st (v,ty)(*(VarOc_toString ty false) (st:pp_state) v*)
  | EEQuote     a   => string_termquote (a_upp (cntinc st) a )
(*
| EEAntiquote att => string_termantiq (TermTermTerm_upp tty att_upp (cntdec st) att )
*)
  | EEVal       va  => colfofx (ref Cyan) ("EEVal") (!Value_upp_ref st va)
(*
    (String_toColoredString ("EEVal") (ref Cyan))
    ^"("^(!Value_upp_ref st va)^")"
*)
end
);


fun Expression_upp (ty:CongType) (a_upp:pp_state -> 'a -> string)
(st:pp_state) (at:'a Expression) : string = (
let
  val tty = (OSmallType (SYCongTypeTerms (EQuote ty)))
  val att_upp = Expression_upp tty a_upp
in
  case at of
    EyVar       v   => TyVariableCond_toString st (v,ty) (*(VarOc_toString ty false) (st:pp_state) v*)
  | EQuote     a   => string_termquote     (a_upp (cntinc st) a )
  | EAntiquote att => string_termantiq (TermTerm_upp tty att_upp (cntdec st) att )
  | EVal       va  =>
    (String_toColoredString ("EVal") (ref Cyan))
     ^"("^(!Value_upp_ref st va)^")"
end
);

fun Syntax_upp (st:pp_state) (sva:Syntax) : string = (
  (optbegin (makestr (st:pp_state) (*(cur:Nat.t) bound*) (VSet sva))) ^
  (
  case sva of
  (*|  VVariable v => "(todo Value_upp)"*)
    SECtx      c => (   Ctf_Expression_upp (st:pp_state) c  )
  | SETheory  th => (TheoryTerm_upp (st:pp_state) th )
  | SEPrf      p => "(todo Prf_upp)"(* Prf_upp bound p *)
  | SERestr    r => ( Restr_Expression_upp (st:pp_state) r  )
  | SEStmt_Expression    s' => (  Stmt_Expression_Expression_upp (st:pp_state) s' )
  (*
  | SEProp     f => (   Prop_Expression_upp (st:pp_state) f  )
  *)
  | SEDec (t,ty) => ((String_toColoredString ("Dec"^(SetType_pp (st:pp_state) ty)) (ref ICyan))^"("^(Class_Expression_upp (st:pp_state) t)^")"
  ))
  ^ (optend "")
)
and Value_upp (st:pp_state) (va:Value) : string = (
  (optbegin (makestr (st:pp_state) va)) ^
  (
  case va of
    VSet    sva => (   Syntax_upp (st:pp_state) sva)
  | VClass    c => (  Class_Expression_upp (st:pp_state) c  )
  | VProp     f => (   Prop_Expression_upp (st:pp_state) f  )
  | VDec (t,ty) =>
  (
  (String_toColoredString ("Dec") (ref ICyan))
  ^"("^(CongType_upp (st:pp_state) ty)^")"
  ^"("^(Class_Expression_upp (st:pp_state) t)^")"
  )
  (*(
  (String_toColoredString ("Dec"^(CongType_pp (st:pp_state) ty)) (ref ICyan))^"("^(Class_Expression_upp (st:pp_state) t)^")"
  )*)

  )
  ^ (optend "")
)
and TheoryTerm_upp (st:pp_state) (th:TheoryTerm) : string = (
  case th of
    Fau => sFau
  | Tau => sTau
  | Qau => sQau
)
(*
datatype 'a Code =
  code of 'a
;

fun decode (c : 'a Code) : 'a =
  case c of
    code v => v
;
*)
(*
and display_bvar (st:pp_state) (v:Variable) (ty:CongType) : string = (  (*DUPLICATE!*)
(
"("^
  VarOc_toString ty true (addbind (v,ty) st)(*((#field_cur st):Nat.t) [(v,ty)] ((#field_cnt st):int)*) v  (*???*)
) ^ ":" ^ (
  (CongType_upp (st:pp_state)(*(cur:Nat.t) [] (cnt:int)*) ty)
)
^")"
)
*)
(*
CEInject (CHVar v) 
|->
CEyVar v
*)
(* Predicate = PropertyTerm *)
and Predicate_upp (st:pp_state) (p:Predicate) : string =
  case p of
    PDef (bvf : Prop_Expression LBound) =>
      (String_toColoredString ("Def") (ref Cyan))
      ^ "("
      ^ (Prop_ExpressionLBound_upp st bvf)(* improvents are possible here*)
      ^ ")"
  | PEmb (ty  : CongType       ) =>
     (String_toColoredString ("Emb") (ref Cyan))
     ^ "("
     ^ (CongType_upp (st:pp_state) ty)
     ^")"
  (* worse alternative: ( "is"^(CongType_pp st ty)) *)
and     Class_Expression_upp (st:pp_state) (x:Class_Expression) : string =
  case x of
    CEVar v     => TyVariableCond_toString st (v,OClass) (*Class_ExpressionVarOc_toString false (st:pp_state) v*)
  | CEAntiquote ctt =>
(* oudated:
  sLAntiquote (*"CEAntiquote("*)^

  (Class_Expression_Expression_upp st ctt(*Term_upp OClass (Class_Expression_upp) st ctt*))

  ^sRAntiquote(*")"*)
*)
   string_termantiq (Class_Expression_Expression_upp st ctt)
  | CEInject xh =>
  case xh of
    CHc     => ("c") (* letter of default color(white) means constant *)
(*
  | CEps (v,f) => string_paren(sEps^(Class_Expression_upp (CVO (v,CBound)))^":"^(Prop_Expression_upp f))
  | CNone => "None"
  | CAny  => "Any"
*)
  (* Control of the levels ? *)
  (*| CKappa (LBind (v,f)) => "{"^(Class_Expression_upp [(v,OClass)] (CEVar v))^"|"^(Prop_Expression_upp ((v,OClass)::bound) f)^"}"*)
  | CHKappa (LBind (v,f)) =>
  "{"^(TyVariable_toString (st:pp_state) (v,OClass))^"|"
     ^(Prop_Expression_upp (addbind (v,OClass) st)(*(cur:Nat.t) ((v,OClass)::bound) (cnt:int)*) f)^"}"
  | CHEmptySet    => sEmptySet
  | CHSets        => "Sets"
  | CHPower t     => sPow^"("^(Class_Expression_upp (st:pp_state) t)^")"
  | CHImage (t1,t2) => (Class_Expression_upp (st:pp_state) t1)^"["^(Class_Expression_upp (st:pp_state) t2)^"]"
(*
  | CProp_Expression => "Prop_ExpressionCode"
  | CTheoryTerm => "TheoryCode"
  | CKappa => "ClassCode"
*)
(*
  | CEncClass t => "ClassToClassCode("^(Class_Expression_upp bound t)^")"
  | CEncProp_Expression f => "Prop_ExpressionToProp_ExpressionCode("^(Prop_Expression_upp bound f)^")"
  | CEncCtx G => "CtxToCtxCode("^(Ctx_upp bound G)^")"
  | CEncFau => "FauCode"
  | CEncTau => "TauCode"
*)
  | CHEnc sva => (String_toColoredString ("Enc"^(SetType_pp (st:pp_state) (smalltypeof sva))) (ref ICyan))
(* DEPRECATED
  | CEmb ty => (String_toColoredString ("ERRORHERE!Emb") (ref Cyan)) ^ "(" ^

  (*String_toColoredString (
    (CongType_pp  (cur:Nat.t) bound ty)
    (ref Green)
  )*)
  (CongType_upp (st:pp_state) ty)
  ^")"
*)
  (*^(CongType_upp bound (typeof va))*)
  (*^"("^(Value_upp bound (TValue ty))^")"*)
  | CHVal va  => "CVal("^(Value_upp (st:pp_state) va)^")"
(*
  | CShift ts => Shift_upp (Class_Expression_upp) (st:pp_state) ts
*)
and (*  | CTRef (n,r) => (AU_GetVariable() n)*)
 Restr_upp (st:pp_state) (x:Restr) : string =
  case x of
    (*CNotIn v => "#field_"^(SetVar_toString v)
  |*) CSubst (v',(*t*)va) =>
  let val v = v' in
  let val ts = (Value_upp (st:pp_state) va) in
  let val vs = (Class_Expression_upp (st:pp_state) (CEVar v)) in
  (* (* UNDER CONSTRUCTION *)
  if opt_lift Variable_eq (Class_Expression_to_Variable (Value_to_Class va)) (SOME v) then ts else
  *) ts^"/"^vs(*^(lvl times of "'")*)
  end
  end
  end
and
 Prop_ExpressionTyBound_upp (ty:CongType) (st:pp_state) (bvf:Prop_Expression LBound) : string =
 case bvf of
   (LBind (v, f)) =>
 (TyVariable_toString (st:pp_state) (v,ty))^","^(Prop_Expression_upp_hlp (addbind (v,ty) st)
 (*(cur:Nat.t) ((v,ty)::bound) (cnt:int)*)
   f true)
and
 Prop_ExpressionLBound_upp st bvf = Prop_ExpressionTyBound_upp OClass st bvf
and
 Prop_Expression_upp_hlp (st:pp_state) (x:Prop_Expression) (flag:bool) : string =
  let
    val Class_Expression_uppb     = Class_Expression_upp     (st:pp_state);
    val Restr_uppb     = Restr_upp     (st:pp_state);
    val   Prop_Expression_uppb_hlp =   Prop_Expression_upp_hlp (st:pp_state);
  in
  case x of
    FBot => sBot
  | FTop => sTop
  | FVar v => TyVariableCond_toString st (v,OProp) (*Prop_ExpressionVarOc_toString false (st:pp_state) v*)
  | FTruth s => (*(eTh, eG, eF)*)
      (parenf (
        Stmt_Expression_upp (st:pp_state) s (*(FTruthToStmt_Expression bound (eTh, eG, eF))*)
      ) flag)

  (*
    let
      val th' = Val2VTheoryTerm (cur:Nat.t) bound (Class2CEnc bound eTh)
      val  g' = Val2VCtx    (cur:Nat.t) bound (Class2CEnc bound eG )
      val  f' = Val2VProp_Expression(cur:Nat.t) bound (Class2CEnc bound eF )
    in
    (parenf (
      Stmt_Expression_upp bound (AStmt_Expression (th', g', f'))
    ) flag)
    end
    *)
(*  ("Prop_ExpressionCodeToProp_Expression("^(Class_Expression_upp bound t)^")") (*Prop_Expression_decode, Prop_ExpressionCodeToProp_Expression *) *)
  | FNeg f => ""^sNeg^""^(Prop_Expression_uppb_hlp f true)^""
  | FImpl (f1, f2) => parenf ((Prop_Expression_uppb_hlp f1 true)^sImpl^(Prop_Expression_uppb_hlp f2 true)) flag
  | FIff  (f1, f2) => parenf ((Prop_Expression_uppb_hlp f1 true)^sIff ^(Prop_Expression_uppb_hlp f2 true)) flag
  | FAnd  (f1, f2) => parenf ((Prop_Expression_uppb_hlp f1 true)^sAnd ^(Prop_Expression_uppb_hlp f2 true)) flag
  | FOr   (f1, f2) => parenf ((Prop_Expression_uppb_hlp f1 true)^sOr  ^(Prop_Expression_uppb_hlp f2 true)) flag
 (*Double check: control the levels! Otherwise it will be possible to bound a high level variable... Is it a bug or a feature? *)
 (* (Class_Expression_upp [(v,ty)] (CEVar v)) *)
 | FFora (ty, bvf) => parenf (sFora^""^(Prop_ExpressionTyBound_upp ty st bvf) ) flag
 | FExis (ty, (LBind (v, f))) => parenf (sExis^""^(TyVariable_toString (st:pp_state) (v,ty))
 ^","^(Prop_Expression_upp_hlp (addbind (v,ty) st)(*(cur:Nat.t) ((v,ty)::bound) (cnt:int)*) f true)) flag
  | FEq (t1,t2) => (Class_Expression_uppb t1)^"="^(Class_Expression_uppb t2)
(*
  | FExists t => paren(Class_Expression_uppb t)^sExists
  | CUnique t => paren(Class_Expression_uppb t)^sUnique
*)
  | FIn  (t1,t2) => parenf ((Class_Expression_uppb t1)^sIn^(Class_Expression_uppb t2 )) true
  | FIs  (t ,p ) => parenf (
  if false then
    (Class_Expression_uppb t )^" "^(Predicate_upp st p)
  else
    fofx (Predicate_upp st p) (Class_Expression_uppb t)
  ) true
  | FSet  t      => parenf ((Class_Expression_uppb t )^" set"                  ) true
  | FFunc t      => parenf ((Class_Expression_uppb t )^" function"             ) true
  | FSub (t1,t2) => parenf ((Class_Expression_uppb t1)^sSub^(Class_Expression_uppb t2)) true

  | FCF n => n

  | FClosure f => "Closure("^(Prop_Expression_uppb_hlp f true)^")"
  | FVal va  => (*"Val2Prop_Expression("^*)(Value_upp (st:pp_state) va)(*^")"*) (* no need to print a technical thing *)
(*DEPRECATED
  | FShift fs => Shift_upp (Prop_Expression_upp) (st:pp_state) fs
*)
  | FAntiquote ptt => (*sLAntiquote(*"FAntiquote("*)^(Term_upp OProp (Prop_Expression_upp) st ptt)^sRAntiquote(*")"*)*)
  string_termantiq (Term_upp OProp (Prop_Expression_upp) st ptt)
  end
and
 Prop_Expression_upp (st:pp_state) (x:Prop_Expression) = Prop_Expression_upp_hlp (st:pp_state) (x:Prop_Expression) true(*false*)
and
  Ctx_upp (st:pp_state) (tGamma : Ctx) =
    case tGamma of
      (XCtx gamma) =>
        ("["^ (String.concatWith ";" (List.map (Prop_Expression_Expression_upp (st:pp_state)) gamma) )^"]")
(*    | XVar v =>  ... (rn to Ctf_Expression, but mabe it is possible to make better 'a Expression type?) *)
and
  Stmt_Expression_upp (st:pp_state) (A:Stmt_Expression) : string = (
    case A of
      (AStmt_Expression (th, tc, tf)) => (*=> Prop_ExpressionVarOc_toString false (st:pp_state) v*)
(TheoryTerm_upp (st:pp_state) th) ^ (
   (if (Ctf_Expression_isEmpty tc) then sEnQuad else  (*""*)
     let
      val s = (Ctf_Expression_upp (st:pp_state) tc)
     in
       ("," ^ s)
     end
   )
    ) ^ sDerives ^ (Prop_Expression_Expression_upp (st:pp_state) tf)
 )
and   Ctf_Expression_upp st t = Expression_upp TCtx     Ctx_upp st t
and  Stmt_Expression_Expression_upp st t = Expression_upp TStmt_Expression   Stmt_Expression_upp st t
and Restr_Expression_upp st t = Expression_upp TRestr Restr_upp st t
(* second order: *)
and Class_Expression_Expression_upp st ctt = Expression_upp OClass (Class_Expression_upp) st ctt
and  Prop_Expression_Expression_upp st ptt = Expression_upp OProp  ( Prop_Expression_upp) st ptt
;


(** old
(*(String.concatWith ";" (ctx_map (Prop_Expression_upp []) C) )*)
fun Stmt_Expression_upp (A:Stmt_Expression) : string =
  case A of
    (C,F) => "F" ^ (Ctx_upp [] C) ^ sDerives ^ (Prop_Expression_upp [] F)
;
*)

val _ = (    Value_upp_ref :=     Value_upp);

val _ = (Class_Expression_upp_ref := Class_Expression_upp);

val _ = ( CongType_upp_ref :=  CongType_upp);

(** standard pretty printer **)
(*(addbind (v,ty) st); pp_init = Nat.zero [] 0*)

val Class_Expression_pp = ref (Class_Expression_upp pp_init);
val  Prop_Expression_pp = ref (  Prop_Expression_upp pp_init);
val  Prop_Expression_Expression_pp = ref (  Prop_Expression_Expression_upp pp_init);

val Stmt_Expression_pp = ref Stmt_Expression_upp;

fun use_color () =
  USUAL_COLOR:=Color_Off(*NORMAL*);

  BOUND_OBJ_VAR_COLOR:=IYellow(*YELLOW*);
  FREE_OBJ_VAR_COLOR:=IRed(*RED*);

  BOUND_FM_VAR_COLOR:=IBlue(*BLUE*);
  FREE_FM_VAR_COLOR:=IPurple(*LBLUE*);

  SMALL_TYPE_COLOR := IGreen ;
        TYPE_COLOR := BGreen  ;

  FM_VAR_COLOR:=Cyan(*LBLUE*);
  ();

use_color ();

(*fun CPROVED x = x;*)
fun Stmt_Expression   wau tc f   =  (AStmt_Expression (wau, tc, f));
fun PROVED wau tc f p = ((AStmt_Expression (wau, tc, f)),p);

(* show class *)
fun Class_Expression_show (f:Class_Expression) = print_endl (!Class_Expression_pp f);
(* show formula *)

fun Prop_Expression_show (f:Prop_Expression) = print_endl (!Prop_Expression_pp f);
fun Prop_Expression_Expression_show (f:Prop_Expression_Expression) = print_endl (!Prop_Expression_Expression_pp f);

(* show statement *)
fun Stmt_Expression_show (st:Stmt_Expression) = print_endl (!Stmt_Expression_pp pp_init st);
val Goal_show = Stmt_Expression_show;

(** Definitions with tags for common functions **)
val tag_Variable : Variable Universal.tag = Universal.tag ();
val tag_Class : Class_Expression Universal.tag = Universal.tag ();
val tag_Prop_Expression : Prop_Expression Universal.tag = Universal.tag ();

val tvar = Universal.tagInject tag_Variable;
val class = Universal.tagInject tag_Class    ; (*DEL!*)
val fm   = Universal.tagInject tag_Prop_Expression;

fun locf (ta:'a Universal.tag) (Ta_f:'a->'b) (u:Universal.universal) (els: 'b option): 'b option =
  if (Universal.tagIs ta u) then (SOME (Ta_f (Universal.tagProject ta u))) else els
;

fun proce
  (
    (Variable_f:Variable->'b),
    (Class_Expression_f:Class_Expression->'b),
    (Prop_Expression_f:Prop_Expression->'b)
  )
(f:'a->Universal.universal) (t:'a) : 'b option =
  let
    val u:Universal.universal = f t
  in
    (
      (locf tag_Variable Variable_f u) o
      (locf tag_Class       Class_Expression_f u) o
      (locf tag_Prop_Expression      Prop_Expression_f u) o
      (* (locf tag_Stmt_Expression     Stmt_Expression_f u) o *)
      (* (locf tag_Thm       Thm_f u) o *)
      (* (locf tag_Prf       Prf_f u) o *)
      (* (locf tag_TheoryTerm TheoryTerm_f u) o *)
      (fn x => x)
    )
    NONE
  end
;

fun show (f:'a->Universal.universal) (t:'a) : unit option =
  proce (Class_Expression_show o CEVar,Class_Expression_show,Prop_Expression_show) f t
;


(**** Parafernalia ****)
val conj_list : bool list -> bool =
 foldr (fn (x,y) => x andalso y) true
;

val disj_list : bool list -> bool =
 foldr (fn (x,y) => x orelse y) false
;

(*********************************)
(******** compaq function ********)
(*********************************)

(** DELAY

fun LBound_compaq
  (A_compaq : ''a -> ''a)
  (B:(''a LBound))
  : (''a LBound)
= (
  case B of
    LBind (v,f) => (
        LBind (v,(A_compaq f))
    )
  )
;

fun Variable_compaq (x : Variable) : Variable =
  case x of
    (namelvl (na,lvl)) => namelvl (na,Nat.succ lvl);
(*  | IVar v => (?)  *)
(*fun meta ((q1,q2,q3) : TyVariable * nat) = (q1,q2,Nat.succ q3);*)

fun TyVariable_compaq ((q1,q2) : TyVariable) : TyVariable =
  (Variable_compaq q1, CongType_compaq q2)
(** Sic! CongTypes don't have variables yet. It is necessary to increase metalevel of a type too, and it makes sense. **)
and
 Stmt_Expression_compaq (s:Stmt_Expression) : Stmt_Expression =
  case s of
    AStmt_Expression (th, c, f) => AStmt_Expression
    (
      (TheoryTerm_compaq th),
      (Ctx_compaq c),
      (Prop_Expression_compaq f)
    )
and
    Value_compaq (va:Value) : Value =
  case va of
    VVariable v => ?
  | VProp f   => VProp (Prop_Expression_compaq f)
  | VClass t => VClass (Class_Expression_compaq t)
  | VCtx c  => VCtx (Ctx_compaq c)
  | VTheoryTerm th => VTheoryTerm (TheoryTerm_compaq th)
  | VPrf   p => (ERROR "(todo Prf_compaq)")
  | VRestr r => VRestr (Restr_compaq r)
  | VStmt_Expression  s => VStmt_Expression (Stmt_Expression_compaq s)
(* ------- *)
(* it is commented to avoid paradoxes in the future:
  | VValue v  => VValue (Value_compaq v)
  | VCongType ty => VCongType (CongType_compaq ty)
*)
(* ======= *)
  (** ANTIQUOTATION: Meta **)
  | VDec (t,ty) => VDec ((Class_Expression_compaq t),ty) (*sic! double-check the type *)
and CongType_compaq (ty:CongType) : CongType =
  case ty of
    TProp   => TProp
  | OClass  => OClass
  | TCtx    => TCtx
  | TTheory => TTheory
  | TPrf    => TPrf
  | TRestr  => TRestr
  | TStmt_Expression   => TStmt_Expression
(* ------- *)
  | TValue  => TValue
  | OType   => TTyp
and TheoryTerm_compaq (th:TheoryTerm) : TheoryTerm =
  case th of
    Tau => Tau
  | Fau => Fau
  | Qau => Qau
and Class_Expression_compaq (t:Class_Expression) : Class_Expression =
  case t of
    CEVar v =>
    ( (*тип известен, неизменен, а левел - нет инфы*)
  case v of
    namelvl (vna, vlvl) => CEVar (namelvl (vna, Nat.succ vlvl))
  | Cc => Cc
(*  | CEps (v, f) => if Variable_eq x v then false else (Prop_Expression_isFree bovar x f) *)
  | CKappa B => CKappa (LBound_compaq Prop_Expression_compaq B)
  | CLam t   => CLam (LBound_compaq Class_Expression_compaq t)  (* avoid *)

  | CEmptySet => CEmptySet
  | CPower t  => CPower (Class_Expression_compaq t)i
  | CImage (t1,t2) => (CImage ((Class_Expression_compaq t1),(Class_Expression_compaq t1)))
  | CSets     => CSets
  | CEnc va   => CEnc (Value_compaq va)
  | CEmb ty   => CEmb (CongType_compaq ty)
  | CVal va   => CVal (Value_compaq va)
  | CShift ts => Shift_compaq ts Class_Expression_compaq
and Prop_Expression_compaq (A:Prop_Expression): Prop_Expression =
  case A of
    FBot => FBot
  | FTop => FTop
  | FNeg f => FNeg (Prop_Expression_compaq f)
  | FImpl (f1, f2) => FImpl((Prop_Expression_compaq f1),(Prop_Expression_compaq f2))
  | FIff  (f1, f2) => FIff ((Prop_Expression_compaq f1),(Prop_Expression_compaq f2))
  | FAnd  (f1, f2) => FAnd ((Prop_Expression_compaq f1),(Prop_Expression_compaq f2))
  | FOr   (f1, f2) => FOr ((Prop_Expression_compaq f1),(Prop_Expression_compaq f2))
  | FFora (ty,B) => FFora (ty,LBound_compaq Prop_Expression_compaq B)
  | FExis (ty,B) => FExis (ty,LBound_compaq Prop_Expression_compaq B)
  | FEq (t1,t2) => FEq ((Class_Expression_compaq t1),(Class_Expression_compaq t2))
  | FTruth s => FTruth (Stmt_Expression_compaq s)
  | FIn (t1,t2) => FIn ((Class_Expression_compaq t1),(Class_Expression_compaq t2))
  | FIs (t1,) => FIs ((Class_Expression_compaq t1),())
  | FSet t => FSet (Class_Expression_compaq t)
  | FFunc t => FFunc (Class_Expression_compaq t)
  | FSub (t1,t2) => FSub ((Class_Expression_compaq t1),(Class_Expression_compaq t2))

  | FCF n => FCF n (*DEL*)
  | FClosure f => FClosure f
  | FVal va  => FVal (Value_compaq va) (** DOUBLE CHECK THAT **)

  | FShift ts => Shift_compaq ts Prop_Expression_compaq
and
 Ctf_Expression_compaq (Gamma:Ctx) : Ctf_Expression =
   case Gamma of
     XCtx l =>
       (XCtx (List.map (Prop_Expression_compaq) l) )
and
  Restr_compaq (r : Restr) : Restr =
  case r of
    CSubst (v,uval) => CSubst (Variable_compaq v, Value_compaq uval)
;
fun compaq (q) = Prop_Expression_compaq q;
*)
fun compaq (q) = q;

(*********************************)
(******** meta function ********)
(*********************************)

fun LBound_meta
  (A_meta : ''a -> ''a)
  (B:(''a LBound))
  : (''a LBound)
= (
  case B of
    LBind (v,f) => (
        LBind (v,(A_meta f))
    )
  )
;

(*DEPRECATED

fun Shift_meta
  (A_meta : ''a -> ''a)
  (S:(''a Shift))
  : (''a Shift)
= (
  case S of
    Quote     a =>     Quote (A_meta a) (** no optimisation here! it must be predictable **)
  | Antiquote a => Antiquote (A_meta a)
  )
;

*)

(*===========
fun Variable_meta ((namelvl (na,lvl)) : Variable) : Variable =
  namelvl (na,Nat.succ lvl,h);
*)

fun Variable_meta (x : Variable) : Variable =
  case x of
    (namelvl (na,lvl,h)) => namelvl (na,Nat.succ lvl, h)
(*  | IVar v => IVar (Variable_meta v)(* no good...*)*)
;
(*fun meta ((q1,q2,q3) : TyVariable * nat) = (q1,q2,Nat.succ q3); =======*)

fun ExpressionTerm_meta
  (AT_meta : ''a Expression -> ''a Expression)
  (S:(''a ExpressionTerm))
  : (''a ExpressionTerm)
= (
let
  (*val ATT_meta = ExpressionTerm_meta (Term_meta A_meta)*)
in
  case S of
    EEyVar v       => EEyVar (Variable_meta v)
  | EEQuote     a => EEQuote (AT_meta a) (** no optimisation here! it must be predictable **)
  (*| EEAntiquote att => EAntiquote (ATT_meta a) *)
end
  )
;

fun Expression_meta
  (A_meta : ''a -> ''a)
  (S:(''a Expression))
  : (''a Expression)
= (
let
  val ATT_meta = ExpressionTerm_meta (Term_meta A_meta)
in
  case S of
    EyVar v         => EyVar       (Variable_meta v)
  | EQuote     a   => EQuote     (A_meta a) (** no optimisation here! it must be predictable **)
  | EAntiquote att => EAntiquote (ATT_meta att)
end
  )
;


fun TyVariable_meta ((q1,q2) : TyVariable) : TyVariable =
  (Variable_meta q1, CongType_meta q2)
(** Sic! CongTypes don't have variables yet. It is necessary to increase metalevel of a type too, and it makes sense. **)
and
 Stmt_Expression_meta (s:Stmt_Expression) : Stmt_Expression =
  case s of
    AStmt_Expression (th, c, f) => AStmt_Expression
    (
      (  TheoryTerm_meta th),
      (     Ctf_Expression_meta c ),
      (Prop_Expression_Expression_meta f )
    )
and
    Syntax_meta (sva:Syntax) : Syntax =
  case sva of
    SECtx          c => SECtx        (     Ctf_Expression_meta c )
  | SETheory      th => SETheory     (  TheoryTerm_meta th)
  | SEPrf          p => (ERROR "(todo Prf_meta)")
  | SERestr        r => SERestr      (   Restr_Expression_meta r )
  | SEStmt_Expression         s => SEStmt_Expression       (    Stmt_Expression_Expression_meta s )
  (*
  | SEProp         f => SEProp       (   Prop_Expression_meta f )
  *)
  | SEDec     (t,ty) => SEDec ((Class_Expression_meta t),(SetType_meta ty)) (*sic! double-check the type *)
and
    Value_meta (va:Value) : Value =
  case va of
  (*| VVariable v => VVariable (Variable_meta v ) *)
    VClass    t => VClass    (   Class_Expression_meta t )
  | VDec (t,ty) => VDec ((Class_Expression_meta t),(CongType_meta ty)) (*sic! double-check the type *)
and SetType_meta (ty:SetType) : SetType =
  case ty of
    SYCtx        => SYCtx
  | SYTheory     => SYTheory
  | SYPrf        => SYPrf
  | SYRestr      => SYRestr
  | SYStmt_Expression       => SYStmt_Expression
  (*
  | SYProp       => SYProp
  *)
and CongType_meta (ty:CongType) : CongType =
  case ty of
    OClass        => OClass
  | OSmallType st => (OSmallType (SetType_meta st))
  | OProp         => OProp
and TheoryTerm_meta (th:TheoryTerm) : TheoryTerm =
  case th of
    Tau => Tau
  | Fau => Fau
  | Qau => Qau
and Class_Expression_meta (t:Class_Expression) : Class_Expression =
  case t of
    CEVar v =>
    ( (*тип известен, неизменен, а левел - нет инфы*)
  case v of
    namelvl (vna, vlvl,h) => CEVar (namelvl (vna, Nat.succ vlvl,h))
    (*
     let
       val iaqtcnt = (Nat.toInt aqtcnt)
       val iq3     = (Nat.toInt q3)
     in
       if (iaqtcnt > iq3) then
         raise (excErr "Unquoted meta in the class!")
       else if (iaqtcnt < iq3) then
         false
       else (* i.e. if iaqtcnt = iq3 then finally: *)
      (
      case q2 of
        OClass (*OClass*) => (if (q3 = Nat.zero) then (Variable_eq q1 v) else false)
      | _ => false
      )
     end
    *)
    )
  |  (CEInject ht) => (
    case ht of
      CHc => Cc
(*??  
    | CEps (v, f) => if Variable_eq x v then false else (Prop_Expression_meta bovar x f) *)
(* TODO: iota *)
    | CHKappa B  => CKappa (LBound_meta Prop_Expression_meta B)
(*CLam
    | CLam t    => CLam (LBound_meta Class_Expression_meta t)  (* avoid *)
*)
    | CHEmptySet => CEmptySet
    | CHPower t  => CPower (Class_Expression_meta t)
    | CHImage (t1,t2) => (CImage ((Class_Expression_meta t1),(Class_Expression_meta t1)))
    | CHSets     => CSets
    | CHEnc sva  => CEnc (Syntax_meta sva)
(*  | CEmb ty   => CEmb (CongType_meta ty)*)
    | CHVal va   => CVal (Value_meta va)
(*DEPRECATED
    | CShift ts => CShift (Shift_meta Class_Expression_meta ts)
*)
    )
and Prop_Expression_meta (A:Prop_Expression): Prop_Expression =
  case A of
    FBot => FBot
  | FTop => FTop
  | FNeg f => FNeg (Prop_Expression_meta f)
  | FImpl (f1, f2) => FImpl((Prop_Expression_meta f1),(Prop_Expression_meta f2))
  | FIff  (f1, f2) => FIff ((Prop_Expression_meta f1),(Prop_Expression_meta f2))
  | FAnd  (f1, f2) => FAnd ((Prop_Expression_meta f1),(Prop_Expression_meta f2))
  | FOr   (f1, f2) => FOr ((Prop_Expression_meta f1),(Prop_Expression_meta f2))
  | FFora (ty,B) => FFora (ty,LBound_meta Prop_Expression_meta B)
  | FExis (ty,B) => FExis (ty,LBound_meta Prop_Expression_meta B)
  | FEq (t1,t2) => FEq ((Class_Expression_meta t1),(Class_Expression_meta t2))
  | FTruth s => FTruth (Stmt_Expression_meta s)
  | FIn (t1,t2) => FIn ((Class_Expression_meta t1),(Class_Expression_meta t2))
  | FIs (t ,p ) => FIs ((Class_Expression_meta t ),(Predicate_meta p ))
  | FSet t => FSet (Class_Expression_meta t)
  | FFunc t => FFunc (Class_Expression_meta t)
  | FSub (t1,t2) => FSub ((Class_Expression_meta t1),(Class_Expression_meta t2))

  | FCF n => FCF n (*DEL*)
  | FClosure f => FClosure f
  | FVal va  => FVal (Value_meta va) (** DOUBLE CHECK THAT **)
(*DEPRECATED
  | FShift ts => FShift (Shift_meta Prop_Expression_meta ts)
*)
  | FAntiquote ptt => FAntiquote (Term_meta (*OClass*) (Prop_Expression_meta) (*st*) ptt)
(*  | CEAntiquote ctt => "CEAntiquote("^(Term_upp OClass (Class_Expression_upp) st ctt)^")"*)
and Prop_ExpressionLBound_meta bvf = LBound_meta Prop_Expression_meta bvf
and Predicate_meta (p:Predicate) : Predicate =
  case p of
    PDef (bvf : Prop_Expression LBound) => PDef (Prop_ExpressionLBound_meta bvf)
  | PEmb (ty  : CongType       ) => PEmb (      CongType_meta ty )
and
 Ctx_meta (gamma:Ctx) : Ctx =
   case gamma of
     XCtx lf =>
       (XCtx (List.map (Prop_Expression_Expression_meta) lf) )
and
  Restr_meta (r : Restr) : Restr =
    case r of
      CSubst (v,uval) => CSubst (Variable_meta v, Value_meta uval)
and       Ctf_Expression_meta t = Expression_meta       Ctx_meta t
and      Stmt_Expression_Expression_meta t = Expression_meta      Stmt_Expression_meta t
and     Restr_Expression_meta t = Expression_meta     Restr_meta t
and  Prop_Expression_Expression_meta t = Expression_meta  Prop_Expression_meta t
;


(*********************************)
(******** isFree function ********)
(*********************************)
type isFree_state =
{
  field_bovar : BOUND,
  field_x:TyVariable,
  field_aqtcnt:nat
};

fun isFree_cons x1 x2 x3 : isFree_state =
{
  field_bovar    = x1,
  field_x        = x2,
  field_aqtcnt   = x3
};
(*
val isFree_init : isFree_state = ss_cons [] [] Nat.zero;
*)
(* Double check: *)
(* Polymorphic function: *)
fun TLBound_isFree (et:CongType)(*expected type*)
  (a_isFree : isFree_state -> ''a -> bool)
  (st:isFree_state)
(*
  (bovar : BOUND)
  (x:TyVariable)
  (aqtcnt:nat)
*)
  (B:(''a LBound))
  : bool
=
let
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
in
(
  case x of
        (namelvl (na,lvl,h), ty) => (
  case B of
    LBind (namelvl (v,no,h),f) => (
      if ((Variable_eq na v) andalso (et = ty)) then
        false
      else
        (a_isFree
          (isFree_cons ((namelvl (v,no,h),et)::bovar) x (aqtcnt:nat))
         f) (*DOUBLE CHECK: no instead of aqtcnt*)
    )
))
end
;

fun LBound_isFree st = TLBound_isFree OClass st;


(*DEPRECATED
fun Shift_isFree
  (a_isFree : BOUND -> (TyVariable) -> nat -> ''a -> bool)
  (bovar : BOUND)
  (x:TyVariable)
  (aqtcnt:nat)
  (S:(''a Shift))
  : bool =
    case S of
    Quote     a => a_isFree (map TyVariable_meta bovar) (TyVariable_meta x) (         aqtcnt) (a)
  | Antiquote a => a_isFree (              bovar) (          x) (Nat.succ aqtcnt) (a)
;
*)
(*
and 'a Expression =
    EyVar       of Variable    (* variables for terms, like x t phi *)
  | EQuote     of 'a           (* "quote" *)
  | EAntiquote of 'a ExpressionTerm  (* "antiquote"/"cite" *)
;

*)
fun Expression_isFree (a_isFree : isFree_state -> ''a -> bool) (st:isFree_state) (at:''a Expression) : bool =
  case at of
    EyVar       (v:Variable) => (raise (excErr "not yet implemented(1)"))
  | EQuote     (a:''a)       => (a_isFree st a)
  (*(raise (excErr "not yet implemented(2)"))*)
  | EAntiquote (att:''a ExpressionTerm) => (raise (excErr "not yet implemented(3)"))
;
(*(bovar : TyVariable list)*)

fun Stmt_Expression_isFree (st:isFree_state) (s:Stmt_Expression) : bool =
  case s of
    AStmt_Expression (th, tc, tf) =>
    (
      (TheoryTerm_isFree (st:isFree_state) th)
        orelse
      (Ctf_Expression_isFree (st:isFree_state) tc)
        orelse
      (Prop_Expression_Expression_isFree (st:isFree_state) tf)
    )
and Syntax_isFree (st:isFree_state) (sva:Syntax) : bool =
let
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
in
  case sva of
    SECtx         c => (   Ctf_Expression_isFree (st:isFree_state) c )
  | SETheory     th => (TheoryTerm_isFree (st:isFree_state) th)
  | SEPrf         p => (ERROR "(todo Prf_isFree)")
  | SERestr       r => (Restr_Expression_isFree (st:isFree_state)  r )
  | SEStmt_Expression        s => ( Stmt_Expression_Expression_isFree  (st:isFree_state) s )
  (*
  | SEProp        f => ( Prop_Expression_isFree (st:isFree_state) f  )
  *)
  | SEDec    (t,ty) => (Class_Expression_isFree (isFree_cons bovar x ((Nat.succ aqtcnt):nat)) t)
  (** andalso (CongType_isFree bovar x ((Nat.succ aqtcnt):nat) ty) **)
end
and Value_isFree (st:isFree_state) (va:Value) : bool =
let
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
in
  case va of (* Value is a collection of all syntax and simultaneously a part of it. *)
    VClass t => Class_Expression_isFree (st:isFree_state) t
  | VDec (t,ty) => (Class_Expression_isFree (isFree_cons bovar x ((Nat.succ aqtcnt):nat)) t)
  (** andalso (CongType_isFree (isFree_cons bovar x ((Nat.succ aqtcnt):nat)) ty) **)
end
and SetType_isFree (st:isFree_state) (ty:SetType) : bool =
  case ty of
    SYProp       => false
  | SYClass      => false
  | SYCtx        => false
  | SYTheory     => false
  | SYPrf        => false
  | SYRestr      => false
  | SYStmt_Expression       => false
and CongType_isFree (st:isFree_state) (ty:CongType) : bool =
  case ty of
    OClass  => false
  | OSmallType sty => SetType_isFree (st:isFree_state) sty
(* ------- *)
  | TValue => false
  | OType  => false
and TheoryTerm_isFree (st:isFree_state) (th:TheoryTerm) : bool =
  case th of
    Tau => false
  | Fau => false
  | Qau => false
and Class_Expression_isFree (st:isFree_state) (t:Class_Expression) : bool =
let
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
in
  case x of
    (namelvl (q1,q3,h), q2) => (

  case t of
    CEVar v =>
    (
     let
       val iaqtcnt = (Nat.toInt aqtcnt)
       val iq3     = (Nat.toInt q3)
     in
       if (iaqtcnt > iq3) then
         raise (excErr "Unquoted meta in the class!")
       else if (iaqtcnt < iq3) then
         false (* because a variable from higher metalevel is not free in..? Double check! *)
       else (* i.e. if iaqtcnt = iq3 then finally: *)
      (
      case q2 of
        OClass (*OClass*) => (Variable_eq (namelvl (q1,q3,h)) v)


        (** SIC? Double check:
                           if (q3 = Nat.zero) then
                               (Variable_eq (namelvl (q1,q3,h)) v)
                            else
                               false) **)
      | _ => false
      )
     end
    )
  | CEAntiquote ct => Expression_isFree Class_Expression_isFree (st:isFree_state) ct
  (* All bound variables become once more "meta".
     The variable being checked also becomes once more meta.
  *)
  | (CEInject ht) => (
    case ht of CHc => false
(*  | CEps (v, f) => if Variable_eq x v then false else (Prop_Expression_isFree bovar x f) *)
(*  | CKappa B => LBoundProp_Expression_isFree bovar x B *)
    | CHKappa B => LBound_isFree Prop_Expression_isFree (st:isFree_state) B
(*CLam
    | CLam t   => LBound_isFree Class_Expression_isFree (st:isFree_state) t  (* avoid *)
*)
(*
    | CNone => false
    | CAny  => false
*)
  (* OLD
    | CEncClass t => Class_Expression_isFree (Variable_meta x) t
    | CEncProp  f =>  Prop_Expression_isFree (Variable_meta x) f
    | CEncCtx   g =>   Ctf_Expression_isFree (Variable_meta x) g
  (*
    | CEncTheory th => false (* todo: TheoryTerm_isFree (Variable_meta x) (aqtcnt:nat) th *)
  *)
    | CEncTau => false
    | CEncFau => false
  *)
    | CHEmptySet => false
    | CHPower t  => Class_Expression_isFree (st:isFree_state) t
    | CHImage (t1,t2) => ((Class_Expression_isFree (st:isFree_state) t1) orelse (Class_Expression_isFree (st:isFree_state) t1))
    | CHSets     => false
  (** DELETE: (val CMetaClass = CEnc o VClass;)
  ANTIQUOTATION: Meta
    | CMetaClass t => (
      Class_Expression_isFree bovar x (Nat.succ aqtcnt) t
    (*
      case x of
        (na, ty, lvl, h) => (
      case lvl of
        Nat.succ lv => Class_Expression_isFree (na, ty, lv) (aqtcnt:nat) t  (* metalevel is decremented by 1 *)
      | Nat.zero => raise (excErr "Unquoted meta in the class!")
    )*)
    )
  *)
  (** QUOTATION: Encoding the syntactic entities **)
    | CHEnc va => Syntax_isFree
  (isFree_cons bovar x (*(map TyVariable_meta bovar) (TyVariable_meta x)*) aqtcnt) va
(* DEPRECATED
    | CEmb ty => CongType_isFree
  (isFree_cons bovar x (*(map TyVariable_meta bovar) (TyVariable_meta x)*) aqtcnt) ty (*double check*) (** No need for chaging meta here! **)
*)
    | CHVal va  => Value_isFree (st:isFree_state) va
(*DEPRECATED
    | CShift fs => Shift_isFree Class_Expression_isFree (st:isFree_state) fs
*)
  )
)
end
(************* NO USE ANYMORE
and RL_isFree (x:CongType Variable) (aqtcnt:nat) (rl:Restr list):bool =
  case rl of
    [] => true
  (*| (CNotIn v)::ta => *)
  | (CSubst (v,t))::ta => (
    let
      val A = not (Variable_eq x v)
      val B = Class_Expression_isFree (st:isFree_state) t
    in
        (if (A andalso B) then (RL_isFree (isFree_cons bovar v (aqtcnt:nat)) ta) else false)
      orelse
        (if (A orelse  B) then (RL_isFree (st:isFree_state) ta) else false)
    end
  )
*****************************)
and Prop_Expression_isFree (st:isFree_state)(A:Prop_Expression): bool =
  (*case x of
    (na, ty, lvl,h) => ( *)
  case A of
  (*bad: | CDot v => varcompare x v *)
    FBot => false
  | FTop => false
  | FNeg f => Prop_Expression_isFree (st:isFree_state) f
  | FImpl (f1, f2) => ((Prop_Expression_isFree (st:isFree_state) f1) orelse (Prop_Expression_isFree (st:isFree_state) f2))
  | FIff  (f1, f2) => ((Prop_Expression_isFree (st:isFree_state) f1) orelse (Prop_Expression_isFree (st:isFree_state) f2))
  | FAnd  (f1, f2) => ((Prop_Expression_isFree (st:isFree_state) f1) orelse (Prop_Expression_isFree (st:isFree_state) f2))
  | FOr   (f1, f2) => ((Prop_Expression_isFree (st:isFree_state) f1) orelse (Prop_Expression_isFree (st:isFree_state) f2))
  | FFora (ty,B) => TLBound_isFree ty Prop_Expression_isFree (st:isFree_state) B
  | FExis (ty,B) => TLBound_isFree ty Prop_Expression_isFree (st:isFree_state) B
  | FEq (t1,t2) => (Class_Expression_isFree (st:isFree_state) t1) orelse (Class_Expression_isFree (st:isFree_state) t2)
(*
  | FExists t => (Class_Expression_isFree bovar x t)
  | CUnique t => (Class_Expression_isFree bovar x t)
*)
(*  | CQuoteProp_Expression t => Prop_Expression_isFree (Variable_meta x) t*)
  | FTruth s => Stmt_Expression_isFree (st:isFree_state) s   (* maybe add one meta? maybe better not *)
    (*FTruth (eTh, eG, eF) =>
    (
      (Class_Expression_isFree bovar x eTh)
        orelse
      (Class_Expression_isFree bovar x eG)
        orelse
      (Class_Expression_isFree bovar x eF)
    )*)
  (* Prop_Expression is a syntactic thing. CMetaProp_Expression is "antiquotation".*)
  (* DELETE also wrong
  | CMetaProp_Expression t => (
      case lvl of
        Nat.succ lv => Class_Expression_isFree (na, ty, lv) (aqtcnt:nat) t
      | Nat.zero    => raise (excErr "Unquoted meta in the formula!")
    )
  *)

  | FIn (t1,t2) => ((Class_Expression_isFree (st:isFree_state) t1) orelse (Class_Expression_isFree (st:isFree_state) t2))
  | FIs (t ,p ) => ((Class_Expression_isFree (st:isFree_state) t ) orelse (Predicate_isFree (st:isFree_state) (p:Predicate)))
  | FSet t => (Class_Expression_isFree (st:isFree_state) t)
  | FFunc t =>  (Class_Expression_isFree (st:isFree_state) t)
  | FSub (t1,t2) => (Class_Expression_isFree (st:isFree_state) t1) orelse (Class_Expression_isFree (st:isFree_state) t2)

  | FCF n => false

  | FClosure _ => false (** Sic! closure of formula. CLosure of Class is also possible!
  closure works only on the level, so it must be either fixed or deleted!
  **)
  | FVal va  => Value_isFree (st:isFree_state) va
(*DEPRECATED
  | FShift fs => Shift_isFree Prop_Expression_isFree (st:isFree_state) fs
*)
and Prop_ExpressionLBound_isFree st bvf = (LBound_isFree Prop_Expression_isFree (st:isFree_state) bvf)
and Predicate_isFree (st:isFree_state) (p:Predicate) : bool =
  case p of
    PDef (bvf : Prop_Expression LBound) => (Prop_ExpressionLBound_isFree (st:isFree_state) bvf)
  | PEmb (ty  : CongType       ) => (      CongType_isFree (st:isFree_state) ty )
and
 Ctx_isFree (st:isFree_state) (Gamma:Ctx) : bool =
let
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
in
   case Gamma of
     XCtx l =>
       (disj_list (List.map (Prop_Expression_Expression_isFree (st:isFree_state)) l) )
end
and

(*   case x of
    (*CNotIn v => "#"^(SetVar_toString v)
  |*) CSubst (v',(*t*)va,lvl,h) => *)
 Restr_isFree (st:isFree_state) (r:Restr) : bool = (** It is not used. **)
let
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
  val vty = x
in
   case vty of
     (nalvl, ty) => (
   case r of
     CSubst (wlvl,va) => Value_isFree (isFree_cons bovar vty aqtcnt) va  (*DOUBLE CHECK IT! *)
   )
end
and       Ctf_Expression_isFree st t = Expression_isFree       Ctx_isFree st t
and      Stmt_Expression_Expression_isFree st t = Expression_isFree      Stmt_Expression_isFree st t
and     Restr_Expression_isFree st t = Expression_isFree     Restr_isFree st t
and  Prop_Expression_Expression_isFree st t = Expression_isFree  Prop_Expression_isFree st t
;


fun merge_contexts ((XCtx l1):Ctx) ((XCtx l2):Ctx) : Ctx * bool =
  if (l1 = l2) then ((XCtx l1), true) else ((XCtx []), false)

(** simultaneous substitution **)

(************* NO USE ANYMORE

fun RestrList_isFree (v:Variable) (rl:Restr list) : bool =
  case rl of
    [] => true
  | he::ta => (if (Restr_isFree bovar v (aqtcnt:nat) he) then (RestrList_isFree bovar v (aqtcnt:nat) ta) else false)
;
******************************)

(**OLD AND STRANGE
fun Class_Expression_acc_check (acc : Variable list) (aqtcnt:nat) (t : Class_Expression) : bool =
  case t of
    CEVar v => (List_in v acc)
  | Cc => false
  | CKappa (v, f) => false (* todo *)
(*
  | CEps (v, f) => false (* todo: "Prop_Expression_acc_check filter acc"*)
  | CNone => false
  | CAny  => false
*)
*)

(*
It does a check for every variable separately, so it desperately needs an optimisation later.
*)
type TYPEDVARLIST = BOUND;
(*(bovar:BOUND) (bulk : TYPEDVARLIST) (aqtcnt:nat) *)
(*(st:isFree_state) (bulk : TYPEDVARLIST)*)
fun A_bulk_isFree a_isFree (bovar:BOUND) (bulk : TYPEDVARLIST) (aqtcnt:nat) (t : 'a) : bool =
let
(*
  val (bovar : BOUND) = (#field_bovar st)
  val (x:TyVariable) = (#field_x st)
  val (aqtcnt:nat) = (#field_aqtcnt st)
*)
in
  (disj_list (map (fn v => a_isFree (isFree_cons bovar v (aqtcnt:nat)) t) bulk))
end
;
(* good but it was already generalised:
fun Class_Expression_bulk_isFree (bovar:BOUND) (bulk : TYPEDVARLIST) (aqtcnt:nat) (t : Class_Expression) : bool =
  (disj_list (map (fn v => Class_Expression_isFree bovar v (aqtcnt:nat) t) bulk))
;
*)
val Class_Expression_bulk_isFree = A_bulk_isFree Class_Expression_isFree;

(*
fun Class_Expression_bulk_isFree (acc : Variable list) (aqtcnt:nat) (t:Class_Expression): bool =
  case bulk of
    [] => false
  | v::rest =>
  let val q = (List_in v bulk) in
  (if q then (Class_Expression_show (CEVar v);print " is in acc "; (List.map (Class_Expression_show o CV) bulk);()) else ());
  q orelse (Class_Expression_bulk_isFree rest t)
  end
*)

(* no need:
fun simsubst_clean (rl:Restr list) : Restr list =
  List.filter (fn p => case p of CSubst (v,t) => (t = (CEVar v))) rl
;
*)
(*
у терма много переменных, у аккумулятора тоже.
если пересекаются листы, то подстановка невозможна.
*)
(**
!!!!
todo: simultaneous substitution may not be successful for classes!!!
Remark: consider situation with several substitution of the same variable!!! (might be forbidden)
**)
(**
"acc" is a list of previously bounded variables.
I cannot have classes containing them be inserted in formula.
**)
(*
           if (not (t = (CEVar v))) andalso (Class_Expression_bulk_isFree acc (aqtcnt:nat) t) then
              (raise (excErr eBadSimSubst))
            else
              t

*)

(* DELDELDEL

type MTyVariable = TyVariable;  (*DEL    = TyVariable*)

fun MTyVariable_eq (a:MTyVariable) (b:MTyVariable) = (a=b);

*)
fun TyVariable_eq v1 v2 = (v1=v2);

(** Necessary, not just an optimistion:
When we dive into a scope of a bound variable need to use
a function cleans substitutions list from a substitution of a particular variable
because it should not be done inside of the scope of a variable.
(because of it has different meaning, since it is bound)
**)
fun clean_rl (w:TyVariable) : Restr list -> Restr list
  = List.filter (fn r => (case r of CSubst (vlvl,uval) =>
    not (TyVariable_eq (vlvl,typeof uval) w))
  )
;

(*
type ('s, 'a) lens = {
  get : 's -> 'a,
  set : 'a -> 's -> 's
}
*)
type ss_state =
{
  field_acc   : TYPEDVARLIST,
  field_rl    : Restr list,
  field_aqtcnt: nat
};

fun ss_cons x1 x2 x3 : ss_state =
{
  field_acc      = x1,
  field_rl       = x2,
  field_aqtcnt   = x3
}

val ss_init : ss_state = ss_cons [] [] Nat.zero;
(*
{
  field_cur   = Nat.zero,
  field_bound = [],
  field_cnt   = 0  (*quotecnt*)
}
*)

(*
val cntLens : (pp_state, int) lens = {
  field_get = fn p => #field_cnt p,
  field_set = fn new_cnt => fn p => {cur = #field_cur p, bound = #field_bound p, cnt = new_cnt}
}

val boundLens : (pp_state, BOUND) lens = {
  field_get = fn p => #field_bound p,
  field_set = fn new_bound => fn p => {cur = #field_cur p, bound = new_bound, cnt = #field_cnt p}
}


fun cntinc st = (#field_set cntLens) ((#field_cnt st)+1) st;
fun cntdec st = (#field_set cntLens) ((#field_cnt st)-1) st;


fun addbind ar(*(v,ty)*) st = (#field_set boundLens) ((ar::(#field_bound st))) st;
*)

(**
 polymorphic function
IMPUT:
A_simsubst a function of substitution of for a type 'a.

Argument acc stores previously bound variables.

**)

fun Shift_simsubst
  (A_simsubst : ss_state -> ''a -> ''a option)
  (ss:ss_state)
  (S:(''a Shift))
  : (''a Shift) option
= (
let
  val acc    = (#field_acc    ss)
  val rl     = (#field_rl     ss)
  val aqtcnt = (#field_aqtcnt ss)
in
  case S of
    Quote     a =>
Option.map     Quote (A_simsubst
(ss_cons (map TyVariable_meta acc) (map Restr_meta rl) (         aqtcnt))
 a)
  | Antiquote a =>
Option.map Antiquote (A_simsubst
(ss_cons (              acc) (               rl) (Nat.succ aqtcnt))
 a)
end
  )
;

(* use two setters? *)
fun LBound_state mtvv (ss:ss_state) =
let
  val acc    = (#field_acc    ss)
  val rl     = (#field_rl     ss)
  val aqtcnt = (#field_aqtcnt ss)
in
  ss_cons (mtvv::acc) (clean_rl mtvv rl) (aqtcnt:nat)
end;

(*(TYPEDVARLIST) -> (Restr list) -> nat*)
fun TLBound_simsubst (et:CongType)
(A_simsubst :  ss_state -> 'a -> 'a option)
(ss:ss_state)
(B:'a LBound): ('a LBound) option =
  case B of
    LBind (vvm, ff) =>
  let val mtvv = (vvm,et) in
        (Option.map (Bind vvm) (A_simsubst (LBound_state mtvv ss) ff))
  end
;

fun LBound_simsubst a_simsubst = TLBound_simsubst OClass a_simsubst;

(*
all necessary functions function for a type as one object
*)
datatype ''a Fs4Typ =
 ick of ((*isFree:*) BOUND -> TyVariable -> nat -> ''a -> bool ) *
        ((*conve:*) Value->''a) *
        ((*ko:*) Variable->''a)
;
(*
Conglomerate's functions.
*)
type ''a CongSpec =
{
  field_a        : CongType,
  field_a_isFree : isFree_state -> ''a -> bool,
  field_conve    : Value        -> ''a,
  field_ko       : Variable     -> ''a
};

fun CongSpec_cons x0 x1 x2 x3 : ''a CongSpec =
{
  field_a        = x0,
  field_a_isFree = x1,
  field_conve    = x2,
  field_ko       = x3
}

(* BEFORE REDUCING*)
fun Value2VClass (st:pp_state) (va:Value) : Class_Expression =
  case va of
    VClass f => f
  | VDec ((CEInject (CHEnc va)), OClass) => Value2VClass (st:pp_state) ((VSet va):Value)
  | _ => raise(excErr (make_err (st:pp_state) "Class" va) )
;
(*{cur =(cur:Nat.t), bound = bound, cnt=0}(st:pp_state)*)



(* FOR SMALL PROP
fun Value2VProp (st:pp_state) (va:Value) : Prop_Expression =
  case va of
    VSet sva => Syntax2SEProp (st:pp_state) (sva:Syntax)
  | VDec ((CEInject (CHEnc va)), OSmallType SYProp) => Value2VProp (st:pp_state) ((VSet va):Value)
  | _ => raise(excErr (make_err (st:pp_state) "Prop" va) )
;
*)
fun Value2VProp (st:pp_state) (va:Value) : Prop_Expression =
  case va of
    VProp f  => f
  | VDec ((CEInject (CHEnc va)), OProp) => Value2VProp (st:pp_state) ((VSet va):Value)
  | _ => raise(excErr (make_err (st:pp_state) "Prop" va) )
;
(**)

(* right?
val Ctf_Expression_spec : Ctf_Expression CongSpec =
  CongSpec_cons OCtx Ctf_Expression_isFree (Value2VCtf_Expression pp_init) (CEVar);
*)

val Class_Expression_spec : Class_Expression CongSpec =
  CongSpec_cons OClass Class_Expression_isFree (Value2VClass pp_init) (CEVar);

(*?
val OProp = OSmallType SYProp;
*)

val Prop_Expression_spec : Prop_Expression CongSpec =
  CongSpec_cons OProp Prop_Expression_isFree (Value2VProp pp_init) (FVar);


(**

Construction

val Ctf_Expression_spec : Ctf_Expression CongSpec =
  CongSpec_cons OCtx Ctf_Expression_isFree (Value2VCtx pp_init) (CEVar);

**)

(*
val ClassVariable_simsubst =
  Variable_simsubst OClass Class_Expression_isFree (Value2VClass pp_init) (CEVar);
*)

fun
(** INPUT:
(acc : TYPEDVARLIST)  --
(rl:Restr list) -- the list of substitutions, which are applied simultaneously.
(x:TyVariable) -- the variable to be substituted
If, accidently, rl has 2 substitutions of the same variable, then only the 1st one is working.
**)
(** todo: Is it possible to make
a registry of types, which can contain a_isFree, conve, and ko? Probably no. **)
Variable_simsubst (cs:''a CongSpec) (*(a:CongType) a_isFree (conve:Value->''a) (ko:Variable->''a)*)
(*(acc : TYPEDVARLIST) (rl:Restr list) (aqtcnt:nat)*)
(ss:ss_state)
(x:Variable) : ''a option =
let (*CongSpec*) (*Class_spec*)
  val a        = (#field_a         cs): CongType
  val a_isFree = (#field_a_isFree  cs): isFree_state -> ''a -> bool
  val conve    = (#field_conve     cs): Value        -> ''a
  val ko       = (#field_ko        cs): Variable     -> ''a
in
let
  val acc    = (#field_acc    ss)
  val rl     = (#field_rl     ss)
  val aqtcnt = (#field_aqtcnt ss)
in
  case (#field_rl ss) of
    [] => SOME (ko x)  (*default result if none of the substitutions happened *)
  | he::ta =>
    let
      val defaultReturn = (Variable_simsubst cs (*a a_isFree conve ko*) (ss_cons acc ta aqtcnt) x)
    in
    (
      case he of
        CSubst (v, va) => (* change "VClass t" into "va" *)
      case v of
        namelvl (vna, vlvl,h) =>
      case x of
        namelvl (xna, xlvl,h) =>

      let
        val t = (conve va)
      in
        (
          if ((Variable_eq v x)) then   (*andalso (lvl = Nat.zero) ? no... double check*)
            (if (t = (ko v)) then
              SOME t  (*just an optimisation *)
            else(*(isFree_cons bovar v (aqtcnt:nat)) *)
                (*(A_bulk_isFree a_isFree [] acc (aqtcnt:nat) t) *)
              (if (A_bulk_isFree a_isFree [] acc (aqtcnt:nat) t) then

                (** previously "(raise (excErr eBadSimSubst));" **)
                (* note: this is why the type of values maybe should not have variables itself *)
                NONE
              else
                SOME t)
            )
          (* USEFUL OR NOT? "type of variables"
          else if (vlvl = Nat.succ xlvl) andalso
                  ((typeof va) = OSmallType (SYVari a)) andalso
                  (xna=vna)
               then
                 case va of
                   VSet (SEVari newvar) => SOME (ko newvar)
                 | _                      => defaultReturn
          *)
          else
             defaultReturn
        )
      end
      | _ => defaultReturn
    )
    (* potential optimisation: (may not be useful)
    find independently & replace without such tail recursion
    *)
    end
end
end
;
(*
fun Expression_meta
  (A_meta : ''a -> ''a)
  (S:(''a Expression))
  : (''a Expression)
= (
let
  val ATT_meta = ExpressionTerm_meta (Term_meta A_meta)
in
  case S of
    EyVar v       => EyVar (Variable_meta v)
  | EQuote     a =>     EQuote (A_meta a) (** no optimisation here! it must be predictable **)
  | EAntiquote att => EAntiquote (ATT_meta att)
end
  )
;
*)
(*(acc : TYPEDVARLIST) (rl:Restr list) (aqtcnt:nat)*)
(*(X:CongType) A_simsubst (conve:Value->''a) (ko:Variable->''a)*)
fun Expression_simsubst (cs:''a CongSpec) A_simsubst (ss:ss_state) (at:''a Expression) : (''a Expression) option =
let
  val a        = (#field_a         cs): CongType
  val a_isFree = (#field_a_isFree  cs): isFree_state -> ''a -> bool
  val conve    = (#field_conve     cs): Value        -> ''a
  val ko       = (#field_ko        cs): Variable     -> ''a
in
let
  val acc    = (#field_acc    ss)
  val rl     = (#field_rl     ss)
  val aqtcnt = (#field_aqtcnt ss)
in
  case at of
    EyVar v         => Option.map EQuote (Variable_simsubst cs ss v)
  | EQuote     a   => Option.map EQuote (A_simsubst ss a) (* TODO: TYPES SHOULD CHANGE *)
  | EAntiquote att => (raise (excErr "not yet done"))(*EAntiquote (ATT_simsubst att)*)
end
end
;
(*** AFTER RED
fun Syntax2VClass (st:pp_state) (sva:Syntax) : Class_Expression =
  case sva of
    VClass f => f
  | VDec ((CEnc sva), OClass) => Syntax2VClass (st:pp_state) (sva:Syntax)
  | _ => raise(excErr (make_err (st:pp_state) "Class" sva) )
;
(*{cur =(cur:Nat.t), bound = bound, cnt=0}(st:pp_state)*)
fun Syntax2VProp_Expression (st:pp_state) (sva:Syntax) : Prop_Expression =
  case sva of
    VSet sva => Syntax2SEProp_Expression (st:pp_state) (sva:Syntax)
  | VDec ((CEInject (CHEnc va)), OSmallType SYProp_Expression) => Syntax2VProp_Expression (st:pp_state) (sva:Syntax)
  | _ => raise(excErr (make_err (st:pp_state) "Prop_Expression" va) )
;
*)


val Class_Expression_Variable_simsubst =
  Variable_simsubst Class_Expression_spec;(*OClass Class_Expression_isFree (Value2VClass pp_init) (CEVar);*)

val  Prop_Expression_Variable_simsubst =
  Variable_simsubst Prop_Expression_spec;(*TProp Prop_Expression_isFree (Value2VProp_Expressionpp_init) (FVar);*)

(* and so on... *)




fun
(*  LBoundProp_Expression_va1 (unary_f:Prop_Expression->BoundProp_Expression) (acc : TYPEDVARLIST) (rl:Restr list) (f:Prop_Expression) : LBoundProp_Expression option=
    Option.map unary_f (Prop_Expression_simsubst acc rl f)
and*)
  va1_class (unary_f:Prop_Expression->Class_Expression) (ss:ss_state) (f:Prop_Expression) : Class_Expression option =
    Option.map unary_f (Prop_Expression_simsubst (ss:ss_state) f)
and
  va1 (unary_f:Prop_Expression->Prop_Expression) (ss:ss_state) (f:Prop_Expression) : Prop_Expression option =
    Option.map unary_f (Prop_Expression_simsubst (ss:ss_state) f)
and
  va2 binary_f (ss:ss_state) f1 f2 =
    Option_map2 binary_f (Prop_Expression_simsubst (ss:ss_state) f1) (Prop_Expression_simsubst (ss:ss_state) f2)
and
(*
BoundProp_Expression_simsubst : (TYPEDVARLIST) -> (Restr list) -> Prop_Expression -> Prop_Expression option = (LBound_simsubst Prop_Expression_simsubst)
*)
(*
BoundProp_Expression_simsubst (acc : TYPEDVARLIST) (rl:Restr list) (B:Prop_Expression LBound): (Prop_Expression LBound) option =
  case B of
    LBind (vv,ff) =>
        (Option.map (Bind vv) (Prop_Expression_simsubst (vv::acc) (clean_rl vv rl) ff))

and
*)

 Stmt_Expression_simsubst (ss:ss_state) (s:Stmt_Expression) : Stmt_Expression option =
  case s of
    AStmt_Expression (th, tc, tf) => Option.map AStmt_Expression
    (
      Option_map3 (fn e1 => fn e2 => fn e3 => (e1,e2,e3))
      (    TheoryTerm_simsubst  (ss:ss_state) th )
      (       Ctf_Expression_simsubst  (ss:ss_state) tc )
      (  Prop_Expression_Expression_simsubst  (ss:ss_state) tf )
    )
and
(*
One better not to mix objects and terms together.
If it is not possible to store objects, then terms are stored.
It is not possible to store Prop.
Moreover the type is called 'SetTerm' (maybe better to call it 'Syntax'?),
so it is more natural to store terms in it.
Also not all sets are storable, so it is not possible to fully implement SML-type 'Set'.
'storable' = 'fully implementable'
*)
    Syntax_simsubst  (ss:ss_state) (sva:Syntax) : Syntax option =
  case sva of
    (*VVariable v => SOME (VVariable v) (* TODO! *)
  |*)
       SECtx       c => Option.map    SECtx     (   Ctf_Expression_simsubst  (ss:ss_state) c )
  | SETheory      th => Option.map SETheory     (TheoryTerm_simsubst  (ss:ss_state) th)
  |    SEPrf       p => (ERROR "(todo Prf_meta)")
  |  SERestr       r => Option.map  SERestr     ( Restr_Expression_simsubst  (ss:ss_state) r )
  |   SEStmt_Expression       s => Option.map   SEStmt_Expression     (  Stmt_Expression_Expression_simsubst  (ss:ss_state) s )
  (*
  |   SEProp       f => Option.map   SEProp     (  Prop_Expression_simsubst  (ss:ss_state) f )
  *)
  | SEDec    (t,sty) =>
    Option.map SEDec (
    Option_map2 (fn e1 => fn e2 => (e1,e2))
     (Class_Expression_simsubst  (ss:ss_state) t  ) (*sic!*)
     (  SetType_simsubst  (ss:ss_state) sty)
    )
and
    Value_simsubst  (ss:ss_state) (va:Value) : Value option =
  case va of
    VClass    t => Option.map VClass (Class_Expression_simsubst  (ss:ss_state) t  )
  | VSet    sva => Option.map VSet   ( Syntax_simsubst  (ss:ss_state) sva) (*different*)
  | VProp     f => Option.map VProp  ( Prop_Expression_simsubst  (ss:ss_state) f  )
  | VDec (t,ty) =>
    Option.map VDec (
    Option_map2 (fn e1 => fn e2 => (e1,e2))
     (Class_Expression_simsubst  (ss:ss_state) t) (*sic!*)
     (CongType_simsubst   (ss:ss_state) ty) (*sic! just in case, types should not have free variables *)
    )
and SetType_simsubst  (ss:ss_state) (sty:SetType) : SetType option =
  (SOME (
  case sty of
    TProp   => TProp
  | TCtx    => TCtx
  | TTheory => TTheory
  | TPrf    => TPrf
  | TRestr  => TRestr
  | TStmt_Expression   => TStmt_Expression
  ))
and CongType_simsubst  (ss:ss_state) (ty:CongType) : CongType option =
  (SOME (
  case ty of
    OClass      => OClass
  | OSmallType sty  => OSmallType sty(*Option.map OSmallType (SetType_simsubst acc rl aqtccnt sty)*)
  ))
and TheoryTerm_simsubst  (ss:ss_state) (th:TheoryTerm) : TheoryTerm option =
  (SOME (
  case th of
    Tau => Tau
  | Fau => Fau
  | Qau => Qau
  ))
and
  Class_Expression_simsubst (ss:ss_state) (u:Class_Expression) : Class_Expression option =
(*
    val isFree_state = (isFree_cons [] (y,ty) Nat.zero)
    val ss_state = (ss_cons (VClass (CEVar y)) Nat.zero x)
*)
let
  val acc    = (#field_acc    ss)
  val rl     = (#field_rl     ss)
  val aqtcnt = (#field_aqtcnt ss)
in
  case u of
    CEVar v   => (Class_Expression_Variable_simsubst (ss:ss_state) v)
  | CEAntiquote (ct:Class_Expression Expression) =>
      Option.map CEAntiquote (Term_simsubst  Class_Expression_spec Class_Expression_simsubst (ss:ss_state) ct)
  | (CEInject hu) => (
    case hu of
      CHc       => SOME Cc
    | CHKappa B => Option.map CKappa ((LBound_simsubst Prop_Expression_simsubst) (ss:ss_state) B)
(*CLam
  | CLam   b => Option.map CLam   ((LBound_simsubst Class_Expression_simsubst) (ss:ss_state) b) (* b - bound class*)
*)
  (**
 CKappa (vv,ff) =>
        (* (Class vv (valOf (Prop_Expression_simsubst (ss:ss_state) ff))) *)
        (valOf (va1_class (Class vv) (vv::acc) (clean_rl vv rl (aqtcnt:nat)) ff))
**)
(* Two cases:
Case1: x=w
  {w|phi}[t/x]
= {w|phi}[t/w]
= {w|phi} (nothing changed since w is not free in class {w|phi})
Case2:
what if w is free in t? This will work only if w is not free in phi, otherwise it will give error message.
{w|phi}[t/x] =  {w|phi[t/x]}


*)
(*  | CEps (vv,ff) =>
        (Eps vv (valOf (Prop_Expression_simsubst (ss:ss_state) ff))) (*todo: option instead of raise/valOf*)
    | CNone => None
    | CAny  => Any
*)
(* it works, but it is not used
and Restr_simsubst (ss:ss_state) (r:Restr) : Restr =
  case r of
    CSubst (v, u) => CSubst (v, Class_Expression_simsubst (ss:ss_state) u)
*)
    | CHEmptySet      => SOME EmptySet
    | CHSets          => SOME Sets
    | CHPower       t => Option.map Power (Class_Expression_simsubst (ss:ss_state) t)
    | CHImage (t1,t2) => (raise (excErr "work is in progress"))
  (*Option_map2 Image ((Class_Expression_simsubst acc rl t1),(Class_Expression_simsubst (ss:ss_state) t2))*)
    | CHEnc        sva => Option.map CEnc (Syntax_simsubst (ss_cons (map TyVariable_meta acc) (map Restr_meta rl) (aqtcnt:nat)) sva)
(*
  | CEmb        ty => Option.map CEmb (CongType_simsubst (ss_cons (map TyVariable_meta acc) (map Restr_meta rl) (aqtcnt:nat)) ty)
*)
    | CHVal        va => Option.map CVal  (Value_simsubst   (ss:ss_state) va)
(*DEPRECATED
  | CShift      ts => Option.map CShift (Shift_simsubst Class_Expression_simsubst  (ss:ss_state) ts)
*)
  )
end
and
 Prop_Expression_simsubst (ss:ss_state) (A:Prop_Expression) : Prop_Expression option =
  case A of
    FBot => SOME Bot
  | FTop => SOME Top
  (* DEL
  | CMetaProp_Expression t => Option.map CMetaProp_Expression (Class_Expression_simsubst (ss:ss_state) t )
  *)
  | FNeg         f => va1 Neg  (ss:ss_state) f
  | FImpl (f1, f2) => va2 Impl (ss:ss_state) f1 f2
  | FIff  (f1, f2) => va2 Iff  (ss:ss_state) f1 f2
  | FAnd  (f1, f2) => va2 And  (ss:ss_state) f1 f2
  | FOr   (f1, f2) => va2 Or   (ss:ss_state) f1 f2
  | FFora (ty,B) =>
      Option.map (fn q=>FFora (ty,q)) ((TLBound_simsubst ty Prop_Expression_simsubst) (ss:ss_state) B)
  | FExis (ty,B) =>
      Option.map (fn q=>FExis (ty,q)) ((TLBound_simsubst ty Prop_Expression_simsubst) (ss:ss_state) B)
(*
  | FFora (v, f) => va1 (Fora v) (v::acc) (clean_rl v rl) (aqtcnt:nat) f
  | FExis (v, f) => va1 (Exis v) (v::acc) (clean_rl v rl) (aqtcnt:nat) f
*)
(*
  | FExists t => SOME (FExists (Class_Expression_simsubst (ss:ss_state) t))
  | CUnique t => SOME (CUnique (Class_Expression_simsubst (ss:ss_state) t))
*)
  | FEq  (t1,t2) =>
      Option_map2 Eq   (Class_Expression_simsubst (ss:ss_state) t1) (Class_Expression_simsubst (ss:ss_state) t2)
  | FIn  (t1,t2) => Option_map2 In   (Class_Expression_simsubst (ss:ss_state) t1) (Class_Expression_simsubst (ss:ss_state) t2)
  | FIs  (t ,p ) => Option_map2 Is   (Class_Expression_simsubst (ss:ss_state) t ) (Predicate_simsubst (ss:ss_state) p)
  | FSet       t => Option.map  Set  (Class_Expression_simsubst (ss:ss_state) t )
  | FFunc      t => Option.map  Func (Class_Expression_simsubst (ss:ss_state) t )
  | FSub (t1,t2) => Option_map2 Sub  (Class_Expression_simsubst (ss:ss_state) t1) (Class_Expression_simsubst (ss:ss_state) t2)
  (*del : *)
  | FCF        n => SOME (FCF n)

  | FClosure   f => SOME (FClosure f)
  | FVal   va => Option.map  FVal (Value_simsubst   (ss:ss_state) va)
(*DEPRECATED
  | FShift  fs => Option.map FShift (Shift_simsubst Prop_Expression_simsubst  (ss:ss_state) fs)
*)
  | FAntiquote (ft:Prop_Expression Expression) =>
      Option.map FAntiquote (Term_simsubst Prop_Expression_spec Prop_Expression_simsubst (ss:ss_state) ft)
(*  | CShift ts  => Option.map CShift (Class_Expression_simsubst  (ss:ss_state) ts)  *)
and Prop_ExpressionLBound_simsubst (ss:ss_state) bvf = ((LBound_simsubst Prop_Expression_simsubst) ss bvf)
and Predicate_simsubst (ss:ss_state) (p:Predicate) : Predicate option =
  case p of
    PDef (bvf : Prop_Expression LBound) => Option.map PDef (Prop_ExpressionLBound_simsubst ss bvf)
  | PEmb (ty  : CongType       ) => Option.map PEmb (      CongType_simsubst ss ty )
(* old
and
 "Prop_Expression_simsubst (rl:Restr list) (A:Prop_Expression) : Prop_Expression option =
 Prop_Expression_simsubst_hlp [] rl A"
and
*)
(*
 Prop_Expression_subst (t:Class_Expression) (x:Variable) (A:Prop_Expression) : Prop_Expression option =
 Prop_Expression_simsubst [] [CSubst (x,t)] A
*)
and
 Prop_Expression_subst (va:Value) (lvl:nat) (xm:Variable) (A:Prop_Expression) : Prop_Expression option =
   Prop_Expression_simsubst (ss_cons [] [CSubst (xm,va)] Nat.zero) A  (* double check it , maybe  (aqtcnt:nat) *)
and
  Ctx_simsubst  (ss:ss_state) (gamma:Ctx) : Ctx option = (
    case gamma of
      XCtx l =>
        (Option.map XCtx
        (sequenceOptions (List.map (Prop_Expression_Expression_simsubst  (ss:ss_state)) l))
        )
  )
and
  Restr_simsubst  (ss:ss_state) (r : Restr) : Restr option =
  case r of
    CSubst (v,uval) => (Option.map (fn e => CSubst e)) (
    Option_map2 (fn e1 => fn e2 => (e1,e2))
    (SOME v)
    (* (ClassVariable_simsubst  (ss:ss_state) v) *)
    (Value_simsubst  (ss:ss_state) uval)
    )
and

  Ctf_Expression_simsubst  (ss:ss_state) (tGamma:Ctf_Expression) : Ctf_Expression option =
    (print_endl "WIP:Ctf_Expression_simsubst"; SOME tGamma)  (* TODO FIX *)
(*
    Expression_simsubst 'Ctx' Ctx_simsubst ss tGamma
*)
and
  Restr_Expression_simsubst  (ss:ss_state) (tR:Restr_Expression) : Restr_Expression option =
    (print_endl "WIP:Restr_Expression_simsubst"; SOME tR)
and
  Stmt_Expression_Expression_simsubst  (ss:ss_state) (tS:Stmt_Expression_Expression) : Stmt_Expression_Expression option =
    (print_endl "WIP:Stmt_Expression_Expression_simsubst"; SOME tS)
and
  Prop_Expression_Expression_simsubst  (ss:ss_state) (ttp:Prop_Expression_Expression) : Prop_Expression_Expression option =
    (print_endl "WIP:Stmt_Expression_Expression_simsubst"; SOME ttp)
;


(**** AXIOMS & BASIC DEFINITIONS ****)

(**
Here Sequent calculus system LK restricted to
the consequents of length 1 is used.
https://en.wikipedia.org/wiki/Sequent_calculus
**)

(* variant1 *)
fun Ctx_eq (c1:Ctx) (c2:Ctx) : bool = (c1=c2);
fun Ctf_Expression_eq (c1:Ctf_Expression) (c2:Ctf_Expression) : bool = (c1=c2);
fun Prop_Expression_Expression_eq (c1:Prop_Expression_Expression) (c2:Prop_Expression_Expression) : bool = (c1=c2);

(* variant2 *)
fun Ctx_eq ((XCtx c1):Ctx) ((XCtx c2):Ctx) : bool =
  conj_list (map (fn (x,y) => Prop_Expression_Expression_eq x y) (ListPair.zip (c1, c2)));

fun Ctf_Expression_eq (c1:Ctf_Expression) (c2:Ctf_Expression) : bool = (c1=c2);


(*
val Tau = CEncTau;
val Fau = CEncFau;
*)
(**
val EncTau = CEncTheoryTerm CTau;
val EncFau = CEncTheoryTerm CFau;

fun Truth theoryarg ctxarg fmarg = FTruth ((EncTheoryTerm theoryarg), (EncCtx ctxarg), (EncProp_Expression fmarg));

(* no need, it will not be printed *)
**)


(*** NEW APPROACH
structure Prf =
struct
datatype t =
  CA1 of Ctf_Expression * Prop_Expression * Prop_Expression
| CA2 of Ctf_Expression * Prop_Expression * Prop_Expression * Prop_Expression
| CGen of  t * (Variable)
| CMP  of  t * t
| CCredo of  t
| COmnis of  t
;
end;


fun main() = (
  use_color();
  (*main_DEMO ();*)




  ()
);
*)






(******************************************DERIVATION NOT OBSOLETE *)
(*** Direct rules: ***)

(** There are some experiments here: **)

(**
  L|-B
------ Weakening
A,L|-B
**)


(**
A in L
----- FromCtx
L|-A
**)

(** End of experiments. **)

(*

datatype 'a ExpressionTerm =
    EEyVar       of Variable
  | EEQuote     of 'a Expression
(*
| EEAntiquote of 'a ExpressionTermTerm
*)
and 'a Expression =
    EyVar       of Variable    (* variables for terms, like x t phi *)
  | EQuote     of 'a           (* "quote" *) (* constants*)
  | EAntiquote of 'a ExpressionTerm  (* "antiquote"/"cite" *)


*)


(** Rule: cheat **)
fun cheat_Stmt_Expression wau l f = Stmt_Expression wau l f;

(** Rule: Weakening **)
fun Weakening_Stmt_Expression (A:Prop_Expression Expression) ((AStmt_Expression (th, tGamma, tB)):Stmt_Expression) : Stmt_Expression =
  case tGamma of
    EQuote gamma => (
      case gamma of
        (XCtx C1) => AStmt_Expression (th, EQuote (XCtx (A::C1)), tB)
    )
  | _ => raise (excErr "WIP: Weakening_Stmt_Expression")
;

(** Rule: Weak **)
fun Weak_Stmt_Expression ((EQuote (XCtx l)):Ctx Expression) ((AStmt_Expression (th, tGamma, tB)):Stmt_Expression) : Stmt_Expression =
  case tGamma of
    EQuote gamma => (
      case gamma of
        XCtx C1 =>
  (AStmt_Expression (th, EQuote (XCtx (l @ C1)), tB))
    )
  | _ => raise (excErr "WIP: Weak_Stmt_Expression")
;

(** Rule: InCtx **)
fun InCtx_Stmt_Expression ((EQuote (XCtx l)):Ctx Expression) ((AStmt_Expression (th, tGamma, tB)):Stmt_Expression) : Stmt_Expression =
  case tGamma of
    EQuote gamma => (
      case gamma of
        XCtx C1 =>
  (AStmt_Expression (th, EQuote (XCtx (C1 @ l)), tB))
    )
  | _ => raise (excErr "WIP: InCtx_Stmt_Expression")
;

(** Rule: Identity **)
(**
----- Ident
A|-A
**)

fun Ident_Stmt_Expression (th:TheoryTerm) (tA:Prop_Expression Expression) : Stmt_Expression =
  (AStmt_Expression (th, EQuote (XCtx [tA]), tA));

(* The following rule is too general, but should I tolerate it? *)
(** Rule: Cut  **)
(**
 T1:(C1|-A) & T2:(A,C2|-B) ==> (Cut T1 T2):(C1,C2|-B)
**)
(**
 (C1|-A)       (A,C2|-B)
 ----------------------- Cut
      (C1,C2|-B)
**)

fun Cut_Stmt_Expression ((AStmt_Expression (Fau, tGamma1, tA)):Stmt_Expression) ((AStmt_Expression (Fau, tGamma2, tB)):Stmt_Expression) : Stmt_Expression =
  case (tGamma1, tGamma2) of
    (EQuote gamma1, EQuote gamma2) => (
      case (gamma1, gamma2) of
        (XCtx C1, XCtx l2) =>
  (case l2 of
    [] => ERROR "There are no assumptions in the Ctf_Expression of T2."
  | tA' :: C2 =>
  (if not(Prop_Expression_Expression_eq tA tA') then
    ERROR "Formulas A and A' are different."
  else
    (AStmt_Expression (Fau, EQuote (XCtx (C1 @ C2)), tB))
  ))
  )
  | (_,_) => raise (excErr "WIP: Cut_Stmt_Expression")
;

(*
fun ImplTerm (tA:Prop_Expression Expression) (tB:Prop_Expression Expression) : Prop_Expression Expression =
  case (tA,tB) of
    (EQuote fA, EQuote fB) => EQuote (Impl fA fB)
  | (_,_) => raise (excErr "WIP: ImplTerm")
*)

fun liftNullary consta : Prop_Expression Expression = EQuote consta;

fun liftUnaryTerm oper (tA:Prop_Expression Expression) : Prop_Expression Expression =
  case tA of
    EQuote fA => EQuote (oper fA)
  | _         => raise (excErr "WIP: liftUnaryTerm")
;

fun liftBinaryTerm oper (tA:Prop_Expression Expression) (tB:Prop_Expression Expression) : Prop_Expression Expression =
  case (tA,tB) of
    (EQuote fA, EQuote fB) => EQuote (oper fA fB)
  | (_,_)                  => raise (excErr "WIP: liftBinaryTerm")
;
(*
fun ImplTerm (tA:Prop_Expression Expression) (tB:Prop_Expression Expression) : Prop_Expression Expression = liftBinaryTerm Impl;
*)
val  NegTerm = liftUnaryTerm Neg;

val ImplTerm = liftBinaryTerm Impl;
val   Or_Expression = liftBinaryTerm   Or;
val  AndTerm = liftBinaryTerm  And;

fun ForaTerm vty = liftUnaryTerm (Fora vty);
fun ExisTerm vty = liftUnaryTerm (Exis vty);

fun Prop_Expression_Expression_subst (va:Value) (lvl:nat) (xm:Variable) x =
  case x of
    EQuote fA =>  Option.map EQuote (Prop_Expression_subst va lvl xm fA)
  | _         => raise (excErr "WIP: Prop_Expression_Expression_subst")
;

(** Rule: Implication Left **) (* kinda transitivity of implication *)
(**
(l |- A)      (B, l |- C)
------------------------- ImplL
((A -> B), l |- C)
**)
fun ImplL_Stmt_Expression ((AStmt_Expression (Fau, tGamma1, tA)):Stmt_Expression) ((AStmt_Expression (Fau, tGamma2, tC)):Stmt_Expression) : Stmt_Expression =
  case (tGamma1, tGamma2) of
    (EQuote gamma1, EQuote gamma2) => (
      case (gamma1, gamma2) of
        (XCtx Ant1, XCtx Ant2) =>
  (case Ant2 of
    [] => ERROR "ImplL: There are no assumptions in the Ctf_Expression of T2."
  | tB :: l =>
    if (Ctx_eq (XCtx Ant1) (XCtx l)) then (
      Stmt_Expression_show (AStmt_Expression (Fau, EQuote (XCtx Ant1), tA));
      Stmt_Expression_show (AStmt_Expression (Fau, EQuote (XCtx Ant2), tC));
      ERROR "ImplL: contexts do not coincide."
    ) else
      (AStmt_Expression (Fau, EQuote (XCtx ((ImplTerm tA tB)::l)), tC))
  )
  | (_,_) => raise (excErr "WIP: ImplL_Stmt_Expression")
  )
;


(** Rule: Implication Right:**)
(**
(A, l |- B)
--------------- ImprR/Ded
(l |- (A -> B))
**)
fun ImplR_Stmt_Expression ((AStmt_Expression (Fau, tGamma, tB)):Stmt_Expression):Stmt_Expression =
  case tGamma of
    EQuote gamma => (
      case gamma of
        XCtx Al =>
  case Al of
    [] => ERROR "ImplR: There are no assumptions in the Ctx."
  | tA :: l => (AStmt_Expression (Fau, EQuote (XCtx l), (ImplTerm tA tB)))
)
;

(** Rule: Or Right:**)
(**
(l |- A)
--------------- OrR
(l |- A \/ B)
**)

fun Or1R_Stmt_Expression (f2:Prop_Expression_Expression)(m:Stmt_Expression): Stmt_Expression =
  case m of
    (AStmt_Expression (wau,tg,f1)) => (AStmt_Expression (wau,tg,(Or_Expression f1 f2)))


(**
(l |- B)
-------------
(l |- A \/ B)
**)

fun Or2R_Stmt_Expression (f1:Prop_Expression_Expression)(m:Stmt_Expression): Stmt_Expression =
  case m of
    (AStmt_Expression (wau,g,f2)) => (AStmt_Expression (wau,g,(Or_Expression f1 f2)))  (* G = (XCtx l) *)
;
(** Or Left **)
(**
(A, l |- C)         (B, l |- C)
------------------------------- OrL
((A \/ B), l |- C)
**)

fun assert_same_theories funame wau1 wau2 =
  (if not((TheoryTerm_eq wau1 wau2)) then
    ERROR (funame^": Different theories!")
  else
    ()
  )


fun OrL_Stmt_Expression (s1:Stmt_Expression)(s2:Stmt_Expression): Stmt_Expression =
  let
    (*val default_output = OrL_? s1 s2*)
  in
  (case s1 of
    (AStmt_Expression (wau1, tg1, f1)) =>
  (case s2 of
    (AStmt_Expression (wau2, tg2, f2)) =>
  (
  assert_same_theories "OrL" wau1 wau2;
  let val wau = wau1 in
(*
  (if not((TheoryTerm_eq wau1 wau2)) then
    ERROR "OrL: Different theories!"
  else
*)
  (case (tg1,tg2) of
    (EQuote g1, EQuote g2) =>
  (case g1 of
    (XCtx Ant1) =>
  (case g2 of
    (XCtx Ant2) =>
  (case Ant1 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfA :: l1 =>(* TODO: prefixes to distinguish variable "A" from variable A here *)
  (case Ant2 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfB :: l2 =>
  (if not((Prop_Expression_Expression_eq f1 f2)) then
    ERROR "OrL: Different formulas!"
  else let val f = f1 in
  (if not(Ctx_eq (XCtx l1) (XCtx l2)) then
    ERROR "OrL: Different te contexts!"
  else let val l = l1 in
    Stmt_Expression wau (EQuote (XCtx ((Or_Expression vfA vfB)::l))) f
  end)
  end)
  ))))
  | (_,_) => raise (excErr "WIP: OrL_Stmt_Expression")
  )
  end
  )))
  end
;


(*
val  = app o app (_Stmt_Expression,_prf);
*)

(** And Left **)
(**
(A, l |- C)
------------------ (And1L B)
((A /\ B), l |- C)
**)
fun And1L_Stmt_Expression (tB:Prop_Expression_Expression)(s:Stmt_Expression): Stmt_Expression =
  (case s of
    AStmt_Expression (wau, tGamma, tKon) =>
  (case tGamma of
    EQuote gamma =>
  (case gamma of
    XCtx Ant =>
  (case Ant of
    [] =>
      ERROR "And1L: There are no assumptions in the Ctx."
    | tA :: l =>
      (Stmt_Expression wau (EQuote (XCtx ((AndTerm tA tB)::l))) tKon)
  )
  )
  | _ => ERROR "WIP: And1L_Stmt_Expression"
  )
  )
;

(**
(B, l |- C)
------------------
((A /\ B), l |- C)
**)
fun And2L_Stmt_Expression (tA:Prop_Expression_Expression)(s:Stmt_Expression): Stmt_Expression =
  (case s of
    (AStmt_Expression (wau, tGamma, tC)) =>
  (case tGamma of
    EQuote gamma =>
  (case gamma of
    XCtx Ant =>
  (case Ant of
    [] => ERROR "And2L: There are no assumptions in the Ctx."
  | tB :: l =>
    Stmt_Expression wau (EQuote (XCtx ((AndTerm tA tB)::l))) tC
  ))))
;


(** And Right **)
(**
(l |- A)           (l |- B)
---------------------------
(l |- (A /\ B))
**)

(*** UNFINISHED!!! ***)
fun AndR_Stmt_Expression (s1:Stmt_Expression)(s2:Stmt_Expression): Stmt_Expression =
  (case s1 of
    (AStmt_Expression (Fau, EQuote (XCtx l ), tA)) =>
  (case s2 of
    (AStmt_Expression (Fau, EQuote (XCtx l'), tB)) =>
  (
    if (l=l') then (Stmt_Expression Fau (EQuote (XCtx l)) (AndTerm tA tB)) else (ERROR "AndR: different contexts!")
  )
  )
  )
;
(*    Stmt_Expression (Ant1 @ Ant2) (And Kon1 Kon2) *)
(***)

(** Neg Left **)
(**
(l |- A)
------------------
((Neg A), l |- B)
**)
fun NegL_Stmt_Expression (tf:Prop_Expression_Expression)(s:Stmt_Expression): Stmt_Expression = (
  case s of
    (AStmt_Expression (Fau, (EQuote (XCtx l)), tA)) =>
      Stmt_Expression Fau (EQuote (XCtx ((NegTerm tA)::l))) tf
);


(** Neg Right **)
(**
(A, l |- Bot)
--------------
(l |- (Neg A))
**)
fun NegR_Stmt_Expression (s:Stmt_Expression): Stmt_Expression =
  (case s of
    (AStmt_Expression (wau, (EQuote (XCtx Ant)), (EQuote tKon))) =>
  (case tKon of
    FBot =>
    (case Ant of
      [] => ERROR "NegR: empty context!"
    | tA::l =>
      Stmt_Expression wau (EQuote (XCtx l)) (NegTerm tA)
    )
  | _ => ERROR "NegR: not a contradiction!"
  )
  );


(* todo: make these 4 rules process the boundness ??*)
(** Forall Left **)
(**
(A[t/x], l |- B)
-------------------- ForaL [(t is free for x in A)]
((Fora x A), l |- B)
**)
fun ForaL_Stmt_Expression (tA:Prop_Expression_Expression)(va:Value)(x:Variable)(d:Stmt_Expression) : Stmt_Expression =
  case d of
    (AStmt_Expression (wau, (EQuote (XCtx Atxl)), tB)) =>
  (case Atxl of
    [] => ERROR "ForaL: empty context!"
  | Atx::l =>
  (case Prop_Expression_Expression_subst va Nat.zero x tA of
    NONE => ERROR eClassSubst
  | SOME Atx' =>
  if not(Prop_Expression_Expression_eq Atx Atx') then
    ERROR "ForaL: Such substitution does not give the first formula in the context."
  else
    (Stmt_Expression wau (EQuote (XCtx ((ForaTerm (x,typeof va) tA)::l))) tB (*ForaL_prf A t x p*))
  )
  )
;



(*
val awer = ( (par (par (ForaL_Stmt_Expression,ForaL_prf))));
val ForaL = (((app o par) o par) o par) (ForaL_Stmt_Expression,ForaL_prf);
val  = app o par (_Stmt_Expression,_prf);
val  = app o par (_Stmt_Expression,_prf);
(** for parameters: **)
fun par (fs,fp) a = ((fs a),(fp a));
(** for applications: **)
fun app (fs,fp) ((s,p):Thm) = ((fs s),(fp p));
*)

(** Exists Right **)

(**
(l |- A[t/x])
------------------- [(t free for x in A)]
(l |- (Exis x A))
**)

fun ExisR_Stmt_Expression (tA:Prop_Expression Expression)(va:Value)(x:Variable)(d:Stmt_Expression) : Stmt_Expression =
  case d of
    (AStmt_Expression (wau, (EQuote (XCtx l)), Atx)) =>
  (case Prop_Expression_Expression_subst va Nat.zero x tA of
    NONE => ERROR ("ExisR: " ^ eClassSubst)
  | SOME Atx' =>
  if not(Prop_Expression_Expression_eq Atx Atx') then
    ERROR "ExisR: Such substitution does not give the derived formula."
  else
    Stmt_Expression wau (EQuote (XCtx l)) (ExisTerm (x,typeof va) tA)
  )
;


(** Forall Right **)
(**
(l |- A[y/x])
------------------- [(y is free for x in A) & (y is not free in (Fora x A),l)]
(l |- (Fora x A))
**)
fun ForaR_Stmt_Expression (tA:Prop_Expression_Expression)(y:Variable)(x:Variable)(ty:CongType)(d:Stmt_Expression) : Stmt_Expression =
  case d of
    (AStmt_Expression (wau, (EQuote (XCtx l)), tAyx)) =>
  let
    val rhs = (ForaTerm (x,ty) tA)
    val isFree_state = (isFree_cons [] (y,ty) Nat.zero)
(*
    val ss_state = (ss_cons (VClass (CEVar y)) Nat.zero x)
*)
  in
  (if (Prop_Expression_Expression_isFree isFree_state (*[] (y,ty) Nat.zero*) rhs) orelse (disj_list (map (Prop_Expression_Expression_isFree isFree_state(*[] (y,ty) Nat.zero*)) l)) then
    ERROR ("ForaR: " ^ "a free variable chosen.")
  else
    (case Prop_Expression_Expression_subst (VClass (CEVar y)) Nat.zero x tA of  (* по сути проверка, что все вхождения х свободны от y  ; used to be VClass*)
      NONE => ERROR ("ForaR: " ^ eClassSubst) (*eVarSubst*)
    | SOME tAyx' => (
      if (Prop_Expression_Expression_eq tAyx tAyx') then
        Stmt_Expression wau (EQuote (XCtx l)) rhs
      else
        ERROR "ForaR: Such substitution does not give the derived formula."
      )
    )
  )
  end
;
(*???
fun MakeMeta (ty:CongType) (t:Class_Expression) =
case ty of
|
*)
(** Exists Left **)

(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)

fun ExisL_Stmt_Expression (tA:Prop_Expression_Expression)(y:Variable)(x:Variable)(ty:CongType)(d:Stmt_Expression) : Stmt_Expression =
    case d of
      (AStmt_Expression (wau, (EQuote (XCtx tAyxl)), tB)) =>
    (case tAyxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | tAyx::l =>
    (case Prop_Expression_Expression_subst (VClass(*VClass*) (CEVar y)) Nat.zero x tA of  (** double check it! *)
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME tAyx' =>
    (case Prop_Expression_Expression_eq tAyx tAyx' of
       false => ERROR (Prop_Expression_Expression_show tAyx;Prop_Expression_Expression_show tAyx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map (Prop_Expression_Expression_isFree (isFree_cons [] (y,ty) Nat.zero)) (tB::(ExisTerm (x,ty) tA)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression wau (EQuote (XCtx ((ExisTerm (x,ty) tA)::l))) tB
    )
    )
    )
;

(** SubDef **)

fun SubDef_Stmt_Expression (A':LVariable)(B':LVariable)(x':LVariable): Stmt_Expression = (
  if (x'=A') orelse (x'=B') then
      ERROR ("SubDef: " ^ "this bound variable can't be used.")
  else
      let
        val x = (CEVar x')
        val A = (CEVar A')
        val B = (CEVar B')
      in
        Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Fora (A',OClass) (Fora (B',OClass) (Iff (Sub A B) (Fora (x',OClass) (Impl (In x A) (In x B)))))))
      end
);


(** SetDef **)
fun SetDef_Stmt_Expression (B':LVariable)(x':LVariable): Stmt_Expression = (
  if (x'=B') then
      ERROR ("SetDef: " ^ "this bound variable can't be used.")
      (* can be "x' should be not free in class B" *)
  else
      let
        val x = (CEVar x')
        val B = (CEVar B')
      in
        Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Fora (B',OClass) (Iff (Set B) (Exis (x',OClass) (In B x)))))
      end
);

(**********
(** WSelect **)
(* works both as a selector & weakening if a formula A is not found in antecedent *)

fun removeFirstOcc (A:Prop_Expression) ((XCtx c):Ctx) : Ctf_Expression =
  case c of
    [] => []
  | h::t =>
  (if Prop_Expression_eq h A then
    (XCtx t)
  else
    (XCtx (h::(removeFirstOcc A t))))
;

fun CTX_WSelect (A:Prop_Expression) (c:Ctx) : Ctf_Expression =
  A::(removeFirstOcc A c)
;

fun WSelect (A:Prop_Expression) (th:Stmt_Expression) : Stmt_Expression =
  case th of
    ((Ant, Kon), p) =>
    Stmt_Expression (CTX_WSelect A Ant) Kon (WSelect_prf p A)
;

(** Double **)
(* doubles the first position *)
fun doubleFirstPos (c:Ctx) : Ctf_Expression =
  case c of
    [] => raise (excErr "There is nothing to double!")
  | h::t => h::h::t
;

(*fun Goal_Double (g:Goal) : Goal =
((doubleFirstPos Ant), Kon)*)

fun Double (c:Stmt_Expression) : Stmt_Expression =
  case c of
    ((Ant, Kon), p) =>
    Stmt_Expression (doubleFirstPos Ant) Kon (Double_prf p)
;

fun Double_val (l : Thm list) : Thm = (
  case l of
    [t0] => (Double t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

(* double rule is useful for direct proofs
double tac is not very useful*)
fun Double_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h1::h2::l => (
      if Prop_Expression_eq h1 h2 then
        ([(h2::l, Kon)], Double_val)
      else
        raise (excErr "Double_tac: First two formulas are not equal!")
    )
  | _ => raise (excErr "Double_tac: Ctf_Expression must contain two formulas!")
  )
);

(* reduct rule is not very useful
reduct tac is useful for backwards proofs *)

fun Reduct (th:Thm) : Thm = (
  case th of
    ((Ant, Kon), p) => (
    case Ant of
      h1::h2::l => (
      if (Prop_Expression_eq h1 h2) then
        Stmt_Expression (h2::l) Kon (Reduct_prf p)
      else
        ERROR "Reduct: First two formulas are not equal!"
      )
    | _ => ERROR "Reduct: Ctf_Expression must have two formulas!"
  )
);

fun Reduct_tac_val (l:Thm list):Thm = (
  case l of
    [t0] => (Reduct t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

fun Reduct_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h::l => ([(h::h::l, Kon)], Reduct_tac_val)
    | [] => raise (excErr "Reduct_tac: Context is empty!")
  )
);

*********)



(**
Other rules
**)

val Top = FTop;
(*
val Top = FRef (AU "Top" sTop) (ref (Bot-->Bot))
*)
(** Rule: A0 **)
fun A0_Stmt_Expression (x:Variable) : Stmt_Expression = Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Exis (x,OClass) Top));

(****  used to work
fun A1 (Gamma:Ctx)(A:Prop_Expression)(B:Prop_Expression) : Thm =
  Stmt_Expression Gamma (A-->(B-->A)) (A1_prf l A B);

fun A2 (l:Ctx)(A:Prop_Expression)(B:Prop_Expression)(C:Prop_Expression) : Thm =
  Stmt_Expression l ((A-->(B-->C))-->((A-->B)-->(A-->C))) (A2_prf l A B C);

fun ANegE (l:Ctx)(A:Prop_Expression) : Thm =
  Stmt_Expression l ((Neg A)-->(A-->Bot)) cheat_prf;

fun ANegI (l:Ctx)(A:Prop_Expression) : Thm =
  Stmt_Expression l ((A-->Bot)-->(Neg A)) cheat_prf;

fun NegI (l:Ctx)(d:Thm) : Thm =
  case d of
(*    CERROR s => ERROR s |*)
  ((l,(FImpl (A, Bot))),p) =>
    Stmt_Expression l (Neg A) cheat_prf
  | _ => ERROR "Not an imp to bot."
;

fun Gen (l:Ctx)(x:CongType Variable) (phi:Prop_Expression) : Thm
  = Stmt_Expression l (Fora x phi) cheat_prf
;

fun B1(l:Ctx)(x:CongType Variable)(A:Prop_Expression)(B:Prop_Expression):Thm =
  if (Prop_Expression_isFree bovar x A) orelse (disj_list (map (Prop_Expression_isFree [] x) l)) then
    ERROR ("Bernay's rule 1: "^(Variable_toString x)^" is a free variable in A:="^(!Prop_Expression_pp A))
  else
    Stmt_Expression l ((A-->B)-->(A-->(Fora x B))) cheat_prf
;

fun B2(l:Ctx)(x:Variable)(A:Prop_Expression)(B:Prop_Expression):Thm =
  if (Prop_Expression_isFree bovar x B) orelse (disj_list (map (Prop_Expression_isFree [] x) l)) then
    ERROR ("Bernay's rule 2: "^(Variable_toString x)^" is a free variable in B:="^(!Prop_Expression_pp B))
  else
    Stmt_Expression l ((A-->B)-->((Exis x A)-->B)) cheat_prf
;

fun A12 (l:Ctx)(x:Variable)(t:Class_Expression)(A:Prop_Expression):Thm =
  case (Prop_Expression_subst t x A) of
    SOME A' => Stmt_Expression l ((Fora x A)-->A') cheat_prf
  | NONE => ERROR eClassSubst
;

fun A13 (l:Ctx)(x:Variable)(t:Class_Expression)(A:Prop_Expression):Thm =
  case (Prop_Expression_subst t x A) of
   SOME A' => Stmt_Expression l (A'-->(Exis x A)) cheat_prf
  | NONE => ERROR eClassSubst
;
*****)
(*
fun A1 (A:Prop_Expression)(B:Prop_Expression) : Thm =
  Stmt_Expression (Impl A (Impl B A));

fun A2 (A:Prop_Expression)(B:Prop_Expression)(C:Prop_Expression) : Thm =
  Stmt_Expression (Impl (Impl A (Impl B C)) );
*)

(* OLD
fun decode_ctx (t:Class_Expression) : Ctf_Expression =
  case t of
    CEncCtx G => G
  | _ => ERROR "The context cannot be decoded!"

fun decode_fm (t:Class_Expression) : Prop_Expression =
  case t of
    CEncProp_Expression f => f
  | _ => ERROR "The formula cannot be decoded!"

*)
(*(eTh, eG, eF)
      FTruth (CEnc (VTheoryTerm Fau),CEnc valG,CEnc valA) => (AStmt_Expression (Fau, (Val2VCtx [] valG), (Val2VProp_Expression [] valA)))

*)


(** Co-Necessitation holds in F **)
fun Credo_Stmt_Expression (GFPrA:Stmt_Expression) : Stmt_Expression =
  case GFPrA of
    (AStmt_Expression (th, (EQuote (XCtx l)), (EQuote FPrA))) =>
      (
      if (th = Fau) then
        (
        if (l = []) then
          case FPrA of
            FTruth stm => stm
          | _ =>  ERROR "Credo: the rule is not applicable for this formula."
        else
          ERROR "Credo: the context is not empty."
        )
      else
        ERROR "Credo: the rule works only for a complete theory F."
      )
  | _ => ERROR "Credo: delayed proof is not yet implemented"
;

(** Necessitation **)
fun Omnis_Stmt_Expression (TGA:Stmt_Expression) : Stmt_Expression =
      (AStmt_Expression (Fau, (EQuote (XCtx [])), (EQuote (FTruth TGA))))
;
(*
  case GA of
    (AStmt_Expression (Fau, G, A)) =>
      (AStmt_Expression (Fau, (XCtx []), FTruth (CEnc (VTheoryTerm Fau), CEnc (VCtx G), CEnc (VProp_Expression A))))
;
*)
fun MP_Stmt_Expression (A:Stmt_Expression)(AtoB:Stmt_Expression) : Stmt_Expression =
  case A of
    (AStmt_Expression (th, (EQuote (XCtx l1)), (EQuote FA1))) =>
  case AtoB of
    (AStmt_Expression (th1, (EQuote (XCtx l2)), (EQuote FAtoB))) =>
  if th = th1 then
  case FAtoB of
    FImpl (FA2,B) =>
    let
      val ((XCtx l), are_equal) = merge_contexts (XCtx l1) (XCtx l2) (*it just checks that they are equal*)
    in
      if are_equal then
        if (Prop_Expression_eq FA1 FA2) then
          Stmt_Expression th (EQuote (XCtx l)) (EQuote B) (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print_endl "qqqqq";
         Prop_Expression_show FA1;(*(!Prop_Expression_pp FA1)*)
          print_endl "wwwww";
         Prop_Expression_show FA2;
          ERROR ("MP: antecedental formula"^" is different from "^".")
        )
      else (
        Stmt_Expression_show A;
        Stmt_Expression_show AtoB;
        ERROR "MP: contexts do not coincide."
      )
    end
  | _ => ERROR "MP: not even an implication."
  else ERROR "MP: different theories."
;

(** Definition of equivalence:
|-(((A-->B)/\(B-->A))-->(A<->B))/\((A<->B)-->((A-->B)/\(B-->A)))
**)

fun IffDef_Stmt_Expression (A:Prop_Expression)(B:Prop_Expression) : Stmt_Expression = (
  Stmt_Expression Fau (EQuote (XCtx []))
  (EQuote ((((A-->B)/\(B-->A))-->(A<->B))/\((A<->B)-->((A-->B)/\(B-->A)))))
);


(**
|-(A-->B)      |-(B-->A)
------------------------IffI(inference rule is to be implemented)
|-(A<->B)
**)

(*
fun IffI (AtoB:Thm)(BtoA:Thm) : Thm =
  case AtoB of
    ((l1, FAtoB), p1) =>
  case FAtoB of
    FImpl (FA2,B) =>

  case AtoB of
    ((l2, FBtoA), p2) =>
  case FAtoB of
    FImpl (FA2,B) =>
    let
      val (l, flag) = merge_contexts l1 l2
    in
      if (Prop_Expression_eq FA1 FA2) andalso flag then
        Stmt_Expression l B (MP_prf (proof A) (proof AtoB))
      else
        ERROR "MP2"
    end
  | _ => ERROR "MP1"
;
*)

(* forall A: forall B: (A=B <-> ((A ⊆ B)/\(B ⊆ A)) ) *)
fun EqDef_Stmt_Expression (A':LVariable) (B': LVariable) : Stmt_Expression = (
  let
    val A = CEVar A'
    val B = CEVar B'
  in
    Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Fora (A',OClass) (Fora (B',OClass) (Eq A B <-> ((Sub A B)/\(Sub B A)) ))))
  end
);



(*

3)  (W in {W|phi}) -> phi
    (W set)/\(phi) -> (W in {W|phi})

{W|phi}[x/W] := ? {W|phi}. Good.

2) {x|phi[x/W]} = {W|phi} (if x is not free in phi)

{x|phi}[x/W]
Class (Bind W phi)
Class: LBoundProp_Expression -> Prop_Expression
Forall: LBoundProp_Expression -> Prop_Expression

(Bind W phi)[x/W] = (Bind W phi)[]
(Bind W phi)[x/Q] = (Bind W phi[x/Q])

1) ( (W in {W|phi}) <-> ((W set)/\(phi)) )


{x|phi[x/W]}={y|phi[y/W]} (if both x and y are not free in phi)
            ={W|phi[W/W]}
            ={W|phi}

((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )

*)
(* for pair:
phi ==  (W=A)\/(W=B)
(x=A)\/(x=B)
(Y=A)\/(Y=B)

(A=A)\/(A=B)
What prevents Y to be A???
*)
(*|-forall W: P
 -------------
 |- P[Y/W]
*)

(* forall Y: P[Y/W] *)

(* forall Y : (((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )[Y/W]) *)
(* forall Y : ((W in {x|phi[x/W]}) <-> ((Y set)/\(phi[Y/W])) ) *)
(*
fun ComprAx (phi:Prop_Expression)(Y':LVariable)(x':LVariable)(W':LVariable) : Thm =
  let
    val Y = CEVar Y';
    val x = CEVar x';
    val W = CEVar W';
    val phixW_opt = Prop_Expression_subst x W' phi
    val phiYW_opt = Prop_Expression_subst Y W' phi
    val phixW = case phixW_opt of SOME f => f | NONE => (raise (excErr "CComprAx: subst1"))
    val phiYW = case phiYW_opt of SOME f => f | NONE => (raise (excErr "CComprAx: subst2"))
    val _ = if (isFree [] Y' phi) then raise (excErr ("'Y' should not be free in 'phi'")) else ()
    val _ = if (isFree [] Y' phixW) then raise (excErr ("'Y' should not be free in 'phi[x/W]'")) else ()
    val f = (Fora Y' (Iff (In Y (Class x' phixW)) (And (Set Y) phiYW)))
  in
    Stmt_Expression [] f (ComprAx_prf phi Y' x' W')
  end
;
*)
(******
fun isWff ... = ... ;

No need for such function, since variable with the same name, but different type are avoided.

It is assumed, that the user knows what he wants.
***)


(** (W in {W|phi}) <-> ((W set)/\(phi)) **)
(*fun ComprAx_Stmt_Expression (W':LVariable)(phi:Prop_Expression) : Stmt_Expression =*)
fun ComprAx_Stmt_Expression (bphi:Prop_Expression LBound) : Stmt_Expression =
  case bphi of
    LBind (W', phi) =>
  let
    val W = CEVar W';
    val f = (Iff (In W (CKappa bphi)) (And (Set W) phi))
  in
    Stmt_Expression Fau (EQuote (XCtx [])) (EQuote f)
  end
;

(** ((phi) -> ((W set) ->(W in {W|phi})) **)


(** ({W|phi} subset V) **)
(** ((W in {W|phi}) -> phi) **)
(** (phi -> (V subset {W|phi}) **)
(*fun ComprAx' (W':LVariable)(phi:Prop_Expression) : Thm =
  let
    val W = CEVar W';
    val f = (Iff (In W (Class W' phi)) (And (Set W) phi))
  in
    Stmt_Expression (XCtx []) f (ComprAx_prf W' phi)
  end
;*)

(** Rule: EpsIndAx **)
fun EpsIndAx_Stmt_Expression (K:Class_Expression) : Stmt_Expression =
  Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Impl (Sub (Power K) K) (Sub Sets K)))
;

(** Rule: PowSetAx **)
fun PowSetAx_Stmt_Expression (A:Class_Expression) : Stmt_Expression =
  Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Impl (Set A) (Set (Power A))))
;

(** Rule: PowDef **)
fun PowDef_Stmt_Expression (v:LVariable)(K:Class_Expression) : Stmt_Expression =
(*   (Class_Expression_isFree bovar v K)  ->  ((v.K) constant expression)
sic! it may be enough, but is not computabely or even , since
((v.K) constant) <-> exists (z.(forall v.(z=K))) ??
 forall v : (K unique).

 We have lots of unspecified classes, just because (t exists) <-> T, by construction.


*)
  if (Class_Expression_isFree (isFree_cons [] (v,OClass) Nat.zero) K) then
    ERROR "PowDef: variable should be fresh"
  else
    Stmt_Expression Fau (EQuote (XCtx [])) (EQuote (Eq (Power K) (Class v (Sub (CEVar v) K))))
;


(*** END OF RULES ***)




(* ":>" is needed here to avoid the fatal direct access to the type "Thm" *)
(*
signature THMS =
sig
  structure ThmWithoutPrf:ThmWithoutPrf
  structure ThmWithPrf:ThmWithPrf
end
  (*
  val q:Thm = (([],Top), PCheat_prf ([],Bot));
  *)

structure THMS:>THMS =
struct
...
end
; (*THMS*)
open THMS;

*)

(**** TODO! WIP, UNCOMMENT
structure ThmWithoutPrf:>ThmWithoutPrf =
struct
  type Thm = Stmt_Expression

  (** Getters **)
  fun Stmt_Expression (t:Thm): Stmt_Expression = t;

  (** Inference rules **)

  val cheat = cheat_Stmt_Expression;
  val Weakening = Weakening_Stmt_Expression;
  val Weak = Weak_Stmt_Expression;
  val InCtx = InCtx_Stmt_Expression;
  val Ident = Ident_Stmt_Expression;
  val Cut = Cut_Stmt_Expression;
  val ImplL = ImplL_Stmt_Expression;
  val ImplR : Thm->Thm = ImplR_Stmt_Expression;
  val Or1R = Or1R_Stmt_Expression;
  val Or2R = Or2R_Stmt_Expression;
  val OrL = OrL_Stmt_Expression;
  val And1L = And1L_Stmt_Expression;
  val And2L = And2L_Stmt_Expression;
  val AndR = raise (exc "wiwiwi")(*AndR_Stmt_Expression*); (** WIP UNFINISHED **)

  val NegL = NegL_Stmt_Expression;
  val NegR = NegR_Stmt_Expression;
  (*val ForaL = ForaL_Stmt_Expression;*)
  (*val ForaL = ForaL_Stmt_Expression; *)
  val ForaL = ForaL_Stmt_Expression;
  val ExisR = ExisR_Stmt_Expression;
  val ForaR = ForaR_Stmt_Expression;
  val ExisL = ExisL_Stmt_Expression;
  val SubDef = SubDef_Stmt_Expression;
  val SetDef = SetDef_Stmt_Expression;

  val A0 = A0_Stmt_Expression;
  val MP = MP_Stmt_Expression;
  (* val MP = MP_Stmt_Expression; *)
  val IffDef = IffDef_Stmt_Expression;
  val EqDef = EqDef_Stmt_Expression;
  val ComprAx = ComprAx_Stmt_Expression;
  val EpsIndAx = EpsIndAx_Stmt_Expression;
  val PowSetAx = PowSetAx_Stmt_Expression;
  val PowDef = PowDef_Stmt_Expression;

  fun show_proof (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt_Expression_show th);
  fun prf_show (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt_Expression_show th);
end
;
****)
structure ThmWithPrf:>ThmWithPrf =
struct
  (*local open ThmWithoutPrf in *)
  (*datatype Thm = datatype ThmWithoutPrf.Thm*)
  (*type Thm = ThmWithoutPrf.Thm;*)
  type Thm = Stmt_Expression * Prf

  fun Stmt_Expression (t:Thm): Stmt_Expression =
    case t of
      (S, P) => S
  ;
  fun prf (t:Thm): Prf =
    case t of
      (S, P) => P
  (*|    _   => raise (excErr "proof: No Proof!") *)
  ;

  fun Thm_show th = Stmt_Expression_show (Stmt_Expression th);

    (** Inference rules **)

  (** Auxillary functions for pairing proofs and statements **)
  (** for parameters: **)
  fun par (fs,fp) a = ((fs a),(fp a));
  fun par2 (fs,fp) a1 a2 = ((fs a1 a2),(fp a1 a2));
  fun par3 (fs,fp) a1 a2 a3 = ((fs a1 a2 a3),(fp a1 a2 a3));
  (** for applications: **)
  fun app (fs,fp) ((s,p):Thm) = ((fs s),(fp p));
  (*fun app4 (fs,fp) ((s,p):Thm) = ((fs a1 a2 a3 s),(fp p)); NO, IDEA IS FUTILE*)

  fun cheat wau l f : Thm = (cheat_Stmt_Expression wau l f, cheat_prf wau l f);
  val Weakening = app o par (Weakening_Stmt_Expression,Weakening_prf);
  val Weak = app o par (Weak_Stmt_Expression,Weak_prf);
  val InCtx = app o par (InCtx_Stmt_Expression,InCtx_prf);

  val Credo : Thm -> Thm = app (Credo_Stmt_Expression, Credo_prf);
  val Omnis : Thm -> Thm = app (Omnis_Stmt_Expression, Omnis_prf);

  val Ident = par2 (Ident_Stmt_Expression , Ident_prf );
  val Cut = app o app (Cut_Stmt_Expression,Cut_prf);
  val ImplL = app o app (ImplL_Stmt_Expression,ImplL_prf);
  val ImplR : Thm->Thm = app (ImplR_Stmt_Expression,ImplR_prf);
  val Or1R = app o par (Or1R_Stmt_Expression,Or1R_prf);
  val Or2R = app o par (Or2R_Stmt_Expression,Or2R_prf);
  val OrL = app o app (OrL_Stmt_Expression,OrL_prf);
  val And1L = app o par (And1L_Stmt_Expression,And1L_prf);
  val And2L = app o par (And2L_Stmt_Expression,And2L_prf);
  val AndR = app o app (AndR_Stmt_Expression,AndR_prf);
  val NegL = app o par (NegL_Stmt_Expression,NegL_prf);
  val NegR = app (NegR_Stmt_Expression,NegR_prf);
  (*val ForaL =  par3 (ForaL_Stmt_Expression,ForaL_prf);*)
  (*fun ForaL A t x (s,p) = (ForaL_Stmt_Expression A t x s, ForaL_prf A t x p);*)
  fun ForaL A va x : Thm -> Thm = app (ForaL_Stmt_Expression A va x, ForaL_prf A va x);
  fun ExisR A va x : Thm -> Thm = app (ExisR_Stmt_Expression A va x, ExisR_prf A va x);
  fun ForaR A y x ty : Thm -> Thm = app (ForaR_Stmt_Expression A y x ty, ForaR_prf A y x ty);
  fun ExisL A y x ty : Thm -> Thm = app (ExisL_Stmt_Expression A y x ty, ExisL_prf A y x ty);
  fun SubDef A' B' x' : Thm = (SubDef_Stmt_Expression A' B' x', SubDef_prf A' B' x');
  fun SetDef B' x' : Thm = (SetDef_Stmt_Expression B' x', SetDef_prf B' x');

  fun A0 (x:Variable) : Thm = (A0_Stmt_Expression x, A0_prf x);
  val MP = app o app (MP_Stmt_Expression,MP_prf);
  (* fun MP ((s1,p1):Thm) ((s2,p2):Thm) : Thm = (MP_Stmt_Expression s1 s2, MP_prf p1 p2); *)
  fun IffDef (A:Prop_Expression)(B:Prop_Expression) : Thm = (IffDef_Stmt_Expression A B, IffDef_prf A B)
  fun EqDef (A':LVariable) (B':LVariable) : Thm = (EqDef_Stmt_Expression A' B', EqDef_prf A' B')
  fun ComprAx (bphi:Prop_Expression LBound) : Thm = (ComprAx_Stmt_Expression bphi, ComprAx_prf bphi)
  fun EpsIndAx (K:Class_Expression) : Thm = (EpsIndAx_Stmt_Expression K, EpsIndAx_prf K);
  fun PowSetAx (A:Class_Expression) : Thm = (PowSetAx_Stmt_Expression A, PowSetAx_prf A);
  (*|  PPowSetAx_prf of Class_Expression (* (A set) -> (Pow(A))*)*)
  fun PowDef (v: LVariable) (K:Class_Expression) : Thm = (PowDef_Stmt_Expression v K, PowDef_prf v K);




  (** Derivation of the statement using only proof class. **)
  (* derivation *)
  fun derive (p:Prf) : Stmt_Expression =
    case p of
      PCheat_prf (AStmt_Expression (wau, l, f)) => (print_endl "cheater"; cheat_Stmt_Expression wau l f) (*raise (excErr "PCheat_prf")*)
    | PWeakening_prf (A,p1) => Weakening_Stmt_Expression A (derive p1)
    | PWeak_prf      (l,p1) => Weak_Stmt_Expression      l (derive p1)
    | PInCtx_prf     (l,p1) => InCtx_Stmt_Expression     l (derive p1)
    | PA0_prf v => A0_Stmt_Expression v
  (*
    | CA1_prf (c,f1,f2) => A1_Stmt_Expression c f1 f2 (* Ctf_Expression * Prop_Expression * Prop_Expression*)
    | CA2_prf (c,f1,f2,f3) => A2_Stmt_Expression c f1 f2 f3 (* Ctf_Expression * Prop_Expression * Prop_Expression * Prop_Expression*)
  *)
    | PCredo_prf     (p1) => Credo_Stmt_Expression (derive p1)
    | POmnis_prf     (p1) => Omnis_Stmt_Expression (derive p1)

    | PMP_prf (p1,p2) => MP_Stmt_Expression (derive p1) (derive p2)
    | PIdent_prf (th,a) => Ident_Stmt_Expression th a
    | PCut_prf (p1, p2) => Cut_Stmt_Expression (derive p1) (derive p2)
    | PImplL_prf (p1, p2) => ImplL_Stmt_Expression (derive p1) (derive p2)
    | PImplR_prf p => ImplR_Stmt_Expression (derive p)

    | PAnd1L_prf (f,p) => And1L_Stmt_Expression f (derive p)
    | PAnd2L_prf (f,p) => And2L_Stmt_Expression f (derive p)
    | PAndR_prf (p1,p2) => AndR_Stmt_Expression (derive p1) (derive p2)

    | POr1R_prf (f,p)   => Or1R_Stmt_Expression f (derive p)
    | POr2R_prf (f,p)   => Or2R_Stmt_Expression f (derive p)
    | POrL_prf  (p1,p2) => OrL_Stmt_Expression  (derive p1) (derive p2)

    | PNegR_prf  p    => NegR_Stmt_Expression (derive p)
    | PNegL_prf (f,p) => NegL_Stmt_Expression f (derive p)

    | PForaL_prf (A,va,x,p) => ForaL_Stmt_Expression A va x (derive p)
    | PExisR_prf (A,va,x,p) => ExisR_Stmt_Expression A va x (derive p)
    | PForaR_prf (A,y,x,ty,p) => ForaR_Stmt_Expression A y x ty (derive p)
    | PExisL_prf (A,y,x,ty,p) => ExisL_Stmt_Expression A y x ty (derive p)
    (** Axioms **)
    |  PComprAx_prf bphi => ComprAx_Stmt_Expression bphi
    | PEpsIndAx_prf K        => EpsIndAx_Stmt_Expression K
    | PPowSetAx_prf A        => PowSetAx_Stmt_Expression A

    (** Definitions **)
    | PEqDef_prf   (x,y) => EqDef_Stmt_Expression x y
    | PIffDef_prf  (A,B) => IffDef_Stmt_Expression A B
    | PSetDef_prf  (B,x) => SetDef_Stmt_Expression B x  (* forall B: ( (B set) <-> exists x: x in B) *)
    (* only if x is not free in B !!! *)
    | PSubDef_prf (A,B,x) => SubDef_Stmt_Expression A B x
    | PPowDef_prf (v,K) => PowDef_Stmt_Expression v K  (* Pow K = Class v (Sub v K) *)
  ;


  (** NEW DEFINITION OF "check": **)
  fun check (p:Prf) : Thm = (derive p, p);

  (** OLD DEFINITION OF "check": **)
  fun slow_check (p:Prf) : Thm =
    case p of
      PCheat_prf (AStmt_Expression (Fau, l, A)) => (print_endl "cheater"; cheat Fau l A) (*raise (excErr "PCheat_prf")*)
    | PWeakening_prf (A,p1) => Weakening A (check p1)
    | PWeak_prf      (l,p1) => Weak      l (check p1)
    | PInCtx_prf     (l,p1) => InCtx     l (check p1)
    | PA0_prf v => A0 v

    | POmnis_prf p1 => Omnis (check p1)
    | PCredo_prf p1 => Credo (check p1)

  (*
    | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctf_Expression * Prop_Expression * Prop_Expression*)
    | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctf_Expression * Prop_Expression * Prop_Expression * Prop_Expression*)
  *)
    | PMP_prf (p1,p2) => MP (check p1) (check p2)
    | PIdent_prf (th,a) => Ident th a
    | PCut_prf (p1, p2) => Cut (check p1) (check p2)
    | PImplL_prf (p1, p2) => ImplL (check p1) (check p2)
    | PImplR_prf p => ImplR (check p)

    | PAnd1L_prf (f,p) => And1L f (check p)
    | PAnd2L_prf (f,p) => And2L f (check p)
    | PAndR_prf (p1,p2) => AndR (check p1) (check p2)

    | POr1R_prf (f,p)   => Or1R f (check p)
    | POr2R_prf (f,p)   => Or2R f (check p)
    | POrL_prf  (p1,p2) => OrL  (check p1) (check p2)

    | PNegR_prf  p    => NegR (check p)
    | PNegL_prf (f,p) => NegL f (check p)

    | PForaL_prf (A,va,x,p) => ForaL A va x (check p)
    | PExisR_prf (A,va,x,p) => ExisR A va x (check p)
    | PForaR_prf (A,y,x,ty,p) => ForaR A y x ty (check p)
    | PExisL_prf (A,y,x,ty,p) => ExisL A y x ty (check p)
    (** Axioms **)
    |  PComprAx_prf bphi => ComprAx bphi
    | PEpsIndAx_prf K        => EpsIndAx K
    | PPowSetAx_prf A        => PowSetAx A

    (** Definitions **)
    | PEqDef_prf   (x,y) => EqDef x y
    | PIffDef_prf  (A,B) => IffDef A B
    | PSetDef_prf   (B,x) => SetDef   B x  (* forall B: ( (B set) <-> exists x: x in B) *)
    | PSubDef_prf (A,B,x) => SubDef A B x
    | PPowDef_prf (v,K) => PowDef v K  (* Pow K = Class v (Sub v K) *)
  ;


fun prev_proofs (p:Prf) : Prf list =
  case p of
    PCheat_prf (AStmt_Expression (Fau, l,A)) => []
  | PWeakening_prf (A, p1) => [p1]
  | PWeak_prf      (l, p1) => [p1]
  | PInCtx_prf     (l, p1) => [p1]

  | PCredo_prf     (p1) => [p1]
  | POmnis_prf     (p1) => [p1]

  | PA0_prf v => []
  | PMP_prf (p1,p2) => [p1, p2]
  | PIdent_prf a => []
  | PCut_prf (p1, p2) => [p1, p2]
  | PImplL_prf (p1, p2) => [p1, p2]
  | PImplR_prf p => [p]

  | PAnd1L_prf (f,p) => [p]
  | PAnd2L_prf (f,p) => [p]
  | PAndR_prf (p1,p2) => [p1, p2]

  | POr1R_prf (f,p)   => [p]
  | POr2R_prf (f,p)   => [p]
  | POrL_prf  (p1,p2) => [p1, p2]

  | PNegR_prf  p    => [p]
  | PNegL_prf (f,p) => [p]

  | PForaL_prf (A,va,x,p) => [p]
  | PExisR_prf (A,va,x,p) => [p]
  | PForaR_prf (A,y,x,ty,p) => [p]
  | PExisL_prf (A,y,x,ty,p) => [p]
  (** Axioms **)
  |  PComprAx_prf bphi => []
  | PEpsIndAx_prf K        => []
  | PPowSetAx_prf A        => []

  (** Definitions **)
  | PEqDef_prf    (s,t) => []
  | PIffDef_prf   (A,B) => []
  | PSetDef_prf   (B,x) => []
  | PSubDef_prf (A,B,x) => []
  | PPowDef_prf   (v,K) => []
;

(* old
fun Thm_toPrf (thm:Thm) : Prf =
  case thm of
    (*CERROR s => raise (excErr ("Thm.prf: "^s))*)
  (st,pr) => pr
;
*)

(*val li : Prf ref;*)

fun linearize (n:int) (p:Prf) : (int*Prf) list = (
  (n,p)::(List.concat (map (linearize (n+1)) (prev_proofs p)))
);

fun prf_show' (t:Thm) = (
 (*
 Thm_show t;
 map (prf_show' o check) (prev_proofs (Thm.prf t));
 *)
 ()
)
;

fun print_line_of_proof (n:int) (p:Prf) : unit = (
  print (concat (List.tabulate (n, fn _ => "|")));
  (*print "*";*)
  (Thm_show o check) p;
  ()
);

fun prf_show (th:Thm) = (
 (*li := [];*)
 (*prf_show' t*)
 let
   val li = (linearize 0 (prf th));
 in
   map (fn (n,p) => print_line_of_proof n p) (List.rev li)
 end;
 ()
)
;

(** Everything connected with various printings of Theorems & Proofs **)

fun calcPlusT (acc:int) (p:Prf) (ln:int)
  (ForaL_f: (Prop_Expression Expression) -> Value -> Variable -> Thm -> Thm) A (va:Value) x =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaL_f A va x oldthm)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
and calcPlusV (acc:int) (p:Prf) (ln:int)
  (ForaR_f: (Prop_Expression Expression) -> Variable -> Variable -> CongType -> Thm -> Thm) A (y: Variable) x ty =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaR_f A y x ty oldthm)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
and checkPlus (acc:int) (p:Prf) (ln:int): Thm * ((int * Thm * int) list) =
  case p of
    PCheat_prf (AStmt_Expression (Fau, l, A))  => raise (excErr "checkPlus: ")
  | PA0_prf l => raise (excErr "checkPlus: ")
(*  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctf_Expression * Prop_Expression * Prop_Expression*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctf_Expression * Prop_Expression * Prop_Expression * Prop_Expression*)
  | PMP_prf (t1,t2) => MP (checkPlus (acc+1) t1) (checkPlus (acc+1) t2)(*Thm * Thm*)
*)
  | PIdent_prf (th,a) => (Ident th a, [])
(*
  | PCut_prf (p1, p2) => Cut (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
  | PImplL_prf (p1, p2) => ImplL (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
*)
  | PImplR_prf p =>
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = ImplR oldthm
    in (newthm, (acc,oldthm, oldln+ln+1)::h) end
  | PAnd1L_prf (f,p) => raise (excErr "checkPlus: ")
  | PAnd2L_prf (f,p) => raise (excErr "checkPlus: ")
  | PAndR_prf (p1,p2) => raise (excErr "checkPlus: ")

  | POr1R_prf (f,p) => raise (excErr "checkPlus: ")
  | POr2R_prf (f,p) => raise (excErr "checkPlus: ")
  | POrL_prf (p1,p2) => raise (excErr "checkPlus: ")

  | PNegR_prf p => raise (excErr "checkPlus: ")
  | PNegL_prf (f,p) => raise (excErr "checkPlus: ")

  | PForaL_prf (A,va,x,p) => (calcPlusT acc p ln ForaL A va x)
  | PExisR_prf (A,va,x,p) => (calcPlusT acc p ln ExisR A va x)
  | PForaR_prf (A,y,x,ty,p) => (calcPlusV acc p ln ForaR A y x ty)
  | PExisL_prf (A,y,x,ty,p) => (calcPlusV acc p ln ExisL A y x ty)
  | _ => raise (excErr "checkPlus _")
;

(*List.last ((0,oldthm,0)::h)*)
      (*List.hd (List.concat [h, [(0,oldthm,0)]])*)
(* of Stmt_Expression * Prf *)
(* for printing purposes *)
datatype PrePrint =
  CStage of int * Stmt_Expression (* уровень сложенности и выражение*)
;

fun repeat f n x =
  case n of
    0 => x
  | n => repeat f (n-1) (f x)
;



fun show_proof shen_test_thm : unit =
  let
    val shen_prf:Prf = (prf shen_test_thm);
    val (tmp_th, li) = (checkPlus 0 shen_prf 0);
    val li = (0,tmp_th, (length li)+1)::li; (* List.concat [li , [(0,tmp_th)]];*)
    val li = List.rev li;
    val m = (map (fn (i,t,ln) =>
      let
        val _ = print ((Int.toString ln)^(repeat (fn y => y^"|") (i+1) "\t"))
      in
        Thm_show t
      end
    ) li) in
  ()
  end
;

end
;

structure Thm = struct
  open ThmWithPrf;
end;

open Thm;

(* some additional pretty printing, because it was not possible to define beforehand *)
fun Thm_upp (A:Thm) : string =
  Stmt_Expression_upp pp_init (Thm.Stmt_Expression A)
;
val  Thm_pp = ref  Thm_upp;
(* show theorem *)
fun Thm_show (te:Thm) = print_endl (!Thm_pp te);

val Ded = ImplR;




(*** Backward rules (aka Tactics) ***)
(** Tactics **)
type Goal         = Stmt_Expression (*Prop_Expression list * Prop_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)

(**** EXTENSION BY DEFINITIONS ****)
(** definitions of classes **)
(*
fun define_class (t:NewClass_Expression) (u:Class) =
PROVED (Fora x (In x t <--> In x u))
*)
(** definitions of formulas **)


(** Basic tactics **)
(*
type Goal         = Stmt_Expression (*Prop_Expression list * Prop_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation
*)
(* e : Tactic -> Proof *)

fun err_tac_result (s:string) : Goal list * Validation =
  ([], fn _ => ERROR s)

(* reminder:
(** Rule: cheat **)
fun cheat_Stmt_Expression wau l f = Stmt_Expression wau l f;
fun cheat l A : Thm = (cheat_Stmt_Expression wau l f, cheat_prf wau l f);
*)

(** Cheat_tac **)
(*fun cheat_val (g:Goal) : Validation = (fn x => cheat (fst g) (snd g));*)
fun cheat_val ((AStmt_Expression (th,tga,f)):Goal) : Validation = (fn _ => cheat th tga f);
val cheat_tac : Tactic = (fn (g:Goal) => ([], cheat_val g));

(** Exact_tac **)
fun exact_val (th:Thm) : Validation = (fn _(*tl*) => th);
fun exact_tac (th:Thm) (g:Goal) : Goal list * Validation = ([], exact_val th);

(** Ident_tac **)
(*
fun Ident_tac_va (x:Thm list) : Thm =
  case x of
    [] => ImplR t0
  | _ => ERROR "validation error"
*)

fun Ident_tac ((AStmt_Expression (th,(EQuote (XCtx c)),tf)):Goal) : Goal list * Validation =
  if Prop_Expression_Expression_eq tf (hd c) then
    ([],
      (
        fn (l:Thm list) =>
          case l of
            [] => (Ident th tf)
          | _  => (ERROR "validation error")
      )
    )
  else
    (err_tac_result "Ident_tac: Goal !")

(** Cut_tac A n**)
val Cut_tac_val : Validation = (
  fn (l:Thm list) => (
   case l of
     [t1,t2] => Cut t1 t2
   | _       => (ERROR "validation error")
  )
);

fun Cut_tac (tA:Prop_Expression Expression) (n:int) (g:Goal) : Goal list * Validation = (
  case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), tKon)) => (
    ([(AStmt_Expression (th, (EQuote (XCtx (List.take (Ant,n)))), tA)),
      (AStmt_Expression (th, (EQuote (XCtx (List.drop (Ant,n)))), tKon))]
      , Cut_tac_val)
  )
);

(** ImplR_tac **)
val ImplR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ImplR t0
    | _    => (ERROR "validation error")
  )
);

fun ImplR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Kon))) => (
    case Kon of
      FImpl (X,Y) => ([(AStmt_Expression (th,(EQuote (XCtx ((EQuote X)::Ant))), (EQuote Y)))], ImplR_tac_val)
    | _ => raise (excErr "ImplR_tac: Formula is not an implication!")
  )
);
(** NegL_tac **)
fun NegL_tac_val (tKon:Prop_Expression Expression): Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegL tKon t0
    | _    => (ERROR "validation error")
  )
);

fun NegL_tac (g:Goal) : Goal list * Validation = (
  case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), tKon)) => (
    case Ant of
      []   => raise (excErr "NegL_tac: Ctf_Expression is empty!")
    | (EQuote h)::t => (
      case h of
        FNeg (X) => ([(AStmt_Expression (th, (EQuote (XCtx t)),(EQuote X)))], NegL_tac_val tKon)
      | _        => raise (excErr "NegL_tac: Formula is not a negation!")
    )
  )
);

(** NegR_tac **)
val NegR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegR t0
    | _    => (ERROR "validation error")
  )
);

fun NegR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Kon))) => (
    case Kon of
      FNeg (X) => ([(AStmt_Expression (th, (EQuote (XCtx ((EQuote X)::Ant))), (EQuote Bot)))], NegR_tac_val)
    | _ => raise (excErr "NegR_tac: Formula is not a negation!")
  )
);

(** ForaR_tac **)
(* "intro y." *)
(*fun ForaR (d:Thm) (A:Prop_Expression) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | ((l,f),p) =>
  (if (Prop_Expression_isFree [] y (Fora x A)) orelse (disj_list (map (Prop_Expression_isFree [] y) l)) then
    ERROR ("ForaR: a free variable chosen.")
  else
    (case Prop_Expression_subst (CEVar y) x A of
      NONE => ERROR eClassSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED l (if (Prop_Expression_eq f Atx) then (Fora x A) else f) (ForaR_prf p A y x))
    )
  )*)
fun ForaR_tac_val (A:Prop_Expression Expression)(y:Variable)(x:Variable)(ty:CongType) : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => ForaR A y x ty th
    | _ => (ERROR "validation error")
  )
);

(*
Ant |- Kon
Kon = Fora (x, A)

*)
(*
   todo: make smarter tactic, where A may be given.
   todo: check code
*)
fun ForaR_tac (y:Variable)(*(ty:CongType)*)(g:Goal) : Goal list * Validation = (
  case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Kon))) =>
  (case Kon of
    FFora (ty,(LBind (x,A))) =>
  (
  if (disj_list (map (Prop_Expression_Expression_isFree (isFree_cons [] (y,ty) Nat.zero)) ((EQuote (Fora (x,ty) A))(*is it necessary?yes!*)::Ant))) then
    raise (excErr "ForaR_tac: a free variable chosen.")
  else
    case (Prop_Expression_subst (VClass(*VClass*) (CEVar y)) Nat.zero x A) of
      NONE => (raise (excErr "ForaR_tac: such substitution is not possible!"))
    | SOME Ayx =>
      let val newgoal = (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Ayx))) in (
      Stmt_Expression_show newgoal;
      ([newgoal], (ForaR_tac_val (EQuote A) y x ty))
      ) end
  )
  | _ => (raise (excErr "ForaR_tac: Formula is not a quantification!"))
  )
);

(** ExisL_tac **)
(*
fun ExisL (d:Thm) (A:Prop_Expression) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | ((l,f),p) =>
  (if (Prop_Expression_isFree (isFree_cons [] (y,ty) Nat.zero) (Exis x A)) orelse (disj_list (map (Prop_Expression_isFree [] y Nat.zero) l)) then
    ERROR ("ExisL: a free variable chosen.")
  else
    (case Prop_Expression_subst (CEVar y) x A of
      NONE => ERROR eClassSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED (replaceFirst Atx (Exis x A) l) f (ExisL_prf p A y x))
    )
  )
*)

(*TODO!!!*)

fun ExisL_tac_val (tA:Prop_Expression Expression)(y:Variable)(x:Variable)(ty:CongType) : Validation = (
      fn (l:Thm list) =>
   (case l of
     [th] => ExisL tA y x ty th
   | _ => (ERROR "validation error"))
);

(*old:
fun findFirstExis (c:Ctx) : (Variable * Prop_Expression) option =
  case c of
    [] => NONE
  | (FExis Y)::t => SOME Y
  | F::t =>
     (findFirstExis t)
;

fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstExis Ant) of
    NONE => raise (excErr "ExisL_tac: quantifier not found")
  | SOME (x,A) =>
(
  let val Ayx = A in
  if (disj_list (map (Prop_Expression_isFree [] y Nat.zero) (Kon::(Exis x A)::Ant))) then
    raise (excErr "ExisL_tac: a free variable chosen.")
  else
      case (Prop_Expression_subst (CEVar y) x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Exis x A) Atx Ant) of
          NONE => raise (excErr "ExisL_tac: Formula not found")
          (*WIP*) (*ERROR eProp_ExpressionNotFound*) (*this will never be raised*)
        | SOME newctx =>
      ([(newctx, Kon)], (ExisL_tac_val A y x))
      )
  end
)
  )
);
*)
(*****RECALL:
(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)
fun ExisL (d:Thm) (A:Prop_Expression) (y:Variable) (x:Variable) : Thm =
    case d of
      ((Ayxl,B),p) =>
    (case Ayxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | Ayx::l =>
    (case Prop_Expression_subst (CEVar y) x A of
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME Ayx' =>
    (case Prop_Expression_eq Ayx Ayx' of
       false => ERROR (Prop_Expression_show Ayx;Prop_Expression_show Ayx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map (Prop_Expression_isFree [] y Nat.zero) (B::(Exis x A)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression ((Exis x A)::l) B (ExisL_prf p A y x)
    )
    )
    )
;
****)

(**
TODO LATER:
A function from CongType to a constructor of variables of the corresponding type.
OClass |-> VClass o CEVar
OClass |-> VClass o CV

Maybe to meta-something, like MetaProp_Expression?
|->
Maybe variables actually ARE MetaSomething?

Moreover, they are proper subset of MetaSomething?
**)

fun ExisL_tac (y: Variable)(g:Goal) : Goal list * Validation =
  (case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote B))) =>
  (case Ant of
    [] => raise (excErr "ExisL_tac: quantifier not found")
  | (EQuote ExA)::l =>
  (case ExA of
    FExis (ty,(LBind (x,A))) =>
  (
  if (disj_list (map (Prop_Expression_Expression_isFree (isFree_cons [] (y,ty) Nat.zero)) ((EQuote B)::(EQuote ExA)::l))) then
    raise (excErr "ExisL_tac: a free variable chosen!")
  else
      case (Prop_Expression_subst (VClass(*VClass*) (CEVar y)) Nat.zero x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Ayx => (
      let val newgoal = (AStmt_Expression (th, (EQuote (XCtx ((EQuote Ayx)::l))), (EQuote B))) in (
      Stmt_Expression_show newgoal;
      ([newgoal], (ExisL_tac_val (EQuote A) y x ty))
      ) end
  ))
  | _ => (raise (excErr "ExisL_tac: formula in the context does not start with exists"))
  )
  )
  );


(** ForaL_tac **)
fun ForaL_tac_val (tA:Prop_Expression Expression)(va:Value)(x:Variable) : Validation = (
  fn (l:Thm list) =>
   (case l of
     [th] => ForaL tA va x th
   | _ => (ERROR "validation error"))
  );

(* old:
fun findFirstFora (c:Ctx) : (Variable * Prop_Expression) option =
  case c of
    [] => NONE
  | (FFora Y)::t => SOME Y
  | F::t =>
     (findFirstFora t);

fun ForaL_tac (t:Class)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstFora Ant) of
    NONE => raise (excErr "ForaL_tac: NONE1")
  | SOME (x,A) =>
(
  let
(*    val A = (Prop_Expression_mk_name CFree x A)*)
    val Atx_opt = (Prop_Expression_subst t x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Fora x A) Atx Ant) of
          NONE => raise (excErr "ForaL_tac: NONE3") (*ERROR eProp_ExpressionNotFound*) (*this will never be raised*)
        | SOME newctx =>
          ([(newctx, Kon)], (ForaL_tac_val A t x))
      )
  end
)
  )
);
*)
fun ForaL_tac (va:Value)(g:Goal) : Goal list * Validation =
  (case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Kon))) =>
  (case Ant of
    []     => (raise (excErr "ForaL_tac: the context is empty."))
  | (EQuote FxA)::l =>
  (case FxA of
     FFora (ty,(LBind (x,A))) =>
(
  let
    val Atx_opt = (Prop_Expression_subst va Nat.zero x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      let val newgoal = (AStmt_Expression (th, (EQuote (XCtx ((EQuote Atx)::l))), (EQuote Kon))) in (
      Stmt_Expression_show newgoal;
      ([newgoal], (ForaL_tac_val (EQuote A) va x))
      ) end
  end
)
  | _ => (raise (excErr "ForaL_tac: formula in the context does not start with forall"))
  )
  )
  )
;



(** ExisR_tac **)
fun ExisR_tac_val (tA:Prop_Expression Expression)(va:Value)(x:Variable) : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => ExisR tA va x th
    | _ => (ERROR "validation error")
  )
);

(* TODO: reduce the amount of calls! debug *)
fun ExisR_tac (va:Value)(g:Goal) : Goal list * Validation =
  (case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Kon))) =>
  (case Kon of
      FExis (ty,(LBind (x,A))) => (
  let
    val Atx_opt = (Prop_Expression_subst va Nat.zero x A)
    (*val _ = print_endl ("debug1: "^ (Prop_Expression_upp A))*)
  in
      case Atx_opt of
        NONE => (raise (excErr "ExisR_tac: such substitution is not possible!"))
      | SOME Atx =>
        (*let val _ = print_endl ("debug2: "^ (Prop_Expression_upp Atx)) in*)
      let val newgoal = (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Atx))) in (
      Stmt_Expression_show newgoal;
      ([newgoal], (ExisR_tac_val (EQuote A) va x))
      ) end
  end
      )
    | _ => (raise (excErr "ExisR_tac: Formula is not a quantification!"))
  )
);

(** AndR_tac **)
val AndR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t1, t2] => AndR t1 t2
    | _ => (ERROR "validation error")
  )
);

fun AndR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote Kon))) => (
    case Kon of
      FAnd (A,B) => (
        ([(AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote A))),
          (AStmt_Expression (th, (EQuote (XCtx Ant)), (EQuote B)))]
          , (AndR_tac_val))
      )
    | _ => (raise (excErr "AndR_tac: Formula is not a conjunction!"))
  )
);

(*err_tac_result exception excErr string*)
(*** Tacticals ***)

(**
fun tac1 THEN tac2 = tac1 THEN_LT ALLGOALS tac2 ;
val op >> = op THEN
**)

fun flatten l = foldr (op @) [] l;

(** THENL **)
fun THENL_construct_validation_hlp
  (w: Validation)
  (accum : Thm list)
  (gls : Goal list list)
  (vs : Validation list)
  : Validation = (* Thm list -> Thm*)
  (fn l:Thm list =>
  case (gls,vs) of
    ([],[]) => w (List.rev accum)
  | (h::t, v::r) =>
     (let
       val le = (length h)
       val leadThmList = (List.take (l, le))
       val restThmList = (List.drop (l, le))
       val newthm = (v leadThmList)
     in
       THENL_construct_validation_hlp w (newthm::accum) t r restThmList
     end)
  | (_,_) => raise (excErr "THENL_construct_validation_hlp")
);

fun THENL_construct_validation w gls vs =
  THENL_construct_validation_hlp w [] gls vs;


fun THENL (t1:Tactic)(tali:Tactic list) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val resl : (Goal list * Validation) list =
      map (fn (x,y)=> (x y)) (ListPair.zipEq (tali,gl))
    val gls : Goal list list = map fst resl
    val vs : Validation list = map snd resl
    val retgl : Goal list = flatten gls
    val retva : Validation = THENL_construct_validation va gls vs
  in
    (retgl, retva) (* Goal list * (Thm list -> Thm)*)
  end
);

(* IT HAS BUG
fun THEN (t1:Tactic)(t2:Tactic) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val tali = List.tabulate ((length gl), fn _ => t2)
  in
    (THENL t1 tali) g
  end
);
*)
val op >| = (fn (x,y) => THENL x y);
infix >|

(*val op >> = (fn (x,y) => THEN x y);*)
val op >> = (fn (x,y) => THENL x [y]);
infix >>
(*wsx*)


(** Other tacticals **)
fun Tac_apply (tac:Tactic) (goal:Goal) : Goal list = [];


fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));

(** Examples **)


(** Proof manager **)
datatype GoalTree =
  CLeaf of Goal (* open goal *)
| CBranch of Goal * Tactic * ((GoalTree ref) list)
; (*includes closed goals *)




val InXY = In GlobVar.ctx GlobVar.cty;
val p_AtoA_goal : Goal = (AStmt_Expression (Fau, (EQuote (XCtx [])), (EQuote (InXY --> InXY))));


val current_goal : Goal ref = ref p_AtoA_goal;
val goal_tree:GoalTree ref = ref (CLeaf p_AtoA_goal);

val Goal_show = Stmt_Expression_show;
val Goals_show = map Goal_show;

fun firstSome (aol :('a option) list): 'a option = (
  case aol of
    [] => NONE
  | h::t => (
    case h of
      NONE => firstSome t
    | SOME a => SOME a
  )
);



fun top_goalTree (t:GoalTree ref) : (GoalTree ref) option =
  case !t of
    CLeaf g => SOME t
  | CBranch (g, ta, gtrl) => firstSome (map top_goalTree gtrl)
;


fun get_tactic (gt:GoalTree ref) : Tactic =
  case !gt of
    CLeaf g => (raise (excErr "Proof is not ready!"))
  | CBranch (g, ta, gtrl) =>
    (ta >| (map get_tactic gtrl))
;

fun get_goal (gt:GoalTree) : Goal =
  case gt of
    CLeaf g => g
  | CBranch (g, ta, gtrl) => g
;

fun get_thm () = prove (get_tactic goal_tree) (get_goal (!goal_tree));

fun ss () =
  (case (top_goalTree goal_tree) of
    SOME gt =>
    (case (!gt) of
       CLeaf g => (Goal_show g)
     | _ => (raise (excErr "Anomaly!"))
    )
  | NONE => (print_endl "Proof is ready!"; Thm_show (get_thm ()))
  )
;

fun set_goal (g:Goal) = (
  goal_tree := (CLeaf g);
  ss()
);


fun ee (ta:Tactic) : unit =
  case (top_goalTree goal_tree) of
    NONE => (raise (excErr "No goal to apply!"))
  | SOME gt =>
    (case (!gt) of
       CLeaf g =>
       (case (ta g) of
         (goli, va) =>
         (gt:= (CBranch (g, ta, (map (ref o CLeaf) goli)
         ));
         ss())
       )
     | _ => (raise (excErr "Anomaly!"))
    )
;



fun shen_test () : unit = (
  let
    open GlobVar;
   (* val _ = print "??? start\n";*)
    val shen_goal:Goal = (AStmt_Expression (Fau, (EQuote (XCtx [])), (EQuote ((Exis (vy,OClass) (Fora (vx,OClass) (InXY)))-->(Fora (vx,OClass) (Exis (vy,OClass) (InXY))))) ));
  (*
  val shen_tac_variant1:Tactic = (
    ImplR_tac >>
    ForaR_tac x >>
    ExisL_tac y >>
    ExisR_tac (CEVar y) >>
    ForaL_tac (CEVar x) >>
    Ident_tac
  );

  val shen_tac_variant2:Tactic = (
    ImplR_tac >>
    ExisL_tac y >>
    ForaR_tac x >>
    ExisR_tac (CEVar y) >>
    ForaL_tac (CEVar x) >>
    Ident_tac
  );

  val shen_tac_variant3:Tactic = (
    ImplR_tac >>
    ExisL_tac y >>
    ForaR_tac x >>
    ForaL_tac (CEVar x) >>
    ExisR_tac (CEVar y) >>
    Ident_tac
  );
  *)
  val shen_tac_variant4:Tactic = (
    ImplR_tac >>
    ForaR_tac va >>
    ExisL_tac vb >>
    ForaL_tac (VClass(*VClass*) cta) >>
    ExisR_tac (VClass(*VClass*) ctb) >>
    Ident_tac
  );
(*
----------------------------------------------------
(InXY) |- (InXY)
----------------------------------------------------
(InXY) |- (Exis y (InXY))
----------------------------------------------------
(Fora x (InXY)) |- (Exis y (InXY))
----------------------------------------------------
(Exis y (Fora x (InXY))) |- (Exis y (InXY))
----------------------------------------------------
(Exis y (Fora x (InXY))) |- (Fora x (Exis y (InXY)))
----------------------------------------------------
(Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY)))
*)

  val shen_tac = shen_tac_variant4;
  val shen_goal0= (AStmt_Expression (Fau, (EQuote (XCtx [(EQuote (Fora (vx,OClass) InXY))])), (EQuote (Exis (vy,OClass) InXY)) ));
  (*([], (Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY))) );*)
  val shen_tac0 = (
  (*  ExisL_tac vy >>*)
    ForaL_tac (VClass(*VClass*) ctx) >>
    ExisR_tac (VClass(*VClass*) cty) >>
    Ident_tac
  );
  (*** Good, but no need:
  val shen_test_thm0 = (prove shen_tac0 shen_goal0);
  val _ = print "!!! middle\n";
  val _ = show_proof shen_test_thm0;
  val _ = print "!!! middle2\n";
  ***)
  val _ = print_endl (sectioncolor^"A simple theorem is being proven using tactics"^Color_Off^":");
  val shen_test_thm = (prove shen_tac shen_goal);
  val _ = print_endl "Displaying the proof of the theorem:";
  val _ = print "Proof.\n";
  val _ = show_proof shen_test_thm;
  val _ = print "Q.E.D.\n";
  in
    ()
  end
);

(** Examples **)

(* --- main --- *)



(*
Theorem:
 |- \forall x: B
 --------------- (t free for x in B)
 |- B[t/x]
Proof:

 Claim1:
  "
  ------------ (t free for x in B)
  \forall x: B |- B[t/x]
  "
 Proof of Claim1:
  ------------------------ Ident
  B[t/x] |- B[t/x]
  ------------------------ ForaL  (ForaL (A:Prop_Expression) (t:Class_Expression) (x:Variable) (d:Thm))
  \forall x: B |- B[t/x]
 Done

  ------------------------ Claim1      ------------------------ Given
  \forall x: B |- B[t/x]                |- (\forall x: B)
  ------------------------------------------------------------- Cut
  B[t/x]
QED.

(A[t/x], l |- B)
-------------------- ForaL [(t is free for x in A)]
((Fora x A), l |- B)

*)


(** Meta inference rules **)

(***
This is how implication, entailment and inference are connected.

for any l:{

1)
A,l |- B
===> ImplR
l |- A --> B
Proof
It is exactly the inference rule ImplR of sequent calculus.
It corresponds to metatheoretical (for predicate calculus without contexts) statement of the deduction theorem .
QED
2)
l |- A --> B
===> (ImplRE) (Weak; Ident, InCtx, MP ...)
A,l |- B
*)

fun ImplRE (t:Thm) : Thm =
  case (Thm.Stmt_Expression t) of
    (AStmt_Expression (th, l, (EQuote (FImpl (A,B))))) => (
  let
    val maj = (Weak (EQuote (XCtx [(EQuote A)])) t)         (* A, l |- A --> B *)
    val min = (InCtx l (Ident Fau (EQuote A)))  (* A, l |- A       *)
  in
    MP maj min                     (* A, l |- B       *)
  end)
  | _ => raise (excErr ("The formula is not an implication."))
;

(**
3)
l |- A --> B
===> impl_to_infer
(
l |- A
--------
l |- B
)
Proof
l |- A --> B          l |- A
---------------------------- (MP)
l |- B
QED
**)

(**
l |- (phi --> psi)

===> (impl_to_infer)

(
l |- phi
--------
l |- psi
)
**)
fun impl_to_infer (AtoB:Thm) : Thm -> Thm = (fn th => MP th AtoB);

(* TEST: *)
if show_tests then
let
open GlobVar;
val AinB = (In ctA ctB);
val XinY = (In ctX ctY);
  val _ = print_endl "TEST: impl_to_infer ";
  (*val thmAtoB = cheat [XinY] (Impl (Top\/Bot) Top);*)
  val thmAtoB = cheat Fau (EQuote (XCtx [(EQuote LL)])) (EQuote (Impl AA BB));
  val _ = Thm_show thmAtoB;
  val inference = (impl_to_infer thmAtoB);
  val arg = cheat Fau (EQuote (XCtx [(EQuote LL)])) (EQuote (AA));
  val _ = print_endl "(((((((((";
  val _ = Thm_show arg;
  val _ = print_endl "---------";
  val res = inference arg;
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";
in () end else ();

(**
4) But also

"for j:=A::l{" or "for all j{"
(
j |- A
---------
j |- B
)
"}"

===> (see proof below)

l |- A --> B

Proof:
---------(assumption(with j := A::l))
A, l |- A
---------(Ident)
A, l |- B
------------(ImplR)
l |- A --> B
QED

}
***)








fun ctx_of (t:Thm) : Ctf_Expression =
  case (Thm.Stmt_Expression t) of
    (AStmt_Expression (th, l, _)) => l
;

(*
fun add_ctx (l:Ctx) (t:Thm) : Thm =
  case l of
    []     => t
  | he::ta => add ctx (Weakening t he)  !!!! reversed order
*)


(** and_elim1_I **)

(**
l |- A/\B
---------  and_elim1_I A B l
l |- A
**)

(* Proof2: GOOD
A |-  A
--------------And2L
A/\B |-  A
--------------ImplR
|- A/\B -> A
-------------- Weak
l |- A/\B -> A
--------------------- impl_to_infer
(
l |- A/\B
---------
l |- A
)
QED
*)

(* number in a rule means the place in conjugation where the original formula stays *)
if show_tests then
let
  open GlobVar;
  val _ = Thm_show (And1L (EQuote BB) (Ident Fau (EQuote AA)));
in () end else ();

fun and_elim1_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (AStmt_Expression (theo, l, (EQuote (FAnd (A,B))))) =>
      impl_to_infer (InCtx (ctx_of th) (ImplR (And1L (EQuote B) (Ident theo (EQuote A)))) ) th
  | _ => raise (excErr "alert")
;

(*  = impl_to_infer (Weakening (ImplR (And2L (Ident A) B )) (A/\B) ); *)
(** TEST of and_elim1_I: **)
if show_tests then
let
  open GlobVar;
  val _ = print_endl "";
  val _ = print_endl "TEST: and_elim1_I ";
  val _ = Thm_show (ImplR (And1L (EQuote BB) (Ident Fau (EQuote AA))));

  val inference = (and_elim1_I);
  val arg = cheat Fau (EQuote (XCtx [(EQuote LL)])) (EQuote (AA/\BB)); (*Ident (AA/\BB)*)
  val _ = print_endl "(((((((((";
  val _ = Thm_show arg;
  val _ = print_endl "---------";
  val res = (inference arg);
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";
in () end else ();

fun and_elim2_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (AStmt_Expression (theor, l, (EQuote (FAnd (A,B))))) =>
      impl_to_infer (InCtx l (ImplR (And2L (EQuote A) (Ident theor (EQuote B))))) th
  | _ => raise (excErr "alert")
;

(** TEST of and_elim2_I: **)

if show_tests then
let
  open GlobVar;
  val _ = print_endl "";
  val _ = print_endl "TEST: and_elim2_I ";
  val _ = Thm_show (ImplR (And2L (EQuote AA) (Ident Fau (EQuote BB))));
  val inference = (and_elim2_I);
  val arg = cheat Fau (EQuote (XCtx [(EQuote LL)])) (EQuote (AA/\BB)); (*Ident (AA/\BB)*)
  val _ = print_endl "(((((((((";
  val _ = Thm_show arg;
  val _ = print_endl "---------";
  val res = (inference arg);
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";
in () end else ();

(**
later
|- ((phi --> psi)/\(psi --> phi)) --> (phi <-> psi)
**)
fun iff_elim1 (phi:Prop_Expression)(psi:Prop_Expression) : Thm = and_elim1_I (IffDef phi psi);
(*TEST*)
if show_tests then let
  open GlobVar;
  val _ = print_endl "iff_elim1";
  val _ = Thm_show (iff_elim1 XX YY);
in () end else ();


(**
|- (phi <-> psi) --> ((phi --> psi)/\(psi --> phi))
**)
(*
*)

fun iff_elim2 (phi:Prop_Expression)(psi:Prop_Expression) : Thm = and_elim2_I (IffDef phi psi);
(*TEST*)
if show_tests then let
  open GlobVar;
  val _ = print_endl "iff_elim2";
  val _ = Thm_show (iff_elim2 XX YY);
in () end else ();



(**
l |- (phi <-> psi) --> (phi --> psi)
**)

(*fun iff_elim_right (phi:Prop_Expression)(psi:Prop_Expression) : Thm = (fn th => MP th AtoB);
*)
(**
l |- (phi <-> psi)
------------------ (iff_elim_right_I)
l |- (phi --> psi)
**)

fun iff_elim_right_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (AStmt_Expression (theor, l, (EQuote (FIff (A,B))))) =>
      (and_elim1_I (impl_to_infer (Weak l (iff_elim2 A B)) th))
  | _ => raise (excErr "alert")
;

(*val iff_elim_right_I = and_elim1_I (impl_to_infer (iff_elim2 phi psi));*)

if show_tests then let
  open GlobVar;
  val _ = print_endl "";
  val _ = print_endl "TEST: iff_elim_right_I";

  val inference = (iff_elim_right_I);
  val arg = cheat Fau (EQuote (XCtx [(EQuote LL)])) (EQuote (AA <-> BB));
  val _ = print_endl "(((((((((";
  val _ = Thm_show arg;
  val _ = print_endl "---------";
  val res = (inference arg);
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";
in () end else ();


(**
l |- (phi <-> psi)
------------------ (iff_elim_left_I)
l |- (psi --> phi)
**)
(* later *)
fun iff_elim_left_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (AStmt_Expression (theor, tga, (EQuote (FIff (A,B))))) =>
      (and_elim2_I (impl_to_infer (Weak tga (iff_elim2 A B)) th))
  | _ => raise (excErr "alert")
;

(**
l |- \forall x : psi
-------------------- (inst)
l |- psi[t/x]
**)
(*Proof:
-------------------- ForaL
(\forall x : psi), l |- psi[t/x]
-------------------- ImplR
l |- (\forall x : psi) --> psi[t/x]
---------------------------------  impl_to_infer
(
l |- \forall x : psi
-------------------- (inst)
l |- psi[t/x]
)
*)
fun instance (B:Prop_Expression)(va:Value)(x:Variable) : Thm =
  (*try catch exception*)
  let
    val Btx_opt = (Prop_Expression_subst va Nat.zero x B)
  in
    case Btx_opt of
      NONE     => ERROR "instance: such substitution is not possible"
    | SOME Btx => (ForaL (EQuote B) va x (Ident Fau (EQuote Btx)))
  end

fun inst (va:Value)(th:Thm): Thm =
  (*try catch exception*)
  (case (Thm.Stmt_Expression th) of
    (AStmt_Expression (theor, tga, (EQuote (FFora (ty,(LBind (x,B))))))) => (
  let
    val _ = if (ty = typeof va) then () else ERROR "inst: Wrong type!"
    val Btx_opt = (Prop_Expression_subst va Nat.zero x B)
  in
    case Btx_opt of
      NONE     => ERROR "instance: such substitution is not possible"
    | SOME Btx => (impl_to_infer (Weak tga (ImplR (ForaL (EQuote B) va x (Ident theor (EQuote Btx))))) th)
  end)
  | _ => (raise (excErr "inst: alert"))
  )
;

(**
l |- (phi <-> psi)

===> (def_to_intro)

(
l |- psi
--------
l |- phi
)
**)
(* For higher-order logic:
datatype CongType =
  i
| o
| imp of CongType * Typ
;
*)



fun def_to_intro (th:Thm) : Thm -> Thm =
  impl_to_infer (iff_elim_left_I th)
;


if show_tests then let
  open GlobVar;
  val _ = print_endl "";
  val _ = print_endl "TEST: def_to_intro";
  val th1 = (SetDef vB vx);
  val _ = Thm_show th1;
  val th2 = inst (VClass(*VClass*) ctB) th1; (* error here *)
  val _ = Thm_show th2;
  val inference = def_to_intro th2;
  val arg = cheat Fau (EQuote (XCtx [])) (EQuote (Exis (vx,OClass) (In ctB ctx)));
  val _ = print_endl "(((((((((";
  val _ = Thm_show arg;
  val _ = print_endl "---------";
  val res = (inference arg);
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";
in () end else ();

(**
l |- (phi <-> psi)

===> (def_to_elim)

(
l |- phi
--------
l |- psi
)
**)
(*good: https://symbl.cc/en/1D6D7/*)

fun print_axioms () = (
let open GlobVar in
  print_endl "";
  print_endl "";

  print_endl "Definitions:";
  print_endl "...";

  print_endl "";
  print_endl "";


  print_endl "Axioms:";


(* TODO:  check for without prf?
  print_endl "1. Class comprehension axiom schema";
  Thm_show (check (ComprAx_prf vX phi));
  print_endl "2. Heredity axiom";
  Stmt_Expression_show ([], Impl (And (Set tA) (Sub tB tA)) (Set tB));
  print_endl "3. Powerset axiom";
  Thm_show (check (PowSetAx_prf tA));
  print_endl "4. Epsilon induction axiom";
  Thm_show (check (EpsIndAx_prf tK));
*)
  print_endl "5. Limitation of size axiom";
  Stmt_Expression_show (AStmt_Expression (Fau, (EQuote (XCtx [])), (EQuote (Iff (Neg (Set ctX)) (Exis (vT,OClass) (And (Func ctT) (Sub Sets (Image ctT ctX))))))));
(*
(X in V) <--> forall (f function) exists (a set) forall (x in X) : (f(x) =/= y)
*)
  print_endl "6. Tarski's axiom";
  print_endl "Fora (X set) (Exis (U set) ((X in U) /\\ (U universe))";
  print_endl "";
  print_endl "";
  print_endl "Definitions: ";

  print_endl "(U universe) <-> (U  transitive, hereditary, powerful, tight)";
  print_endl "(A  transitive) <-> (forall (B in A): (B C A))";

  print_endl "(A  hereditary) <-> (forall (B in A): forall (X C B): (X in A))";
  print_endl "(U  powerful) <-> (forall (B in U): ((Pow B) in U))";
(*
  print_endl "(U tight) <-> (forall(z subclass U):";
  print_endl "  (forall (f function): exists(y in U): forall(x in X):(f(x) =/= y)) ";
(* not(exists f surj func from z to U) *)
  print_endl "  --> (z in U)";
  print_endl ")";
*)
(* GOOD DEFINITIONS:*)
  print_endl "(z smaller than U) <--> (exists f surj func from z to U)";
  print_endl "(z large for U) <--> (not (z smaller than U))";
  print_endl "(U tight) <--> (forall (z subclass of U): (z smaller than U) <--> (z in U))";

  print_endl "Axiom of limitation of size:";
  print_endl "(Sets tight)";
  Stmt_Expression_show (AStmt_Expression (Fau, (EQuote (XCtx [])), (EQuote (Impl (Neg (Set ctX)) (Exis (vT,OClass) (And (Func ctT) (Sub Sets (Image ctT ctX))))))));
  print_endl "(Sets universe)";
  ()
  end
);

(**  Complete Presentation of underlying theory of Class-Theoretic Foundations:
Morse-Kelley class theory + Tarski's axiom

Syntax:
a,b,c,...,x,y,z denote variables and classes; phi,psi,... denote formulas
phi[a/x] denote the substitution. (only for cases when a is free for x in phi("ffi a x phi"))
Technical axioms for substitutions of binders are ommited: e.g. {x|phi}={w|phi[w/x]} (ffi w x phi).

Constructors of classes and formulas:
Sets : Class_Expression
c : Class_Expression -> Class_Expression (* "super global choice" *)
 _ : Var -> Class_Expression
-[-/-] : Var * Class_Expression * Prop_Expression -> Prop_Expression (*order: x,t,phi for phi[t/x]; raises exception if subst isn't possible)*)
Bot : Prop_Expression (* falsehood *)
(- <-> -), (- & -), (- \/ -), (- -> -) : Prop_Expression * Prop_Expression -> Prop_Expression
forall, exists : Var * Prop_Expression -> Prop_Expression
{-|-} : Var * Prop_Expression -> Class_Expression
{-,-}, (-,-): Class_Expression * Class_Expression -> Class_Expression
{-}, pow(-), dom(-), ran(-), union(-), inter(-) : Class_Expression -> Class_Expression
(- in -),(- = -), (- C -),(- from -),(- onto -),(- smaller than -) : Class_Expression * Class_Expression -> Prop_Expression
(- func),(- transitive),(- hereditary),(- powerful),(- tight),(- universe) : Class_Expression -> Prop_Expression
(!-:-): Var * Prop_Expression -> Prop_Expression

Todo: measure the complexity of the definition in depth of amount of constructors/connectives
or in... ?
Definitions: (constructors of type Prf; rules of the 1st order logic are ommited)
{t|phi, x bound} := {z| exists x : t = z /\ phi }  (* z is not free neither in t not in phi *)
                  = Class (z. (exists x : t = z /\ phi))
Compr : LBound Prop_Expression -> Class_Expression

   { } = {x|Bot} (* compl. = 2 *)
    V  = {x|Top}
(A x B) := {(a,b)| (a in A) /\ (b in B)} (* compl. = 4 *)
(F relation) :<-> (F C (V x V))  (* compl. = 2 *)
(A C B) <-> (forall x: x in A -> x in B)  (* :Var*Class_Expression*Class_Expression->Prf *) (**s"A C B" means "A is a subclass of B"**)

(if (X empty) then V else union X)
{t|phi, }

{z|phi} = Class (z.phi)

(unite x.t) := {(union t)| (x any) /\ (t inhabited)} (*x is a bound variable for both sides*)
             = {z| exists x: (z=(union t))/\(t inhabited) }
             = {z| exists x': (z=(union t[x'/x]))/\(t inhabited) }
             = {z| exists x': (z=(union (x.t)(x') ))/\(t inhabited) }

W = {w|(w inhabited)}
"x.t" is surely a bounded class

(* s.phi := x. x=s /\ phi[s/x] ? *)

(Lam x t) = {(x,s)|(s sss t)}
(Lam x.t) = {(x,s)|(s sss t)}
          = {z| exists x: ((z=(x,s)) /\ (s sss t))}
          = Class z.(exists x.((z=(x,s)) /\ (s sss t)) )
F(x) := (union {s|(x,s) in F})

(pow B) := {A|(A C B)}       (* :Var*Class_Expression->Prf *)  (* compl. = 2 *)
(dom R) := {x|exists s: (x,s) in R}  (* compl. = 3 *)
(ran R) := {y|exists x: (x,y) in R}  (* compl. = 3 *)
(Dom F) := dom(F)
(Ran F) := { F(x) | (x in Dom(F)) }
         = Repl (x |-> F(x)) Dom(F)
         = F[Dom F]
         = (unite {s|(x,s) in F} for x)
 ?
F|A = F n fst^{-1}[A]


  F|A := {(a,s) in F | a in A}

 F[A] := Ran F|A
dom F := fst[F]

union : Class_Expression -> Class_Expression

 [-]: Class_Expression -> ((Class_Expression -> Class_Expression) -> Class_Expression)
-[Q]: (Class_Expression -> Class_Expression) -> Class_Expression

U:Class_Expression -> Class_Expression
"U[Q]":= {union m| m in Q}

up : Class_Expression -> (Class_Expression -> Class_Expression)
  (up F) := (fn x => F(x))

down : (Class_Expression -> Class_Expression) -> Class_Expression
(down S) := { (x, S(x)) | x any }

up_opt : Class_Expression -> (Class_Expression -> Prf -> (Class_Expression option))
  (up F) := (fn x => if (x in (dom F)) then SOME F(x) else NONE)

down_opt : (Class_Expression -> (Class_Expression option)) -> Class_Expression
(down S) := { (x,z) | (x any) /\ (case S(x) of SOME y => z=y ; NONE => Bot) }

"-[-]" : (Class_Expression -> Class_Expression) -> Class_Expression -> Class_Expression

"(F |--> (x |--> F(x))" : Class_Expression -> (Class_Expression -> Class_Expression)


F|A = F n (A x V)
F[A] = (Ran (F|A))
Ran F|(A n dom(F))

   F/A/ := {F(a) | (a in A)}
(Ran F) := F/dom(F)/
   F[A] := Ran F|A

   F[A] := {F(a) | (a in A)/\(a in dom(F))}
   F[A] := {F(a) | (a in (A n dom(F)))}
   F[A] := {F(a) | (a in A)/\(a in dom(F))}

(Ran F) := { F(x) | (x in dom(F)) }
(Ran F) := F[V]
(Ran F) := F[dom(F)]

(Ran F) := {y|exists (x in dom(F)): F(x) = y}    (* compl. = 4 *)
(Ran F) := {y|exists x: (exists s: (x,s) in F)/\ F(x) = y}    (* compl. = 4 *)

(Ran F) := {y|exists x: (exists s: (x,s) in F) /\ (union {s|(x,s) in F} = y)}    (* compl. = 4 *)
(Ran F) := {(union m)|exists x: (exists s: (x,s) in F) /\ ({s|(x,s) in F} = m)}
(Ran F) := {(union m)|exists x: (m inhabited) /\ ({s|(x,s) in F} = m)}
(Ran F) := {(union {s|(x,s) in F})| (x any) /\ ({s|(x,s) in F} inhabited)}
(qqq t) := {(union t)| (x any) /\ (t inhabited)}
(Ran F) := unite_inhabited ( x.{s|(x,s) in F} )


(m inhabited) <-> (exists q: q in m)  (* compl. = 2 *)
F[A] = {s| exists (a in A): (a,s) in F}
F[{x}] = {s|(x,s) in F}

(F from A) <-> (dom(F) = A)   (* :Class_Expression*Class_Expression->Prf *)
(F onto B) <-> (ran(F) = B)  (* :Class_Expression*Class_Expression->Prf *)
(not phi) <-> (phi -> Bot) (* negation *)
(z smaller than U) <-> (not (exists f: (f func) & (f from z) & (f onto U)))  (* :Var*Class_Expression*Class_Expression->Prf *)
(U transitive) <-> (forall (B in U): (B C U))  (* :Var*Class_Expression->Prf *) (*B not free in U*)
(U hereditary) <-> (forall (B in U): forall (X C B): (X in U))  (* :Var*Var*Class_Expression->Prf *)
(U powerful) <-> (forall (B in U): ((pow B) in U))  (* :Var*Class_Expression->Prf *)
(U tight) <-> (forall (z C U): ((z smaller than U) <-> (z in U)))  (* :Var*Class_Expression->Prf *)
(U universe) <-> (U  transitive, hereditary, powerful, tight)  (* :Class_Expression->Prf *)
SetUniverses = {U|U universe}   (* :Var->Prf *)
(union X) = {z|exists (y in X): z in y}  (*:Var*Var*Class_Expression -> Prf*) (*order: z,y,X*)

Axioms: (constructors of type Prf) (* first 4 are given axiomatically, but they can be defined *)
 (A C B) & (B C A) -> (A = B)
 (A = B) -> (phi[A/v] -> phi[B/v])
 (phi & (W in Sets)) <-> (W in {W|phi})  (*:Var*Prop_Expression->Prf*)
 ((pow K) C K) -> (Sets C K)             (*:Class_Expression->Prf*)
 (Sets universe)                         (*:Prf*)
 Sets C (union SetUniverses)             (*:Prf*)

Def. ("s is a semi-singleton subset of x")
 (s sss x) <-> (s C x) /\ (s ss)

Axioms for constructions:
Sometimes objects can be defined by explicit class, but often they are working only in certain conditions, and we don't want the details, and keep focus on important properties.
The main idea is that you cannot say anything about class, if it is unspecified.
# Singleton (3 equivalent variants.)
(
intro: (A set) -> (A in {A})
elim: (A set) -> ((B in {A}) -> (B = A))
,
(A set) -> ((B in {A}) -> (B = A))
(A set) -> ((B = A) -> (B in {A}))
,
(A set) -> ((B in {A}) <-> (B = A))
)

(A set) -> ({A} set)
Projection class-functions:
  fst := {z|exists x,y: z = ((x,y),x)}
  snd := {z|exists x,y: z = ((x,y),y)}
# Composition ?
# union of two classes
  A u B := {x|(x in A) \/ (x in B) }

# Ordered pair of sets.
  forall (a1, b1, a2, b2 sets): (((a1, b1) = (a2, b2)) <-> ((a1 = a2) /\ (b1 = b2)))
  forall (a, b sets): ((a, b) set)

  ([a, b] sets) -> ((a, b) set)
# Family constructor (big lambda)
  (x |-> t) := {(x,s) | (s C t) /\ (s ss)}  := {(x,s)|(s sss t)}
  (both x and s are bound by class comprehension on r.h.s., variable s is not free in t)
# Identity:
  Function: id = {(x,x) | x any}
  Family:   (note: here Id = {(x,s) | (s C x) /\ (s ss)})  ("sic! preimage of the inverse of sss relation class")
            Id := (x |-> x). (*GOOD for family! "(Lambda x x)" *)
# (Binary) Product of families of classes:
  Classes:  A x B := {(a,b)|(a in A)/\(b in B)}
  Families: F x G := ...
  it implies that there is an ordered pair of proper classes. E.g. [F(a), G(a)]. ... sth is shady

# Binary product of functions
  For usual functions:
  (f1 times f2) := {(x,(y1,y2)) | ((x,y1) in f1) /\ ((x,y2) in f2)}
  For families(WIP):
  (F1 times F2) := {(x,[y1,y2]) | (F1(x)=y1) /\ ((F2(x)=y2))}
  (F1 times F2) := {(x,s) | (x in dom(F1)) /\ (dom(F1)=dom(F2)) /\ (s ss) /\ (s C [y1,y2]) /\ (F1(x)=y1) /\ (F2(x)=y2)}
  (F times G) := (x |-> [F(x),G(x)])
  For any classes A and B,
  [A, B] := {(1,s)|(s sss A)}u{(0,s)|(s sss B)} (*Note the reversed order! It is correct.*)
          = (x |-> A)|`{1} u (x |-> B)|`{0}
# Lists of classes(!).
  Intended use:
   "([a,b,c] are sets) -> ..."
  Constructors: (nil:Class_Expression), (cons:Class_Expression->Class_Expression)
  Notation:
       :: := cons    (infix op)
       [] := nil
      [c] := c::nil
    [b,c] := b::[c]
  [a,b,c] := a::[b,c]
  "(h :: t) increases first elements of pairs in t by one(1+alpha), and adds {(0,{q})|q in t}."

  Semantics:
       nil := emptyclass
  (h :: t) := {(0,{q})|q in h} u ((1+_) times Id)[t]
  (h :: t) := {(0,{q})|q in h} u {(1+n,x)|(n,x) in t}
(*" 'n+1':= n u {n} "
    '1+n':=?
  By Transfinite recursion:
    1+0 := 1
    1+(q+1) = (1+q)+1
    (1+α) := sup {1+m| m < α}. (if n is a limit ordinal)
           = if (α non-zero limit ordinal) then α else (α+1).
           note: Ord is a limit ordinal proper class.
# Transfinite recursion (yet for functions only, which is enough for the previous application)

    G:V^On -> V   ?
    K={f\in V^On| \forall x in (dom f): f(x)=G(f|`x)}
    F:=(union K)
    1) (F mapping), (dom(F) = On)
    2) forall (α ordinal): F(α) = G(F|`α)
    3) Mapping with properties (1) and (2) is unique.

Ординал α называется предельным, если не существует ординала β такого, что α = β + 1.
семантика супремум ординалов в ординальных множествах — объединение.)
*)
  ([x1,x2,...] are sets) :<-> forall (j in (dom [x1,x2,...])): ([x1,x2,...](j) is set)

# Descriptors
  (exists X: phi) -> phi[(eps X: phi)/X]
  (exists_unique X: phi) -> phi[(iota X: phi)/X]
  (basically the extension by definitions embedded in the system)
  (if (not (exists X: phi)) then (eps X: phi) is not specified.)

# Dependent classes
  E = {(x,y)| x ϵ y}  (*A relation, it can not be a family, since it is not functional. *)
 ΣP = {(x,y)| y ϵ P(x)} (* good for both cases: function P and family P *)

# image of a function

(* Every class can be enumerated by an ordinal class.
   Therefore, it is possible to define family of classes as an image of some family.
   Basically, it is a restriction of original family to any class.
*)
# Value of a function
  (x in (dom f)) -> f(x) := (U(f[{x}]))

End of foundations. **)

(*
 (* BEGIN ! TODO: define separately for classes and for sets *)
 (x in (dom f)) -> f(x) := (union {y|(x,y) in f}) (* works good for a relation *)

*)

(*
 {x,y} = {w|(w=x)\/(w=y)}   (* :Var*Class_Expression*Class_Expression->Prf *) (* BAD: good for sets, but is inadequate for classes *)
(* OLD:   {x} = {x,x}              (* :Class_Expression->Prf *) *)
*)
(*note: Family can represent a "CONSTRUCTION", i.e. it has some arguments...*)

(** old ordered pair definition
 (x,y) = {{x},{x,y}}        (* :Class_Expression*Class_Expression->Prf *) (* Kuratowski is good for sets, but is inadequate for classes *)
**)

(** old, but okey definition. It is not necessary anymore, since epsilon operator is more general.
 (THE x : phi) = (union { x | phi /\ !x:phi }) (* If necessary, f(x) can be defined as (THE y : (x,y) in f), but it doesn't work for F(x). So don't multiply entities. *)

 {x,y} = (THE q : (x in q) /\ (y in q) /\ (forall w in q: (w=x)\/(w=y))) (*GOOD definition is good for both sets and proper classes, but will give V if x or y is a proper class*)
note: this is also not good, we decided, that it should be unspecified, rather than V.
it should always be obvious when something is speccified or not.
**)

(** Old choice axiom:
 (* ... *)
 ((X = {}) \/ ((c X) in X))
 (c {}) = {} (* since c is a funtional symbol, it need to be defined. It is defined this way({} not V), to coincide with choice function.*)

**)


(** {t(x1,...,xn)|phi} = {z|exists x1, ..., xn: (z = t(x1,...xn)) /\ phi }, z is not free in t, z is not free in phi. Note: (z set). **)
(** maybe for classes, but too complex
 ({a1, b1} = {a2, b2}) <-> (((a1=a2)/\(b1=b2))\/((a1=b2)/\(b1=a2)))
 ({a,b} set) <-> ((a set)/\(b set))
 ((a1, b1) = (a2, b2)) <-> ((a1=a2)/\(b1=b2))
 ((a,b) set) <-> ((a set)/\(b set))
**)

(* stop overcomplicating. Just don't consider "unatural" cases as interesting.

(F family) :<-> (F relation) (*?*)

(!x:phi) <-> (forall a: forall b: phi[a/x] & phi[b/x] -> (a = b)) (* :Var*Var*Var*Prop_Expression->Prf; order: a,b,x,phi *)
(f univocal relation) <->  (f relation) /\ (forall x: !y: (x,y) in f) (* :Var*Var*Class_Expression->Prf *) (* not in line *)
(f function) :<-> (f univocal relation)

(*
(F family) <->
(*

(Dom F) "is defined"
(forall x in (Dom F): F(x) "is defined"

(F dfn) <-> ((Dom F) dfn) /\ (forall (x in (Dom F)): (F(x) dfn))

\exists! y: y=z.

\exists! y: y=(Dom F). -- trviallly true

eval := {(F,(a,b)) | (F family) /\ (b sss F(a)) } BAD
BUT FAMILY MAY NOT BE A SET!

*)
1) (F in (Dom Dom)) BUT FAMILY MAY NOT BE A SET!
2) forall x in (Dom F): ?
Dom не определеён, так что не знаем, что это V.
(eval F x) = F(x)
F in

(forall x in (Dom F): exists!
\forall x in

*)

(F family) -> (x in (dom F)) -> F(x) := (union {s|(x,s) in F})

(R relation) -> (dom R) := {x|exists y: (x,y) in R}  (* :Var*Var*Class_Expression->Prf *) (*order: x,y,f*)
(R relation) -> (ran R) := {y|exists x: (x,y) in R}  (* :Var*Var*Class_Expression->Prf *) (*order: x,y,f*)

(F family) -> (Dom F) := {x|exists s: (x,s) in F}
(F family) -> (Ran F) := {y|exists (x in Dom(F)): F(x)=y}
(* Q: What can go wrong with: (ran F) := {y|exists x: F(x)=y} ?
   A: Easy: F(x) is not specified when x not in (dom F). Therefore the default value will bin in range, that is unacceptable.
   Previous definition works only for univocal relations.
   Note: We need to restrict a definition being unspecified for non-relations.
*)


*)

(*
 (*{x,y} set,!, x set, y set -> {x,y} set, but wen families are considered, axiom may be different*)
 (*forall (a1, b1, a2, b2 sets): (((a1, b1) = (a2, b2)) <-> ((a1=a2)/\(b1=b2)))*)
can ordered pairs be used for proper classes?
forall (a1, b1, a2, b2): (((a1, b1) = (a2, b2)) <-> ((a1=a2)/\(b1=b2)))
it doesn't include anythyng about memberships, but does such class REALLY exist?
Even {x,y} can(i think so) be defined via
 forall (a1, b1, a2, b2 sets): (((a1, b1) = (a2, b2)) <-> (((a1=a2)/\(b1=b2))\/((a1=b2)/\(b1=a2))))
But does a proper set with such property REALLY exists?
Maybe the solution is a disjoint union: it preserves the elements of both classes, and they can be recreated.
Sigma F = E^(-1) o F
F:{0,1}-> A cup B
F(0)=A
F(1)=B

It raises the necessity to define a union on proper classes.
If proper classes are indexed by a set, then it may be possible to define a dependent product, via defining F.

forall i in I: exists
Basically family of proper classes is a class of ordered pairs, where the first element belongs to I, and ran[{i}] is a desired class with index i.
Definition: "Family of classes" (indexed by a set? not necessary!)
(F family) <=> (F relation) /\ (F injective NOT NECESSARY!: some classes have the same elements) /\ ...
union of a family of classes:
(x in U F) <-> (exists i: (i,x) in F)
U F := union (ran F)
F_i := F[{i}]
Delta(X) := {(x,x)|x in X}
To which family (for the union of a family) corresponds the union of a set X?
ran(Delta(X))=X, therefore  U (Delta X) = union(ran(Delta(X))) = union(X). So one of the answers is Delta(X). Also "{{}} x X" (aka "1xX").

"range of a family" has no sense, since it may collect proper classes, e.g. "{V}", for F := 1xV.
"Families as Relations" approach:
Families are represented as relations.
"range of a relation F" makes sense.
ouside of the domain of the discourse it looks like "q:Relations -> Families".
"F:Family" may mean something like (F family).
But if we can code in this way Families, then maybe we also can also code an element of the collection?

"P IN F" <-> (exists (i set): union(F[{i}])=P)  (maybe i in dom(F))
So even if A and B are proper classes, we still can define "{A,B}" as a family F={(x,y)|((x=0)/\(y in A))\/((x=1)/\(y in B))}. (And even (A,B), in the same coding, but being treated differently)
in this encoding it is also true, that (A set /\ B set -> {A,B} set), as with a pair of sets definition via "THE ...".

Obviously, a generalization of a powerset of a family should not be possible, but i'll try anyway.

F:={(x,{y})|x any, y in x} \cup {({},{})}  . (it is E^(-1),  so F[{i}] = E^(-1)[{i}]=union({i})=i )
then (Q IN F) <-> (Q set) .
proof:
1) Q IN F. <=> exists (i set): union(F[{i}])=Q.
if i not in dom F then union(F[{i}]) = {}, so Q={}, obviously a set.
if i in dom F. then  union(F[{i}]) = E^(-1)[{i}]=union({i})=i. i is in dom F, so i is a set. Therefore F[{i}] is a set. We have F[{i}]=Q, so Q is a set.
2) Q set. i:=Q. So (i set). So {i} is defined and {i} is a set. (via simple definition of {-}). So (i in {i}). Also (i,{i}) is a set. So (i,{i}) is in {(x,y)|x any, y in x} via x:={i}, y:=i.
QED

Is it possible to define a family of all classes? (NO, but i need to prove that)
Task: define F, such that for all P, P IN F <-> T.
to show T<-> (exists (i set): F[{i}]=P).
to show i:=?
F:={()}
Assume
(*For classes {a,b}_C := (a,b) \cup (b,a)  NO*)

Maybe it will require coding of "families of families".
Maybe then every object in the discussion should have a semantics of a pair: (level, object). It will allow to speak about families(and even more?).

(*
even super global choice doesn't help in specifying the proper class. Therefore epsilon operator is primary.
BUT there is a problem: it cannot be interpreted if phi <-> Bot.
(ε x : phi)

strange: "epsop : Prop_Expression -> Class_Expression option", and wrong

BUT, it can have special standard model: 1+V, but it opens gates for changng the logic from existence logic to definedness logic.
The solution is to make sure through axioms that it can never be used in wrong context. Is it possible?

(ε x : Bot)

Может быть можно определить дескрипторы аксиомами так, чтобы снаружи невозможно было понять, что речь идёт о V, но это невозможно было бы доказать.

(eps x: phi) exists <-> \exist (x set): phi



(iota x: phi) defined <-> \exist (x set):

*)
(*
ANY x:phi := (c {x|phi})
THE x:phi := (c {x|phi /\ (!x:phi)})     or  inter {x|phi /\ (!x:phi)}
optional:  (c {}) = Sets, or any other proper class. But it is useless, except for equality of definitions in the previous line.
(ε x : phi) := (c {x|phi})
phi[(c {x|phi})/x] is provable only if {x|phi} is nonempty and (c {x|phi}) is a set
*)
(**
(A C A) therefore from axiom (A C B) & (B C A) -> (A = B) , we have  (A C A) & (A C A) -> (A = A), and, finally, (A = A).
phi:=(v=A), so (A=B)-> ((A=A)->(B=A))  , so we have symmetry.
therefore for each fixed phi,  (A = B) -> (phi[A/v] <-> phi[B/v]) is provable.
this (A = B) -> (A C B) & (B C A)   follows from phi := (x in v) for theorem  (A = B) -> (phi[A/v] <-> phi[B/v]) . Indeed, (A = B) -> ((x in A) <-> (x in B)) is obtained.
   (A = B) -> (forall M: A in M <-> B in M)  it can't imply second axiom for formulas about A and B, for the case when A anb B are proper classes
  Sets = {w|True}           (* :Var->Prf *) (* note: use ax class constr instead *)
**)
(*
 {W|phi} C Sets                          (*:Var*Prop_Expression->Prf*)
 (W in {W|phi}) -> phi                   (*:Var*Prop_Expression->Prf*)

 forall x: x in Sets -> exists (U universe): (x in U) & (U in Sets)  (*:Var*Var->Prf*)
*)

if show_tests then let
in () end else ();

(*
Stmt_Expression_show ([],
*)
(* OR "not (z small in U)"
(z large in U)
<-->
not(exists f surj func from z to U)
*)
(*
(U tight)
<-->
(forall (z subclass of U):
  not(exists f surj func from z to U)
)
*)
(* BAD DEFINITION
(U tight)
<-->
{z in Pow U | not(exists f surj func from z to U)} is subclass of U
*)
(* BAD THEOREM(TRIVIAL)
(Here V = Sets.)
Thm: (V universe). (trivial in this formulation
1,2,3) obvious
4) obvious:
Since
((Pow V) = V)
and the following is the subclass of (Pow V)
{z in Pow V | not(exists f surj func from z to V)}
we obtain
{z in Pow V | not(exists f surj func from z to V)} is subclass of V.
Therefore (V is tight).
So (V is a universe).
QED
*)
(*


Large sets of the universe U:
LargeSets(U) := {z | (z subset U) and (not(exists f surj func from z to U))}.
-- doesn't help with V, since z are sets. (empty set for V)

Small sets of the universe U:
SmallSets(U) := U.

*)
(* bad
print_endl "";
print_endl "5': Limitation of size axiom";
print_endl "(X set) <-> (forall (f function): exists(y set): forall(x in X):(f(x) =/= y)  )";
*)
(****

print_endl "";
print_endl "";

****)

(** FUNCTION "SAVE THEOREM" **)
(**
saves the proven statemnt to the axioms
It will allow to avoid hidden variables in proofs.
It will allow to shorten the proofs.

**)
(*
fun save_thm (t:Thm) = ... .

save_thm : Thm -> new state of additonal axioms.
*)
*)

fun Stmt_Expression th tga fo = AStmt_Expression (th, tga, fo);


fun copyContentBetweenMarkers inputFileName =
  let
    val inFile = TextIO.openIn inputFileName
    val outFile = TextIO.openOut "CONTENT.ML"

    (* Helper to process lines *)
    fun loop (inStream, foundStart) =
      case TextIO.inputLine inStream of
          NONE => ()  (* End of file *)
        | SOME line =>
            if String.isPrefix "(*** TO PDF PART END ***)" line then
              (if foundStart then TextIO.output(outFile, line) else ();
               ())  (* Stop after END *)
            else if String.isPrefix "(*** TO PDF PART BEGIN ***)" line then
              (TextIO.output(outFile, line); loop (inStream, true))
            else if foundStart then
              (TextIO.output(outFile, line); loop (inStream, true))
            else
              loop (inStream, false)

  in
    loop (inFile, false);
    TextIO.closeIn inFile;
    TextIO.closeOut outFile
  end




(********

fun CMetaProp_Expression (t:Class_Expression) : Prop_Expression = (Val2VProp_Expression [] (VDec (t,TProp))); (* == (DecProp_Expression t)*)  (** probematic **)
(**
ToDo: add constructor DecProp_Expression.
In case of argument, which is not a code of a formula, it returns one specific, but unspecified formula.
(Let's say it is \bot, but it is not necessarily true.
Even though the theory \Fau is complete, and "knows" whether it is true or false, I prefer not to make certain nether of this options, because encoding of formulas is not specified as well, therefore there is no a priory right answer.

The encoding is not specified in order to avoid technicalities, and also it is a matter of a personal taste.

So nothing useful can be said about "(CMetaProp_Expression \emptyset)", because it depends on encoding.
)

**)

fun CMetaClass (t:Class_Expression) : Class_Expression = (Val2VClass [] (VDec (t,TProp))); (** probematic **)

********)
val OProp_Expression = OSmallType (SYCongTypeTerms (EQuote OProp))
val PProp_Expression = PEmb OProp_Expression;
val PProp     = PEmb OProp;


(*bad naming*)
fun CMetaProp_Expression (t:Class_Expression) : Prop_Expression  = FVal (VDec (t,OProp )); (* == (DecProp_Expression t) *)
fun CMetaClass    (t:Class_Expression) : Class_Expression = CVal (VDec (t,OClass)); (* == (DecClass t)    *)
fun CMetaProp_Expression_Expression (t:Class_Expression) : Prop_Expression Expression = EVal (VDec (t, OProp_Expression )); (* == (DecProp_Expression t) *)

val CDecProp_Expression_Expression = CMetaProp_Expression_Expression;
val CDecProp_Expression     = CMetaProp_Expression;
val CDecClass        = CMetaClass;



fun main_DEMO() = (
  use_color(); (**)
  (*
  show class (Class va (In ta tb));
  show fm (Neg (Exis vb (In tb (Class va (In ta tb)))));
  shen_test ();
  *)
  (* explicit forward proof *)
  let
    open GlobVar;
  val inFile = "demo_newchecker.ML";
  val _ = copyContentBetweenMarkers inFile;
  (*
    val thm_3_3_goal:Goal = ([], (In tB tA)-->(Set tB) );
    val _ = Stmt_Expression_show thm_3_3_goal;
    val thm1 = SetDef vB vx;
    val _ = Thm_show (thm1);
    val f = (Iff (Set tB) (Exis vx (In tx tB)));
    val thm2 = instance (f) tB vB;
    val _ = Thm_show (thm2);
    val thm3 = Cut thm1 thm2;
    val _ = Thm_show (thm3);
  *)
  (* idea: use VClass(*VClass*) instead of VClass at least here*)
  val _ = print_endl (sectioncolor^"Some elementary theorems"^Color_Off^":");
  val th5 = ExisR (EQuote (In ctB ctx)) (VClass(*VClass*) ctx) vx (Ident Fau (EQuote (In ctB ctx)));
  val _ = print "th5 : ";
  val _ = Thm_show th5;

  val th1 = Weak (EQuote (XCtx [(EQuote (In ctB ctx))])) (SetDef vB vx);
  val _ = print "th1 : ";
  val _ = Thm_show th1;
  val th2 = inst (VClass(*VClass*) ctB) th1;
  val _ = print "th2 : ";
  val _ = Thm_show th2;

  val inference = (def_to_intro th2);
  val arg = th5;
  val _ = print_endl (sectioncolor^"An inference rule"^Color_Off^":");
  val _ = print_endl "(((((((((";
  val _ = print "th5 : ";
  val _ = Thm_show arg;
  val _ = print_endl "------------------------------------------  (def_to_intro th2)";
  val res = (inference arg);
  val _ = print "res : ";
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";

  val _ = print_endl (sectioncolor^"An application of a deduction rule"^Color_Off^":");
  val res2 = ImplR res;
  val _ = print "res2 : ";
  val _ = Thm_show res2;

  val res2 = Omnis res2;
  val res2 = Credo res2;

    (** GOOD: **)
    val _ = print_endl "Using: shen_test ();";
    val _ = shen_test ();
    (**)
  (**
    (** VERY GOOD:*)
    val _ = print_endl "Using: prf_show res2;";
    val _ = prf_show res2;
  **)

  val res2 = Omnis res2;
  val res2 = Credo res2;

  (*val _ = print_endl ("");*)
  val _ = print_endl (sectioncolor^"Incompleteness-related statements"^Color_Off^":"); (*UBlue*)
  (*val _ = print_endl ("");*)
(*
*)
  (* val CProp_Expression = CEnc (VCongType TProp); *)
  (**! may not be true, but interesting:
  "
  val CProp_Expression = CEmb TProp;
  "
  now it should be something like
  "
  val CProp_Expression = CKappa (PEmb TProp);
  "
  PEmb = sem ???!!!
  **)

(*
  val CEncTau = CEnc (VTheoryTerm Tau);
  val CEncFau = CEnc (VTheoryTerm Fau);
  val CEncQau = CEnc (VTheoryTerm Qau);
*)
(*(CMetaProp_Expression (CMetaClass ))*)
  val vphicode = namelvl (sphi^sCode, Nat.zero, SOME Nat.zero)
(*  val vphicode = Variable_meta vphi;*)
  val tphi = CEVar vphicode;
  val fphi = (FVar vphi);
  val fphicode = (CDecProp_Expression (CEVar vphicode)); (*DEPRECATED*)
  val efphicode = (CDecProp_Expression_Expression (CEVar vphicode));
  val newefphi = (EyVar vphi): Prop_Expression Expression;
  val newfphi : Prop_Expression = FAntiquote (newefphi);
  val ectx = (EQuote (XCtx []));

  fun Loeb (efphi:Prop_Expression Expression) : Prop_Expression = (  (*(fphi:Prop_Expression)*)
    let
    (*val stm1 = Stmt_Expression Tau ectx (CMetaProp_Expression (CMetaClass tphi));*)
    val stm1 = Stmt_Expression Tau ectx efphi(*(EQuote fphi)*);
    val _ = Stmt_Expression_upp pp_init stm1;
    (*  val _ = print_endl ("03");*)
    val f001 = Truth stm1;
    (*    val _ = print_endl ("04");*)
    val fphi : Prop_Expression = FAntiquote (efphi);
    val f002 = Impl f001 fphi;
    val f003 = Truth (Stmt_Expression Tau ectx (EQuote f002));
    (**
    Idea:
    type depends on metalevel
    every type of every variable(?) becomes a class,
    **)
    val f004 = Truth (Stmt_Expression Tau ectx efphi(*(EQuote fphi)*)); (*(CMetaProp_Expression tphi)*)
    (*
  (**EERRRORORRR**)  val f004 = Truth (Stmt_Expression Tau ectx (*fphi*)(Val2VProp_Expression [] (VDec tphi)));(*(CMetaProp_Expression tphi)*)
    *)
    val f005 = Impl f003 f004;
    val f006 = Truth (Stmt_Expression Qau ectx (EQuote f005));
    in
      f006
    end
  );

  (*val f007 = Fora (vphicode,OClass) (Impl (Is tphi PProp_Expression ) f006);*)
  val _ = print_endl ("Let "^(TheoryTerm_upp pp_init Qau)^" be Robinson's arithmetic.");
  val _ = print_endl ("Let "^(TheoryTerm_upp pp_init Tau)^" be a recursively axiomatizable theory of classes. (The base theory of the proof assistant.)");
  val _ = print_endl ("Let "^(TheoryTerm_upp pp_init Fau)^" be an extension(not recursively axiomatizable) of "^(TheoryTerm_upp pp_init Tau)^" (in the extension\n\
\ of the language that has all Henkin constants), which is complete,\n\
\ and admits the reflection axiom.");
  val _ = print_endl ("The introducing of the types allows to hide both "^sGoedel^"'s encoding and decoding,\n and to keep all variables on the same metalevel.");
  (*"The types are even more simple than \"simple\" types of STLC: they don't even have functions. "*)
  val _ = print_endl (subsectioncolor^sLoeb ^ "'s theorem"^Color_Off^":");
  val _ = print_endl ("1) partially unfolded version, for demonstration purposes");
  val f007 = Fora (vphicode,OClass) (Impl (Is tphi PProp_Expression ) (Loeb (efphicode)));
  val _ = Prop_Expression_show f007;
  (*val _ = print_endl ("");*)
  (*val _ = print_endl (subsectioncolor^sLoeb ^ "'s theorem"^Color_Off^" (in the most laconic higher-order notation):"^Color_Off);*)
  val _ = print_endl ("2) in the most laconic higher-order notation");
  val f007 = Fora (vphi,TFm(*TProp*)) (Loeb newefphi);
  val _ = Prop_Expression_show f007;
  val f001 = Truth (AStmt_Expression (Tau, ectx, (EQuote Bot)));
  val f002 = Neg f001;
  val f003 = Truth (Stmt_Expression Tau ectx (EQuote f002));
  val f004 = Truth (Stmt_Expression Tau ectx (EQuote Bot) );
  val f005 = Impl (Neg f004) (Neg f003);
  val f006 = Truth (Stmt_Expression Qau ectx (EQuote f005));
  (*val _ = print_endl ("");*)
  val _ = print_endl (subsectioncolor^sGoedel^"'s second incompleteness theorem"^Color_Off^":"^Color_Off);
  val _ = Prop_Expression_show f006;
  (*val _ = print_endl ("");*)
  val _ = print_endl ("Host functional symbols: (DecProp : Class_Expression -> Prop_Expression), (EncProp : Prop_Expression -> Class_Expression)");

  (*TODO*)
(* sssss !Prop_Expression_pp *)
  val f  = (QuoteProp_Expression (In (AntiquoteClass ctta) ctb));
  val Prop_Expression_Expression_upp = Expression_upp (OProp:CongType) (Prop_Expression_upp:pp_state -> Prop_Expression -> string) pp_init;
  fun InBold i j = (QuoteProp_Expression (In (AntiquoteClass i) (AntiquoteClass j)))
  val f2 = (InBold ctta (QuoteClass ctb));
  val _ = print_endl ((sectioncolor^"Example of computation of antiquotations"^Color_Off^":\n")^
                            (Prop_Expression_Expression_upp f2)^"  "^ sRSquiggle ^"  "^(Prop_Expression_Expression_upp (f)));
  (**)
  (* TODO!!!: val _ = print_endl ((!Prop_Expression_pp (QuoteProp_Expression f))^"  "^ sIff ^"  "^(!Prop_Expression_pp (f2))); *)
  (*
  val q = Fora vf (Truth (Impl (Is tf PProp_Expression )(CMetaProp_Expression tA));
  val q = Fora vf (Impl (Is tf PProp_Expression ) (CMetaProp_Expression A));
  val _ = Prop_Expression_show q;
  *)
    (**)
  (*val _ = show_proof res2;*)
  in

    (* forward proof
         ⊢ (B set)

      B∈A ⊢ (B set)
         ⊢ (B∈A→ (B set))
    *)
    ()
  end;
  (* REPL, but I think it would be better and handy just to use this file as a library for PolyML.
  In absence of "theorems as types" approach, this opens ability to write a code that proves false statements. Therefore writing the run-time part is inevitable for safety.

  Technically, for debug purposes, I can just write code outside the main, instead of compiling and running.(Not with REPL.)

  let
    val a = TextIO.inputLine TextIO.stdIn;
    val s = case a of SOME s => s | NONE => "!"
  in
    print s
  end;
  *)
  (*
  val _ = show tvar x;
  val _ = show class (CEVar x);
  val _ = show fm (In (CEVar a) (CEVar b));
  *)
  ()
);

(* delete it when the project is done: *)
(*
main ();
*)

(** Theorems:
(P proper class) /\ (M set) --> ((P minus M) proper class)

Global choice axiom for classes: (works even for proper classes)

c - constructor

For all class A:
|-  (A non-empty) --> (c(A) in A)

Or maybe c is class?.. (No! then it is not a class!!! rather conglomerate.)

ax1: (A non-empty) --> (c(A) in A)
nice property: (c(A) in A) --> (c(A) defined)
thm: (A non-empty) --> (c(A) defined)


**)

(* (begin of comment was line 4181) *)
(**********)


(*
val Tau = CEncTau;
val Fau = CEncFau;
*)


fun main() = (
  use_color();
  (*main_DEMO ();*)

  ()
);

(* *********************)



