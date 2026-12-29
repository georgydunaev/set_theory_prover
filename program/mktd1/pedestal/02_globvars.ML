(**
  program/mktd1/pedestal/02_globvars.ML
**)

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
val vF = zero_name "F";
val vG = zero_name "G";
val vH = zero_name "H";
val vI = zero_name "I";
val vK = zero_name "K";
val vL = zero_name "L";
val vM = zero_name "M";
val vN = zero_name "N";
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

(** Small Greek letters as variables **)

(** Capital Greek letters as variables **)

val vGamma = zero_name s_context_variable;

(** The variable of sort Theory in statements "for any theory" **)
val vTheory = zero_name s_theory_variable;

(** Class Variables **)

fun CEwVar v = CEVar (v)
val ctf = CEwVar vf;
val ctg = CEwVar vg;
val cth = CEwVar vh;
val ctt = CEwVar vt;
val ctu = CEwVar vu;
val ctv = CEwVar vv;
val ctw = CEwVar vw;
val ctx = CEwVar vx;
val cty = CEwVar vy;
val ctz = CEwVar vz;

val ctD = CEwVar vD;
val ctF = CEwVar vF;
val ctG = CEwVar vG;
val ctH = CEwVar vH;
val ctK = CEwVar vK;
val ctP = CEwVar vP;
val ctQ = CEwVar vQ;
val ctR = CEwVar vR;
val ctT = CEwVar vT;
val ctU = CEwVar vU;
val ctV = CEwVar vV;
val ctW = CEwVar vW;
val ctX = CEwVar vX;
val ctY = CEwVar vY;
val ctZ = CEwVar vZ;




(** Formula variables for demonstrations.  [WHY] D10 (2026-12-03): until then they were
    "closed formulas" TpCF n, a temporary constructor outside the model; a formula variable
    EAnti (EVar v) plays the same role in the propositional examples. **)

fun CF (n:string) : Truth.Expression = EAnti (EVar (zero_name n));
val II = (CF "II");
val PP = (CF "PP");
end;
unmute ();

fun TyBind x y = (TyBound_id ( (x,y)));

(** Synonyms. (The types may be explicitly specified here later.) **)
(* (0) Stage 1b: Head-Injected Truth.Expre Constructors *)
val HPBot   : Truth.Expre = HP TpBot ;
val HPTop   : Truth.Expre = HP TpTop ;

val HPNeg   : Truth.Expression -> Truth.Expre = HP o TpNeg;
val HPConj  : Truth.Expression list -> Truth.Expre = HP o TpConj;
val HPAnd   : Truth.Expression * Truth.Expression -> Truth.Expre = fn (p, q) => HPConj [p, q];
val HPDisj  : Truth.Expression list -> Truth.Expre = HP o TpDisj;
val HPOr    : Truth.Expression * Truth.Expression -> Truth.Expre = fn (p, q) => HPDisj [p, q];
val HPImpl  : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpImpl;
val HPIff   : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpIff;
val HPIn    : Class.Expression * Class.Expression -> Truth.Expre = HP o TpIn;
(* [WHY] D3: a defined predicate is the generic head TpSymbol, and its meaning is the registry
   definition (def_tight_class, def_class_of_ordinals, ...). Each name is spelled only in this block.
   The name of a unary predicate starts with "is"; shared/libs/notation.ML says how it looks:
   isOrdClass(x), but x set for the name isSet. HPSymClass1 builds a unary head whose flag says that
   it stands before its argument, HPSymClass1Post one that stands after it, HPSymClass2 a binary
   infix one (Subclass, shown as an inclusion sign); destHPSymClass1/2 recognise them. *)
fun HPSymClass1 (name : string) (u : Class.Expression) : Truth.Expre =
  HP (TpSymbol (name, false, [EInject (HLO (VClass u))]));
fun HPSymClass1Post (name : string) (u : Class.Expression) : Truth.Expre =
  HP (TpSymbol (name, true, [EInject (HLO (VClass u))]));   (* displayed after its argument *)
fun HPSymClass2 (name : string) ((a, b) : Class.Expression * Class.Expression) : Truth.Expre =
  HP (TpSymbol (name, true, [EInject (HLO (VClass a)), EInject (HLO (VClass b))]));
fun destHPSymClass2 (name : string) (f : Truth.Expre) : (Class.Expression * Class.Expression) option =
  case f of
      HP (TpSymbol (n, _, [EInject (HLO (VClass a)), EInject (HLO (VClass b))])) =>
        if n = name then SOME (a, b) else NONE
    | _ => NONE;
fun destHPSymClass1 (name : string) (f : Truth.Expre) : Class.Expression option =
  case f of
      HP (TpSymbol (n, _, [EInject (HLO (VClass u))])) => if n = name then SOME u else NONE
    | _ => NONE;
val HPEq    : Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "Eq";
val destHPEq = destHPSymClass2 "Eq";
val HPLess  : Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "CardLess";
val destHPLess = destHPSymClass2 "CardLess";
val HPSub   : Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "Subclass";
val destHPSub = destHPSymClass2 "Subclass";
val HPLessEq: Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "CardLessEq";
val HPSet          : Class.Expression -> Truth.Expre = HPSymClass1Post "isSet";
val destHPSet = destHPSymClass1 "isSet";
(* [WHY] Views for code that inspects formulas: the old patterns EInject (HP (TpEq (a, b))) and
   EInject (HP (TpSet t)) become  case eqParts f of SOME (a, b) => ...  (D3). *)
fun eqParts (f : Truth.Expression) : (Class.Expression * Class.Expression) option =
  case f of EInject h => destHPEq h | _ => NONE;
fun setPart (f : Truth.Expression) : Class.Expression option =
  case f of EInject h => destHPSet h | _ => NONE;
val HPProper       : Class.Expression -> Truth.Expre = HPSymClass1Post "isProper";
val HPClassPreuniverse  : Class.Expression -> Truth.Expre = HPSymClass1Post "isClassPreuniverse";
val HPClassUniverse     : Class.Expression -> Truth.Expre = HPSymClass1Post "isClassUniverse";
val HPUniverse     : Class.Expression -> Truth.Expre = HPSymClass1Post "isUniverse";
val HPTrans        : Class.Expression -> Truth.Expre = HPSymClass1 "isTransClass";
val HPHereditary   : Class.Expression -> Truth.Expre = HPSymClass1 "isHereditary";
val HPPowerful     : Class.Expression -> Truth.Expre = HPSymClass1 "isPowerful";
val HPPairful      : Class.Expression -> Truth.Expre = HPSymClass1 "isPairful";
val HPTight        : Class.Expression -> Truth.Expre = HPSymClass1 "isTight";
val HPInd          : Class.Expression -> Truth.Expre = HPSymClass1 "isIndClass";
val HPOrd          : Class.Expression -> Truth.Expre = HPSymClass1 "isOrdClass";
val destHPOrd = destHPSymClass1 "isOrdClass";
val HPCard         : Class.Expression -> Truth.Expre = HPSymClass1 "isCard";
val HPSingleton    : Class.Expression -> Truth.Expre = HPSymClass1Post "isSingleton";
val HPFlat         : Class.Expression -> Truth.Expre = HPSymClass1Post "isFlat";
val HPConcentrated : Class.Expression -> Truth.Expre = HPSymClass1Post "isConcentrated";
val HPFamily       : Class.Expression -> Truth.Expre = HPSymClass1Post "isFamily";
val HPSetValued    : Class.Expression -> Truth.Expre = HPSymClass1Post "isSetValued";
val HPClassFunc    : Class.Expression -> Truth.Expre = HPSymClass1Post "isClassFunction";
val HPInjective    : Class.Expression -> Truth.Expre = HPSymClass1Post "isInjective";
val HPClassInjection : Class.Expression -> Truth.Expre = HPSymClass1Post "isClassInjection";
val destHPClassInjection = destHPSymClass1 "isClassInjection";
val HPFunc         : Class.Expression -> Truth.Expre = HPSymClass1Post "isFunc";

val HPFora     : Fm_TyBound_t -> Truth.Expre = HP o TpFora ;
val HPExis     : Fm_TyBound_t -> Truth.Expre = HP o TpExis ;
(* [WHY] D11 option 2: at most one and exists unique are binder symbols defined by def_at_most_one_binder
   and def_exists_unique_binder (06_definitions.ML); the constructors TpUniq / TpExisUniq are retired. *)
val HPUniq     : Fm_TyBound_t -> Truth.Expre = fn b => HP (TpBinder ("AtMostOne", b));
val HPExisUniq : Fm_TyBound_t -> Truth.Expre = fn b => HP (TpBinder ("ExistsUnique", b));
val HPHolds    : Stmt.Expression -> Truth.Expre = HP o TpHolds;
val HPFFI      : Large.Term.Expression * Large.Term.Expression * Variable.Expression -> Truth.Expre = HP o TpFFI;
val HPIFV      : Variable.Expression * Large.Term.Expression -> Truth.Expre = HP o TpIFV;
val HPCtxIFV   : Variable.Expression * Large.Obj.Expression -> Truth.Expre = HP o TpCtxIFV;

(* (1) Level 1: Truth.Expression (= Fm) Constructors *)
val EPBot   = EInject HPBot;
val EPTop   = EInject HPTop;
(*----*)
val EPNeg   = EInject o HPNeg;
val EPAnd   = EInject o HPAnd;
val EPOr    = EInject o HPOr;
val EPImpl  = EInject o HPImpl;
val EPEq    = EInject o HPEq;
val EPSub   = EInject o HPSub;
val EPIff   = EInject o HPIff;
val EPIn    = EInject o HPIn;
val EPSet          = EInject o HPSet;
val EPFunc         = EInject o HPFunc;

val EPFora     = EInject o HPFora;
val EPExis     = EInject o HPExis;
val EPHolds    = EInject o HPHolds;
val EPFFI      = EInject o HPFFI;
val EPIFV      = EInject o HPIFV;
val EPCtxIFV   = EInject o HPCtxIFV;

(* (2) Formula-Level Aliases (F<Stem> and Canonical Type-Postfixed F<Stem>_<ArgTypes>_Truth_Expression) *)
val FBot   = Fm_id EPBot;
val FTop   = Fm_id EPTop;
(*----*)
val FNeg   = Fm_id o EPNeg;
val FAnd   = Fm_id o EPAnd;
val FOr    = Fm_id o EPOr;
val FImpl  = Fm_id o EPImpl;
val FEq    = Fm_id o EPEq;
val FSub   = Fm_id o EPSub;
val FIff   = Fm_id o EPIff;
val FIn    = Fm_id o EPIn;
val FSet          = Fm_id o EPSet;
val FFunc         = Fm_id o EPFunc;

val FFora     = Fm_id o EPFora;
val FExis     = Fm_id o EPExis;
val FHolds    = Fm_id o EPHolds;
val FFFI      = Fm_id o EPFFI;
val FIFV      = Fm_id o EPIFV;
val FCtxIFV   = Fm_id o EPCtxIFV;

(* Canonical type-postfixed Truth.Expression (= Fm) constructors: *)
fun FFFI_Term_Variable_Term_Truth_Expression (t : Large.Term.Expression, x : Variable.Expression, phi : Large.Term.Expression) : Truth.Expression =
  FFFI (phi, t, x);

val HPSemiSingleton : Class.Expression -> Truth.Expre =
  fn s => HP (TpSymbol ("isSemiSingleton", true, [class_expr_to_large_obj s]));

val HPLimitOrd : Class.Expression -> Truth.Expre =
  fn A => HP (TpSymbol ("isLimitOrd", false, [class_expr_to_large_obj A]));
val FLimitOrd : Class.Expression -> Truth.Expression = Fm_id o EInject o HPLimitOrd;

(** Curried constructors for classes **)


fun Fora (vty:TyVariable) f =
  FFora (Fm_TyBound_id (TyBound_id ( (vty, f))));
fun Exis (vty:TyVariable) f =
  FExis (Fm_TyBound_id (TyBound_id ( (vty, f))));

(**)


(**
(for "'Class_Truth_FUNEX" variant of the implementation)
**)
fun Class v f = CKappa (ClassBound v f);

fun Eps   v f =   CEps (ClassBound v f);
fun Iota  v f =  CIota (ClassBound v f);

val EmptySet    = CEmptySet   ;
fun Power t     = CPower t    ;
fun Image t1 t2 = CImage (t1, t2);
val Sets        = CSets       ;

fun   Truth_Expression_eq (f1:  Truth.Expression) (f2:  Truth.Expression) : bool = (f1 = f2)
fun Theory_Expression_eq (h1:Theory.Expression) (h2:Theory.Expression) : bool = (h1 = h2)


fun Holds s = FHolds s;

val Bot = FBot;
val Top = FTop;

fun Neg  f     = FNeg  f;
fun Eq   t1 t2 = FEq   (t1, t2);
fun Impl t1 t2 = FImpl (t1, t2);
fun Iff  t1 t2 = FIff  (t1, t2);
fun Conj (ts : Truth.Expression list) = Fm_id (EInject (HPConj ts));
fun Disj (ts : Truth.Expression list) = Fm_id (EInject (HPDisj ts));
fun And  t1 t2 = FAnd  (t1, t2);
fun Or   t1 t2 = FOr   (t1, t2);

fun In   t1 t2 = FIn   (t1, t2);
fun Sub  t1 t2 = FSub  (t1, t2);

fun Set  t     = FSet  t;
fun Func t     = FFunc t;

val EmptySet = CEmptySet;
fun Power t  = (CPower (t));
val Sets     = CSets    ;

infix -->
val op --> = FImpl

infix /\
val op /\ = FAnd

infix \/
val op \/ = FOr

infix <->
val op <-> = FIff

infix <-->
val op <--> = FIff

structure FormulaASCII =
struct
  val T = FTop
  val F = FBot
  val op --> = FImpl
  val op <--> = FIff
  val op /\ = FAnd
  val op \/ = FOr
end;


open ProofTerms;  (* MP_prf, Cut_prf, ...: generated, mktd1/pedestal/proof_passes.ML *)

fun  EqDef_prf x y   = Prf_id (PPedestalDef_prf ("def_class_eq", [x, y]));
fun SubDef_prf A B x = Prf_id (PPedestalDef_prf ("def_subclass", [A, B, x]));
fun SetDef_prf B x   = Prf_id (PPedestalDef_prf ("def_is_set", [B, x]));
fun PowClassDef_prf K x = Prf_id (PPedestalDef_prf ("def_power_class", [K, x]));
(*
Write a proof
*)
(* NOT OBSOLETE DERIVATION *******************)


val CEVar  = EVar;


