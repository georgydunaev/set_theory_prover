(**
  program/newchecker/02_globvars.ML
  Component lines 2531..3226 of newchecker architecture.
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

(** Small Greek letters as variables **)

(** Capital Greek letters as variables **)

val vGamma = zero_name sGamma;

(** Class Variables **)

fun CEwVar v = CEVar (LVariable_id v)
val ctd = CEwVar vd;
val cte = CEwVar ve;
val ctf = CEwVar vf;
val ctg = CEwVar vg;
val cth = CEwVar vh;
val cti = CEwVar vi;
val ctj = CEwVar vj;
val ctk = CEwVar vk;
val ctl = CEwVar vl;
val ctm = CEwVar vm;
val ctn = CEwVar vn;
(*val cto = CEwVar vo;*)
val ctp = CEwVar vp;
val ctq = CEwVar vq;
val ctr = CEwVar vr;
val cts = CEwVar vs;
val ctt = CEwVar vt;
val ctu = CEwVar vu;
val ctv = CEwVar vv;
val ctw = CEwVar vw;
val ctx = CEwVar vx;
val cty = CEwVar vy;
val ctz = CEwVar vz;

val ctD = CEwVar vD;
val ctE = CEwVar vE;
val ctF = CEwVar vF;
val ctG = CEwVar vG;
val ctH = CEwVar vH;
val ctI = CEwVar vI;
val ctJ = CEwVar vJ;
val ctK = CEwVar vK;
val ctL = CEwVar vL;
val ctM = CEwVar vM;
val ctN = CEwVar vN;
val ctO = CEwVar vO;
val ctP = CEwVar vP;
val ctQ = CEwVar vQ;
val ctR = CEwVar vR;
val ctS = CEwVar vS;
val ctT = CEwVar vT;
val ctU = CEwVar vU;
val ctV = CEwVar vV;
val ctW = CEwVar vW;
val ctX = CEwVar vX;
val ctY = CEwVar vY;
val ctZ = CEwVar vZ;



(** Mono
val tphi = CEVar vphi;
*)



(** Formula variables for demonstrations.  [WHY] D10 (2026-12-03): until then they were
    "closed formulas" TpCF n, a temporary constructor outside the model; a formula variable
    EAnti (EVar v) plays the same role in the propositional examples. **)

fun CF (n:string) : Truth.Expression = EAnti (EVar (zero_name n));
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
unmute ();
(**
fun semantics (va:Large.Obj.Expression):Class.Expression =
  case va of
  | VClass t => t
  | va => Enc va
; (* Maybe it need to be better defined. *)
**)
(*todo*)

(* STRANGE: *)
val boxedA =
  (EVar GlobVar.vA);
val boxedA_Expression =
  (EInject (HHI (OpConstructor (UExpression boxedA))));

(* GOOD: *)
val lazyboxedA =
  ((EAnti) (EVar GlobVar.vA));
val lazyboxedA_Expression =
  (EInject (HHI (OpConstructor (UExpression lazyboxedA))));


fun Ctx_isEmpty ((XCtx l):Ctx) : bool = (List.null l);

fun Ctx_Expression_isEmpty (gt:Ctx.Expression) : bool = (
  case gt of
    EVar    _ => raise (excErr "CONTEXT IS OR HAS A CONTEXT VARIABLE")
  | EInject qh => Ctx_Expre_isEmpty qh (*EQuote  q => Ctx_isEmpty q*)
  | _         => raise (excErr "NOT YET DEVELOPED")
)
and
    Ctx_Expre_isEmpty (qh:Ctx_Expre) : bool = (
  case qh of
    Ctx_t2Expre_tmp (c:Ctx) => Ctx_isEmpty c
)
(*qh: Ctx_Expre *)
(*gh: Fm_Expre erpxE_List_Expre *)
(*lh: ('a_Expre sion, 'a_Expre erpxE_List_Expre sion) pList *)
(**

**)
(**
val  LBind :  LVariable * 'b -> ( LVariable, 'b) AnyBound_p
 = AnyBind;
val TyBind : TyVariable * 'b -> (TyVariable, 'b) AnyBound_p
 = AnyBind;
**)
fun  LBind x y = ( LBound_id ((**AnyBind**) (x,y)));
fun TyBind x y = (TyBound_id ((**AnyBind**) (x,y)));


fun Bind0 (v:Variable) (f:Truth.Expression)
: Truth.Expression LBound =
(
  (* (EInject (HLD (LBound *)
  (LBind (LVariable_id v) f)
  (* ))) *)
);

fun LPrediBind v f = LPredicate_id (LTpDef (Bind0 v f));
(* OR
fun predBind  v f =  EInject (HLD (LBound_id (LBind (v, f))));?*)
(*** NO NEED ANYMORE
fun newFora
  ((a,b):Huge_Col_Expre sion * LPredicate_Expre sion)
  : Truth_Expre sion =
  EInject (HP (TpFora (a,b)));
***)
(*aaaa
fun newBind (v:Variable.Expre) (f:Truth.Expression.Expre)
: Truth.Expression.LBound.Expre =
(
  (* (EInject (HLD *)
  (LBound_id (LBind ((LVariable_id v), f)))
  (* )) *)
);
*)
(*hhh*)
(** Synonyms. (The types may be explicitly specified here later.) **)
(* (0) Stage 1b: Head-Injected Truth.Expre Constructors *)
val HPBot   : Truth.Expre = HP TpBot ;
val HPTop   : Truth.Expre = HP TpTop ;

val HPNeg   : Truth.Expression -> Truth.Expre = HP o TpNeg;
val HPAnd   : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpAnd;
val HPOr    : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpOr;
val HPImpl  : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpImpl;
val HPIff   : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpIff;
val HPIn    : Class.Expression * Class.Expression -> Truth.Expre = HP o TpIn;
(*todo
val HPIs    : Class.Expression * LPredicate.Expression -> Truth.Expre = HP o TpIs;
*)
(* [WHY] D3: a defined predicate is the generic head TpSymbol, and its meaning is the registry
   definition (DefTightClass, DefClassOfOrdinals, ...). Each name is spelled only in this block;
   HPSymClass1 builds a unary prefix head (Ord(x)), HPSymClass1Post a postfix one
   (x proper), HPSymClass2 a binary infix one (A Sub B, shown by libs/notation.ML);
   destHPSymClass1/2 recognise them. *)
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
val HPLess  : Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "Less";
val destHPLess = destHPSymClass2 "Less";
val HPSub   : Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "Sub";
val destHPSub = destHPSymClass2 "Sub";
val HPLessEq: Class.Expression * Class.Expression -> Truth.Expre = HPSymClass2 "LessEq";
val HPSet          : Class.Expression -> Truth.Expre = HPSymClass1Post "set";
val destHPSet = destHPSymClass1 "set";
(* [WHY] Views for code that inspects formulas: the old patterns EInject (HP (TpEq (a, b))) and
   EInject (HP (TpSet t)) become  case eqParts f of SOME (a, b) => ...  (D3). *)
fun eqParts (f : Truth.Expression) : (Class.Expression * Class.Expression) option =
  case f of EInject h => destHPEq h | _ => NONE;
fun setPart (f : Truth.Expression) : Class.Expression option =
  case f of EInject h => destHPSet h | _ => NONE;
val HPProper       : Class.Expression -> Truth.Expre = HPSymClass1Post "proper";
val HPUniverse     : Class.Expression -> Truth.Expre = HPSymClass1Post "universe";
val HPTrans        : Class.Expression -> Truth.Expre = HPSymClass1 "Tr";
val HPHereditary   : Class.Expression -> Truth.Expre = HPSymClass1 "Hereditary";
val HPPowerful     : Class.Expression -> Truth.Expre = HPSymClass1 "Powerful";
val HPPairful      : Class.Expression -> Truth.Expre = HPSymClass1 "Pairful";
val HPTight        : Class.Expression -> Truth.Expre = HPSymClass1 "Tight";
val HPInd          : Class.Expression -> Truth.Expre = HPSymClass1 "Ind";
val HPOrd          : Class.Expression -> Truth.Expre = HPSymClass1 "Ord";
val destHPOrd = destHPSymClass1 "Ord";
val HPCard         : Class.Expression -> Truth.Expre = HPSymClass1 "Card";
val HPSingleton    : Class.Expression -> Truth.Expre = HPSymClass1Post "singleton";
val HPFlat         : Class.Expression -> Truth.Expre = HPSymClass1Post "flat proper values";
val HPConcentrated : Class.Expression -> Truth.Expre = HPSymClass1Post "concentrated set values";
val HPFamily       : Class.Expression -> Truth.Expre = HPSymClass1Post "family";
val HPSetValued    : Class.Expression -> Truth.Expre = HPSymClass1Post "set-valued";
val HPClassFunc    : Class.Expression -> Truth.Expre = HPSymClass1Post "class-function";
val HPInjective    : Class.Expression -> Truth.Expre = HPSymClass1Post "injective";
val destHPInjective = destHPSymClass1 "injective";
val HPFunc         : Class.Expression -> Truth.Expre = HPSymClass1Post "function";

val HPFora     : Fm_TyBound_t -> Truth.Expre = HP o TpFora ;
val HPExis     : Fm_TyBound_t -> Truth.Expre = HP o TpExis ;
(* [WHY] D11 option 2: at most one and exists unique are binder symbols defined by DefAtMostOne
   and DefExistsUnique (06_definitions.ML); the constructors TpUniq / TpExisUniq are retired. *)
val HPUniq     : Fm_TyBound_t -> Truth.Expre = fn b => HP (TpBinder ("AtMostOne", b));
val HPExisUniq : Fm_TyBound_t -> Truth.Expre = fn b => HP (TpBinder ("ExistsUnique", b));
fun HPBinder (name : string) (b : Fm_TyBound_t) : Truth.Expre = HP (TpBinder (name, b));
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
val EPLess  = EInject o HPLess;
val EPLessEq= EInject o HPLessEq;
(*
val EPIs    = EInject o HPIs;
*)
val EPSet          = EInject o HPSet;
val EPProper       = EInject o HPProper;
val EPUniverse     = EInject o HPUniverse;
val EPTrans        = EInject o HPTrans;
val EPHereditary   = EInject o HPHereditary;
val EPPowerful     = EInject o HPPowerful;
val EPPairful      = EInject o HPPairful;
val EPTight        = EInject o HPTight;
val EPInd          = EInject o HPInd;
val EPOrd          = EInject o HPOrd;
val EPCard         = EInject o HPCard;
val EPSingleton    = EInject o HPSingleton;
val EPFlat         = EInject o HPFlat;
val EPConcentrated = EInject o HPConcentrated;
val EPFamily       = EInject o HPFamily;
val EPSetValued    = EInject o HPSetValued;
val EPClassFunc    = EInject o HPClassFunc;
val EPInjective    = EInject o HPInjective;
val EPFunc         = EInject o HPFunc;

val EPFora     = EInject o HPFora;
val EPExis     = EInject o HPExis;
val EPUniq     = EInject o HPUniq;
val EPExisUniq = EInject o HPExisUniq;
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
val FLess  = Fm_id o EPLess;
val FLessEq= Fm_id o EPLessEq;
(*
val FIs    = Fm_id o EPIs;
*)
val FSet          = Fm_id o EPSet;
val FProper       = Fm_id o EPProper;
val FUniverse     = Fm_id o EPUniverse;
val FTrans        = Fm_id o EPTrans;
val FHereditary   = Fm_id o EPHereditary;
val FPowerful     = Fm_id o EPPowerful;
val FPairful      = Fm_id o EPPairful;
val FTight        = Fm_id o EPTight;
val FInd          = Fm_id o EPInd;
val FOrd          = Fm_id o EPOrd;
val FCard         = Fm_id o EPCard;
val FSingleton    = Fm_id o EPSingleton;
val FFlat         = Fm_id o EPFlat;
val FConcentrated = Fm_id o EPConcentrated;
val FFamily       = Fm_id o EPFamily;
val FSetValued    = Fm_id o EPSetValued;
val FClassFunc    = Fm_id o EPClassFunc;
val FInjective    = Fm_id o EPInjective;
val FFunc         = Fm_id o EPFunc;

val FFora     = Fm_id o EPFora;
val FExis     = Fm_id o EPExis;
val FUniq     = Fm_id o EPUniq;
val FExisUniq = Fm_id o EPExisUniq;
val FHolds    = Fm_id o EPHolds;
val FFFI      = Fm_id o EPFFI;
val FIFV      = Fm_id o EPIFV;
val FCtxIFV   = Fm_id o EPCtxIFV;

(* Canonical type-postfixed Truth.Expression (= Fm) constructors: *)
val FBot_Truth_Expression  : Truth.Expression = FBot;
val FTop_Truth_Expression  : Truth.Expression = FTop;
val FNeg_Truth_Truth_Expression       : Truth.Expression -> Truth.Expression = FNeg;
val FImpl_Truth_Truth_Truth_Expression: Truth.Expression * Truth.Expression -> Truth.Expression = FImpl;
val FIff_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression -> Truth.Expression = FIff;
val FAnd_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression -> Truth.Expression = FAnd;
val FOr_Truth_Truth_Truth_Expression  : Truth.Expression * Truth.Expression -> Truth.Expression = FOr;
val FIn_Class_Class_Truth_Expression  : Class.Expression * Class.Expression -> Truth.Expression = FIn;
val FEq_Class_Class_Truth_Expression  : Class.Expression * Class.Expression -> Truth.Expression = FEq;
val FSub_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression = FSub;
val FLess_Class_Class_Truth_Expression  : Class.Expression * Class.Expression -> Truth.Expression = FLess;
val FLessEq_Class_Class_Truth_Expression: Class.Expression * Class.Expression -> Truth.Expression = FLessEq;
val FSet_Class_Truth_Expression          : Class.Expression -> Truth.Expression = FSet;
val FProper_Class_Truth_Expression       : Class.Expression -> Truth.Expression = FProper;
val FUniverse_Class_Truth_Expression     : Class.Expression -> Truth.Expression = FUniverse;
val FTrans_Class_Truth_Expression        : Class.Expression -> Truth.Expression = FTrans;
val FHereditary_Class_Truth_Expression   : Class.Expression -> Truth.Expression = FHereditary;
val FPowerful_Class_Truth_Expression     : Class.Expression -> Truth.Expression = FPowerful;
val FPairful_Class_Truth_Expression      : Class.Expression -> Truth.Expression = FPairful;
val FTight_Class_Truth_Expression        : Class.Expression -> Truth.Expression = FTight;
val FInd_Class_Truth_Expression          : Class.Expression -> Truth.Expression = FInd;
val FOrd_Class_Truth_Expression          : Class.Expression -> Truth.Expression = FOrd;
val FCard_Class_Truth_Expression         : Class.Expression -> Truth.Expression = FCard;
val FSingleton_Class_Truth_Expression    : Class.Expression -> Truth.Expression = FSingleton;
val FFlat_Class_Truth_Expression         : Class.Expression -> Truth.Expression = FFlat;
val FConcentrated_Class_Truth_Expression : Class.Expression -> Truth.Expression = FConcentrated;
val FFamily_Class_Truth_Expression       : Class.Expression -> Truth.Expression = FFamily;
val FSetValued_Class_Truth_Expression    : Class.Expression -> Truth.Expression = FSetValued;
val FClassFunc_Class_Truth_Expression    : Class.Expression -> Truth.Expression = FClassFunc;
val FInjective_Class_Truth_Expression    : Class.Expression -> Truth.Expression = FInjective;
val FFunc_Class_Truth_Expression         : Class.Expression -> Truth.Expression = FFunc;
val FFora_FmTyBound_Truth_Expression     : Fm_TyBound_t -> Truth.Expression = FFora;
val FExis_FmTyBound_Truth_Expression     : Fm_TyBound_t -> Truth.Expression = FExis;
val FUniq_FmTyBound_Truth_Expression     : Fm_TyBound_t -> Truth.Expression = FUniq;
val FExisUniq_FmTyBound_Truth_Expression : Fm_TyBound_t -> Truth.Expression = FExisUniq;
val FHolds_Stmt_Truth_Expression         : Stmt.Expression -> Truth.Expression = FHolds;
val FFFI_LargeTerm_LargeTerm_Variable_Truth_Expression : Large.Term.Expression * Large.Term.Expression * Variable.Expression -> Truth.Expression = FFFI;
fun HPFFI_Term_Variable_Term (t : Large.Term.Expression, x : Variable.Expression, phi : Large.Term.Expression) : Truth.Expre =
  HP (TpFFI (phi, t, x));
fun FFFI_Term_Variable_Term_Truth_Expression (t : Large.Term.Expression, x : Variable.Expression, phi : Large.Term.Expression) : Truth.Expression =
  FFFI (phi, t, x);
val FIFV_Variable_LargeTerm_Truth_Expression : Variable.Expression * Large.Term.Expression -> Truth.Expression = FIFV;
val FCtxIFV_Variable_LargeObj_Truth_Expression : Variable.Expression * Large.Obj.Expression -> Truth.Expression = FCtxIFV;

(* Descriptive & conservative-symbol Stage 1a/1b/1c Truth.Expression (= Fm) constructors: *)
val FIsSet    : Class.Expression -> Truth.Expression = FSet;
val FIsSet_Class_Truth_Expression : Class.Expression -> Truth.Expression = FSet_Class_Truth_Expression;
val FIsProper : Class.Expression -> Truth.Expression = FProper;
val FIsProper_Class_Truth_Expression : Class.Expression -> Truth.Expression = FProper_Class_Truth_Expression;
val FTransitive : Class.Expression -> Truth.Expression = FTrans;
val FTransitive_Class_Truth_Expression : Class.Expression -> Truth.Expression = FTrans_Class_Truth_Expression;
val FOrdinal  : Class.Expression -> Truth.Expression = FOrd;
val FOrdinal_Class_Truth_Expression : Class.Expression -> Truth.Expression = FOrd_Class_Truth_Expression;
val FInductive : Class.Expression -> Truth.Expression = FInd;
val FInductive_Class_Truth_Expression : Class.Expression -> Truth.Expression = FInd_Class_Truth_Expression;
val FCardinal : Class.Expression -> Truth.Expression = FCard;
val FCardinal_Class_Truth_Expression : Class.Expression -> Truth.Expression = FCard_Class_Truth_Expression;
val FIsSingleton : Class.Expression -> Truth.Expression = FSingleton;
val FIsSingleton_Class_Truth_Expression : Class.Expression -> Truth.Expression = FSingleton_Class_Truth_Expression;
val FFlatProper : Class.Expression -> Truth.Expression = FFlat;
val FFlatProper_Class_Truth_Expression : Class.Expression -> Truth.Expression = FFlat_Class_Truth_Expression;
val FFunction : Class.Expression -> Truth.Expression = FFunc;
val FFunction_Class_Truth_Expression : Class.Expression -> Truth.Expression = FFunc_Class_Truth_Expression;
val FCardLeq  : Class.Expression * Class.Expression -> Truth.Expression = FLessEq;
val FCardLeq_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression = FLessEq_Class_Class_Truth_Expression;
val FCardLt   : Class.Expression * Class.Expression -> Truth.Expression = FLess;
val FCardLt_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression = FLess_Class_Class_Truth_Expression;

val HPSemiSingleton : Class.Expression -> Truth.Expre =
  fn s => HP (TpSymbol ("semi-singleton", true, [class_expr_to_large_obj s]));
val FSemiSingleton : Class.Expression -> Truth.Expression = Fm_id o EInject o HPSemiSingleton;
val FSemiSingleton_Class_Truth_Expression : Class.Expression -> Truth.Expression = FSemiSingleton;

val HPNatModel : Class.Expression -> Truth.Expre =
  fn M => HP (TpSymbol ("NatModel", false, [class_expr_to_large_obj M]));
val FNatModel : Class.Expression -> Truth.Expression = Fm_id o EInject o HPNatModel;
val FNatModel_Class_Truth_Expression : Class.Expression -> Truth.Expression = FNatModel;

val HPLimitOrd : Class.Expression -> Truth.Expre =
  fn A => HP (TpSymbol ("LimitOrd", false, [class_expr_to_large_obj A]));
val FLimitOrd : Class.Expression -> Truth.Expression = Fm_id o EInject o HPLimitOrd;
val FLimitOrd_Class_Truth_Expression : Class.Expression -> Truth.Expression = FLimitOrd;

val HPIndexedUnionClosed : Class.Expression -> Truth.Expre =
  fn U => HP (TpSymbol ("IndexedUnionClosed", false, [class_expr_to_large_obj U]));
val FIndexedUnionClosed : Class.Expression -> Truth.Expression = Fm_id o EInject o HPIndexedUnionClosed;
val FIndexedUnionClosed_Class_Truth_Expression : Class.Expression -> Truth.Expression = FIndexedUnionClosed;

val HPVStageLaws : Class.Expression -> Truth.Expre =
  fn V => HP (TpSymbol ("VStageLaws", false, [class_expr_to_large_obj V]));
val FVStageLaws : Class.Expression -> Truth.Expression = Fm_id o EInject o HPVStageLaws;
val FVStageLaws_Class_Truth_Expression : Class.Expression -> Truth.Expression = FVStageLaws;

val HPSemiSub : Class.Expression * Class.Expression -> Truth.Expre =
  fn (s, B) => HP (TpSymbol ("sss", true, [class_expr_to_large_obj s, class_expr_to_large_obj B]));
val FSemiSub : Class.Expression * Class.Expression -> Truth.Expression = Fm_id o EInject o HPSemiSub;
val FSemiSub_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression = FSemiSub;

val HPSetRankLaws : Class.Expression * Class.Expression -> Truth.Expre =
  fn (R, V) => HP (TpSymbol ("SetRankLaws", false, [class_expr_to_large_obj R, class_expr_to_large_obj V]));
val FSetRankLaws : Class.Expression * Class.Expression -> Truth.Expression = Fm_id o EInject o HPSetRankLaws;
val FSetRankLaws_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression = FSetRankLaws;

val HPTransfiniteApprox : Class.Expression * Class.Expression -> Truth.Expre =
  fn (G, g) => HP (TpSymbol ("TransfiniteApprox", false, [class_expr_to_large_obj G, class_expr_to_large_obj g]));
val FTransfiniteApprox : Class.Expression * Class.Expression -> Truth.Expression = Fm_id o EInject o HPTransfiniteApprox;
val FTransfiniteApprox_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression = FTransfiniteApprox;

(*
newchecker.ML:1400: error: Type error in function application.
   Function: FFora :
      Huge_Col_Expre sion * LPredicate_Expre sion -> Truth_Expre sion
   Argument: (ty, (Bind v f)) : TyVariable.B.t * 'a LBound
   Reason:
      Can't unify LPredicate_Expre sion with 'a LBound
         (Different type constructors)
Found near FFora (ty, (Bind v f))
*)
(*
fun f1' (elty : Huge.Col.Expression(*Type*)) : Huge_Col_Expre sion =
  elty(*(EInject (LTpDef tyv))*);
*)
(** Curried constructors for classes **)
(*
fun gg (pelb : Truth_Expre sion LBound)
  : Truth_Expre sion expre erpxE_LBound_Expre sion =
  (EInject (HLB pelb));

fun fu2 (pelb : Truth_Expre sion LBound)
  : LPredicate_Expre sion =
  (EInject (HLD (LTpDef (gg pelb))));
*)

(**
fun fu2 x = x;
fun Fora ((TyVariable_id (v,ty)):TyVariable) f =
  FFora (ty, fu2 (Bind v f));
fun Exis ((TyVariable_id (v,ty)):TyVariable) f =
  FExis (ty, fu2 (Bind v f));
**)
(*DELETE LATER
(* monstrosity: *)
fun fntmp v f = LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f))))

fun Fora (TyVariable_id (v,ty):TyVariable) f =
  FFora (ty, (fntmp v f));
fun Exis (TyVariable_id (v,ty):TyVariable) f =
  FExis (ty, (fntmp v f));
*)

fun Fora (vty:TyVariable) f =
  FFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, f))));
fun Exis (vty:TyVariable) f =
  FExis (Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, f))));

(**)

(*
fun Class v f = CKappa (LPredicate_id (LTpDef (LBind v f)));
fun Eps   v f =   CEps (LPredicate_id (LTpDef (LBind v f)));
fun Iota  v f =  CIota (LPredicate_id (LTpDef (LBind v f)));
*)
(** REJECTED
(**
(for "'Class_Truth_Fn_Expression_EXPRESSION" variant of the implementation)
**)
fun Class v f = CKappa (EInject (HQuote (Fm_LBound_id (LBind v (EInject (HQuote f))))));
**)

(**
(for "'Class_Truth_FUNEX" variant of the implementation)
**)
fun Class (LVariable_id v) f = CKappa (ClassBound v f);

(*
erpxE_LBound_Expre
HLB
*)
(** REJECTED
?
(**newer**)
fun Class_new v f = (
  (EInject (HC (CpKappa_new
  (EInject (HLB (AnyBind
    (
      (EInject
        (LVariable_Expre_id
          (*(HName ... )*)
          (tmp_Name_EXPRESSION v)        
        )
      )
    , 
      (EInject (HQuote f))
    )
  )))
  )))
);
*)
fun Eps   (LVariable_id v) f =   CEps (ClassBound v f);
fun Iota  (LVariable_id v) f =  CIota (ClassBound v f);

val EmptySet    = CEmptySet   ;
fun Power t     = CPower t    ;
fun Image t1 t2 = CImage (t1, t2);
val Sets        = CSets       ;

fun  Class_Expression_eq (t1: Class.Expression) (t2: Class.Expression) : bool = (t1 = t2)
fun   Truth_Expression_eq (f1:  Truth.Expression) (f2:  Truth.Expression) : bool = (f1 = f2)
fun Theory_Expression_eq (h1:Theory.Expression) (h2:Theory.Expression) : bool = (h1 = h2)

(* Rest_toValue is better
fun Restr_toClass r = case r of RSubst (v,t) => t;
*)
(*val None = CNone;*)
(*val Any  = CAny ;*)

(*fun Holds t1 t2 t3 = FHolds (t1, t2, t3);*)
fun Holds s = FHolds s;

val Bot = FBot;
val Top = FTop;

fun Neg  f     = FNeg  f;
fun Eq   t1 t2 = FEq   (t1, t2);
fun Impl t1 t2 = FImpl (t1, t2);
fun Iff  t1 t2 = FIff  (t1, t2);
fun And  t1 t2 = FAnd  (t1, t2);
fun Or   t1 t2 = FOr   (t1, t2);

fun In   t1 t2 = FIn   (t1, t2);
(*todo
fun Is   t  p  = FIs   (t , p );
*)
fun Sub  t1 t2 = FSub  (t1, t2);

fun Set  t     = FSet  t;
fun Func t     = FFunc t;

(** Default-typed quantifiers: Class (TClass = OpClass, the constant-true
    predicate on classes \lambda(C:Class). \top, i.e., the conglomerate of all
    classes) is the default type when a quantifier is written without an
    explicit type annotation:
      \forall x, \varphi(x)  :\equiv  \forall (x:Class), \varphi(x)
      \exists x, \varphi(x)  :\equiv  \exists (x:Class), \varphi(x)
**)
fun Fora_default (v:Variable) (f:Truth.Expression) : Truth.Expression =
  Fora (TyVariable_id (v, TClass)) f;
fun Exis_default (v:Variable) (f:Truth.Expression) : Truth.Expression =
  Exis (TyVariable_id (v, TClass)) f;

(** Bound (bounded) quantifiers (short forms using the default type Class):
      \forall (x \in Y), \varphi(x)  :\equiv  \forall (x:Class), (x \in Y) \rightarrow \varphi(x)
      \exists (x \in Y), \varphi(x)  :\equiv  \exists (x:Class), (x \in Y) \land \varphi(x)
**)
fun Fora_in (v:Variable, y:Class.Expression) (f:Truth.Expression) : Truth.Expression =
  Fora (TyVariable_id (v, TClass)) (Impl (In (EVar v) y) f);
fun Exis_in (v:Variable, y:Class.Expression) (f:Truth.Expression) : Truth.Expression =
  Exis (TyVariable_id (v, TClass)) (And (In (EVar v) y) f);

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
  val not_fm = FNeg
end;

(* Unfortunately, Unicode is not supported:
infix \226\138\134
val op \226\138\134 = CSub
*)

(* \208\155\208\190\208\178\208\184\209\130\209\140 \208\184\209\129\208\186\208\187\209\142\209\135\208\181\208\189\208\184\209\143 \208\191\209\128\208\184 \208\184\209\129\208\191\208\190\208\187\208\189\208\181\208\189\208\184\208\184 \208\180\208\187\209\143 \209\128\208\176\208\183\209\128\208\181\209\136\208\181\208\189\208\184\209\143 *)
(*
type Ctx_Expression  = Truth.Expression List (* Context *)
type Stmt_Expression = Theory.Expression * Ctx.Expression * Truth.Expression (* Statement *)
*)

fun Truth_Expression_in (x:Truth.Expression) (l:Truth.Expression.List) : bool =
  case l of
    [] => false
  | he::ta => if (Truth_Expression_eq he x) then true else (Truth_Expression_in x ta)
;


val ctx_map = List.map
(**???
(** Carried versions of proof constructers **)
val ApStmt = pAStmt
*)
(*val TpCheat_prf = PCheat_tree;*)

(* RETIRED 2026-12-03 with PCheat_prf (D9):
fun     cheat_prf wau l tA = Prf_id (PCheat_prf (EInject (HA (ApStmt(*_Expression*) (wau, l, tA)))));
*)
(*val          A0_prf =    PA0_prf       ; *)
fun Weakening_prf A p = Prf_id (PWeakening_prf (A,p));
fun      Weak_prf l p = Prf_id (     PWeak_prf (l,p));
fun     InCtx_prf l p = Prf_id (    PInCtx_prf (l,p));
fun        A0_prf v   = Prf_id (       PA0_prf (v));

fun        Credo_prf p   = Prf_id (    PCredo_prf (p));
fun        Omnis_prf p   = Prf_id (    POmnis_prf (p));
fun          InT_prf p   = Prf_id (      PInT_prf (p));
fun      A1_prf l a b   = Prf_id (PA1_prf (l,a,b));
fun    A2_prf l a b c   = Prf_id (PA2_prf (l,a,b,c));
fun      A3_prf l a b   = Prf_id (PA3_prf (l,a,b));
fun      A4_prf l a b   = Prf_id (PA4_prf (l,a,b));
fun      A5_prf l a b   = Prf_id (PA5_prf (l,a,b));
fun      A6_prf l a b   = Prf_id (PA6_prf (l,a,b));
fun      A7_prf l a b   = Prf_id (PA7_prf (l,a,b));
fun    A8_prf l a b c   = Prf_id (PA8_prf (l,a,b,c));
fun        A9_prf l a   = Prf_id (PA9_prf (l,a));
fun     A10_prf l a b   = Prf_id (PA10_prf (l,a,b));
fun       A11_prf l a   = Prf_id (PA11_prf (l,a));
fun       A12_prf l a   = Prf_id (PA12_prf (l,a));
fun         A13_prf l   = Prf_id (PA13_prf (l));
(*
fun      A1_prf l a b = Prf_id (CA1_prf (l,a,b));
fun    A2_prf l a b c = Prf_id (CA2_prf (l,a,b,c));
*)
fun        MP_prf a b  = Prf_id (   PMP_prf (a,b));
fun     Ident_prf th f = Prf_id (PIdent_prf (th,f));
fun     Cut_prf p1 p2  = Prf_id (  PCut_prf (p1, p2));
fun   ImplL_prf p1 p2  = Prf_id (PImplL_prf (p1, p2));
fun   ImplR_prf     p  = Prf_id (PImplR_prf p);

fun     And1L_prf f p  = Prf_id (PAnd1L_prf (f,p));
fun     And2L_prf f p  = Prf_id (PAnd2L_prf (f,p));
fun    AndR_prf p1 p2  = Prf_id ( PAndR_prf (p1,p2));

fun    Or1R_prf f p    = Prf_id ( POr1R_prf (f,p));
fun    Or2R_prf f p    = Prf_id ( POr2R_prf (f,p));
fun     OrL_prf p1 p2  = Prf_id (  POrL_prf (p1,p2));

fun    NegR_prf p      = Prf_id ( PNegR_prf p); (*Delta = Bot*)
fun    NegL_prf f p    = Prf_id ( PNegL_prf (f,p)); (*Delta = (Any Truth_Expression)*)

fun ForaL_prf A va x p   = Prf_id (PForaL_prf (A,va,x,p));
fun ExisR_prf A va x p   = Prf_id (PExisR_prf (A,va,x,p));
fun ForaR_prf A y x ty p = Prf_id (PForaR_prf (A,y,x,ty,p));
fun ExisL_prf A y x ty p = Prf_id (PExisL_prf (A,y,x,ty,p));

(*
fun WSelect_prf p f   = Prf_id (PWSelect_prf (p,f));
fun  Double_prf p     = Prf_id ( PDouble_prf p);
fun  Reduct_prf p     = Prf_id ( PReduct_prf p);
*)

(** Axioms **)
(*fun  ComprAx_prf W' phi = Prf_id ( PComprAx_prf (W',phi);*)
fun  ComprAx_prf bphi = Prf_id ( PComprAx_prf bphi);
fun EpsIndAx_prf K      = Prf_id (PEpsIndAx_prf (K)     );
fun PowSetAx_prf K      = Prf_id (PPowSetAx_prf (K)     );

(** Definitions **)
(** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
fun  EqDef_prf x y   = Prf_id ( PEqDef_prf (x,y));
**)
fun  EqDef_prf x y   = Prf_id (PKernelDef_prf ("DefClassEq", [x, y]));
fun IffDef_prf A B   = Prf_id (PIffDef_prf (A,B));
(** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
fun SubDef_prf A B x = Prf_id (PSubDef_prf (A,B,x));
fun SetDef_prf B x   = Prf_id (PSetDef_prf (B,x));
(* x.B should be a "constant function from Class.Expression to Class.Expression" *)
fun PowDef_prf x B   = Prf_id (PPowDef_prf (x,B));
fun UnivClassDef_prf x = Prf_id (PUnivClassDef_prf x);
fun TransDef_prf A B = Prf_id (PTransDef_prf (A, B));
fun HereditaryDef_prf A B X = Prf_id (PHereditaryDef_prf (A, B, X));
fun PowerfulDef_prf U B = Prf_id (PPowerfulDef_prf (U, B));
fun PairfulDef_prf U A B = Prf_id (PPairfulDef_prf (U, A, B));
fun TightDef_prf U B = Prf_id (PTightDef_prf (U, B));
fun UniverseDef_prf U = Prf_id (PUniverseDef_prf U);
fun SemiSingletonDef_prf s x y = Prf_id (PSemiSingletonDef_prf (s, x, y));
fun SemiSingletonSubclassDef_prf s A = Prf_id (PSemiSingletonSubclassDef_prf (s, A));
fun NatModelDef_prf M n = Prf_id (PNatModelDef_prf (M, n));
**)
fun SubDef_prf A B x = Prf_id (PKernelDef_prf ("DefSubclass", [A, B, x]));
fun SetDef_prf B x   = Prf_id (PKernelDef_prf ("DefIsSet", [B, x]));
fun PowClassDef_prf K x = Prf_id (PKernelDef_prf ("DefPowerClass", [K, x]));
fun UnivClassDef_prf x = Prf_id (PKernelDef_prf ("DefUniversalClass", [x]));
fun TransDef_prf A B = Prf_id (PKernelDef_prf ("DefTransitiveClass", [A, B]));
fun HereditaryDef_prf A B X = Prf_id (PKernelDef_prf ("DefHereditaryClass", [A, B, X]));
fun PowerfulDef_prf U B = Prf_id (PKernelDef_prf ("DefPowerfulClass", [U, B]));
fun PairfulDef_prf U A B = Prf_id (PKernelDef_prf ("DefPairfulClass", [U, A, B]));
fun TightDef_prf U B = Prf_id (PKernelDef_prf ("DefTightClass", [U, B]));
fun UniverseDef_prf U = Prf_id (PKernelDef_prf ("DefGrothendieckUniverse", [U]));
fun SemiSingletonDef_prf s x y = Prf_id (PKernelDef_prf ("DefSemiSingleton", [s, x, y]));
fun SemiSingletonSubclassDef_prf s A = Prf_id (PKernelDef_prf ("DefSemiSingletonSubclass", [s, A]));
fun NatModelDef_prf M n = Prf_id (PKernelDef_prf ("DefNaturalNumberModels", [M, n]));
fun KernelDef_prf nm vars = Prf_id (PKernelDef_prf (nm, vars));
fun LeftInSoundAx_prf X Y Z = Prf_id (PLeftInSoundAx_prf (X, Y, Z));
fun RightInSoundAx_prf X Y W = Prf_id (PRightInSoundAx_prf (X, Y, W));
fun HeredityAx_prf A B = Prf_id (PHeredityAx_prf (A, B));
fun SizeLimAx_prf X = Prf_id (PSizeLimAx_prf X);
fun CardLessOrderAx_prf A B = Prf_id (PCardLessOrderAx_prf (A, B));
fun PairSetAx_prf A B = Prf_id (PPairSetAx_prf (A, B));
fun OmegaSetAx_prf () = Prf_id POmegaSetAx_prf;
fun IfTrueAx_prf phi A B = Prf_id (PIfTrueAx_prf (phi, A, B));
fun IfFalseAx_prf phi A B = Prf_id (PIfFalseAx_prf (phi, A, B));
fun VUniverseAx_prf () = Prf_id PVUniverseAx_prf;
fun TarskiAx_prf () = Prf_id PTarskiAx_prf;
fun UnionSetAx_prf () = Prf_id PUnionSetAx_prf;
fun EpsChoiceAx_prf bphi = Prf_id (PEpsChoiceAx_prf bphi);
fun SigmaAx_prf phi t x = Prf_id (PSigmaAx_prf (phi, t, x));
fun SigmaClassAx_prf a t x = Prf_id (PSigmaClassAx_prf (a, t, x));
fun ZetaAx_prf phi t x = Prf_id (PZetaAx_prf (phi, t, x));
fun ZetaClassAx_prf a t x z = Prf_id (PZetaClassAx_prf (a, t, x, z));
fun BinderDef_prf name x phi aux = Prf_id (PBinderDef_prf (name, x, phi, aux));
(*
Write a proof
*)
(* NOT OBSOLETE DERIVATION *******************)





(**  Fresh variable finding **)
fun Truth_Expression_fresh (_:Truth.Expression) : Variable =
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
(*todo
val TLarge_TypeTerms = OpSmall_Type o SYpLarge_TypeTerms o EQuote;
(* val SYpFm = SYpLarge_TypeTerms OpTruth; no need for it *)
val TFm = TLarge_TypeTerms OpTruth;
*)

val CEVar  = EVar;
(*del
val toPred (*(pelb:Truth_Expre sion LBound)*)= EInject o HD;
fun toPred2 x = x;
*)
(*todo:
fun ghjk (pe : LPredicate_Expre sion) : Truth.Expression LBound  = (
  case pe of
    EVar  (_:Variable) => ERROR "ghjk: error in EVar: not implemented"
  | EAnti (_: Huge_Col_Expre sion expre sion) => ERROR "ghjk: error in EAnti: not implemented"
  | ELOS  (_: Large.Obj.Expression) => ERROR "ghjk: error in ELOS: not implemented"
  | EInject (HLD (LBound_id pelb)) => pelb
);

(**  Semantics of Huge.Col.Expression(*Type*) **)
fun sem (lte:(*Huge.Col.Expression(*Type*)*)Huge_Col_Expre sion) (freshv:Variable list ref)
: LPredicate_Expre sion
(*: Truth.Expression LBound *)
=
let
(*
  val (v:Variable) = Truth_Expression_fresh ...
*)
  val v  = take_fresh freshv
  val v2 = take_fresh freshv
  (*...*)
in
  case lte of
    EVar  (_:Variable) => ERROR "sem: error in EVar: not implemented"
  | EAnti (_: Huge_Col_Expre sion expre sion) => ERROR "sem: error in EAnti: not implemented"
  | ELOS  (_: Large.Obj.Expression) => ERROR "sem: error in ELOS: not implemented"
  | EInject (HHI cy) => (
  case cy of
  (**  pre-defined conglomerates: **)
    OpTruth => toPred2 (Bind v (Sub (CEVar v) EmptySetSingletone))
(*todo
  | OpSet =>  (Bind v (Exis (v2,OpClass) ((In (CEVar v) (CEVar v2)))))
*)
   (* or: (Bind v (FSet (CEVar v)) *)
  | OpClass => toPred2 (Bind v Top)
  | OpFamily =>  raise(excErr "not yet implemented (OpFamily)")
(*todo
  | OpSmall_Type (sety:Small_Type)  => raise(excErr "not yet implemented (OpSmallType)")
*)
  (** user-defined conglomerates: **)
(*todo
  | CongDef (a:Truth.Expression LBound) => a
*)
  | _  => raise(excErr "not yet implemented (unknown)")
  )
end;
*)




