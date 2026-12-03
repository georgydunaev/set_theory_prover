(* libs/notation.ML: role layer. What each symbol means (sDerives, sImpl, sTau, ...) and how
   quotations are printed. Glyphs come by name from libs/unicodedefs.ML; to use a different
   symbol for a role, change its one definition here. Until 2026-12-02 this was the body of
   libs/unicodedefs.ML. *)

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(* https://graphicdesign.stackexchange.com/questions/127427/what-are-the-function-of-em-and-en-spaces *)


(* The necessity of adding the space bars depends on the chosen font. *)
(** 
fun addws s = (s^" ");
**)
fun addws s = s; (* if no need *)


(* Whitespaces: *)

(*https://symbl.cc/en/2004/*)
val sEm     = gEmSpace; (*1*)
val sEn     = gEnSpace; (*1/2*)
val sEmQuad = gEmQuad; (*1/4*)
val sEnQuad = gEnQuad; (*1/8*)

val sLess = gPrecedes;
(*\226\137\186,\prec,"Precedes", https://symbl.cc/en/227A/ *)
val sLessEq = gPrecedesOrEqualTo;
(*\226\137\188,\prec,"Precedes or Equal To", https://symbl.cc/en/227C/ *)

val sBinInter = gIntersection;
(*\226\136\169,,"binary intersection", https://symbl.cc/en/2229/*)
val sBinUnion = gUnion;
(*\226\136\170,,"binary union", https://symbl.cc/en/222A/*)
val sInter = gNAryIntersection;
(*\226\139\130,,"intersection", https://symbl.cc/en/22C2/*)
val sUnion = gNAryUnion;
(*\226\139\131,,"union", https://symbl.cc/en/22C3/*)

val sStar = addws gBlackStar; (*\226\152\133, https://symbl.cc/en/collections/star-symbols/ , https://symbl.cc/en/2605/*)

(* Avoid if possible, because it can be confused with a repeated single quote. *)
val sLGuillemets = gLeftPointingDoubleAngleQuotationMark; (*https://symbl.cc/en/00AB/*) (* \194\171 *)
val sRGuillemets = gRightPointingDoubleAngleQuotationMark; (*https://symbl.cc/en/00BB/*) (* \194\187 *)

(* Originally: "Use the double brackets for quoting instead."
   NOW: THESE BRACKETS ARE FOR TERM EQUIVALENCE CLASSES,
   I.E. FOR ANTIQUOTATION.
   Inference of the judgement (\240\157\155\151:Fm) allows to infere (\226\159\166\240\157\155\151\226\159\167:Prop).
   Inference of the judgement (t:ClassTerm) allows to infere (\226\159\166t\226\159\167:Class).

   ### Assignment for a type 'a : "a:'a Var -> 'a".
   (Just "assignment" means collection of assgmenents, a mapping depending on a type.
    Assigment is a dependent product of assignment for type.
   )
   ### Interpretation:
"i:
   (Constructor of ('a Term) out of ('b1 Term), ..., ('bn Term))
   ->
   (Mapping to 'a out of 'b1, ..., 'bn)"
   ### Valuation :  "v(a):'a Term -> 'a" (valuation depends on the assignment)
   ### Valid formula: "Valid" = "true for every assigment".
   ### Soundness property: If \240\157\155\151 is a valid formula, then \226\159\166\240\157\155\151\226\159\167 is an inhabited proposition.
   (E.g. in CIC, it is a term and a type simultaneously, but to avoid confusion:
   term(\226\159\166\240\157\155\151\226\159\167) = \226\128\185\226\159\166\240\157\155\151\226\159\167\226\128\186  is equivalent to \240\157\155\151   is a term ("of type Fm").
   (SIC! ASSUMING THAT EVERY PROPOSITION HAS REPRESENTITIVE???!!!
   It is done here with a "1 step shift", so it may have sense... hmm...
   )
    \226\159\166\240\157\155\151\226\159\167 is a type ("of sort Prop").Nt
   Is Prop a type? Better if "no". A universe? Certainly "no".
   Is Class a type? Better if "no". A universe? Also "no", but it has some properties of a universe. (Which exactly?)
   Both "Prop" and "Class" (and "Set" and "SmallTypes"(or is these the same?)) are sorts of types.
   A subsorts of a sort "Type".(Large one)
   So \226\159\166-\226\159\167 is not "a function from Fm to Prop", but rather a "constructor of a sort Prop".

   The virtual meaning of  \226\159\166-\226\159\167  is a VALUATION UNDER THE CURRENT (unnamed) ASSIGNMENT.
     \226\159\166-\226\159\167_a is a valuation under the assignment a.
   Therefore, the definition of antiquotation is
    "Antiquotation is a valuation under the current unnamed assignment.".


*)

val sLWCurly = gLeftWhiteCurlyBracket;  (*https://symbl.cc/en/2983/*) (* \226\166\131 *)
val sRWCurly = gRightWhiteCurlyBracket;  (*https://symbl.cc/en/2984/*) (* \226\166\132 *)



val sLWSquare = gMathLeftWhiteSquareBracket;  (*https://symbl.cc/en/27E6/  *) (* \226\159\166 *)
val sRWSquare = gMathRightWhiteSquareBracket;  (*https://symbl.cc/en/27E6/  *) (* \226\159\167 *)

(* Ticket 2 (bracket taxonomy): mathematical angle brackets, used ONLY for
   tuples/pairs-like grouping and metatheoretic antiquotation (splicing);
   distinct from  single-angle quotation (sLAngle, sRAngle) and from the
   valuation brackets (sLWSquare, sRWSquare).  ASCII escapes only (CakeML-safe). *)
val sLMathAngle = gMathLeftAngleBracket;  (*https://symbl.cc/en/27E8/*) (* \226\159\168 *)
val sRMathAngle = gMathRightAngleBracket;  (*https://symbl.cc/en/27E9/*) (* \226\159\169 *)

(*outdated
val sLAntiquote = sLWSquare;
val sRAntiquote = sRWSquare;
*)

(* Originally: Single quote for meta, antiquoting, just like tags in HTML.
   NOW THE OPPOSITE: THE QUOTE SYMBOL IS FOR QUOTING
*)
(*
   NO! \226\159\166\240\157\155\151\226\159\167 is a term ("of type Prop").
   NO! type(\226\159\166\240\157\155\151\226\159\167) is a type.
   Better the opposite:

*)
val sLAngle = gSingleLeftPointingAngleQuotationMark; (*https://symbl.cc/en/2039/*) (* \226\128\185 *)
val sRAngle = gSingleRightPointingAngleQuotationMark; (*https://symbl.cc/en/203A/*) (* \226\128\186 *)

val sLQ1 = gLeftSingleQuotationMark; (*https://symbl.cc/en/2018/*) (* \226\128\152 *)
val sRQ1 = gRightSingleQuotationMark; (*https://symbl.cc/en/2019/*) (* \226\128\153 *)


val sLQ2 = gLeftDoubleQuotationMark; (*https://symbl.cc/en/201C/*) (* \226\128\156 *)
val sRQ2 = gRightDoubleQuotationMark; (*https://symbl.cc/en/201D/*) (* \226\128\157 *)


(*
TODO: switch paring of paretheses and unicode pairing,
because then it will be useful for unary symbols too.
*)

(*
datatype AUSymbol =
  AUSI of ASymbol * USymbol
;
*)

type ASymbol = string;
type USymbol = string;

type AUSymbol =
{
  field_asymb :  ASymbol,
  field_usymb :  USymbol
};

fun AUS_init a u : AUSymbol =
{
  field_asymb = a,
  field_usymb = u
};

val AUSLWSquare : AUSymbol = AUS_init "[|" sLWSquare;
val AUSRWSquare : AUSymbol = AUS_init "|]" sRWSquare;
(* todo: ...continue the implementation here...*)

datatype QuotationSymbol =
  LR of string * string  (* todo: string |-> AUSymbol *)
;

type 'a LeftRight =
{
  field_left  :  'a,
  field_right :  'a
};

(* todo:
type QuotationSymbol = AUSymbol LeftRight
*)


(*ASCII-UNICODE pair*)
datatype AUP =
  AUPI of QuotationSymbol * QuotationSymbol
;

fun AQS (aup:AUP) : QuotationSymbol =
  case aup of
    (AUPI (aqs,_)) => aqs
;

fun UQS (aup:AUP) : QuotationSymbol =
  case aup of
    (AUPI (_,uqs)) => uqs
;

val QSAngle = LR (sLAngle, sRAngle);

fun Colorise_opt colopt s = (
  case colopt of
    NONE     => s
  | SOME col => (Colorise col s)
);

fun useQS (qs:QuotationSymbol) (colopt:ColorCodeRef option) (s:string) : string = (
  case qs of
    LR (sL, sR) => (
    (* sL ^ s ^ sR *)
      ""
    ^ (Colorise_opt colopt sL)
    ^ (s)
    ^ (Colorise_opt colopt sR)
    ^ ""
  )
);

(*

ACSII-support is of the lowest priority, because the combinations of ascii symbols may be needed for something else.

E.g. "Terms-in-ASCII" approach idea: instead of writing constructor names explicitly,
the expressions(=terms) may be written using the ASCII symbols. (it is not yet implemented)
In such case, the character encodings must be organised much more accurately than currently.

Q: Because how then the meaning of the terms is displayed in ASCII?
A: using one additional ASCII parentheses, like "display(" and ")".

Whether implement it or not is not yet decided. (low priority)
*)

val QSA_Round      = LR ("("    , ")"   );
val QSA_Brace      = LR ("["    , "]"   );
val QSA_Angle      = LR ("<"    , ">"   );
val QSA_Guillemets = LR ("<|"   , "|>"  ); (*because 'QSAGuillemets = LR ("<<",">>")' is confusing.*)
val QSA_WCurly     = LR ("{|"   , "|}"  );
val QSA_WSquare    = LR ("[|"   , "|]"  );
val QSA_SiQu       = LR ("'"    , "'"   );
val QSA_DoQu       = LR ("\""   , "\""  );
val QSA_InText     = LR ("\"^(" , ")^\"");

val QSU_Round      = QSA_Round;
val QSU_Brace      = QSA_Brace;
val QSU_Angle      = LR (sLAngle     , sRAngle     ); (* single angle *)
val QSU_Guillemets = LR (sLGuillemets, sRGuillemets); (* double angle *)
val QSU_WCurly     = LR (sLWCurly    , sRWCurly    ); (* white curly *)
val QSU_WSquare    = LR (sLWSquare   , sRWSquare   ); (* white square *)
val QSU_SiQu       = LR (sLQ1        , sRQ1        ); (* single mark  *)
val QSU_DoQu       = LR (sLQ2        , sRQ2        ); (* double mark  *)
val QSU_InText     = LR (sRQ2^"^("   , ")^"^sLQ2   ); (*inversed order; it's a trick for displaying string antiquotations and converted char terms *)

val AUP_Round      = AUPI (QSA_Round     , QSU_Round     );
val AUP_Brace      = AUPI (QSA_Brace     , QSU_Brace     );
val AUP_Angle      = AUPI (QSA_Angle     , QSU_Angle     );
val AUP_Guillemets = AUPI (QSA_Guillemets, QSU_Guillemets);
val AUP_WCurly     = AUPI (QSA_WCurly    , QSU_WCurly    );
val AUP_WSquare    = AUPI (QSA_WSquare   , QSU_WSquare   );
val AUP_SiQu       = AUPI (QSA_SiQu      , QSU_SiQu      );
val AUP_DoQu       = AUPI (QSA_DoQu      , QSU_DoQu      );
val AUP_InText     = AUPI (QSA_InText    , QSU_InText    );


(* TODO:
val AUPBStar = sStar
*)

(*
Choosing the enclosing symbols for (anti)quotation, parentheses, etc:
*)

val AUP_Paren_ref     = ref AUP_Round  ;
val AUP_List_ref      = ref AUP_Brace  ;
val AUP_CharQuote_ref = ref AUP_SiQu   ;
val AUP_TextQuote_ref = ref AUP_DoQu   ;
val AUP_TextAntiq_ref = ref AUP_InText ;
val AUP_TermQuote_ref = ref AUP_Angle  ;
val AUP_TermAntiq_ref = ref AUP_WSquare;
val AUP_VariAntiq_ref = ref AUP_WCurly ;
(*
Choosing the encoding of all symbols:
*)

datatype CharacterEncodingName =
  ASCII
| Unicode
;

fun project (ce:CharacterEncodingName) =
  case ce of
    ASCII   => AQS
  | Unicode => UQS
;


fun notyet (_:ColorCodeRef option)(_:string) : string = "(the printing method is not yet chosen)";

val string_paren_ref     : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_list_ref      : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_charquote_ref : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_textquote_ref : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_textantiq_ref : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_termquote_ref : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_termantiq_ref : (ColorCodeRef option -> string -> string) ref = ref notyet;
val string_variantiq_ref : (ColorCodeRef option -> string -> string) ref = ref notyet;


(** Optionally colored various quote functions **)
fun string_paren     s = (!string_paren_ref    ) s;
fun string_list      s = (!string_list_ref     ) s;
fun string_charquote s = (!string_charquote_ref) s;
(*
...
*)
fun string_textquote s = (!string_textquote_ref) s;
fun string_textantiq s = (!string_textantiq_ref) s;

fun string_termquote s = (!string_termquote_ref) s;
fun string_termantiq s = (!string_termantiq_ref) s;

fun string_variantiq s = (!string_variantiq_ref) s;


(** Transparent version **)
fun string_tparen      s = string_paren     NONE s;
fun string_ttermantiq  s = string_termantiq NONE s;

(** Color_Off version **)
fun string_oparen      s = string_paren     (SOME (ref Color_Off)) s;
fun string_otermantiq  s = string_termantiq (SOME (ref Color_Off)) s;


type builtEncoding = {
  field_string_paren_ref     : (ColorCodeRef option -> string -> string) ref,
  field_string_list_ref      : (ColorCodeRef option -> string -> string) ref,
  field_string_charquote_ref : (ColorCodeRef option -> string -> string) ref,
  field_string_textquote_ref : (ColorCodeRef option -> string -> string) ref,
  field_string_textantiq_ref : (ColorCodeRef option -> string -> string) ref,
  field_string_termquote_ref : (ColorCodeRef option -> string -> string) ref,
  field_string_termantiq_ref : (ColorCodeRef option -> string -> string) ref,
  field_string_variantiq_ref : (ColorCodeRef option -> string -> string) ref
}

(*
Building of the printing functions:
*)
type QuotationSettings = {
       bgcol : ColorCodeRef option,
   insidecol : ColorCodeRef option,
  betweencol : ColorCodeRef option,  
  outsidecol : ColorCodeRef option
};




fun build_encoding (ce:CharacterEncodingName) : builtEncoding =
  let
    val pr : AUP -> QuotationSymbol = (project ce)
    fun useRAUP (r:AUP ref) : ColorCodeRef option -> string -> string = (useQS (pr (!r)))
  in
    {
      field_string_paren_ref     = ref (useRAUP AUP_Paren_ref    ),
      field_string_list_ref      = ref (useRAUP AUP_List_ref     ),
      field_string_charquote_ref = ref (useRAUP AUP_CharQuote_ref),
      field_string_textquote_ref = ref (useRAUP AUP_TextQuote_ref),
      field_string_textantiq_ref = ref (useRAUP AUP_TextAntiq_ref),
      field_string_termquote_ref = ref (useRAUP AUP_TermQuote_ref),
      field_string_termantiq_ref = ref (useRAUP AUP_TermAntiq_ref),
      field_string_variantiq_ref = ref (useRAUP AUP_VariAntiq_ref)
    }
  end

;
val built_encoding_ASCII   = build_encoding ASCII  ;
val built_encoding_Unicode = build_encoding Unicode;


(*default primitive encoding*)
val default_character_encoding_ref = ref built_encoding_ASCII;

(*current primitive encoding*)
val character_encoding_ref = ref (!default_character_encoding_ref);

fun update_encoding () = (
  let
    val character_encoding = (!character_encoding_ref)
  in
    string_paren_ref     := !(#field_string_paren_ref     character_encoding);
    string_list_ref      := !(#field_string_list_ref      character_encoding);
    string_charquote_ref := !(#field_string_charquote_ref character_encoding);
    string_textquote_ref := !(#field_string_textquote_ref character_encoding);
    string_textantiq_ref := !(#field_string_textantiq_ref character_encoding);
    string_termquote_ref := !(#field_string_termquote_ref character_encoding);
    string_termantiq_ref := !(#field_string_termantiq_ref character_encoding);
    string_variantiq_ref := !(#field_string_variantiq_ref character_encoding);
    ()
  end
);

update_encoding ();

(* Whenever needed, use either
"
character_encoding_ref := built_encoding_ASCII;
update_encoding ();
"
or
"
character_encoding_ref := built_encoding_Unicode;
update_encoding ();
"
.
*)

character_encoding_ref := built_encoding_Unicode;
update_encoding ();


val sLSquiggle = gLeftwardsSquiggleArrow; (*https://symbl.cc/en/21DC/*) (*\226\135\156*)
val sRSquiggle = gRightwardsSquiggleArrow; (*https://symbl.cc/en/21DD/*) (*\226\135\157*)

val sCode =(gModifierSmallC ^ gModifierSmallO ^ gModifierSmallD ^ gModifierSmallE);

(* \207\137 , https://symbl.cc/en/03C9/ *)
val sOmega    = gGreekSmallOmega


val sIn       = addws gElementOf;
val sBot      = addws gUpTack;
val sTop      = addws gDownTack;
val sNeg      =       gNotSign;
val sFora     =       gForAll;(*^sEnQuad*)
val sExis     =       gThereExists;(*^sEnQuad*)
(* MKTD1 ("for formulas"): horizontal dash + rightwards arrow \226\128\148\226\134\146 (\longrightarrow / -->) so it is 2ch wide in monospace *)
val sImpl     = addws (gEmDash ^ gRightwardsArrow); (*\226\128\148\226\134\146*)
(* MKTD2 ("for types" / function spaces): short rightwards arrow U+2192 (\rightarrow / ->) *)
val sFuncArrow = addws gRightwardsArrow; (*\226\134\146*)
val sTypeArrow = sFuncArrow;
(* MKTD1 ("for formulas"): leftarrow + rightarrow \226\134\144\226\134\146 (\longleftrightarrow / <-->) to be visually long in Unicode fonts *)
val sIff      = addws (gLeftwardsArrow ^ gRightwardsArrow); (*\226\134\144\226\134\146*)
(* MKTD2 ("for types"): short left-right arrow U+2194 (\leftrightarrow / <->) *)
val sTypeIff  = addws gLeftRightArrow; (*\226\134\148*)
(* MKTD2 ("for types"): Unit type U+1D7D9 (\mathbf{1} / Unit) and Void type U+1D7D8 (\mathbf{0} / Void) *)
val sUnitType = gMathDoubleStruckDigitOne;
val sVoidType = gMathDoubleStruckDigitZero;
val sTimes    = addws gMultiplicationSign;
(* Boolean values (Bool : Type): unambiguous true / false *)
val sBoolTrue  = "true";
val sBoolFalse = "false";
(*val sAnd = " \226\136\167 ";*)
val sAnd      = addws gLogicalAnd;
val sOr       = addws gLogicalOr;

(* ========================================================================= *)
(* Unambiguous 3-Strategy Notation Records (LaTeX, Unicode, Plain-Text ASCII)*)
(*   1) Prover MKTD1 ("for formulas" - Sort Fm)                         *)
(*   2) Prover MKTD2 ("for types"    - Sort Type / Prop)                *)
(*   3) Boolean Values    ("for Bool"     - Sort Bool)                       *)
(* ========================================================================= *)
datatype NotationStrategy =
    StrategyLatex
  | StrategyUnicode
  | StrategyAscii;

val v1FormulaSymbols = {
  top  = { latex = "\\top",                unicode = gDownTack, ascii = "T" },
  bot  = { latex = "\\bot",                unicode = gUpTack, ascii = "F" },
  impl = { latex = "\\longrightarrow",     unicode = (gEmDash ^ gRightwardsArrow), ascii = "-->" },
  iff  = { latex = "\\longleftrightarrow", unicode = (gLeftwardsArrow ^ gRightwardsArrow), ascii = "<-->" },
  conj = { latex = "\\land",               unicode = gLogicalAnd, ascii = "/\\" },
  disj = { latex = "\\lor",                unicode = gLogicalOr, ascii = "\\/" },
  neg  = { latex = "\\neg",                unicode = gNotSign,     ascii = "~" },
  fora = { latex = "\\forall",             unicode = gForAll, ascii = "forall" },
  exis = { latex = "\\exists",             unicode = gThereExists, ascii = "exists" },
  exun = { latex = "\\exists!",            unicode = (gThereExists ^ "!"),ascii = "exists!" },
  uniq = { latex = "!",                    unicode = "!",            ascii = "!" }
};

val v2TypeSymbols = {
  unitTy = { latex = "\\mathbf{1}",      unicode = gMathDoubleStruckDigitOne, ascii = "Unit" },
  voidTy = { latex = "\\mathbf{0}",      unicode = gMathDoubleStruckDigitZero, ascii = "Void" },
  arrow  = { latex = "\\rightarrow",     unicode = gRightwardsArrow,     ascii = "->" },
  iffTy  = { latex = "\\leftrightarrow", unicode = gLeftRightArrow,     ascii = "<->" },
  prod   = { latex = "\\times",          unicode = gMultiplicationSign,         ascii = "*" },
  sum    = { latex = "+",                unicode = "+",                ascii = "+" },
  piTy   = { latex = "\\Pi",             unicode = gGreekCapPi,         ascii = "Pi" },
  sigmaTy= { latex = "\\Sigma",          unicode = gGreekCapSigma,         ascii = "Sigma" },
  lam    = { latex = "\\lambda",         unicode = gGreekSmallLamda,         ascii = "fn" }
};

val boolValueSymbols = {
  falseVal = { latex = "\\mathsf{false}", unicode = "false", ascii = "false" },
  trueVal  = { latex = "\\mathsf{true}",  unicode = "true",  ascii = "true" },
  boolTy   = { latex = "\\mathsf{Bool}",  unicode = "Bool",  ascii = "Bool" }
};
val sSub1     =       gSubscriptOne;
val sDefEqv   = addws gIdenticalTo;
val sDefEq    = addws gColonEquals;
val sEmptySet =       gEmptySet;
val sDerives  = addws gRightTack;
val sPi       =       gNAryProduct; (*\226\136\143*)
val sMaps     = addws gRightwardsArrowFromBar; (*\226\134\166*)

val sEps      =       gGreekSmallEpsilon;  (* Greek epsilon U+03B5, the glyph of NOTATION.txt and the symbol pages *)
(** sEps small epsilon: https://symbl.cc/en/025B/ **)
val sSub      = addws gSubsetOfOrEqualTo;
val sPow      = addws gMathScriptCapP; (*https://symbl.cc/en/1D4AB/*)

(* [WHY] D3, docs/decisions.txt "symbol-names": a defined symbol (TpSymbol / CpSymbol) is
   identified by an ASCII name; how it looks comes from this table, keyed by that name.
   Between g : a binary symbol printed as  a g b  (g carries its own spacing), bracketed when
               nested.
   Around ps : the strings ps are printed around and between the arguments:
               p0 a1 p1 ... an pn, so a constant is Around [glyph] and {a,b} is
               Around ["{", ",", "}"].
   A name without an entry is printed as itself: name(args), or with the infix flag between or
   after its arguments. *)
datatype symbol_shape = Between of string | Around of string list;
val symbol_notation : (string * symbol_shape) list = [
  ("Eq",          Between "="),
  ("Less",        Between sLess),
  ("Sub",         Between sSub),
  ("LessEq",      Between sLessEq),
  ("EmptySet",    Around [sEmptySet]),
  ("Sets",        Around ["V"]),
  ("On",          Around ["On"]),
  ("Omega",       Around [sOmega]),
  ("Power",       Around [sPow ^ "(", ")"]),
  ("Dom",         Around ["Dom(", ")"]),
  ("Singleton",   Around ["{", "}"]),
  ("Image",       Around ["", "[", "]"]),
  ("UPair",       Around ["{", ",", "}"]),
  ("OPair",       Around ["(", ",", ")"]),
  ("ValOf",       Around ["", "(", ")"]),
  ("BinInter",    Around ["(", sBinInter, ")"]),
  ("BinUnion",    Around ["(", sBinUnion, ")"]),
  ("Inter",       Around [sInter, ""]),
  ("Union",       Around [sUnion, ""]),
  ("Cardinality", Around ["|", "|"])
];
(* [WHY] D11 option 2 (docs/PLAN_4_BINDERS.md): the glyph of each defined binder symbol, printed
   as  glyph x. body.  A binder without a row is printed with its name. *)
val binder_notation : (string * string) list = [
  ("AtMostOne",    sExis ^ gLessThanOrEqualTo ^ "1"),
  ("ExistsUnique", sExis ^ "!"),
  ("Description",  gGreekSmallIota)
];
fun binder_notation_of (name : string) : string =
  case List.find (fn (n, _) => n = name) binder_notation of SOME (_, g) => g | NONE => name;
fun symbol_notation_of (name : string) : symbol_shape option =
  Option.map #2 (List.find (fn (n, _) => n = name) symbol_notation);
(* p0 a1 p1 ... an pn; NONE when the numbers of strings and arguments do not fit. *)
fun symbol_around (ps : string list) (args : string list) : string option =
  if length ps <> length args + 1 then NONE
  else SOME (hd ps ^ String.concat (ListPair.map (op ^) (args, tl ps)));


val sGamma = gGreekCapGamma (**\206\147 , https://symbl.cc/en/0393/ **)

val sPhi = gMathBoldSmallPhi;(*todo*)

(** Better Greek math alphabeth symbols: **)
val sphi = gMathBoldSmallPhi; (* Mathematical Bold Small Phi *)
val ssigma = gMathBoldSmallFinalSigma;(*?**)

(** bold greek*)
val salpha = gMathBoldSmallAlpha (** \240\157\155\130, "\\alpha", https://symbl.cc/en/1D6C2/ **)
val sbeta  = gMathBoldSmallBeta (** \240\157\155\131, "\\beta" , https://symbl.cc/en/1D6C3/ **)
val sgamma = gMathBoldSmallGamma (** \240\157\155\132, "\\gamma", https://symbl.cc/en/1D6C4/ **)

val spsi = gMathBoldSmallPsi; (** \240\157\155\153 , "\\psi" , https://symbl.cc/en/1D6D9/ **)
val schi = gMathBoldSmallChi; (** \240\157\155\152 , "\\chi" , https://symbl.cc/en/1D6D8/ **)

(* italic, phi is too similar to emptyset
val sphi = "\240\157\156\153";(*https://symbl.cc/en/1D719/*)
val spsi = "\240\157\156\147";(*https://symbl.cc/en/1D713/*)
val schi = "\240\157\156\146";(*https://symbl.cc/en/1D712/*)
*)

val soe = gLatinSmallOWithDiaeresis; (*\195\182*)

val sGoedel = "G"^soe^"del";
val sLoeb   = "L"^soe^"b";
(*
val sTau = "\240\157\155\181";
val sFau = "\240\157\155\181";
*)


val TheoryColor = IPurple;
fun fTheory s = (TheoryColor^s^Color_Off);

(** Latin Symbols (sic!) **)
(*^sEnQuad*)
val sEau = fTheory gMathSansSerifItalicCapE;(* https://symbl.cc/de/1D60C/ *)
val sFau = fTheory gMathSansSerifItalicCapF;(* https://symbl.cc/de/1D60D/ *)
val sQau = sEau;
val sTau = fTheory gMathSansSerifItalicCapT;
val sWau = fTheory gMathSansSerifItalicCapW;(* https://symbl.cc/de/1D61E/ *)

(** TODO:
(** Greek Symbols **)
val sTheta = fTheory "\240\157\155\169";(*!!! https://symbl.cc/en/1D6E9/*)
(* Real $\Tau$ : *)
val sTau   = fTheory "\240\157\154\187";(* https://symbl.cc/de/1D6BB/ *)
**)

(* DUPLICATES! *)
(*fun parenf s flag = if flag then paren s else s*)
val sImpl    = addws (gEmDash ^ gRightwardsArrow); (*\226\128\148\226\134\146*)
val sDerives = addws gRightTack; (*\226\138\162,https://symbl.cc/en/22A2/*)
val sPi      =       gNAryProduct; (*\226\136\143*)
val sCoPi    =       gNAryCoproduct; (*the symbol \226\136\144 has non-standard view, and it is drawn poorly in terminal *)
val sSi      =       gNArySummation; (*\226\136\145*)
val sSigma   = sSi;
val sMaps    = addws gRightwardsArrowFromBar; (*\226\134\166*)
val sLam     =       gGreekSmallLamda; (*\206\187*)


(*226 136 144*)

(*
https://en.wikipedia.org/wiki/Unicode_subscripts_and_superscripts
https://symbl.cc/en/2080/
*)

val sSub0 = gSubscriptZero;
val sSub1 = gSubscriptOne;
val sSub2 = gSubscriptTwo;
val sSub3 = gSubscriptThree;
val sSub4 = gSubscriptFour;
val sSub5 = gSubscriptFive;
val sSub6 = gSubscriptSix;
val sSub7 = gSubscriptSeven;
val sSub8 = gSubscriptEight;
val sSub9 = gSubscriptNine;

(* Small Unicode subscript / modifier letters for dependent conditional and indexed variables *)
val sSub_a = gLatinSubscriptSmallA; (* \226\130\144 U+2090 *)
val sSub_d = "d";            (* standard Latin d to avoid spurious superscript U+1D48 *)
val sSub_e = gLatinSubscriptSmallE; (* \226\130\145 U+2091 *)
val sSub_p = gLatinSubscriptSmallP; (* \226\130\154 U+209A *)
val sSubDep = "_dep";
val sIfDep  = "if_dep";       (* clean, unambiguous identifier in all formats *)
val sTe     = "T" ^ sSub_e;   (* T\226\130\145 *)
val st1     = "t" ^ sSub1;    (* t\226\130\129 *)
val st2     = "t" ^ sSub2;    (* t\226\130\130 *)
val sSigma1 = gGreekCapSigma ^ sSub1; (* \206\163\226\130\129 *)
val sISigma1 = "I" ^ sSigma1;     (* I\206\163\226\130\129 *)


fun substituteDigits subs n =
  let
    val str = Int.toString n
    fun substChar #"0" = List.nth(subs, 0)
      | substChar #"1" = List.nth(subs, 1)
      | substChar #"2" = List.nth(subs, 2)
      | substChar #"3" = List.nth(subs, 3)
      | substChar #"4" = List.nth(subs, 4)
      | substChar #"5" = List.nth(subs, 5)
      | substChar #"6" = List.nth(subs, 6)
      | substChar #"7" = List.nth(subs, 7)
      | substChar #"8" = List.nth(subs, 8)
      | substChar #"9" = List.nth(subs, 9)
      | substChar c = Char.toString c  (* handle non-digit characters like '-' *)
  in
    String.concat (map substChar (String.explode str))
  end;

val subs = [sSub0, sSub1, sSub2, sSub3, sSub4, sSub5, sSub6, sSub7, sSub8, sSub9];


(** Test: OK

val q = substituteDigits subs 1209;

val _ = (print_endl q);

**)

val sDefined = gDownwardsArrow (*downward arrow: https://symbl.cc/en/2193/ *)


val s48  =(gEsc ^ "(0j" ^ gEsc ^ "(B")
val s24  =(gEsc ^ "(0k" ^ gEsc ^ "(B")
val s68  =(gEsc ^ "(0l" ^ gEsc ^ "(B")
val s26  =(gEsc ^ "(0m" ^ gEsc ^ "(B")
val s2468=(gEsc ^ "(0n" ^ gEsc ^ "(B")
val s46  =(gEsc ^ "(0q" ^ gEsc ^ "(B")
val s268 =(gEsc ^ "(0t" ^ gEsc ^ "(B")
val s248 =(gEsc ^ "(0u" ^ gEsc ^ "(B")
val s468 =(gEsc ^ "(0v" ^ gEsc ^ "(B")
val s246 =(gEsc ^ "(0w" ^ gEsc ^ "(B")
val s28  =(gEsc ^ "(0x" ^ gEsc ^ "(B")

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
  (* forall A: forall B: ((A = B) <-> ((A \226\138\134 B)/\(A \226\138\134 B)) ) *)

(* coloring constants *)





  
  
  

fun print_endl s = print (s^(!ENDL));

fun parenf flag s = (if flag then string_oparen (*NONE*)(*SOME (ref Color_Off)*) s else s);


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


