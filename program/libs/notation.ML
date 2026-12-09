(* libs/notation.ML: role layer. What each symbol means (sDerives, sImpl, sTau, ...) and how
   quotations are printed. Glyphs come by name from libs/unicodedefs.ML; to use a different
   symbol for a role, change its one definition here. Until 2026-12-02 this was the body of
   libs/unicodedefs.ML. *)

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(* https://graphicdesign.stackexchange.com/questions/127427/what-are-the-function-of-em-and-en-spaces *)


(* The necessity of adding the space bars depends on the chosen font. *)
fun addws s = s; (* if no need *)


(* Whitespaces: *)

(*https://symbl.cc/en/2004/*)
val sEm     = g_em_space; (*1*)
val sEn     = g_en_space; (*1/2*)
val sEmQuad = g_em_quad; (*1/4*)
val sEnQuad = g_en_quad; (*1/8*)

val sLess = g_precedes;
(*\226\137\186,\prec,"Precedes", https://symbl.cc/en/227A/ *)
val sLessEq = g_precedes_or_equal_to;
(*\226\137\188,\prec,"Precedes or Equal To", https://symbl.cc/en/227C/ *)

val sBinInter = g_intersection;
(*\226\136\169,,"binary intersection", https://symbl.cc/en/2229/*)
val sBinUnion = g_union;
(*\226\136\170,,"binary union", https://symbl.cc/en/222A/*)
val sInter = g_n_ary_intersection;
(*\226\139\130,,"intersection", https://symbl.cc/en/22C2/*)
val sUnion = g_n_ary_union;
(*\226\139\131,,"union", https://symbl.cc/en/22C3/*)

val sStar = addws g_black_star; (*\226\152\133, https://symbl.cc/en/collections/star-symbols/ , https://symbl.cc/en/2605/*)

(* Avoid if possible, because it can be confused with a repeated single quote. *)
val sLGuillemets = g_left_pointing_double_angle_quotation_mark; (*https://symbl.cc/en/00AB/*) (* \194\171 *)
val sRGuillemets = g_right_pointing_double_angle_quotation_mark; (*https://symbl.cc/en/00BB/*) (* \194\187 *)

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
   Answered 2026-12-09 (FACTBOOK, "Four meanings of Type"): small types (model a set, sorts
   SmallType n, model U_n), large types (over the domain of discourse, e.g. Class -> Class; MKTD3
   LargeType i, the word DependentSyntax.largeTypeWord), the sort Type of all types (not a type),
   and Type.Expression (syntax). Prop and Class are sorts of types, not universes.
   So \226\159\166-\226\159\167 is not "a function from Fm to Prop", but rather a "constructor of a sort Prop".

   The virtual meaning of  \226\159\166-\226\159\167  is a VALUATION UNDER THE CURRENT (unnamed) ASSIGNMENT.
     \226\159\166-\226\159\167_a is a valuation under the assignment a.
   Therefore, the definition of antiquotation is
    "Antiquotation is a valuation under the current unnamed assignment.".


*)

val sLWCurly = g_left_white_curly_bracket;  (*https://symbl.cc/en/2983/*) (* \226\166\131 *)
val sRWCurly = g_right_white_curly_bracket;  (*https://symbl.cc/en/2984/*) (* \226\166\132 *)


val sLWSquare = g_math_left_white_square_bracket;  (*https://symbl.cc/en/27E6/  *) (* \226\159\166 *)
val sRWSquare = g_math_right_white_square_bracket;  (*https://symbl.cc/en/27E6/  *) (* \226\159\167 *)

(* Ticket 2 (bracket taxonomy): mathematical angle brackets, used ONLY for
   tuples/pairs-like grouping and metatheoretic antiquotation (splicing);
   distinct from  single-angle quotation (sLAngle, sRAngle) and from the
   valuation brackets (sLWSquare, sRWSquare).  ASCII escapes only (CakeML-safe). *)
val sLMathAngle = g_math_left_angle_bracket;  (*https://symbl.cc/en/27E8/*) (* \226\159\168 *)
val sRMathAngle = g_math_right_angle_bracket;  (*https://symbl.cc/en/27E9/*) (* \226\159\169 *)


(* Originally: Single quote for meta, antiquoting, just like tags in HTML.
   NOW THE OPPOSITE: THE QUOTE SYMBOL IS FOR QUOTING
*)
(*
   NO! \226\159\166\240\157\155\151\226\159\167 is a term ("of type Prop").
   NO! type(\226\159\166\240\157\155\151\226\159\167) is a type.
   Better the opposite:

*)
val sLAngle = g_single_left_pointing_angle_quotation_mark; (*https://symbl.cc/en/2039/*) (* \226\128\185 *)
val sRAngle = g_single_right_pointing_angle_quotation_mark; (*https://symbl.cc/en/203A/*) (* \226\128\186 *)

val sLQ1 = g_left_single_quotation_mark; (*https://symbl.cc/en/2018/*) (* \226\128\152 *)
val sRQ1 = g_right_single_quotation_mark; (*https://symbl.cc/en/2019/*) (* \226\128\153 *)


val sLQ2 = g_left_double_quotation_mark; (*https://symbl.cc/en/201C/*) (* \226\128\156 *)
val sRQ2 = g_right_double_quotation_mark; (*https://symbl.cc/en/201D/*) (* \226\128\157 *)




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

datatype QuotationSymbol =
  LR of string * string  
;

type 'a LeftRight =
{
  field_left  :  'a,
  field_right :  'a
};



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


val sLSquiggle = g_leftwards_squiggle_arrow; (*https://symbl.cc/en/21DC/*) (*\226\135\156*)
val sRSquiggle = g_rightwards_squiggle_arrow; (*https://symbl.cc/en/21DD/*) (*\226\135\157*)

val sCode =(g_modifier_small_c ^ g_modifier_small_o ^ g_modifier_small_d ^ g_modifier_small_e);

(* \207\137 , https://symbl.cc/en/03C9/ *)
val sOmega    = g_greek_small_omega


val sIn       = addws g_element_of;
val sBot      = addws g_up_tack;
val sTop      = addws g_down_tack;
val sNeg      =       g_not_sign;
val sFora     =       g_for_all;(*^sEnQuad*)
val sExis     =       g_there_exists;(*^sEnQuad*)
(* MKTD1 ("for formulas"): one long arrow U+27F6, LaTeX \longrightarrow, ASCII --> (operator
   2026-12-09: a single Unicode symbol instead of dash + arrow) *)
val sImpl     = addws g_long_rightwards_arrow;
(* MKTD3 ("for types" / function spaces): short rightwards arrow U+2192 (\rightarrow / ->) *)
val sFuncArrow = addws g_rightwards_arrow; (*\226\134\146*)
val sTypeArrow = sFuncArrow;
(* MKTD1 ("for formulas"): one long arrow U+27F7, LaTeX \longleftrightarrow, ASCII <--> *)
val sIff      = addws g_long_left_right_arrow;
(* MKTD3 ("for types"): the type former Iff A B, a pair (A -> B) x (B -> A) (DependentEval
   definitionTable). Short left-right arrow U+2194 (\leftrightarrow / <->), unused by MKTD1
   (operator 2026-12-08). *)
val sTypeIff  = addws g_left_right_arrow;
(* MKTD3 ("for types"): Unit type U+1D7D9 (\mathbf{1} / Unit) and Void type U+1D7D8 (\mathbf{0} / Void) *)
val sUnitType = g_math_double_struck_digit_one;
val sVoidType = g_math_double_struck_digit_zero;
val sTimes    = addws g_multiplication_sign;
(* Boolean values (Bool : Type): unambiguous true / false *)
val sBoolTrue  = "true";
val sBoolFalse = "false";
val sAnd      = addws g_logical_and;
val sOr       = addws g_logical_or;

(* ========================================================================= *)
(* Unambiguous 3-Strategy Notation Records (LaTeX, Unicode, Plain-Text ASCII)*)
(*   1) Prover MKTD1 ("for formulas" - Sort Fm)                         *)
(*   2) Prover MKTD3 ("for types"    - Sort Type / Prop)                *)
(*   3) Boolean Values    ("for Bool"     - Sort Bool)                       *)
(* ========================================================================= *)
datatype NotationStrategy =
    StrategyLatex
  | StrategyUnicode
  | StrategyAscii;

val v1FormulaSymbols = {
  top  = { latex = "\\top",                unicode = g_down_tack, ascii = "T" },
  bot  = { latex = "\\bot",                unicode = g_up_tack, ascii = "F" },
  impl = { latex = "\\longrightarrow",     unicode = g_long_rightwards_arrow, ascii = "-->" },
  iff  = { latex = "\\longleftrightarrow", unicode = g_long_left_right_arrow, ascii = "<-->" },
  conj = { latex = "\\land",               unicode = g_logical_and, ascii = "/\\" },
  disj = { latex = "\\lor",                unicode = g_logical_or, ascii = "\\/" },
  neg  = { latex = "\\neg",                unicode = g_not_sign,     ascii = "~" },
  fora = { latex = "\\forall",             unicode = g_for_all, ascii = "forall" },
  exis = { latex = "\\exists",             unicode = g_there_exists, ascii = "exists" },
  exun = { latex = "\\exists!",            unicode = (g_there_exists ^ "!"),ascii = "exists!" },
  uniq = { latex = "!",                    unicode = "!",            ascii = "!" }
};

val v2TypeSymbols = {
  unitTy = { latex = "\\mathbf{1}",      unicode = g_math_double_struck_digit_one, ascii = "Unit" },
  voidTy = { latex = "\\mathbf{0}",      unicode = g_math_double_struck_digit_zero, ascii = "Void" },
  arrow  = { latex = "\\rightarrow",     unicode = g_rightwards_arrow,     ascii = "->" },
  iffTy  = { latex = "\\leftrightarrow", unicode = g_left_right_arrow,     ascii = "<->" },
  prod   = { latex = "\\times",          unicode = g_multiplication_sign,         ascii = "*" },
  sum    = { latex = "+",                unicode = "+",                ascii = "+" },
  piTy   = { latex = "\\Pi",             unicode = g_greek_cap_pi,         ascii = "Pi" },
  sigmaTy= { latex = "\\Sigma",          unicode = g_greek_cap_sigma,         ascii = "Sigma" },
  lam    = { latex = "\\lambda",         unicode = g_greek_small_lamda,         ascii = "fn" }
};

val boolValueSymbols = {
  falseVal = { latex = "\\mathsf{false}", unicode = "false", ascii = "false" },
  trueVal  = { latex = "\\mathsf{true}",  unicode = "true",  ascii = "true" },
  boolTy   = { latex = "\\mathsf{Bool}",  unicode = "Bool",  ascii = "Bool" }
};
val sSub1     =       g_subscript_one;
val sDefEqv   = addws g_identical_to;
val sDefEq    = addws g_colon_equals;
val sEmptySet =       g_empty_set;
val sDerives  = addws g_right_tack;
val sPi       =       g_n_ary_product; (*\226\136\143*)
val sMaps     = addws g_rightwards_arrow_from_bar; (*\226\134\166*)

val sEps      =       g_greek_small_epsilon;  (* Greek epsilon U+03B5, the glyph of NOTATION.txt and the symbol pages *)
(** sEps small epsilon: https://symbl.cc/en/025B/ **)
val sSub      = addws g_subset_of_or_equal_to;
val sPow      = addws g_math_script_cap_p; (*https://symbl.cc/en/1D4AB/*)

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
  ("AtMostOne",    sExis ^ g_less_than_or_equal_to ^ "1"),
  ("ExistsUnique", sExis ^ "!"),
  ("Description",  g_greek_small_iota)
];
fun binder_notation_of (name : string) : string =
  case List.find (fn (n, _) => n = name) binder_notation of SOME (_, g) => g | NONE => name;
fun symbol_notation_of (name : string) : symbol_shape option =
  Option.map #2 (List.find (fn (n, _) => n = name) symbol_notation);
(* p0 a1 p1 ... an pn; NONE when the numbers of strings and arguments do not fit. *)
fun symbol_around (ps : string list) (args : string list) : string option =
  if length ps <> length args + 1 then NONE
  else SOME (hd ps ^ String.concat (ListPair.map (op ^) (args, tl ps)));


val sGamma = g_greek_cap_gamma (**\206\147 , https://symbl.cc/en/0393/ **)

val sPhi = g_math_bold_small_phi;

(** Better Greek math alphabeth symbols: **)
val sphi = g_math_bold_small_phi; (* Mathematical Bold Small Phi *)
val ssigma = g_math_bold_small_final_sigma;(*?**)

(** bold greek*)
val salpha = g_math_bold_small_alpha (** \240\157\155\130, "\\alpha", https://symbl.cc/en/1D6C2/ **)
val sbeta  = g_math_bold_small_beta (** \240\157\155\131, "\\beta" , https://symbl.cc/en/1D6C3/ **)
val sgamma = g_math_bold_small_gamma (** \240\157\155\132, "\\gamma", https://symbl.cc/en/1D6C4/ **)

val spsi = g_math_bold_small_psi; (** \240\157\155\153 , "\\psi" , https://symbl.cc/en/1D6D9/ **)
val schi = g_math_bold_small_chi; (** \240\157\155\152 , "\\chi" , https://symbl.cc/en/1D6D8/ **)


val soe = g_latin_small_o_with_diaeresis; (*\195\182*)

val sGoedel = "G"^soe^"del";
val sLoeb   = "L"^soe^"b";


val TheoryColor = IPurple;
fun fTheory s = (TheoryColor^s^Color_Off);

(** Latin Symbols (sic!) **)
(*^sEnQuad*)
val sEau = fTheory g_math_sans_serif_italic_cap_e;(* https://symbl.cc/de/1D60C/ *)
val sFau = fTheory g_math_sans_serif_italic_cap_f;(* https://symbl.cc/de/1D60D/ *)
val sQau = sEau;
val sTau = fTheory g_math_sans_serif_italic_cap_t;
val sWau = fTheory g_math_sans_serif_italic_cap_w;(* https://symbl.cc/de/1D61E/ *)


(* DUPLICATES! *)
val sImpl    = addws g_long_rightwards_arrow;
val sDerives = addws g_right_tack; (*\226\138\162,https://symbl.cc/en/22A2/*)
val sPi      =       g_n_ary_product; (*\226\136\143*)
val sCoPi    =       g_n_ary_coproduct; (*the symbol \226\136\144 has non-standard view, and it is drawn poorly in terminal *)
val sSi      =       g_n_ary_summation; (*\226\136\145*)
val sSigma   = sSi;
val sMaps    = addws g_rightwards_arrow_from_bar; (*\226\134\166*)
val sLam     =       g_greek_small_lamda; (*\206\187*)


(*226 136 144*)

(*
https://en.wikipedia.org/wiki/Unicode_subscripts_and_superscripts
https://symbl.cc/en/2080/
*)

val sSub0 = g_subscript_zero;
val sSub1 = g_subscript_one;
val sSub2 = g_subscript_two;
val sSub3 = g_subscript_three;
val sSub4 = g_subscript_four;
val sSub5 = g_subscript_five;
val sSub6 = g_subscript_six;
val sSub7 = g_subscript_seven;
val sSub8 = g_subscript_eight;
val sSub9 = g_subscript_nine;

(* Small Unicode subscript / modifier letters for dependent conditional and indexed variables *)
val sSub_a = g_latin_subscript_small_a; (* \226\130\144 U+2090 *)
val sSub_d = "d";            (* standard Latin d to avoid spurious superscript U+1D48 *)
val sSub_e = g_latin_subscript_small_e; (* \226\130\145 U+2091 *)
val sSub_p = g_latin_subscript_small_p; (* \226\130\154 U+209A *)
val sSubDep = "_dep";
val sIfDep  = "if_dep";       (* clean, unambiguous identifier in all formats *)
val sTe     = "T" ^ sSub_e;   (* T\226\130\145 *)
val st1     = "t" ^ sSub1;    (* t\226\130\129 *)
val st2     = "t" ^ sSub2;    (* t\226\130\130 *)
val sSigma1 = g_greek_cap_sigma ^ sSub1; (* \206\163\226\130\129 *)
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


val sDefined = g_downwards_arrow (*downward arrow: https://symbl.cc/en/2193/ *)


val s48  =(g_esc ^ "(0j" ^ g_esc ^ "(B")
val s24  =(g_esc ^ "(0k" ^ g_esc ^ "(B")
val s68  =(g_esc ^ "(0l" ^ g_esc ^ "(B")
val s26  =(g_esc ^ "(0m" ^ g_esc ^ "(B")
val s2468=(g_esc ^ "(0n" ^ g_esc ^ "(B")
val s46  =(g_esc ^ "(0q" ^ g_esc ^ "(B")
val s268 =(g_esc ^ "(0t" ^ g_esc ^ "(B")
val s248 =(g_esc ^ "(0u" ^ g_esc ^ "(B")
val s468 =(g_esc ^ "(0v" ^ g_esc ^ "(B")
val s246 =(g_esc ^ "(0w" ^ g_esc ^ "(B")
val s28  =(g_esc ^ "(0x" ^ g_esc ^ "(B")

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

fun parenf flag s = (if flag then string_oparen (*SOME (ref Color_Off)*) s else s);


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


