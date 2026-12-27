(* shared/libs/notation.ML: role layer. What each symbol means (s_derives, s_impl, s_tau, ...) and how
   quotations are printed. Glyphs come by name from shared/libs/unicodedefs.ML; to use a different
   symbol for a role, change its one definition here. Until 2026-12-02 this was the body of
   shared/libs/unicodedefs.ML. *)

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(* https://graphicdesign.stackexchange.com/questions/127427/what-are-the-function-of-em-and-en-spaces *)


(* The necessity of adding the space bars depends on the chosen font. *)
fun addws s = s; (* if no need *)


(* Whitespaces: *)

(*https://symbl.cc/en/2004/*)
val s_em     = g_em_space; (*1*)
val s_en     = g_en_space; (*1/2*)
val s_em_quad = g_em_quad; (*1/4*)
val s_en_quad = g_en_quad; (*1/8*)

val s_less = g_precedes;
(*\226\137\186,\prec,"Precedes", https://symbl.cc/en/227A/ *)
val s_less_eq = g_precedes_or_equal_to;
(*\226\137\188,\prec,"Precedes or Equal To", https://symbl.cc/en/227C/ *)

val s_bin_inter = g_intersection;
(*\226\136\169,,"binary intersection", https://symbl.cc/en/2229/*)
val s_bin_union = g_union;
(*\226\136\170,,"binary union", https://symbl.cc/en/222A/*)
val s_inter = g_n_ary_intersection;
(*\226\139\130,,"intersection", https://symbl.cc/en/22C2/*)
val s_union = g_n_ary_union;
(*\226\139\131,,"union", https://symbl.cc/en/22C3/*)
val s_complement = g_complement;
(*\226\136\129,\complement,"complement of a class", https://symbl.cc/en/2201/*)

val s_star = addws g_black_star; (*\226\152\133, https://symbl.cc/en/collections/star-symbols/ , https://symbl.cc/en/2605/*)

(* Avoid if possible, because it can be confused with a repeated single quote. *)
val s_l_guillemets = g_left_pointing_double_angle_quotation_mark; (*https://symbl.cc/en/00AB/*) (* \194\171 *)
val s_r_guillemets = g_right_pointing_double_angle_quotation_mark; (*https://symbl.cc/en/00BB/*) (* \194\187 *)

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

val s_lw_curly = g_left_white_curly_bracket;  (*https://symbl.cc/en/2983/*) (* \226\166\131 *)
val s_rw_curly = g_right_white_curly_bracket;  (*https://symbl.cc/en/2984/*) (* \226\166\132 *)


val s_lw_square = g_math_left_white_square_bracket;  (*https://symbl.cc/en/27E6/  *) (* \226\159\166 *)
val s_rw_square = g_math_right_white_square_bracket;  (*https://symbl.cc/en/27E6/  *) (* \226\159\167 *)

(* Ticket 2 (bracket taxonomy): mathematical angle brackets, used ONLY for
   tuples/pairs-like grouping and metatheoretic antiquotation (splicing);
   distinct from  single-angle quotation (s_l_angle, s_r_angle) and from the
   valuation brackets (s_lw_square, s_rw_square).  ASCII escapes only (CakeML-safe). *)
val s_l_math_angle = g_math_left_angle_bracket;  (*https://symbl.cc/en/27E8/*) (* \226\159\168 *)
val s_r_math_angle = g_math_right_angle_bracket;  (*https://symbl.cc/en/27E9/*) (* \226\159\169 *)


(* Originally: Single quote for meta, antiquoting, just like tags in HTML.
   NOW THE OPPOSITE: THE QUOTE SYMBOL IS FOR QUOTING
*)
(*
   NO! \226\159\166\240\157\155\151\226\159\167 is a term ("of type Prop").
   NO! type(\226\159\166\240\157\155\151\226\159\167) is a type.
   Better the opposite:

*)
val s_l_angle = g_single_left_pointing_angle_quotation_mark; (*https://symbl.cc/en/2039/*) (* \226\128\185 *)
val s_r_angle = g_single_right_pointing_angle_quotation_mark; (*https://symbl.cc/en/203A/*) (* \226\128\186 *)

val s_lq_1 = g_left_single_quotation_mark; (*https://symbl.cc/en/2018/*) (* \226\128\152 *)
val s_rq_1 = g_right_single_quotation_mark; (*https://symbl.cc/en/2019/*) (* \226\128\153 *)


val s_lq_2 = g_left_double_quotation_mark; (*https://symbl.cc/en/201C/*) (* \226\128\156 *)
val s_rq_2 = g_right_double_quotation_mark; (*https://symbl.cc/en/201D/*) (* \226\128\157 *)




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

val AUSLWSquare : AUSymbol = AUS_init "[|" s_lw_square;
val AUSRWSquare : AUSymbol = AUS_init "|]" s_rw_square;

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

val QSAngle = LR (s_l_angle, s_r_angle);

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
val QSU_Angle      = LR (s_l_angle     , s_r_angle     ); (* single angle *)
val QSU_Guillemets = LR (s_l_guillemets, s_r_guillemets); (* double angle *)
val QSU_WCurly     = LR (s_lw_curly    , s_rw_curly    ); (* white curly *)
val QSU_WSquare    = LR (s_lw_square   , s_rw_square   ); (* white square *)
val QSU_SiQu       = LR (s_lq_1        , s_rq_1        ); (* single mark  *)
val QSU_DoQu       = LR (s_lq_2        , s_rq_2        ); (* double mark  *)
val QSU_InText     = LR (s_rq_2^"^("   , ")^"^s_lq_2   ); (*inversed order; it's a trick for displaying string antiquotations and converted char terms *)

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


val s_l_squiggle = g_leftwards_squiggle_arrow; (*https://symbl.cc/en/21DC/*) (*\226\135\156*)
val s_r_squiggle = g_rightwards_squiggle_arrow; (*https://symbl.cc/en/21DD/*) (*\226\135\157*)

val s_code =(g_modifier_small_c ^ g_modifier_small_o ^ g_modifier_small_d ^ g_modifier_small_e);

(* \207\137 , https://symbl.cc/en/03C9/ *)
val s_omega    = g_greek_small_omega


val s_in       = addws g_element_of;
val s_bot      = addws g_up_tack;
val s_top      = addws g_down_tack;
val s_neg      =       g_not_sign;
val s_fora     =       g_for_all;(*^s_en_quad*)
val s_exis     =       g_there_exists;(*^s_en_quad*)
(* MKTD1A ("for formulas"): one long arrow U+27F6, LaTeX \longrightarrow, ASCII --> (operator
   2026-12-09: a single Unicode symbol instead of dash + arrow) *)
val s_impl     = addws g_long_rightwards_arrow;
(* MKTD3 ("for types" / function spaces): short rightwards arrow U+2192 (\rightarrow / ->) *)
val s_func_arrow = addws g_rightwards_arrow; (*\226\134\146*)
val s_type_arrow = s_func_arrow;
(* MKTD1A ("for formulas"): one long arrow U+27F7, LaTeX \longleftrightarrow, ASCII <--> *)
val s_iff      = addws g_long_left_right_arrow;
(* MKTD3 ("for types"): the type former Iff A B, a pair (A -> B) x (B -> A) (DependentEval
   definitionTable). Short left-right arrow U+2194 (\leftrightarrow / <->), unused by MKTD1A. *)
val s_type_iff  = addws g_left_right_arrow;
(* MKTD3 ("for types"): Unit type U+1D7D9 (\mathbf{1} / Unit) and Void type U+1D7D8 (\mathbf{0} / Void) *)
val s_unit_type = g_math_double_struck_digit_one;
val s_void_type = g_math_double_struck_digit_zero;
val s_times    = addws g_multiplication_sign;
(* Boolean values (Bool : Type): unambiguous true / false *)
val s_bool_true  = "true";
val s_bool_false = "false";
val s_and      = addws g_logical_and;
val s_or       = addws g_logical_or;
(* the prefix signs, for a list of formulas with less than two members *)
val s_conj     = g_n_ary_logical_and;
val s_disj     = g_n_ary_logical_or;

(* ========================================================================= *)
(* Unambiguous 3-Strategy Notation Records (LaTeX, Unicode, Plain-Text ASCII)*)
(*   1) Prover MKTD1A ("for formulas" - Sort Fm)                         *)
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
val s_sub_1     =       g_subscript_one;
val s_def_eqv   = addws g_identical_to;
val s_def_eq    = addws g_colon_equals;
val s_empty_set =       g_empty_set;
val s_derives  = addws g_right_tack;
val s_pi       =       g_n_ary_product; (*\226\136\143*)
val s_maps     = addws g_rightwards_arrow_from_bar; (*\226\134\166*)

(* [WHY] Two epsilons. s_eps_set (U+03B5, LaTeX \varepsilon) is the
   choice binder of MKTD1A, which chooses among sets (EpsChoiceAx). s_eps_class (U+03F5, LaTeX
   \epsilon) is kept for a binder choosing among classes; no system has one yet. *)
val s_eps_set   =       g_greek_small_epsilon;
val s_eps_class =       g_greek_lunate_epsilon_symbol;
val s_sub      = addws g_subset_of_or_equal_to;
val s_pow      = addws g_math_script_cap_p; (*https://symbl.cc/en/1D4AB/*)

(* [WHY] D3, docs/decided/decisions.txt "symbol-names": a defined symbol (TpSymbol / CpSymbol) is
   identified by an ASCII name; how it looks comes from this table, keyed by that name.
   Between g : a binary symbol printed as  a g b  (g carries its own spacing), bracketed when
               nested.
   Around ps : the strings ps are printed around and between the arguments:
               p0 a1 p1 ... an pn, so a constant is Around [glyph] and {a,b} is
               Around ["{", ",", "}"].
   After w : a unary predicate printed as the word w after its argument: (x set).
   A name without an entry is printed as itself: name(args), or with the infix flag between or
   after its arguments. *)
datatype symbol_shape = Between of string | Around of string list | After of string;
val symbol_notation : (string * symbol_shape) list = [
  ("Eq",          Between "="),
  ("CardLess",    Between s_less),
  ("Subclass",    Between s_sub),
  ("CardLessEq",  Between s_less_eq),
  ("ClassMap",    Around ["(",":",g_rightwards_arrow,")"]),
  ("EmptySet",    Around [s_empty_set]),
  ("Sets",        Around ["V"]),
    ("omega",       Around [s_omega]),
  ("Power",       Around [s_pow ^ "(", ")"]),
  ("pr",          Around ["pr(", ")(", ")"]),
  ("Dom",         Around ["Dom(", ")"]),
  ("dom",         Around ["dom(", ")"]),
  ("ran",         Around ["ran(", ")"]),
  ("Singleton",   Around ["{", "}"]),
  ("Image",       Around ["", "[", "]"]),
  ("UPair",       Around ["{", ",", "}"]),
  ("DOPair",      Around ["(", ",", ")"]),
  ("ValOf",       Around ["", "(", ")"]),
  ("BinInter",    Around ["(", s_bin_inter, ")"]),
  ("BinUnion",    Around ["(", s_bin_union, ")"]),
  ("Inter",       Around [s_inter, ""]),
  ("Union",       Around [s_union, ""]),
  ("Cardinality", Around ["|", "|"]),
  ("isSet", After "set"),
  ("isProper", After "proper"),
  ("isClassPreuniverse", After "class-preuniverse"),
  ("isClassUniverse", After "class-universe"),
  ("isUniverse", After "universe"),
  ("isSingleton", After "singleton"),
  ("isFlat", After "flat proper values"),
  ("isConcentrated", After "concentrated set values"),
  ("isFamily", After "family"),
  ("isSetValued", After "set-valued"),
  ("isClassFunction", After "class-function"),
  ("isInjective", After "injective"),
  ("isClassInjection", After "class-injection"),
  ("isFunc", After "function"),
  ("isSemiSingleton", After "semi-singleton")
];
(* [WHY] D11 option 2: the glyph of each defined binder symbol, printed
   as  glyph x. body.  A binder without a row is printed with its name. *)
(* [WHY] "at most one" is displayed by the plain glyph "!".
   s_at_most_one_counting (exists, less-or-equal, 1) is a kept alternative display, used nowhere;
   to switch, set s_at_most_one to it. *)
val s_at_most_one_counting = s_exis ^ g_less_than_or_equal_to ^ "1";
val s_at_most_one = "!";
val binder_notation : (string * string) list = [
  ("AtMostOne",    s_at_most_one),
  ("ExistsUnique", s_exis ^ "!"),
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


val s_context_variable = "C";
(* the name of a formula on a derivation page: the sign and a number *)
val s_formula_name = g_section_sign;

val s_phi = g_math_bold_small_phi;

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

val s_goedel = "G"^soe^"del";
val s_loeb   = "L"^soe^"b";


val TheoryColor = IPurple;
fun fTheory s = (TheoryColor^s^Color_Off);

(** Latin Symbols (sic!) **)
(*^s_en_quad*)
val s_fau = fTheory g_script_cap_f;
val s_tau = fTheory g_math_script_cap_t;
val s_theory_variable = g_math_script_cap_w;
val s_wau = fTheory s_theory_variable;


(* DUPLICATES! *)
val s_impl    = addws g_long_rightwards_arrow;
val s_derives = addws g_right_tack; (*\226\138\162,https://symbl.cc/en/22A2/*)
val s_pi      =       g_n_ary_product; (*\226\136\143*)
val s_co_pi    =       g_n_ary_coproduct; (*the symbol \226\136\144 has non-standard view, and it is drawn poorly in terminal *)
val s_si      =       g_n_ary_summation; (*\226\136\145*)
val s_sigma   = s_si;
val s_maps    = addws g_rightwards_arrow_from_bar; (*\226\134\166*)
val s_lam     =       g_greek_small_lamda; (*\206\187*)


(*226 136 144*)

(*
https://en.wikipedia.org/wiki/Unicode_subscripts_and_superscripts
https://symbl.cc/en/2080/
*)

val s_sub_0 = g_subscript_zero;
val s_sub_1 = g_subscript_one;
val s_sub_2 = g_subscript_two;
val s_sub_3 = g_subscript_three;
val s_sub_4 = g_subscript_four;
val s_sub_5 = g_subscript_five;
val s_sub_6 = g_subscript_six;
val s_sub_7 = g_subscript_seven;
val s_sub_8 = g_subscript_eight;
val s_sub_9 = g_subscript_nine;

(* Small Unicode subscript / modifier letters for dependent conditional and indexed variables *)
val s_sub_a = g_latin_subscript_small_a; (* \226\130\144 U+2090 *)
val s_sub_d = "d";            (* standard Latin d to avoid spurious superscript U+1D48 *)
val s_sub_e = g_latin_subscript_small_e; (* \226\130\145 U+2091 *)
val s_sub_p = g_latin_subscript_small_p; (* \226\130\154 U+209A *)
val s_sub_dep = "_dep";
val s_if_dep  = "if_dep";       (* clean, unambiguous identifier in all formats *)
val s_te     = "T" ^ s_sub_e;   (* T\226\130\145 *)
val st1     = "t" ^ s_sub_1;    (* t\226\130\129 *)
val st2     = "t" ^ s_sub_2;    (* t\226\130\130 *)
val s_sigma_1 = g_greek_cap_sigma ^ s_sub_1; (* \206\163\226\130\129 *)
val s_i_sigma_1 = "I" ^ s_sigma_1;     (* I\206\163\226\130\129 *)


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

val subs = [s_sub_0, s_sub_1, s_sub_2, s_sub_3, s_sub_4, s_sub_5, s_sub_6, s_sub_7, s_sub_8, s_sub_9];


val s_defined = g_downwards_arrow (*downward arrow: https://symbl.cc/en/2193/ *)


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

(* [WHY] PLAN_9 section 2.4 (#8237): eigenvariable names. A variable whose name starts with this
   prefix is reserved: no formula, class-term or context code may contain it free (instance guard,
   07_theorems.ML), so [[phi]] never depends on it and ForaR/ExisL may use it beside [[phi]].
   User names never start with it. *)
val s_eigen_prefix = "_";
