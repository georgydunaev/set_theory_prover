(* ========================================================================= *)

(* Dedicated Symbol Pages (generated/symbols/*.html)      *)
(* Explains how each quotation/antiquotation, encoding/decoding, embedding,  *)
(* interpretation, type/sort, binder, conditional, and delimiter symbol      *)
(* should be understood in MKTD1-system (MKTD1-theory) and MKTD3-system (MKTD3-theory). *)
(* Uses shared HTML/text escaping and file I/O helpers from html_common.ML.  *)
(* ========================================================================= *)

(* [WHY] Symbol kinds and signatures used by many rows below; one definition each, so the
   wording cannot drift between symbols (#8097 clarity audit 2026-11-28). *)
val kind_unary_pred = "Predicate Symbol (Unary Class Predicate)";
val kind_unary_postfix_pred = "Predicate Symbol (Unary Postfix Class Predicate)";
val kind_binary_rel = "Predicate Symbol (Binary Class Relation)";
val kind_side_condition = "Predicate Symbol (Metatheoretic Side-Condition Predicate)";
val kind_unary_op = "Functional Symbol (Unary Class Operator)";
val kind_binary_op = "Functional Symbol (Binary Class Operator)";
val kind_constant = "Functional Symbol (0-ary Class Constant)";
val kind_ordinal_numeral = "Functional Symbol (0-ary Ordinal Numeral Constant)";
val sig_unary_pred = ("Class.Expression " ^ g_rightwards_arrow ^ " Fm   |   Class " ^ g_rightwards_arrow ^ " Bool");
val sig_unary_op = ("Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression   |   Class " ^ g_rightwards_arrow ^ " Class");
val sig_binary_op = ("Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression   |   Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Class");
val sig_binary_rel = ("Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm   |   Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Bool");
val sig_constant = "Class.Expression (0-ary)   |   Class";

fun role_text (r: symbol_role) : string =
  case r of
      RoleTheory => ("symbol of the theory (a predicate, operation or constant of " ^ nameMKTD1 ^ ")")
    | RoleLogic => "logical symbol (connective, quantifier or type former)"
    | RoleMeta => "reflective symbol (speaks about syntax or derivability)"
    | RoleJudgement => "judgement symbol (forms a judgement, not a formula)"
    | RoleNotation => "notation (punctuation or part of a binder, no meaning of its own)"
    | RoleSort => "name of a sort or type"
    | RoleSortFamily => "family of sorts indexed by a sort (not itself a sort)"
    | RoleVariable => "variable letters"
    | RoleAnnotation => "printer annotation (only in displayed schemata of types)"
    | RoleMetatheory => "notation of the metatheory (not in either formal language)"
    | RoleOverview => "overview of several symbols";

fun role_short (r: symbol_role) : string =
  case r of
      RoleTheory => "theory"
    | RoleLogic => "logical"
    | RoleMeta => "reflective"
    | RoleJudgement => "judgement"
    | RoleNotation => "notation"
    | RoleSort => "sort"
    | RoleSortFamily => "sort family"
    | RoleVariable => "variables"
    | RoleAnnotation => "annotation"
    | RoleMetatheory => "metatheory"
    | RoleOverview => "overview";

fun system_text (sy: symbol_system) : string =
  case sy of
      InMKTD1 => nameMKTD1
    | InMKTD3 => nameMKTD3
    | InBoth => (nameMKTD1 ^ ", " ^ nameMKTD3)
    | InNeither => "neither (metatheory)";

(* Laws and a formation rule exist only for symbols that build expressions with a meaning. *)
fun has_laws (slug: string) : bool =
  List.exists (fn r => r = RoleTheory orelse r = RoleLogic orelse r = RoleMeta orelse r = RoleSort orelse r = RoleSortFamily)
    (#1 (symbol_role_info slug));

fun symbol_kind_html slug =
  String.concatWith "; " (List.map role_text (#1 (symbol_role_info slug))) ^ " (" ^ htAA [htAttr "href" "../glossary.html#symbol", htAttr "class" "sym-link"] ("what \"symbol\" means") ^ ")";

val personal_symbol_pages : (string * string * string * string * string * string * string * string * string * (string * string) list) list = [
  ("quotation.html",
   (g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark),
   "\\langle \\dots \\rangle",
   ("Explicit Syntactic Quotation Brackets (Syntax Coding: A.Expression " ^ g_rightwards_arrow ^ " Class)"),
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("A.Expression " ^ g_rightwards_arrow ^ " Class (or Fm " ^ g_rightwards_arrow ^ " Class)"),
   ("Encodes an already formed finite syntactic formula or expression " ^ htCode ("e : A.Expression") ^ " into its canonical hereditary set code " ^ htCode ("Enc_A(e) " ^ g_element_of ^ " Code_A " ^ g_subset_of_or_equal_to ^ " V") ^ " inside " ^ htStrong ((nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory)")) ^ " (does not reify arbitrary unnameable semantic classes into syntax)."),
   (htP ("In the " ^ htStrong ("Morse-Kelley + Tarski + Dunaev") ^ " foundational framework &mdash; " ^ htStrong ((nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory, " ^ nameMKTD1 ^ "-framework)")) ^ " &mdash; " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_alpha ^ g_single_right_pointing_angle_quotation_mark) ^ " denotes " ^ htStrong ("explicit syntactic quotation") ^ " (Corner / Guillemet Quotation). Rather than confusing a formula " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ " (or expression " ^ htCode ("e : A.Expression") ^ ") with its semantic denotation or its code inside the universe of classes, quotation explicitly maps finite syntax into the valid-code carrier " ^ htCode ("Code_A " ^ g_subset_of_or_equal_to ^ " V") ^ ":")) ^ htUl ((htLi (htStrong ("Acts on Existing Syntax (Not Arbitrary Semantic Reification)") ^ ": Quotation consumes an already represented finite syntactic expression " ^ htCode ("e : A.Expression") ^ " and produces its set code " ^ htCode ("Enc_A(e) : Class") ^ ". By the cardinal/diagonal obstruction in " ^ htCode "130_classes_as_types.tex" ^ ", countable finite syntax cannot name every semantic class (e.g. every function " ^ htCode ("N " ^ g_rightwards_arrow ^ " {0,1}") ^ "), nor is semantic valuation injective on syntax (" ^ htCode ("Enc(" ^ g_single_left_pointing_angle_quotation_mark ^ "0+0" ^ g_single_right_pointing_angle_quotation_mark ^ ") " ^ g_not_equal_to ^ " Enc(" ^ g_single_left_pointing_angle_quotation_mark ^ "0" ^ g_single_right_pointing_angle_quotation_mark ^ ")") ^ " despite equal denotation).")) ^ (htLi (htStrong ("Compositional Quasi-Quotation") ^ ": Inside a quoted expression " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark) ^ ", logical connectives and binders are quoted as AST constructors unless spliced at the syntactic level via antiquotation " ^ htCode (g_math_left_white_square_bracket ^ " ... " ^ g_math_right_white_square_bracket) ^ " (angle brackets are quotation brackets, never antiquotation; NOTATION.txt).")) ^ htLiOpen ^ htStrong ("Role in Reflection &amp; Incompleteness") ^ ": Used throughout Section " ^ ref_entry "rul_soundness_of_full_theory" ^ "&ndash;" ^ ref_entry "thm_dunaev_second_projection" ^ (", Section 4 (Metalogical Laws), and Section 5 (L" ^ g_latin_small_o_with_diaeresis ^ "b's Theorem ") ^ ref_entry "thm_loeb" ^ (" and G" ^ g_latin_small_o_with_diaeresis ^ "del's Second Incompleteness Theorem ") ^ ref_entry "thm_second_incompleteness" ^ (") to state provability " ^ htCode (g_math_script_cap_t ^ " " ^ g_right_tack ^ " " ^ g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_alpha ^ g_single_right_pointing_angle_quotation_mark) ^ " cleanly." ^ htLiClose)),
   ("(" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " " ^ g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_alpha ^ g_single_right_pointing_angle_quotation_mark ^ ") " ^ g_logical_and ^ " (" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " " ^ g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_beta ^ g_single_right_pointing_angle_quotation_mark ^ ") " ^ g_rightwards_double_arrow ^ " (" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " " ^ g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_alpha ^ " " ^ g_logical_and ^ " " ^ g_math_bold_small_beta ^ g_single_right_pointing_angle_quotation_mark ^ ")"),
   [rel_entry "axm_meta_conecessitation",
    rel_entry "thm_loeb",
    rel_entry "thm_second_incompleteness",
    ("antiquotation.html", ("Explicit Antiquotation " ^ g_math_left_white_square_bracket ^ " ... " ^ g_math_right_white_square_bracket)),
    ("enc.html", "Syntactic Encoding Enc")]),

  ("antiquotation.html",
   (g_math_left_white_square_bracket ^ " ... " ^ g_math_right_white_square_bracket),
   "[\\![ \\dots ]\\!]",
   "Explicit Antiquotation Brackets (EAnti)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("A.Expression " ^ g_rightwards_arrow ^ " A"),
   ("Antiquotation " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ " takes a syntactic expression " ^ htCode ("u : A.Expression") ^ " one level down to " ^ htCode "A" ^ ": it splices " ^ htCode "u" ^ " into the surrounding quoted syntax " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark) ^ " (constructor " ^ htCode "EAnti" ^ "). It is the inverse direction of quotation. Evaluation of an expression is a different constructor with its own notation, " ^ htCode "eval(u)" ^ " (" ^ htCode "EEval" ^ ")."),
   (htP ("In " ^ htStrong (nameMKTD1 ^ "-system") ^ " quotation and antiquotation are dual constructors of the expression layer (" ^ htCode "typetheory.ML" ^ "): quotation " ^ htCode ("HQuote : A " ^ g_rightwards_arrow ^ " A.Expression") ^ " goes one metalevel up, antiquotation " ^ htCode ("EAnti : A.Expression " ^ g_rightwards_arrow ^ " A") ^ " goes one metalevel down. Evaluation " ^ htCode "EEval" ^ ", written " ^ htCode "eval(u)" ^ ", is a separate constructor (" ^ htAA [htAttr "href" "eval.html"] "eval.html" ^ ").")) ^ htOl ((htLi (htStrong "Brackets" ^ " (NOTATION.txt): quotation is written with angle brackets, " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_phi ^ g_single_right_pointing_angle_quotation_mark) ^ " in Unicode and " ^ htCode "\\langle\\varphi\\rangle" ^ " in LaTeX; antiquotation is written with white square brackets " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ " (ASCII " ^ htCode "[|u|]" ^ "). Angle brackets are never antiquotation brackets.")) ^ (htLi (htStrong ("Splicing inside a quotation") ^ ": " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ " " ^ g_for_all ^ "x:Class. " ^ g_math_left_white_square_bracket ^ "Dec_Fm(c)" ^ g_math_right_white_square_bracket ^ " " ^ g_single_right_pointing_angle_quotation_mark) ^ " places the syntax tree " ^ htCode "Dec_Fm(c)" ^ " under the quoted binder.")) ^ htLi (htStrong ("Not evaluation, not a scope") ^ ": white square brackets mean only antiquotation. Evaluation is " ^ htCode "eval(u)" ^ " (" ^ htCode "EEval" ^ "); scopes are delimited by binders and parentheses.") ^ htLi (htStrong "Pairs" ^ ": the ordered pair is written " ^ htCode ("(a, b)") ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ "); angle brackets never denote a pair.")),
   (g_single_left_pointing_angle_quotation_mark ^ "(" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " " ^ g_math_left_white_square_bracket ^ "Enc(" ^ g_math_bold_small_alpha ^ ")" ^ g_math_right_white_square_bracket ^ ") " ^ g_rightwards_double_arrow ^ " " ^ g_math_bold_small_alpha ^ g_single_right_pointing_angle_quotation_mark),
   [("quotation.html", ("Explicit Quotation " ^ g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark)),
    ("enc.html", "Syntactic Encoding Enc"),
    ("dec.html", "Syntactic Decoding Dec"),
    rel_entry "def_dunaev_ordered_pair"]),

  ("metalevel-brackets.html",
   (g_left_white_curly_bracket ^ " ... " ^ g_right_white_curly_bracket),
   "\\lbrace\\!\\!\\lvert \\dots \\rvert\\!\\!\\rbrace",
   ("Variable-Name Brackets " ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ " (a Variable as a Syntactic Object)"),
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("Variable " ^ g_rightwards_arrow ^ " Variable"),
   (htCode (g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket) ^ " denotes the variable " ^ htCode "v" ^ " itself, as an element of the sort " ^ htCode "Variable" ^ ", where a hygiene predicate or a substitution needs the variable as data rather than as an occurrence (formation rule F.16: " ^ htCode ("(v : Variable) " ^ g_long_rightwards_double_arrow ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ " : Variable)") ^ ")."),
   (htP ("White curly brackets " ^ htCode (g_left_white_curly_bracket ^ " ... " ^ g_right_white_curly_bracket) ^ " (U+2983 / U+2984; ASCII " ^ htCode ("{| ... |}") ^ ") have one meaning: they mark a variable name used as a syntactic object (constructor " ^ htCode "IVariable_t" ^ "). They are not set or class braces (those are " ^ htCode ("{ ... }") ^ "), not quotation (" ^ htCode (g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark) ^ ") and not antiquotation (" ^ htCode (g_math_left_white_square_bracket ^ " ... " ^ g_math_right_white_square_bracket) ^ ").")),
   (g_left_white_curly_bracket ^ "x" ^ g_right_white_curly_bracket ^ " : Variable"),
   [("quotation.html", ("Explicit Quotation " ^ g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark)),
    ("antiquotation.html", ("Antiquotation " ^ g_math_left_white_square_bracket ^ " ... " ^ g_math_right_white_square_bracket)),
    ("variable-sort.html", "Variable Sort")]),

  ("enc.html",
   "Enc",
   "\\mathsf{Enc}",
   ("Syntactic Encoding Operator (A.Expression " ^ g_rightwards_arrow ^ " Code_A " ^ g_subset_of_or_equal_to ^ " Class)"),
   "Encoding, Decoding &amp; Reflection",
   ("A.Expression " ^ g_rightwards_arrow ^ " Class  (and Fm " ^ g_rightwards_arrow ^ " Class, Prf " ^ g_rightwards_arrow ^ " Class)"),
   ("Injectively encodes any finite syntactic expression, formula, context, or proof tree into its valid-code domain " ^ htCode ("Code_A " ^ g_subset_of_or_equal_to ^ " V " ^ g_subset_of_or_equal_to ^ " Class") ^ " in " ^ htStrong ((nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory)")) ^ "."),
   htP (htStrong ("How to Understand " ^ htCode "Enc" ^ " (" ^ htCode "Enc_A" ^ "):")) ^ (htP ("In Dunaev's refinement of Morse-Kelley + Tarski &mdash; " ^ htStrong ((nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory)")) ^ " &mdash; finite syntax is reflected inside the universe of classes via hereditary set codes in " ^ htCode ("Code_A = im(Enc_A) " ^ g_subset_of_or_equal_to ^ " V") ^ ". " ^ htCode "Enc_A(e)" ^ " maps an already constructed syntactic entity " ^ htCode ("e : A.Expression") ^ " (such as a variable, class expression, formula " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ ", or proof " ^ htCode ("p : Prf") ^ ") to its canonical set code:")) ^ htUl ((htLi (htStrong ("Injectivity on Syntax (Not Semantic Equivalence)") ^ ": Each AST constructor has a distinct tag, so " ^ htCode ("Enc_A(e_1) = Enc_A(e_2) " ^ g_rightwards_double_arrow ^ " e_1 = e_2") ^ " as syntactic trees. Distinct expressions with equal denotation (such as " ^ htCode "0+0" ^ " and " ^ htCode "0" ^ ") have distinct codes " ^ htCode ("Enc_A(" ^ g_single_left_pointing_angle_quotation_mark ^ "0+0" ^ g_single_right_pointing_angle_quotation_mark ^ ") " ^ g_not_equal_to ^ " Enc_A(" ^ g_single_left_pointing_angle_quotation_mark ^ "0" ^ g_single_right_pointing_angle_quotation_mark ^ ")") ^ ".")) ^ (htLiOpen ^ htStrong ("Syntax Round-Trip Identity with " ^ htCode "Dec_A") ^ ": For every well-formed syntactic object " ^ htCode ("e : A.Expression") ^ ", " ^ htCode ("Dec_A(Enc_A(e)) = e") ^ "; conversely, for every class " ^ htCode ("c : Class") ^ ", " ^ htCode ("Enc_A(Dec_A(c)) = c") ^ " holds on the valid-code domain " ^ htCode ("c " ^ g_element_of ^ " Code_A") ^ " (see Entries ") ^ ref_entry "axm_meta_instantiation" ^ "&ndash;" ^ ref_entry "axm_meta_generalisation" ^ ")." ^ htLiClose ^ (htLi (htStrong ("Connection to Quotation") ^ ": For a static formula " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ ", its quotation " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_alpha ^ g_single_right_pointing_angle_quotation_mark) ^ " evaluates to " ^ htCode ("Enc(" ^ g_math_bold_small_alpha ^ ")") ^ "; superscript " ^ htCode (g_math_bold_small_alpha ^ g_modifier_small_c ^ g_modifier_small_o ^ g_modifier_small_d ^ g_modifier_small_e) ^ " is shorthand for " ^ htCode ("Enc(" ^ g_math_bold_small_alpha ^ ")") ^ "."))),
   (g_for_all ^ "(e:A.Expression). (Dec_A(Enc_A(e)) = e)"),
   [("dec.html", "Syntactic Decoding Operator Dec"),
    ("enc.html", ("G" ^ g_latin_small_o_with_diaeresis ^ "del Code Superscript " ^ g_modifier_small_c ^ g_modifier_small_o ^ g_modifier_small_d ^ g_modifier_small_e)),
    ("quotation.html", ("Explicit Quotation " ^ g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark)),
    rel_entry "axm_meta_class_comprehension",
    rel_entry "axm_meta_generalisation"]),

  ("dec.html",
   "Dec",
   "\\mathsf{Dec}",
   ("Syntactic Decoding / Reflection Operator (Class " ^ g_rightwards_arrow ^ " A.Expression on Valid Codes Code_A)"),
   "Encoding, Decoding &amp; Reflection",
   ("Class " ^ g_rightwards_arrow ^ " A.Expression  (or Class " ^ g_rightwards_arrow ^ " Fm)"),
   ("Decodes a class-level syntactic code " ^ htCode ("c " ^ g_element_of ^ " Code_A " ^ g_subset_of_or_equal_to ^ " V") ^ " back into the corresponding syntactic expression or formula in " ^ htCode "A.Expression" ^ "."),
   htP (htStrong ("How to Understand " ^ htCode "Dec" ^ " (" ^ htCode "Dec_A" ^ "):")) ^ (htPOpen ^ htCode ("Dec_A : Class " ^ g_rightwards_arrow ^ " A.Expression") ^ " is the left-inverse of " ^ htCode "Enc_A" ^ ". Given a class " ^ htCode ("c " ^ g_element_of ^ " Code_A") ^ " that encodes a syntactic expression or formula of sort " ^ htCode "A" ^ ", " ^ htCode "Dec_A(c)" ^ " recovers the syntactic AST object so that it can participate in meta-rules (such as Entry ") ^ ref_entry "axm_meta_instantiation" ^ " Class Comprehension Schema and Entry " ^ ref_entry "axm_meta_generalisation" ^ (" Generalisation) or be translated and evaluated via " ^ htCode ("Eval_(A," ^ g_greek_small_rho ^ ")(c) = Val_" ^ g_greek_small_rho ^ "(" ^ g_greek_small_mu ^ "_A(Dec_A(c)))") ^ ":" ^ htPClose) ^ htUl ((htLi (htStrong ("Syntax Round-Trip Law") ^ ": " ^ htCode ("Dec_A(Enc_A(e)) = e") ^ " for every syntactic object " ^ htCode ("e : A.Expression") ^ ", and " ^ htCode ("c " ^ g_element_of ^ " Code_A " ^ g_rightwards_double_arrow ^ " Enc_A(Dec_A(c)) = c") ^ " (with a fixed fallback default expression for " ^ htCode ("c " ^ g_not_an_element_of ^ " Code_A") ^ ").")) ^ (htLi (htStrong ("Semantic Bridge") ^ ": Combining " ^ htCode "Dec_A" ^ " with type-indexed expression translation " ^ htCode (g_greek_small_mu ^ "_A : A.Expression " ^ g_rightwards_arrow ^ " Class.Expression") ^ " and semantic valuation " ^ htCode ("Val_" ^ g_greek_small_rho ^ " : Class.Expression " ^ g_rightwards_arrow ^ " Class") ^ " yields " ^ htCode ("Eval_(A," ^ g_greek_small_rho ^ ")(c) = Val_" ^ g_greek_small_rho ^ "(" ^ g_greek_small_mu ^ "_A(Dec_A(c)))") ^ "."))),
   ("(" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " (" ^ g_math_left_white_square_bracket ^ g_math_script_cap_c ^ g_math_right_white_square_bracket ^ " " ^ g_assertion ^ " Dec(Enc(" ^ g_math_bold_small_alpha ^ ")))) " ^ g_rightwards_double_arrow ^ " (" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " (" ^ g_math_left_white_square_bracket ^ g_math_script_cap_c ^ g_math_right_white_square_bracket ^ " " ^ g_assertion ^ " (" ^ g_for_all ^ "x:Class. " ^ g_math_bold_small_alpha ^ ")))"),
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("mu-interpretation.html", ("Expression Translation " ^ g_greek_small_mu ^ "_A &amp; Valuation " ^ g_greek_small_mu ^ "_" ^ g_greek_small_rho)),
    rel_entry "axm_meta_class_comprehension",
    rel_entry "axm_meta_generalisation"]),

  ("emb.html",
   "Emb",
   "\\mathsf{Emb}",
   "Type-to-Predicate Embedding (Emb, constructors LTpEmb / TyTpEmb)",
   "Embedding &amp; Interpretation",
   ("Type.Expression " ^ g_rightwards_arrow ^ " Predicate"),
   (htCode "Emb(A)" ^ " is the predicate of a type expression " ^ htCode "A" ^ ": it holds of " ^ htCode "x" ^ " exactly when " ^ htCode ("x : A") ^ ". A predicate (" ^ htCode "LPredicate_p" ^ ") is either " ^ htCode ("Def(x. " ^ g_math_bold_small_phi ^ ")") ^ ", given by a formula, or " ^ htCode "Emb(A)" ^ ", given by a type."),
   (htP ("In " ^ htCode "typetheory.ML" ^ " the datatype " ^ htCode "LPredicate_p" ^ " has the two constructors " ^ htCode "LTpDef" ^ " and " ^ htCode "LTpEmb" ^ " (and " ^ htCode "TyPredicate_p" ^ " the analogous " ^ htCode "TyTpDef" ^ " and " ^ htCode "TyTpEmb" ^ "). " ^ htCode "Emb" ^ " therefore turns a type, which is a conglomerate (FACTBOOK section 4), into the corresponding predicate on classes. It does not map classes to expressions and is not an inclusion of universes.")),
   "Emb(Class)",
   [("class-type.html", "Default Type Class"),
    ("type-sort.html", "Type"),
    ("typing-colon.html", "Typing Colon (x : A)")]),
  ("mu-interpretation.html",
   (g_greek_small_mu ^ "_A  /  " ^ g_greek_small_mu ^ "_" ^ g_greek_small_rho),
   "\\mu_{A} \\; / \\; \\mu^{\\mathrm{val}}_{\\rho}",
   ("Type-Indexed Expression Translation (" ^ g_greek_small_mu ^ "_A) &amp; Assignment-Indexed Valuation (" ^ g_greek_small_mu ^ "_" ^ g_greek_small_rho ^ ")"),
   "Embedding &amp; Interpretation",
   (g_greek_small_mu ^ "_A : A.Expression " ^ g_rightwards_arrow ^ " Class.Expression  |  " ^ g_greek_small_mu ^ "_" ^ g_greek_small_rho ^ " : A.Expression " ^ g_rightwards_arrow ^ " Class"),
   ("Distinguishes the type-indexed syntactic translation " ^ htCode (g_greek_small_mu ^ "_A : A.Expression " ^ g_rightwards_arrow ^ " Class.Expression") ^ " (Entry " ^ htCode "axm_meta_generalisation" ^ " 4.02 &amp; " ^ htCode "130_classes_as_types.tex" ^ ") from the assignment-indexed semantic valuation shorthand " ^ htCode (g_greek_small_mu ^ "_" ^ g_greek_small_rho ^ "(e) = Val_" ^ g_greek_small_rho ^ "(" ^ g_greek_small_mu ^ "_A(e)) : Class") ^ "."),
   (htP (htStrong ("Reconciling the Two Signatures of " ^ htCode g_greek_small_mu ^ " in Obelisk:"))) ^ htPOpen ^ "Across the book (" ^ htCode "130_classes_as_types.tex" ^ ") and the index (Entries " ^ ref_entry "axm_meta_class_comprehension" ^ " and " ^ ref_entry "axm_meta_generalisation" ^ ("), the symbol " ^ htCode g_greek_small_mu ^ " is used in two distinct, compatible ways depending on whether the subscript is a " ^ htStrong "type/conglomerate" ^ " " ^ htCode ("A : Type") ^ " or a " ^ htStrong ("variable assignment") ^ " " ^ htCode (g_greek_small_rho ^ " : Variable " ^ g_rightwards_arrow ^ " Class") ^ ":" ^ htPClose) ^ htUl ((htLiOpen ^ htStrong ("1. Type-Indexed Expression Translation (" ^ htCode (g_greek_small_mu ^ "_A : A.Expression " ^ g_rightwards_arrow ^ " Class.Expression") ^ ")") ^ ": In " ^ htCode "130_classes_as_types.tex" ^ " and Entry ") ^ ref_entry "axm_meta_generalisation" ^ (" (where " ^ htCode (g_greek_small_mu ^ "_Variable : Variable.Expression " ^ g_rightwards_arrow ^ " Class.Expression") ^ "), " ^ htCode (g_greek_small_mu ^ "_A") ^ " is a syntactic translation mapping expressions of sort " ^ htCode "A" ^ " into class expressions." ^ htLiClose) ^ (htLiOpen ^ htStrong ("2. Assignment-Indexed Semantic Valuation (" ^ htCode (g_greek_small_mu ^ "_" ^ g_greek_small_rho ^ " : A.Expression " ^ g_rightwards_arrow ^ " Class") ^ ", often written " ^ htCode (g_greek_small_mu ^ "_A") ^ " when " ^ htCode ("A = " ^ g_greek_small_rho) ^ " is an assignment)") ^ ": Composing " ^ htCode (g_greek_small_mu ^ "_A") ^ " with Tarski semantic valuation " ^ htCode ("Val_" ^ g_greek_small_rho ^ " : Class.Expression " ^ g_rightwards_arrow ^ " Class") ^ " yields the semantic denotation " ^ htCode (g_greek_small_mu ^ "^val_" ^ g_greek_small_rho ^ "(e) = Val_" ^ g_greek_small_rho ^ "(" ^ g_greek_small_mu ^ "_A(e)) : Class") ^ " (so that in Entry ") ^ ref_entry "axm_meta_class_comprehension" ^ (", " ^ htCode ("x " ^ g_element_of ^ " " ^ g_greek_small_mu ^ "_" ^ g_greek_small_rho ^ "(Dec_A(e)) " ^ g_left_right_double_arrow ^ " ((x set) " ^ g_logical_and ^ " " ^ g_math_bold_small_alpha ^ "(x))") ^ " under hygiene condition " ^ htCode ("NFV(e, x)") ^ ")." ^ htLiClose)),
   (g_for_all ^ "x:Class. ((x " ^ g_element_of ^ " Val_" ^ g_greek_small_rho ^ "(" ^ g_greek_small_mu ^ "_A(Dec_A(e)))) " ^ g_left_right_double_arrow ^ " ((x set) " ^ g_logical_and ^ " " ^ g_math_bold_small_alpha ^ "(x)))"),
   [("eval.html", ("Composite Code Evaluator Eval_(A," ^ g_greek_small_rho ^ ") / eval")),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("ffi-pred.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    rel_entry "axm_meta_class_comprehension",
    rel_entry "axm_meta_generalisation"]),

  ("eval.html",
   "eval",
   "\\mathsf{eval}",
   "Evaluation eval(u) (constructor EEval)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("A.Expression.Expression " ^ g_rightwards_arrow ^ " A.Expression   (e.g. Fm.Expression " ^ g_rightwards_arrow ^ " Fm)"),
   (htCode "eval(u)" ^ " evaluates the expression " ^ htCode "u" ^ " one metalevel down, under the current assignment (constructor " ^ htCode "EEval" ^ ", " ^ htCode "typetheory.ML" ^ "). It is distinct from antiquotation " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ " (" ^ htCode "EAnti" ^ "), which splices " ^ htCode "u" ^ " into a surrounding quotation."),
   htPOpen ^ "Entry " ^ ref_entry "stm_semantic_completeness_of_full_theory" ^ (" is stated with it: " ^ htCode (g_for_all ^ "(" ^ g_math_bold_small_phi ^ ":Fm)(eval(" ^ g_math_bold_small_phi ^ ") " ^ g_long_rightwards_arrow ^ " (" ^ g_math_sans_serif_italic_cap_f ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ "))") ^ ". Like " ^ htCode "Holds" ^ ", " ^ htCode "FFI" ^ " and " ^ htCode "IFV" ^ ", " ^ htCode "eval" ^ " is a metalevel symbol: formulas containing it are not object-level (" ^ htCode ("Fm" ^ g_subscript_zero) ^ "), so they cannot be used in comprehension or definitions (FACTBOOK section 3). The kernel has no typing rule for " ^ htCode "EEval" ^ " yet." ^ htPClose),
   ("eval(" ^ g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_phi ^ g_single_right_pointing_angle_quotation_mark ^ ")"),
   [("antiquotation.html", ("Antiquotation " ^ g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket ^ " (EAnti)")),
    ("quotation.html", ("Quotation " ^ g_single_left_pointing_angle_quotation_mark ^ " ... " ^ g_single_right_pointing_angle_quotation_mark)),
    rel_entry "stm_semantic_completeness_of_full_theory"]),
  ("class-type.html", "Class", "\\mathsf{Class}", "The sort of classes, the objects of the theory", "Sort", "",
   "A variable declared x : Class ranges over classes.",
   htP ("Class names a base sort of the expression grammar. As a type expression it denotes the predicate that holds of every class."), "", [("type-sort.html", "Type")]),

  ("typing-colon.html", ":", ":", "Typing colon (:)", "Notation", "",
   "In a quantifier, (x : A) binds a variable named x with type expression A.",
   htP (htCode (g_for_all ^ "(x : Class) " ^ g_greek_small_phi) ^ (" binds x in the formula " ^ g_greek_small_phi ^ ". The kernel represents the declaration by ") ^ htCode "TyVariable_id (x, A)" ^ ". In a formation rule, " ^ htCode (g_greek_small_phi ^ " : Fm") ^ (" is a metalanguage judgement saying that " ^ g_greek_small_phi ^ (" stands for a formula. It does not form a formula of " ^ nameMKTD1 ^ ". The printer uses [") ^ g_greek_small_phi ^ " @ Fm.Expression] for a stored sort annotation.")), "", [("binders.html", "Binders"), ("stored-type-brackets.html", "Stored sort annotations")]),

  ("type-sort.html", "Type", "\\mathsf{Type}", "The sort of all types (not itself a type)", "Sort", "",
   ("Type is the sort of all types; it is a base sort of the " ^ nameMKTD1 ^ " grammar and is not itself a type, so there is no rule Type : Type."),
   htP (("Every " ^ nameMKTD1 ^ " type annotation is a large type: its value in the model is a predicate on the domain of classes (some large types are modelled by a class, others are not). Set-sized types have their own sort SmallType and enter annotations through small(a). Small types, whose model is a set, and the large hierarchy of " ^ nameMKTD3 ^ " are separate sorts; type expressions have the sort Type.Expression (FACTBOOK, \"Four meanings of Type\").")), "", [("class-type.html", "Class")]),

  ("fm-sort.html",
   "Fm",
   "\\mathsf{Fm}",
   "The sort of formulas",
   "Metatheoretic AST Sorts",
   ("Syntactic Sort (" ^ nameMKTD1 ^ "-system AST)"),
   (("The ML and metatheoretic sort of " ^ nameMKTD1 ^ " object formulas (") ^ htCode (g_math_bold_small_alpha ^ ", " ^ g_math_bold_small_beta ^ ", " ^ g_math_bold_small_gamma ^ " : Fm") ^ (") manipulated by the " ^ nameMKTD1 ^ "-system kernel (") ^ htCode "newchecker.ML" ^ ")."),
   htP ("In " ^ htStrong ((nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory)")) ^ ", object-level formulas belong to the explicit syntactic sort " ^ htCode "Fm" ^ ":") ^ htUl ((htLi ("Constructed from atomic predicates (" ^ htCode ("x " ^ g_element_of ^ " y") ^ ", " ^ htCode ("x = y") ^ ", " ^ htCode "Set(x)" ^ "), propositional connectives (" ^ htCode (g_logical_and ^ ", " ^ g_logical_or ^ ", " ^ g_rightwards_double_arrow ^ ", " ^ g_left_right_double_arrow ^ ", " ^ g_not_sign ^ ", " ^ g_down_tack ^ ", " ^ g_up_tack) ^ "), and quantifiers (" ^ htCode (g_for_all ^ ", " ^ g_there_exists ^ ", " ^ g_there_exists ^ "!") ^ ").")) ^ (htLi ("Encoded into the class universe via " ^ htCode ("Enc : Fm " ^ g_rightwards_arrow ^ " Class") ^ " and quoted via " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_alpha ^ g_single_right_pointing_angle_quotation_mark) ^ "."))),
   (g_for_all ^ "(" ^ g_math_bold_small_alpha ^ ":Fm). " ^ g_for_all ^ "(" ^ g_math_bold_small_beta ^ ":Fm). Fm"),
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("ctx-sort.html", ("Assumption Context Sort Ctx (" ^ g_math_script_cap_c ^ ")")),
    ("formula-metavariables.html", ("Greek Formula Metavariables " ^ g_math_bold_small_alpha ^ ", " ^ g_math_bold_small_beta ^ ", " ^ g_math_bold_small_gamma))]),

  ("stmt-sort.html",
   "Stmt",
   "\\mathsf{Stmt}",
   ("The sort of statements, sequents " ^ g_math_script_cap_c ^ " " ^ g_assertion ^ " " ^ g_math_bold_small_alpha),
   "Metatheoretic AST Sorts",
   ("Syntactic Sort (" ^ nameMKTD1 ^ "-system Sequent Judgment)"),
   ("Represents a hypothetical sequent judgment " ^ htCode (g_math_script_cap_c ^ " " ^ g_assertion ^ " " ^ g_math_bold_small_alpha) ^ " pairing a finite context of assumption formulas " ^ htCode (g_math_script_cap_c ^ " : Ctx") ^ " with a conclusion formula " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ "."),
   htP ("In the " ^ htStrong (nameMKTD1 ^ "-system") ^ " kernel (" ^ htCode "program/types/foundations.ML" ^ " and " ^ htCode "newchecker.ML" ^ "), theorems are proved about sequent statements of sort " ^ htCode "Stmt" ^ ":") ^ htUl ((htLi ("Written " ^ htCode (g_math_script_cap_c ^ " " ^ g_assertion ^ " " ^ g_math_bold_small_alpha) ^ ", where " ^ htCode g_assertion ^ " is the syntactic consequence turnstile within a theory.")) ^ (htLiOpen ^ "A theory " ^ htCode (g_math_script_cap_t ^ " : Theory") ^ " proving a statement is written " ^ htCode (g_math_script_cap_t ^ " " ^ g_right_tack ^ " (" ^ g_math_script_cap_c ^ " " ^ g_assertion ^ " " ^ g_math_bold_small_alpha ^ ")") ^ " (Entries ") ^ ref_entry "rul_soundness_of_full_theory" ^ "&ndash;" ^ ref_entry "stm_base_subtheory_of_full" ^ ")." ^ htLiClose),
   (g_math_script_cap_t ^ " " ^ g_right_tack ^ " (" ^ g_math_script_cap_c ^ " " ^ g_assertion ^ " " ^ g_math_bold_small_alpha ^ ")"),
   [("fm-sort.html", "Formula Sort Fm"),
    ("ctx-sort.html", ("Context Sort Ctx (" ^ g_math_script_cap_c ^ ")")),
    ("theory-sort.html", "Theory Sort &amp; 12+6 theory variants"),
    rel_entry "rul_soundness_of_full_theory"]),

  ("ctx-sort.html",
   "Ctx",
   "\\mathsf{Ctx}",
   "The sort of contexts, lists of assumed formulas",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (Finite List/Set of Assumption Formulas)",
   ("Represents an assumption context " ^ htCode (g_math_script_cap_c ^ " : Ctx") ^ " (or " ^ htCode g_greek_cap_gamma ^ ") in sequent judgments " ^ htCode (g_math_script_cap_c ^ " " ^ g_assertion ^ " " ^ g_math_bold_small_alpha) ^ "."),
   (htP ("In " ^ htStrong ((nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory)")) ^ ", " ^ htCode (g_math_script_cap_c ^ " : Ctx") ^ " denotes the context of local hypotheses on the left of the sequent turnstile " ^ htCode g_assertion ^ ":")) ^ htUl ((htLiOpen ^ "Supports context extension " ^ htCode (g_math_script_cap_c ^ ", " ^ g_math_bold_small_alpha) ^ ", context weakening (Entry ") ^ ref_entry "rul_soundness_of_full_theory" ^ "), deduction theorem / implication introduction (Entry " ^ ref_entry "rul_soundness_of_full_theory" ^ "), and modus ponens (Entry " ^ ref_entry "stm_base_subtheory_of_full" ^ ")." ^ htLiClose ^ (htLiOpen ^ "Reflected at the class level via " ^ htCode (g_math_left_white_square_bracket ^ g_math_script_cap_c ^ g_math_right_white_square_bracket) ^ " in metalogical laws (Entries ") ^ ref_entry "axm_meta_instantiation" ^ "&ndash;" ^ ref_entry "axm_meta_generalisation" ^ ")." ^ htLiClose),
   ("(" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " ((" ^ g_math_script_cap_c ^ ", " ^ g_math_bold_small_alpha ^ ") " ^ g_assertion ^ " " ^ g_math_bold_small_beta ^ ")) " ^ g_left_right_double_arrow ^ " (" ^ g_math_script_cap_t ^ " " ^ g_right_tack ^ " (" ^ g_math_script_cap_c ^ " " ^ g_assertion ^ " (" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_double_arrow ^ " " ^ g_math_bold_small_beta ^ ")))"),
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 theory variants"),
    rel_entry "rul_soundness_of_full_theory"]),

  ("theory-sort.html",
   "Theory",
   "\\mathsf{Theory}",
   "The sort of theories (T, F, E and the variable W)",
   "Metatheoretic AST Sorts",
   "Syntactic sort (Theory.Expression)",
   ("The sort of the theory component of a statement " ^ htCode ("(" ^ g_math_sans_serif_italic_cap_w ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")") ^ " and of " ^ htCode "Holds" ^ ". Its constants are " ^ htCode g_math_sans_serif_italic_cap_t ^ ", " ^ htCode g_math_sans_serif_italic_cap_f ^ ", " ^ htCode g_math_sans_serif_italic_cap_e ^ " and the theory variable " ^ htCode g_math_sans_serif_italic_cap_w ^ " (FACTBOOK section 2)."),
   htUl ((htLi (htCode g_math_sans_serif_italic_cap_t ^ " (" ^ htCode "IpTau" ^ "): the base theory, consistent and recursively axiomatizable.")) ^ (htLi (htCode g_math_sans_serif_italic_cap_f ^ " (" ^ htCode "IpFau" ^ "): the theory of the intended model; a complete extension of " ^ htCode g_math_sans_serif_italic_cap_t ^ ", not recursively axiomatizable.")) ^ (htLi (htCode g_math_sans_serif_italic_cap_e ^ " (" ^ htCode "IpEau" ^ "): an unspecified elementary metatheory, strong enough for the Hilbert&ndash;Bernays&ndash;L&ouml;b conditions.")) ^ (htLi (htCode g_math_sans_serif_italic_cap_w ^ " (" ^ htCode "IpWau" ^ ("): an arbitrary " ^ nameMKTD1 ^ " theory (a parameter).")))) ^ htP ("The names " ^ htCode "NBG1" ^ ", " ^ htCode nameMKTD3 ^ ", &hellip; in the headers of " ^ htCode ".nbg" ^ " files name the target system and theory of a file. They are not values of this sort."),
   ("(" ^ g_math_sans_serif_italic_cap_w ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")"),
   [("theory-tau.html", ("Base Theory " ^ g_math_sans_serif_italic_cap_t)),
    ("theory-fau.html", ("Theory of the Intended Model " ^ g_math_sans_serif_italic_cap_f)),
    ("theory-eau.html", ("Elementary Metatheory " ^ g_math_sans_serif_italic_cap_e)),
    ("theory-wau.html", ("Theory Variable " ^ g_math_sans_serif_italic_cap_w))]),
  ("prf-sort.html",
   "Prf",
   "\\mathsf{Prf}",
   "The sort of proofs (derivation trees)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort of Proof Certificates",
   ("Represents a formal derivation tree / proof certificate " ^ htCode ("p : Prf") ^ " witnessing that a theory " ^ htCode g_math_script_cap_t ^ " derives a statement " ^ htCode ("S : Stmt") ^ "."),
   htPOpen ^ "In " ^ htStrong (nameMKTD1 ^ "-system") ^ " (" ^ htCode "newchecker.ML" ^ "), every theorem entry is accompanied by an explicit derivation tree checked by the kernel. In metatheoretic reflection (Entries " ^ ref_entry "rul_soundness_of_full_theory" ^ "&ndash;" ^ ref_entry "thm_dunaev_second_projection" ^ ("), " ^ htCode "Prf" ^ " is the sort of proof objects whose existence witnesses " ^ htCode (g_math_script_cap_t ^ " " ^ g_right_tack ^ " S") ^ "." ^ htPClose),
   (g_there_exists ^ "(p:Prf). Proofs(p, Enc(" ^ g_math_bold_small_alpha ^ "))"),
   [("theory-sort.html", "Theory Sort &amp; 12+6 theory variants"),
    ("stmt-sort.html", "Sequent Statement Sort Stmt"),
    rel_entry "stm_semantic_completeness_of_full_theory"]),

  ("implicit-substitution.html",
   (g_math_bold_small_alpha ^ "[t/x]"),
   "\\alpha[t/x]",
   ("Implicit Substitution " ^ g_math_bold_small_alpha ^ "[t/x]"),
   "Syntactic Hygiene &amp; Substitution",
   (g_math_bold_small_alpha ^ " : A.Expression, t : Class.Expression, x : Variable  " ^ g_rightwards_arrow ^ "  A.Expression"),
   (htCode (g_math_bold_small_alpha ^ "[t/x]") ^ " is the result of putting " ^ htCode "t" ^ " for the free occurrences of " ^ htCode "x" ^ " in " ^ htCode g_math_bold_small_alpha ^ ", renaming bound variables to avoid capture. It is carried out at once when a term is built (" ^ htCode "simSubst" ^ ", " ^ htCode "04_subst.ML" ^ "; " ^ htCode "LetSubst.subst_fm" ^ ") and leaves no node in the syntax. It is refused when " ^ htCode "x" ^ " occurs inside a quotation."),
   (htP ("One of four constructs (FACTBOOK section 4): the explicit substitution " ^ htCode (g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket) ^ " (" ^ htAA [htAttr "href" "explicit-substitution.html"] "explicit-substitution.html" ^ ") is a node whose meaning is this operation (rule SigmaAx); the explicit let-binder is " ^ htAA [htAttr "href" "let-binder.html"] "let-binder.html" ^ " and the implicit let is " ^ htAA [htAttr "href" "where-let.html"] "where-let.html" ^ ". Whether " ^ htCode "t" ^ " may be substituted is the side condition " ^ htCode ("Fm.FFI(t, x, " ^ g_math_bold_small_alpha ^ ")") ^ ".")),
   ("(" ^ g_for_all ^ "x. " ^ g_math_bold_small_alpha ^ ") " ^ g_long_rightwards_double_arrow ^ " " ^ g_math_bold_small_alpha ^ "[t/x]"),
   [("explicit-substitution.html", ("Explicit Substitution " ^ g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket)),
    ("ffi-pred.html", "Free-For-Instantiation Fm.FFI"),
    rel_entry "rul_forall_instantiation"]),
  ("explicit-substitution.html",
   (g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket),
   "\\alpha\\llparenthesis t/x\\rrparenthesis",
   ("Explicit Substitution " ^ g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket ^ " (ESubst)"),
   "Syntactic Hygiene &amp; Substitution",
   (g_math_bold_small_alpha ^ " : A.Expression, t : Class.Expression, x : Variable  " ^ g_rightwards_arrow ^ "  A.Expression"),
   (htCode (g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket) ^ " is a node of the syntax (" ^ htCode "ESubst" ^ ", every sort) that stands for " ^ htCode g_math_bold_small_alpha ^ " with " ^ htCode "t" ^ " put for " ^ htCode "x" ^ "; " ^ htCode "x" ^ " is bound in " ^ htCode g_math_bold_small_alpha ^ ". The kernel rule " ^ htCode "SigmaAx" ^ " removes it: " ^ htCode (g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket ^ " " ^ g_left_right_arrow ^ " " ^ g_math_bold_small_alpha ^ "[t/x]") ^ " (class version " ^ htCode "SigmaClassAx" ^ "), for object-level arguments."),
   (htP ("The substitution is kept in the term until the rule is applied, which lets a statement such as 4.06 axm_meta_class_comprehension (class comprehension) speak about " ^ htCode (g_math_bold_small_phi ^ g_z_notation_left_image_bracket ^ "k/x" ^ g_z_notation_right_image_bracket) ^ " without computing it. Implicit substitution: " ^ htAA [htAttr "href" "implicit-substitution.html"] "implicit-substitution.html" ^ "; explicit let: " ^ htAA [htAttr "href" "let-binder.html"] "let-binder.html" ^ ".")),
   ("(x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ")" ^ g_z_notation_left_image_bracket ^ g_empty_set ^ "/x" ^ g_z_notation_right_image_bracket ^ " " ^ g_left_right_arrow ^ " (" ^ g_empty_set ^ " " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ")"),
   [("implicit-substitution.html", ("Implicit Substitution " ^ g_math_bold_small_alpha ^ "[t/x]")),
    ("let-binder.html", "Explicit Let-Binder"),
    rel_entry "axm_meta_class_comprehension"]),
  ("where-let.html",
   (g_math_bold_small_phi ^ " where x = t"),
   "\\varphi\\ \\mathsf{where}\\ x = t",
   ("Implicit Let " ^ g_math_bold_small_phi ^ " where x = t"),
   "Binder (Implicit Let)",
   (g_math_bold_small_phi ^ " : Fm, x : Variable, t : Class.Expression  " ^ g_rightwards_arrow ^ "  Fm"),
   (htCode (g_math_bold_small_phi ^ " where x = t") ^ " abbreviates " ^ htCode (g_there_exists ^ "(x:Class)((x = t) " ^ g_logical_and ^ " " ^ g_math_bold_small_phi ^ ")") ^ ", with " ^ htCode "x" ^ " not free in " ^ htCode "t" ^ ". It is built at once (" ^ htCode "LetSubst.where_fm" ^ ") and leaves no node; for a class body it is " ^ htCode ("{z | " ^ g_there_exists ^ "(x:Class)((x = t) " ^ g_logical_and ^ " (z " ^ g_element_of ^ " A))}") ^ " (" ^ htCode "LetSubst.where_class" ^ ")."),
   (htP ("It is the right-hand side of the rule ZetaAx for the explicit let-binder (" ^ htAA [htAttr "href" "let-binder.html"] "let-binder.html" ^ "). On object-level formulas it is equivalent to " ^ htCode (g_math_bold_small_phi ^ "[t/x]") ^ " (derived theorem " ^ htCode "LetSubst.where_iff_subst" ^ ").")),
   ("(x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ") where x = " ^ g_empty_set),
   [("let-binder.html", "Explicit Let-Binder"),
    ("implicit-substitution.html", ("Implicit Substitution " ^ g_math_bold_small_alpha ^ "[t/x]"))]),
  ("binders.html", "Binders", "Binders", "Binders", "Notation", "",
   "A binding occurrence determines the scope of a variable in a formula or expression.",
   htP (htCode (g_for_all ^ "(x : Class) " ^ g_greek_small_phi) ^ (" binds x in " ^ g_greek_small_phi ^ ". Existential quantification binds its variable in the same way. Class comprehension binds x in the defining formula of {x | " ^ g_greek_small_phi ^ "}.")), "", [("forall-binder.html", "Universal quantifier"), ("exists-binder.html", "Existential quantifier"), ("class-comprehension.html", "Class comprehension")]),

  ("conditionals-if-dep.html",
   s_if_dep,
   "\\mathsf{if}_{\\mathsf{dep}}",
   "Dependent Conditional (" ^ s_if_dep ^ ", thm_dependent_conditional_true and _false)",
   "Conditionals &amp; Dependent Elimination",
   (g_greek_cap_pi ^ "(") ^ s_te ^ (" : Bool " ^ g_rightwards_arrow ^ " Type), " ^ g_greek_cap_pi ^ "(b : Bool), ") ^ s_te ^ ("(true) " ^ g_rightwards_arrow ^ " ") ^ s_te ^ ("(false) " ^ g_rightwards_arrow ^ " ") ^ s_te ^ "(b)",
   ("Book notation for selection from a Boolean-indexed type family. " ^ nameMKTD1 ^ " entry ") ^
   ref_entry "thm_dependent_conditional_true" ^ " proves class membership for each of the two branches of the class conditional.",
   htP ("For the true condition the theorem places the selected element in the selected class when x belongs to X. For the false condition its premise is that y belongs to Y."),
   s_if_dep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ")",
   [("bool-sort.html", "Propositions Prop and Booleans Bool"),
    ("bool-true.html", "Boolean Value true : Bool"),
    ("bool-false.html", "Boolean Value false : Bool"),
    rel_entry "thm_simple_conditional_true", rel_entry "thm_simple_conditional_false",
    rel_entry "thm_dependent_conditional_true", rel_entry "thm_dependent_conditional_false"]),

  ("formula-metavariables.html",
   (g_math_bold_small_alpha ^ "  " ^ g_math_bold_small_beta ^ "  " ^ g_math_bold_small_gamma ^ "  " ^ g_math_bold_small_phi ^ "  " ^ g_math_bold_small_psi ^ "  " ^ g_math_bold_small_chi),
   "\\alpha, \\beta, \\gamma, \\varphi, \\psi, \\chi",
   "Greek Formula &amp; Schema Metavariables",
   "Variables &amp; Metavariables",
   "Fm",
   "Mathematical bold Greek metavariables ranging over arbitrary object formulas in logical axiom schemas and inference rules (Sections 1&ndash;5).",
   (htP ("In " ^ htStrong (nameMKTD1 ^ "-system") ^ ", bold mathematical Greek letters " ^ htCode (g_math_bold_small_alpha ^ ", " ^ g_math_bold_small_beta ^ ", " ^ g_math_bold_small_gamma ^ ", " ^ g_math_bold_small_phi ^ ", " ^ g_math_bold_small_psi ^ ", " ^ g_math_bold_small_chi) ^ " (FACTBOOK section 4) represent schematic formula variables of sort " ^ htCode "Fm" ^ ":")) ^ htUl (htLiOpen ^ "In propositional logic (Entries " ^ ref_entry "axm_prop_weakening" ^ "&ndash;" ^ ref_entry "axm_prop_verum" ^ "), they stand for any well-formed formula instantiated into an axiom schema (such as Frege's Axiom " ^ ref_entry "axm_prop_frege" ^ (" " ^ htCode ("(" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_double_arrow ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_rightwards_double_arrow ^ " " ^ g_math_bold_small_gamma ^ ")) " ^ g_rightwards_double_arrow ^ " ((" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_double_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_rightwards_double_arrow ^ " (" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_double_arrow ^ " " ^ g_math_bold_small_gamma ^ "))") ^ ")." ^ htLiClose)),
   ("(" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_double_arrow ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_rightwards_double_arrow ^ " " ^ g_math_bold_small_alpha ^ "))"),
   [("fm-sort.html", "Syntactic Formula Sort Fm"),
    rel_entry "axm_prop_weakening",
    rel_entry "axm_prop_frege"]),

  ("mktd3-application.html", "(f a)", "f\\,a", "Applying a term to an argument", "Application", "",
   ("The " ^ nameMKTD3 ^ " term (f a) applies f to a. The index also displays a named constant applied to an argument as f(a)."),
   htP ("If f has dependent function type " ^ htCode "Pi(x:A), B(x)" ^ " and a has type A, the result has type B(a).") ^
   htP ("Applying a lambda expression substitutes the argument for the bound variable in its body. For example, " ^
     htCode "((fun (x:A). x) a)" ^ " reduces to a."),
   "(f a)", [("lambda-binder.html","Lambda abstraction")]),

  ("stored-type-brackets.html",
   "[ ... @ ... ]",
   "[ \\dots @ \\dots ]",
   "Printer Annotation [x @ S] (Schemata of Types)",
   "Type Annotations &amp; Kernel AST Scopes",
   "written symbol x, its sort S as written",
   ("Not part of any formula. In the rows " ^ htEm ("Schema of Types") ^ ", the printer writes each variable and constant as " ^ htCode ("[x @ S]") ^ ", where " ^ htCode "S" ^ " is the sort of " ^ htCode "x" ^ " " ^ htEm ("as written inside the formula") ^ ": " ^ htCode ("[z @ Class.Expression]") ^ ", " ^ htCode ("[" ^ g_math_bold_small_alpha ^ " @ Fm.Expression]") ^ ", " ^ htCode ("[Class @ Type]") ^ "."),
   (htP ("The annotation answers the question " ^ g_left_double_quotation_mark ^ "what kind of piece of syntax is written here?" ^ g_right_double_quotation_mark ^ ". The typing colon answers a different question, " ^ g_left_double_quotation_mark ^ "what does this letter stand for?" ^ g_right_double_quotation_mark ^ ", one metalevel lower:") ^ htUl (htLi (htCode ("(X : Class)") ^ " in the " ^ htEm "Judgements" ^ " row: X stands for a class. " ^ htCode ("[X @ Class.Expression]") ^ " in the schema: the written X is a class expression.") ^ htLi (htCode ("(" ^ g_math_bold_small_alpha ^ " : Fm)") ^ ": " ^ g_math_bold_small_alpha ^ " stands for a formula. " ^ htCode ("[" ^ g_math_bold_small_alpha ^ " @ Fm.Expression]") ^ ": the written " ^ g_math_bold_small_alpha ^ " is an expression whose value is a formula, and " ^ htCode (g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket) ^ " turns it into that formula (antiquotation lowers the metalevel by one).")) ^ htP ("The square brackets here are not the substitution brackets " ^ htCode (g_math_bold_small_phi ^ "[t/x]") ^ " (" ^ htAA [htAttr "href" "implicit-substitution.html"] ("substitution") ^ ") and not the image " ^ htCode "f[A]" ^ " (" ^ htAA [htAttr "href" "image-op.html"] "image" ^ "). The annotation is produced by the printer of " ^ htCode "program/newchecker/03_printers.ML" ^ " when it shows types; the kernel stores the same information in the type of each expression.")),
   ("[z @ Class.Expression] " ^ g_element_of ^ " [X @ Class.Expression]"),
   [("typing-colon.html", "Typing Colon (x : A)"),
    ("image-op.html", "Relational Image Brackets f[A]"),
    ("fm-sort.html", "Formula Sort Fm"),
    ("antiquotation.html", "Antiquotation")]),

  ("variables.html", "x", "x", "Variables", "Notation", "",
   "In x : Class the variable x ranges over classes.",
   htP (("In a formation rule, " ^ g_greek_small_phi ^ " : Fm declares a metavariable ranging over formulas. In a quantifier the variable named by the binder is bound in its body.")), "", [("typing-colon.html", "Typing colon"), ("formula-metavariables.html", "Formula metavariables")]),

  ("class-comprehension.html",
   ("{ x | " ^ g_math_bold_small_phi ^ " }  /  " ^ g_greek_small_kappa),
   "\\{ x \\mid \\varphi \\} \\;/\\; \\kappa",
   ("Class Comprehension Binder ({ x | " ^ g_math_bold_small_phi ^ " }, AST Constructor: CpKappa)"),
   "Binder (Class-Forming Variable-Binding Functional Symbol)",
   ("(Variable " ^ g_multiplication_sign ^ " Fm) " ^ g_rightwards_arrow ^ " Class.Expression   |   Semantically: (Class " ^ g_rightwards_arrow ^ " Bool) " ^ g_rightwards_arrow ^ " Class"),
   ("The primitive class comprehension binder " ^ htCode ("{ x | " ^ g_math_bold_small_phi ^ " }") ^ " (also denoted " ^ htCode g_greek_small_kappa ^ ") forms the class of all sets " ^ htCode ("x : Class") ^ " satisfying syntactic formula " ^ htCode (g_math_bold_small_phi ^ " : Fm") ^ ". All three tokens " ^ htCode "{" ^ ", " ^ htCode "|" ^ ", and " ^ htCode "}" ^ " in a comprehension expression resolve to this single binder symbol."),
   htP (htStrong ("Kernel AST &amp; Logical Specification of Class Comprehension:")) ^ htUl (htLi (htStrong ("SML AST Constructor (in " ^ htCode "ClassTerm" ^ " / " ^ htCode "Class_p" ^ ", " ^ htCode "typetheory.ML:554" ^ ")") ^ ": " ^ htCode ("HC (CpKappa of 'Class_Truth_FUNEX)") ^ " where " ^ htCode ("'Class_Truth_FUNEX = Fm_LBound_id (LBound_id (LVariable_id vx, phi))") ^ ".") ^ (htLi (htStrong ("Constructor Arguments (Arity 1 variable-binding operator / 2 syntactic components)") ^ ": " ^ htOl (htLi ("Bound variable " ^ htCode ("x : Variable") ^ " (ranging over default object type " ^ htCode "Class" ^ "; never " ^ htCode "Set" ^ "),") ^ htLi ("Comprehension matrix / formula body " ^ htCode (g_math_bold_small_phi ^ " : Fm") ^ " (" ^ htCode ("= Bool.Expression") ^ ").")))) ^ (htLi (htStrong ("Metatype / Signature") ^ ": " ^ htCode ("(Variable " ^ g_multiplication_sign ^ " Fm) " ^ g_rightwards_arrow ^ " Class.Expression") ^ " (or semantic binder signature " ^ htCode ("(Class " ^ g_rightwards_arrow ^ " Bool) " ^ g_rightwards_arrow ^ " Class") ^ ").")) ^ (htLi (htStrong ("Symbol Classification") ^ ": " ^ htStrong "Binder" ^ " (variable-binding class-forming functional symbol). Clicking " ^ htCode "{" ^ ", " ^ htCode "|" ^ ", or " ^ htCode "}" ^ " in " ^ htCode ("{x | " ^ g_math_bold_small_phi ^ "}") ^ " always navigates to this single symbol page.")) ^ htLi (htStrong ("Defining Axiom &amp; Rule") ^ ": Governed by " ^ htAA [htAttr "href" ("../" ^ entries_page ^ "#axm_class_comprehension"), htAttr "class" "sym-link"] (htCode "axm_class_comprehension" ^ " (" ^ entry_num "axm_class_comprehension" ^ ")") ^ " and " ^ htAA [htAttr "href" ("../" ^ entries_page ^ "#axm_meta_class_comprehension"), htAttr "class" "sym-link"] (htCode "axm_meta_class_comprehension" ^ " (" ^ entry_num "axm_meta_class_comprehension" ^ ")") ^ ", printed in full below.")),
   (g_for_all ^ "(k:Class.Expression)" ^ g_for_all ^ "(x:Name)" ^ g_for_all ^ "(" ^ g_math_bold_small_phi ^ ":Fm)(FFI(k," ^ g_single_left_pointing_angle_quotation_mark ^ "x" ^ g_single_right_pointing_angle_quotation_mark ^ "," ^ g_math_bold_small_phi ^ ") " ^ g_rightwards_arrow ^ " ((" ^ g_math_left_white_square_bracket ^ "k" ^ g_math_right_white_square_bracket ^ " " ^ g_element_of ^ " {" ^ g_left_white_curly_bracket ^ "x" ^ g_right_white_curly_bracket ^ "|" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ "}) " ^ g_long_left_right_arrow ^ " ((" ^ g_math_left_white_square_bracket ^ "k" ^ g_math_right_white_square_bracket ^ " set) " ^ g_logical_and ^ " (let " ^ g_single_left_pointing_angle_quotation_mark ^ "x" ^ g_single_right_pointing_angle_quotation_mark ^ " = " ^ g_math_left_white_square_bracket ^ "k" ^ g_math_right_white_square_bracket ^ " in " ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ "))))"),
   [rel_entry "axm_class_comprehension",
    rel_entry "axm_meta_class_comprehension",
    ("in-pred.html", ("Membership Predicate " ^ g_element_of ^ " (TpIn)")),
    ("set-pred.html", "Sethood Predicate set")]),

  ("impl-conn.html", (g_long_rightwards_arrow), "\\longrightarrow", "Material Implication Connective", ("Logical Connective (" ^ nameMKTD1 ^ "-system Formula Implication)"), ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   (("Primitive binary logical connective of material implication on formulas in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode (g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta) ^ ", LaTeX: " ^ htCode "\\longrightarrow" ^ ", Plain-text ASCII: " ^ htCode "--&gt;" ^ "), governed by Hilbert axioms A01, A02 and Modus Ponens (Rule ") ^ ref_entry "rul_modus_ponens" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpImpl of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:651" ^ "). Takes two formula arguments " ^ htCode ("(" ^ g_math_bold_small_alpha ^ " : Fm, " ^ g_math_bold_small_beta ^ " : Fm)") ^ ". Distinguished across all three printing strategies (using a horizontal dash in front of the arrow in Unicode " ^ htCode (g_long_rightwards_arrow) ^ (" so it is twice as long in monospace fonts) from " ^ nameMKTD3 ^ "-system's function space / type arrow ") ^ htCode g_rightwards_arrow ^ " (LaTeX " ^ htCode "\\rightarrow" ^ ", ASCII " ^ htCode "-&gt;" ^ ").")),
   (g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ ")"),
   [rel_entry "axm_prop_weakening", rel_entry "axm_prop_frege", rel_entry "rul_modus_ponens", ("func-arrow.html", ("Function Space Type (" ^ nameMKTD3 ^ "-system)"))]),

  ("func-arrow.html", g_rightwards_arrow, "\\rightarrow", "Function Space Arrow", (("Type Constructor (" ^ nameMKTD3 ^ " kernel notation for ") ^ g_greek_cap_pi ^ " _ : A. B; .nbg constructor TArrow)"), ("Type " ^ g_multiplication_sign ^ " Type " ^ g_rightwards_arrow ^ " Type"),
   (("Function space / non-dependent arrow type constructor in " ^ nameMKTD3 ^ "-system and type signatures (Unicode: ") ^ htCode ("A " ^ g_rightwards_arrow ^ " B") ^ ", LaTeX: " ^ htCode "\\rightarrow" ^ ", Plain-text ASCII: " ^ htCode "-&gt;" ^ ("), distinct from " ^ nameMKTD1 ^ "-system's formula implication ") ^ htCode (g_long_rightwards_arrow) ^ " (" ^ htCode "\\longrightarrow" ^ " / " ^ htCode "--&gt;" ^ ")."),
   (htPOpen ^ htStrong ("SML AST Constructor:") ^ " " ^ htCode ("TArrow (A, B)") ^ " in " ^ htCode "nbg_compiler.ML" ^ " and non-dependent " ^ htCode ("Pi (\"_\", A, B)") ^ " in " ^ htCode "dependent_syntax.ML" ^ ", as well as type family signatures such as " ^ htCode ("Bool " ^ g_rightwards_arrow ^ " Type") ^ " in " ^ htCodeOpen) ^ s_if_dep ^ htCodeClose ^ "." ^ htPClose,
   ("A " ^ g_rightwards_arrow ^ " (B " ^ g_rightwards_arrow ^ " A)"),
   [("impl-conn.html", ("Material Implication (" ^ nameMKTD1 ^ "-system)")), ("pi-binder.html", ("Dependent Product " ^ g_greek_cap_pi ^ " (Pi)")), rel_entry "thm_dependent_conditional_true"]),

  ("iff-conn.html", g_long_left_right_arrow, "\\longleftrightarrow", "Logical Bi-Implication Connective", ("Logical Connective (" ^ nameMKTD1 ^ "-system Formula Equivalence)"), ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   (("Binary bi-implication connective on formulas in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode (g_math_bold_small_alpha ^ " " ^ g_long_left_right_arrow ^ " " ^ g_math_bold_small_beta) ^ ", LaTeX: " ^ htCode "\\longleftrightarrow" ^ ", Plain-text ASCII: " ^ htCode "&lt;--&gt;" ^ "), asserting logical equivalence of two formulas."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpIff of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:652" ^ "). Semantically equivalent to " ^ htCode ("(" ^ g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_logical_and ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ ")") ^ (". Distinguished from " ^ nameMKTD3 ^ "-system's type equivalence ") ^ htCode g_left_right_arrow ^ " (" ^ htCode "\\leftrightarrow" ^ " / " ^ htCode "&lt;-&gt;" ^ ").")),
   ("(" ^ g_math_bold_small_alpha ^ " " ^ g_long_left_right_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_long_left_right_arrow ^ " ((" ^ g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_logical_and ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ "))"),
   [rel_entry "thm_extensionality", ("impl-conn.html", "Implication (TpImpl)"), ("type-iff.html", ("Type Equivalence (" ^ nameMKTD3 ^ "-system)"))]),

  ("type-iff.html", g_left_right_arrow, "\\leftrightarrow", "Type Equivalence Bi-Arrow", ("Defined type constructor (" ^ nameMKTD3 ^ " kernel: constant Iff : Prop ") ^ g_rightwards_arrow ^ " Prop " ^ g_rightwards_arrow ^ " Prop, unfolded by DependentEval.definitionTable; .nbg: TIff)", ("Type " ^ g_multiplication_sign ^ " Type " ^ g_rightwards_arrow ^ " Type"),
   (("Type-level equivalence / logical isomorphism in " ^ nameMKTD3 ^ "-system (Unicode: ") ^ htCode ("A " ^ g_left_right_arrow ^ " B") ^ ", LaTeX: " ^ htCode "\\leftrightarrow" ^ ", Plain-text ASCII: " ^ htCode "&lt;-&gt;" ^ "), defined as the product of function spaces " ^ htCode ("(A " ^ g_rightwards_arrow ^ " B) " ^ g_multiplication_sign ^ " (B " ^ g_rightwards_arrow ^ " A)") ^ "."),
   (htP (htStrong ("Kernel term:") ^ " " ^ htCode ("App (App (Const \"Iff\", A), B)") ^ ", definition " ^ htCode ("DefType (\"Iff\", [Prop, Prop], ...)") ^ " in " ^ htCode "dependent_eval.ML" ^ "; .nbg constructor " ^ htCode ("TIff (A, B)") ^ " in " ^ htCode "nbg_compiler.ML" ^ (". Distinguished from " ^ nameMKTD1 ^ "-system's formula bi-implication ") ^ htCode g_long_left_right_arrow ^ " (" ^ htCode "\\longleftrightarrow" ^ " / " ^ htCode "&lt;--&gt;" ^ ").")),
   ("(A " ^ g_left_right_arrow ^ " B) " ^ g_identical_to ^ " ((A " ^ g_rightwards_arrow ^ " B) " ^ g_multiplication_sign ^ " (B " ^ g_rightwards_arrow ^ " A))"),
   [("iff-conn.html", ("Formula Bi-Implication (" ^ nameMKTD1 ^ "-system)")), ("func-arrow.html", "Function Space Type"), ("prod-type.html", ("Product Type " ^ g_multiplication_sign))]),

  ("prod-type.html", g_multiplication_sign, "\\times", "Binary Cartesian Product Type", ("Type Constructor (.nbg surface language only (second checker NBGCompiler; not in the " ^ nameMKTD3 ^ " kernel))"), ("Type " ^ g_multiplication_sign ^ " Type " ^ g_rightwards_arrow ^ " Type"),
   (("Binary Cartesian product type in " ^ nameMKTD3 ^ "-system (Unicode: ") ^ htCode ("A " ^ g_multiplication_sign ^ " B") ^ ", LaTeX: " ^ htCode "\\times" ^ ", Plain-text ASCII: " ^ htCode ("A * B") ^ "), inhabited by pairs " ^ htCode (g_math_left_angle_bracket ^ "a, b" ^ g_math_right_angle_bracket) ^ " with projections " ^ htCode "fst" ^ " and " ^ htCode "snd" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("UBinaryProduct (A, B)") ^ " in " ^ htCode "typetheory.ML" ^ ", " ^ htCode ("TProd (A, B)") ^ " in " ^ htCode "nbg_compiler.ML" ^ ", and non-dependent " ^ htCode ("Sigma (\"_\", A, B)") ^ " in " ^ htCode "dependent_syntax.ML" ^ (". Distinguished from " ^ nameMKTD1 ^ "-system's formula conjunction ") ^ htCode g_logical_and ^ " (" ^ htCode "\\land" ^ " / " ^ htCode "/\\" ^ ").")),
   ("(A " ^ g_multiplication_sign ^ " B) " ^ g_rightwards_arrow ^ " A"),
   [("and-conn.html", ("Formula Conjunction " ^ g_logical_and ^ (" (" ^ nameMKTD1 ^ "-system)"))), ("sigma-binder.html", ("Dependent Sum " ^ g_greek_cap_sigma ^ " (Sigma)"))]),

  ("and-conn.html", g_logical_and, "\\land", "Logical Conjunction Connective", ("Logical Connective (" ^ nameMKTD1 ^ "-system Formula Conjunction)"), ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   (("Binary logical conjunction connective on formulas in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode (g_math_bold_small_alpha ^ " " ^ g_logical_and ^ " " ^ g_math_bold_small_beta) ^ ", LaTeX: " ^ htCode "\\land" ^ ", Plain-text ASCII: " ^ htCode "/\\" ^ "), governed by axioms A03, A04, and A05."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpAnd of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:653" ^ "). Takes left conjunct " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ " and right conjunct " ^ htCode (g_math_bold_small_beta ^ " : Fm") ^ ".")),
   ("(" ^ g_math_bold_small_alpha ^ " " ^ g_logical_and ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_alpha),
   [rel_entry "axm_prop_conj_left", rel_entry "axm_prop_conj_right", rel_entry "axm_prop_conj_intro", ("prod-type.html", ("Product Type " ^ g_multiplication_sign ^ (" (" ^ nameMKTD3 ^ "-system)")))]),

  ("or-conn.html", g_logical_or, "\\lor", "Logical Disjunction Connective", ("Logical Connective (" ^ nameMKTD1 ^ "-system Formula Disjunction)"), ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   (("Binary inclusive logical disjunction connective on formulas in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode (g_math_bold_small_alpha ^ " " ^ g_logical_or ^ " " ^ g_math_bold_small_beta) ^ ", LaTeX: " ^ htCode "\\lor" ^ ", Plain-text ASCII: " ^ htCode "\\/" ^ "), governed by axioms A06, A07, and A08."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpOr of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:654" ^ "). Takes left disjunct " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ " and right disjunct " ^ htCode (g_math_bold_small_beta ^ " : Fm") ^ ".")),
   (g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " (" ^ g_math_bold_small_alpha ^ " " ^ g_logical_or ^ " " ^ g_math_bold_small_beta ^ ")"),
   [rel_entry "axm_prop_disj_left", rel_entry "axm_prop_disj_right", rel_entry "axm_prop_disj_elim"]),

  ("neg-conn.html", g_not_sign, "\\neg", "Logical Negation Connective", ("Logical Connective (" ^ nameMKTD1 ^ "-system Formula Negation)"), ("Fm " ^ g_rightwards_arrow ^ " Fm"),
   (("Unary logical negation connective on formulas in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode (g_not_sign ^ g_math_bold_small_alpha) ^ ", LaTeX: " ^ htCode "\\neg" ^ ", Plain-text ASCII: " ^ htCode "~" ^ "), governed by axioms A09, A10, and Law of Excluded Middle A12."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpNeg of 'Truth_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:650" ^ "). Takes one formula argument " ^ htCode (g_math_bold_small_alpha ^ " : Fm") ^ ".")),
   (g_math_bold_small_alpha ^ " " ^ g_logical_or ^ " (" ^ g_not_sign ^ g_math_bold_small_alpha ^ ")"),
   [rel_entry "axm_prop_neg_elim", rel_entry "axm_prop_neg_intro", rel_entry "axm_prop_excluded_middle"]),

  ("top-const.html", g_down_tack, "\\top", "Verum (Logical Truth Formula)", ("Logical Formula Constant (" ^ nameMKTD1 ^ "-system Sort Fm)"), "Fm",
   (("0-ary logical truth formula constant in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode g_down_tack ^ ", LaTeX: " ^ htCode "\\top" ^ ", Plain-text ASCII: " ^ htCode "T" ^ "), postulated directly by Axiom A13 (" ^ htCodeOpen) ^ ref_entry "axm_prop_verum" ^ (": " ^ g_down_tack ^ htCodeClose ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP TpTop") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:649" ^ "). 0-ary formula constructor of sort " ^ htCode "Fm" ^ (". Strictly distinguished from " ^ nameMKTD3 ^ "-system's Unit type ") ^ htCode g_math_double_struck_digit_one ^ " (" ^ htCode "Unit" ^ " / " ^ htCode "\\mathbf{1}" ^ ") and from the Boolean value " ^ htCode ("true : Bool") ^ " (" ^ htCode "\\mathsf{true}" ^ ").")),
   g_down_tack,
   [rel_entry "axm_prop_verum", ("bot-const.html", ("Falsum Formula " ^ g_up_tack)), ("unit-type.html", ("Unit Type " ^ g_math_double_struck_digit_one ^ (" (" ^ nameMKTD3 ^ "-system)"))), ("bool-true.html", "Boolean Value true : Bool")]),

  ("bot-const.html", g_up_tack, "\\bot", "Falsum (Logical Absurdity Formula)", ("Logical Formula Constant (" ^ nameMKTD1 ^ "-system Sort Fm)"), "Fm",
   (("0-ary logical absurdity formula constant in " ^ nameMKTD1 ^ "-system (Unicode: ") ^ htCode g_up_tack ^ ", LaTeX: " ^ htCode "\\bot" ^ ", Plain-text ASCII: " ^ htCode "F" ^ "), governed by Ex Falso Quodlibet A11 (" ^ htCode (g_up_tack ^ " -" ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_alpha) ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP TpBot") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:648" ^ "). 0-ary formula constructor of sort " ^ htCode "Fm" ^ (". Strictly distinguished from " ^ nameMKTD3 ^ "-system's Void/Empty type ") ^ htCode g_math_double_struck_digit_zero ^ " (" ^ htCode "Void" ^ " / " ^ htCode "\\mathbf{0}" ^ ") and from the Boolean value " ^ htCode ("false : Bool") ^ " (" ^ htCode "\\mathsf{false}" ^ ").")),
   (g_up_tack ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_alpha),
   [rel_entry "axm_prop_ex_falso", ("top-const.html", ("Verum Formula " ^ g_down_tack)), ("void-type.html", ("Void Type " ^ g_math_double_struck_digit_zero ^ (" (" ^ nameMKTD3 ^ "-system)"))), ("bool-false.html", "Boolean Value false : Bool")]),

  ("unit-type.html", g_math_double_struck_digit_one, "\\mathbf{1} \\; (\\mathsf{Unit} \\;/\\; \\top)", "Unit Type (Singleton Top Type)", ("Defined type (" ^ nameMKTD3 ^ " library: Unit := Sum True False)"), "Type",
   (("Singleton / top type in " ^ nameMKTD3 ^ "-system (Unicode: ") ^ htCode g_math_double_struck_digit_one ^ ", LaTeX: " ^ htCode "\\mathbf{1}" ^ " or " ^ htCode "\\mathsf{Unit}" ^ " / " ^ htCode "\\top" ^ ", Plain-text ASCII: " ^ htCode "Unit" ^ ") with canonical inhabitant " ^ htCode "()" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "UUnit" ^ " in " ^ htCode "typetheory.ML" ^ ", " ^ htCode "TTop" ^ " in the .nbg surface language, and the defined type " ^ htCode "Unit" ^ (" in " ^ nameMKTD3 ^ "-system (not the proposition ") ^ htCode "True" ^ ("). Distinguished from " ^ nameMKTD1 ^ "-system's formula Verum ") ^ htCode (g_down_tack ^ " : Fm") ^ " (ASCII " ^ htCode "T" ^ ") and from the Boolean value " ^ htCode ("true : Bool") ^ ".")),
   ("() : " ^ g_math_double_struck_digit_one),
   [("void-type.html", ("Void Type " ^ g_math_double_struck_digit_zero ^ (" (" ^ nameMKTD3 ^ "-system)"))), ("top-const.html", ("Formula Verum " ^ g_down_tack ^ (" (" ^ nameMKTD1 ^ "-system)"))), ("bool-true.html", "Boolean Value true : Bool")]),

  ("void-type.html", g_math_double_struck_digit_zero, "\\mathbf{0} \\; (\\mathsf{Void} \\;/\\; \\bot)", "Void Type (Empty Bottom Type)", ("Defined type (" ^ nameMKTD3 ^ " library: Empty := W Unit (fn _ => Unit))"), "Type",
   (("Uninhabited empty / bottom type in " ^ nameMKTD3 ^ "-system (Unicode: ") ^ htCode g_math_double_struck_digit_zero ^ ", LaTeX: " ^ htCode "\\mathbf{0}" ^ " or " ^ htCode "\\mathsf{Void}" ^ " / " ^ htCode "\\bot" ^ ", Plain-text ASCII: " ^ htCode "Void" ^ ") with empty eliminator " ^ htCode "abort" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "UVoid" ^ " in " ^ htCode "typetheory.ML" ^ ", " ^ htCode "TBottom" ^ " in the .nbg surface language, and the defined type " ^ htCode "Empty" ^ (" in " ^ nameMKTD3 ^ "-system (not the proposition ") ^ htCode "False" ^ ("). Distinguished from " ^ nameMKTD1 ^ "-system's formula Falsum ") ^ htCode (g_up_tack ^ " : Fm") ^ " (ASCII " ^ htCode "F" ^ ") and from the Boolean value " ^ htCode ("false : Bool") ^ ".")),
   ("EmptyElim A : " ^ g_math_double_struck_digit_zero ^ " " ^ g_rightwards_arrow ^ " A for every large type A of level 0"),
   [("unit-type.html", ("Unit Type " ^ g_math_double_struck_digit_one ^ (" (" ^ nameMKTD3 ^ "-system)"))), ("bot-const.html", ("Formula Falsum " ^ g_up_tack ^ (" (" ^ nameMKTD1 ^ "-system)"))), ("bool-false.html", "Boolean Value false : Bool")]),

  ("bool-true.html", "true", "\\mathsf{true}", "Boolean Truth Value (true : Bool)", ("Semantic Truth Value (metatheory; not a symbol of the " ^ nameMKTD1 ^ " or " ^ nameMKTD3 ^ " language)"), "Bool",
   ("Canonical truth value " ^ htCode ("true : Bool") ^ " (LaTeX: " ^ htCode "\\mathsf{true}" ^ ", Unicode/ASCII: " ^ htCode "true" ^ ") inhabiting the two-element Boolean type " ^ htCode "Bool" ^ "."),
   htPOpen ^ "Used as the first branch selector in polymorphic conditional " ^ htCode ("simple_if(T_e, true, t_1, t_2) = t_1") ^ " (Entry " ^ ref_entry "thm_simple_conditional_true" ^ ") and dependent conditional " ^ htCodeOpen ^ s_if_dep ^ ("(true, t_1, t_2) = t_1" ^ htCodeClose ^ " over " ^ htCode ("T_e : Bool " ^ g_rightwards_arrow ^ " Type") ^ " (Entry ") ^ ref_entry "thm_dependent_conditional_true" ^ (("). Strictly distinct from " ^ nameMKTD1 ^ "-system's formula Verum ") ^ htCode (g_down_tack ^ " : Fm") ^ " (ASCII " ^ htCode "T" ^ (") and " ^ nameMKTD3 ^ "-system's type ") ^ htCode "Unit" ^ " (" ^ htCode g_math_double_struck_digit_one ^ ")." ^ htPClose),
   "simple_if(" ^ s_te ^ ", true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1,
   [("bool-false.html", "Boolean Value false : Bool"), ("bool-sort.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ s_if_dep), rel_entry "thm_simple_conditional_true", rel_entry "thm_dependent_conditional_true"]),

  ("bool-false.html", "false", "\\mathsf{false}", "Boolean Falsity Value (false : Bool)", ("Semantic Truth Value (metatheory; not a symbol of the " ^ nameMKTD1 ^ " or " ^ nameMKTD3 ^ " language)"), "Bool",
   ("Canonical falsity value " ^ htCode ("false : Bool") ^ " (LaTeX: " ^ htCode "\\mathsf{false}" ^ ", Unicode/ASCII: " ^ htCode "false" ^ ") inhabiting the two-element Boolean type " ^ htCode "Bool" ^ "."),
   htPOpen ^ "Used as the second branch selector in polymorphic conditional " ^ htCode ("simple_if(T_e, false, t_1, t_2) = t_2") ^ " (Entry " ^ ref_entry "thm_simple_conditional_true" ^ ") and dependent conditional " ^ htCodeOpen ^ s_if_dep ^ ("(false, t_1, t_2) = t_2" ^ htCodeClose ^ " over " ^ htCode ("T_e : Bool " ^ g_rightwards_arrow ^ " Type") ^ " (Entry ") ^ ref_entry "thm_dependent_conditional_true" ^ (("). Strictly distinct from " ^ nameMKTD1 ^ "-system's formula Falsum ") ^ htCode (g_up_tack ^ " : Fm") ^ " (ASCII " ^ htCode "F" ^ (") and " ^ nameMKTD3 ^ "-system's type ") ^ htCode "Void" ^ " (" ^ htCode g_math_double_struck_digit_zero ^ ")." ^ htPClose),
   "simple_if(" ^ s_te ^ ", false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2,
   [("bool-true.html", "Boolean Value true : Bool"), ("bool-sort.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ s_if_dep), rel_entry "thm_simple_conditional_true", rel_entry "thm_dependent_conditional_true"]),

  ("forall-binder.html", g_for_all, "\\forall", ("Universal Quantifier Binder (" ^ g_for_all ^ ", AST Constructor: TpFora)"), "Binder (Universal Quantifier)", ("(Variable : Type) " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   ("Primitive universal quantifier binder " ^ htCode (g_for_all ^ "(x:A), " ^ g_math_bold_small_phi) ^ " (and bounded macro " ^ htCode (g_for_all ^ "(x" ^ g_element_of ^ "Y), " ^ g_math_bold_small_phi ^ " " ^ g_identical_to ^ " " ^ g_for_all ^ "(x:Class), ((x" ^ g_element_of ^ "Y)" ^ g_rightwards_arrow ^ g_math_bold_small_phi ^ ")") ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpFora of (UCol * 'Truth_AFUNEX))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:655" ^ "). " ^ htStrong "Classification:" ^ " Binder. Takes domain conglomerate type " ^ htCode ("A : UCol") ^ " (default " ^ htCode "Class" ^ ") and bound formula abstraction " ^ htCode ("(x, " ^ g_math_bold_small_phi ^ ")") ^ ".")),
   ("(" ^ g_for_all ^ "(x:X)" ^ g_math_bold_small_phi ^ ") " ^ g_rightwards_arrow ^ " (let x = t in " ^ g_math_bold_small_phi ^ ")"),
   [rel_entry "rul_forall_instantiation", rel_entry "rul_forall_abstraction"]),

  ("exists-binder.html", g_there_exists, "\\exists", ("Existential Quantifier Binder (" ^ g_there_exists ^ ", AST Constructor: TpExis)"), "Binder (Existential Quantifier)", ("(Variable : Type) " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   ("Primitive existential quantifier binder " ^ htCode (g_there_exists ^ "(x:A), " ^ g_math_bold_small_phi) ^ " (and bounded macro " ^ htCode (g_there_exists ^ "(x" ^ g_element_of ^ "Y), " ^ g_math_bold_small_phi ^ " " ^ g_identical_to ^ " " ^ g_there_exists ^ "(x:Class), ((x" ^ g_element_of ^ "Y)" ^ g_logical_and ^ g_math_bold_small_phi ^ ")") ^ ")."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpExis of (UCol * 'Truth_AFUNEX))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:656" ^ "). " ^ htStrong "Classification:" ^ " Binder. Governed by Non-emptiness of Class (" ^ ref_entry "axm_discourse_non_empty" ^ "), Exists Introduction (" ^ ref_entry "rul_exists_instantiation" ^ "), and Exists Elimination/Abstraction (" ^ ref_entry "rul_exists_abstraction" ^ ")."),
   ("(let x = t in " ^ g_math_bold_small_phi ^ ") " ^ g_rightwards_arrow ^ " (" ^ g_there_exists ^ "(x:X)" ^ g_math_bold_small_phi ^ ")"),
   [rel_entry "axm_discourse_non_empty", rel_entry "rul_exists_instantiation", rel_entry "rul_exists_abstraction"]),

  ("uniq-binder.html", "!", "!", "At-Most-One Uniqueness Binder (!, AST Constructor: TpBinder AtMostOne)", "Binder (Uniqueness Quantifier)", ("(Variable : Type) " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   ("Defined uniqueness binder " ^ htCode ("!(v:A), " ^ g_math_bold_small_phi) ^ " asserting that at most one element of type " ^ htCode "A" ^ " satisfies " ^ htCode g_math_bold_small_phi ^ "."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpBinder (AtMostOne, _)), defined by def_at_most_one") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:657" ^ "). " ^ htStrong "Classification:" ^ " Binder. Defined by Entry " ^ ref_entry "def_at_most_one_binder" ^ "."),
   ("(!(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ") " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(v" ^ g_subscript_one ^ ":A)" ^ g_for_all ^ "(v" ^ g_subscript_two ^ ":A)((" ^ g_math_bold_small_phi ^ "[v" ^ g_subscript_one ^ "/v] " ^ g_logical_and ^ " " ^ g_math_bold_small_phi ^ "[v" ^ g_subscript_two ^ "/v]) " ^ g_rightwards_arrow ^ " (v" ^ g_subscript_one ^ " = v" ^ g_subscript_two ^ "))"),
   [rel_entry "def_at_most_one_binder", ("exists-uniq-binder.html", ("Unique Existence " ^ g_there_exists ^ "! (TpBinder ExistsUnique)"))]),

  ("exists-uniq-binder.html", (g_there_exists ^ "!"), "\\exists!", ("Unique Existence Binder (" ^ g_there_exists ^ "!, AST Constructor: TpBinder ExistsUnique)"), "Binder (Unique Existence Quantifier)", ("(Variable : Type) " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm"),
   ("Defined unique-existence quantifier binder " ^ htCode (g_there_exists ^ "!(v:A), " ^ g_math_bold_small_phi) ^ " combining existence (" ^ htCode g_there_exists ^ ") and uniqueness (" ^ htCode "!" ^ ")."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpBinder (ExistsUnique, _)), defined by def_exists_unique") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:658" ^ "). " ^ htStrong "Classification:" ^ " Binder. Defined by Entry " ^ ref_entry "def_exists_unique_binder" ^ "."),
   ("(" ^ g_there_exists ^ "!(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ") " ^ g_long_left_right_arrow ^ " ((" ^ g_there_exists ^ "(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (!(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ "))"),
   [rel_entry "def_exists_unique_binder", ("uniq-binder.html", "Uniqueness Binder ! (TpBinder AtMostOne)")]),

  ("iota-binder.html", g_greek_small_iota, "\\iota", ("Definite Description Binder (" ^ g_greek_small_iota ^ ", AST Constructor: CpBinder Description)"), "Binder (Definite Description Operator)", ("(Variable : Class) " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Class.Expression   |   (Class " ^ g_rightwards_arrow ^ " Bool) " ^ g_rightwards_arrow ^ " Class"),
   ("Definite description binder " ^ htCode (g_greek_small_iota ^ "(x:Class), " ^ g_math_bold_small_phi ^ "(x)") ^ " denoting the unique class satisfying " ^ htCode g_math_bold_small_phi ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HC (CpBinder (Description, _)), defined by def_description") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:573" ^ "). " ^ htStrong "Classification:" ^ " Binder.")),
   ("(" ^ g_there_exists ^ "!(x:Class)" ^ g_math_bold_small_phi ^ "(x)) " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_phi ^ "(" ^ g_greek_small_iota ^ "(x:Class)" ^ g_math_bold_small_phi ^ "(x))"),
   [("exists-uniq-binder.html", ("Unique Existence " ^ g_there_exists ^ "! (TpBinder ExistsUnique)")), ("eps-binder.html", ("Hilbert Choice " ^ g_greek_small_epsilon ^ " (CpEps)"))]),

  ("eps-binder.html", g_greek_small_epsilon, "\\varepsilon", ("Hilbert Indefinite Choice Binder (" ^ g_greek_small_epsilon ^ ", AST Constructor: CpEps)"), "Binder (Hilbert Indefinite Choice)", ("(Variable : Class) " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Class.Expression   |   (Class " ^ g_rightwards_arrow ^ " Bool) " ^ g_rightwards_arrow ^ " Class"),
   ("Hilbert indefinite choice binder " ^ htCode (g_greek_small_epsilon ^ "(x:Class), " ^ g_math_bold_small_phi ^ "(x)") ^ " selecting a canonical witness when one exists."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HC (CpEps of 'Class_Truth_FUNEX)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:572" ^ "). " ^ htStrong "Classification:" ^ " Binder.")),
   ("(" ^ g_there_exists ^ "(x:Class)" ^ g_math_bold_small_phi ^ "(x)) " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_phi ^ "(" ^ g_greek_small_epsilon ^ "(x:Class)" ^ g_math_bold_small_phi ^ "(x))"),
   [rel_entry "axm_size_limitation", ("iota-binder.html", ("Definite Description " ^ g_greek_small_iota ^ " (CpBinder Description)"))]),

  ("lambda-binder.html", g_greek_small_lamda, "\\lambda", ("Function &amp; Family Abstraction Binder (" ^ g_greek_small_lamda ^ ", AST Constructor: EFun / Class Lambda)"), "Binder (Function / Family Abstraction)", ("(Variable : A) " ^ g_multiplication_sign ^ " B(x) " ^ g_rightwards_arrow ^ " (" ^ g_greek_cap_pi ^ "(x:A), B(x))"),
   ("Variable-binding abstraction operator " ^ htCode (g_greek_small_lamda ^ "(x:A). t(x)") ^ " constructing a class-family (") ^ ref_entry "thm_family_evaluation" ^ (") or dependent function in " ^ htCode (g_greek_cap_pi ^ "(x:A), B(x)") ^ " (") ^ ref_entry "thm_sigma_model" ^ ").",
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("EFun of (UCol * 'a LBound_id)") ^ " and class-family comprehension " ^ htCode ("{(x,s) | s sss t}") ^ " (Entry " ^ ref_entry "thm_family_evaluation" ^ "). " ^ htStrong "Classification:" ^ " Binder."),
   ("(" ^ g_greek_small_lamda ^ "(x:Class). t(x))(a) = t(a)"),
   [rel_entry "thm_family_evaluation", rel_entry "thm_dependent_product_abstraction"]),

  ("sigma-binder.html", g_greek_cap_sigma, "\\Sigma", ("Dependent Sum " ^ g_greek_cap_sigma ^ "(B) (Entry ") ^ ref_entry "def_dependent_sum" ^ ")", kind_unary_op, sig_unary_op,
   ("Class model of the dependent sum type: " ^ htCode (g_greek_cap_sigma ^ "(B) = {s | " ^ g_there_exists ^ "a " ^ g_there_exists ^ "b ((s = (a, b)) " ^ g_logical_and ^ " (a " ^ g_element_of ^ " Dom(B)) " ^ g_logical_and ^ " (b " ^ g_element_of ^ " B(a)))}") ^ ", the class of Dunaev pairs whose first coordinate is an index of B and whose second coordinate lies in the value of B at that index (Entry ") ^ ref_entry "def_dependent_sum" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_sigma_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"Sigma\", ...))" ^ "). Pairing: " ^ ref_entry "thm_dependent_sum_pairs" ^ "; projections and eta: " ^ ref_entry "thm_dependent_sum_projections" ^ "; beta: " ^ ref_entry "thm_projections_of_pair" ^ "."),
   ("((x " ^ g_element_of ^ " Dom(B)) " ^ g_logical_and ^ " (y " ^ g_element_of ^ " B(x))) " ^ g_long_left_right_arrow ^ " ((x, y) " ^ g_element_of ^ " " ^ g_greek_cap_sigma ^ "(B))"),
   [rel_entry "def_dependent_sum", rel_entry "thm_dependent_sum_pairs", rel_entry "thm_dependent_sum_projections", rel_entry "thm_sigma_model", ("pi-binder.html", ("Dependent Product " ^ g_greek_cap_pi))]),

  ("pi-binder.html", g_greek_cap_pi, "\\Pi", ("Dependent Product " ^ g_greek_cap_pi ^ "(B) (Entry ") ^ ref_entry "def_dependent_product" ^ ")", kind_unary_op, sig_unary_op,
   ("Class model of the dependent product type: " ^ htCode (g_greek_cap_pi ^ "(B)") ^ " is the class of sets " ^ htCode ("f " ^ g_subset_of_or_equal_to ^ " " ^ g_greek_cap_sigma ^ "(B)") ^ " that give every " ^ htCode ("x " ^ g_element_of ^ " Dom(B)") ^ " exactly one value (Entry ") ^ ref_entry "def_dependent_product" ^ "), equivalently set functions on " ^ htCode "Dom(B)" ^ " fibrewise in " ^ htCode "B" ^ " (" ^ ref_entry "thm_dependent_product_characterization" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_pi_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"Pi\", ...))" ^ "). Characterization: " ^ ref_entry "thm_dependent_product_characterization" ^ "; application: " ^ ref_entry "thm_dependent_product_application" ^ "; abstraction and beta: " ^ ref_entry "thm_dependent_product_abstraction" ^ " / " ^ ref_entry "thm_dependent_product_lambda" ^ "; eta (extensionality): " ^ ref_entry "thm_dependent_product_extensionality" ^ "."),
   ("((f " ^ g_element_of ^ " " ^ g_greek_cap_pi ^ "(B)) " ^ g_logical_and ^ " (x " ^ g_element_of ^ " Dom(B))) " ^ g_rightwards_arrow ^ " (((x, f(x)) " ^ g_element_of ^ " f) " ^ g_logical_and ^ " (f(x) " ^ g_element_of ^ " B(x)))"),
   [rel_entry "def_dependent_product", rel_entry "thm_dependent_product_characterization", rel_entry "thm_dependent_product_application", rel_entry "thm_dependent_product_abstraction", rel_entry "thm_dependent_product_lambda", rel_entry "thm_dependent_product_extensionality", ("sigma-binder.html", ("Dependent Sum " ^ g_greek_cap_sigma)), ("arrow-op.html", "Function Space Arrow")]),

  ("in-pred.html", g_element_of, "\\in", ("Primitive Class Membership Predicate (" ^ g_element_of ^ ", AST Constructor: TpIn)"), "Predicate Symbol (Binary Primitive Relation)", ("Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Bool   |   Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm"),
   ("Undefinable primitive binary membership predicate " ^ htCode ("x " ^ g_element_of ^ " Y") ^ " asserting that class " ^ htCode "x" ^ " is an element of class " ^ htCode "Y" ^ " (which implies " ^ htCode ("x set") ^ " by Entry ") ^ ref_entry "def_is_set" ^ "). Never used for typing (use " ^ htCode ":" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpIn of ('Class_EXP * 'Class_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:659" ^ "). Takes two class term arguments " ^ htCode ("(x : Class, Y : Class)") ^ ".")),
   (g_for_all ^ "(X:Class)((X set) " ^ g_long_left_right_arrow ^ " (" ^ g_there_exists ^ "(Y:Class)(X " ^ g_element_of ^ " Y)))"),
   [rel_entry "axm_class_comprehension", rel_entry "def_is_set", rel_entry "thm_extensionality"]),

  ("notin-pred.html", g_not_an_element_of, "\\notin", ("Defined Negated Class Membership Predicate (" ^ g_not_an_element_of ^ ")"), "Predicate Symbol (Binary Defined Relation)", ("Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Bool   |   Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm"),
   ("Defined binary negated membership predicate " ^ htCode ("x " ^ g_not_an_element_of ^ " Y") ^ " asserting that class " ^ htCode "x" ^ " is not an element of class " ^ htCode "Y" ^ " (defined as " ^ htCode (g_not_sign ^ "(x " ^ g_element_of ^ " Y)") ^ ")."),
   htP (htStrong ("SML AST Representation:") ^ " Formed by applying logical negation " ^ htCode ("HP (TpNeg ...)") ^ " to the primitive membership relation " ^ htCode ("HP (TpIn (x, Y))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Asserts that class " ^ htCode "x" ^ " is not a member of class " ^ htCode "Y" ^ ".") ^ (htPOpen ^ "In " ^ htStrong (nameMKTD1 ^ "-system") ^ ", " ^ htCode ("x " ^ g_not_an_element_of ^ " Y") ^ " is logically equivalent to " ^ htCode (g_not_sign ^ "(x " ^ g_element_of ^ " Y)") ^ ". In particular, for the empty set " ^ htCode g_empty_set ^ ", " ^ htCode (g_for_all ^ "(x:Class)(x " ^ g_not_an_element_of ^ " " ^ g_empty_set ^ ")") ^ " holds unconditionally by Entry ") ^ ref_entry "def_empty_set" ^ "." ^ htPClose,
   (g_for_all ^ "(x:Class)(x " ^ g_not_an_element_of ^ " " ^ g_empty_set ^ ")"),
   [("in-pred.html", ("Membership Predicate " ^ g_element_of ^ " (TpIn)")), ("neg-conn.html", ("Negation Connective " ^ g_not_sign ^ " (TpNeg)")), rel_entry "def_empty_set", rel_entry "def_is_set"]),

  ("eq-pred.html", "=", "=", "Class &amp; Term Equality Predicate (=, AST Constructor: TpSymbol \"Eq\")", "Predicate Symbol (Binary Identity Relation)", ("Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm   |   Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Bool   |   A " ^ g_multiplication_sign ^ " A " ^ g_rightwards_arrow ^ " Bool"),
   ("Binary identity predicate " ^ htCode ("X = Y") ^ " on classes and typed terms, governed by Left/Right " ^ g_element_of ^ "-Soundness (") ^ ref_entry "axm_left_in_sound" ^ ", " ^ ref_entry "axm_right_in_sound" ^ "), Extensionality (" ^ ref_entry "thm_extensionality" ^ "), and Intensionality (" ^ ref_entry "thm_intensionality" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPEq of (UCol * 'a * 'a)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:660" ^ "). Takes conglomerate type " ^ htCode ("A : UCol") ^ " and two operands " ^ htCode ("(X : A, Y : A)") ^ ".")),
   ("(" ^ g_for_all ^ "(z:Class)((z " ^ g_element_of ^ " X) " ^ g_long_left_right_arrow ^ " (z " ^ g_element_of ^ " Y))) " ^ g_rightwards_arrow ^ " (X = Y)"),
   [rel_entry "axm_left_in_sound", rel_entry "axm_right_in_sound", rel_entry "thm_extensionality", rel_entry "thm_intensionality"]),

  ("neq-pred.html", g_not_equal_to, "\\neq", ("Defined Class &amp; Term Inequality Predicate (" ^ g_not_equal_to ^ ")"), "Predicate Symbol (Binary Defined Relation)", ("Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm   |   Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Bool   |   A " ^ g_multiplication_sign ^ " A " ^ g_rightwards_arrow ^ " Bool"),
   ("Defined binary inequality predicate " ^ htCode ("X " ^ g_not_equal_to ^ " Y") ^ " asserting that " ^ htCode "X" ^ " and " ^ htCode "Y" ^ " are distinct objects (defined as " ^ htCode (g_not_sign ^ "(X = Y)") ^ ")."),
   htP (htStrong ("SML AST Representation:") ^ " Formed by applying logical negation " ^ htCode ("HP (TpNeg ...)") ^ " to the identity relation " ^ htCode ("HPEq (A, X, Y)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Asserts that classes or typed terms " ^ htCode "X" ^ " and " ^ htCode "Y" ^ " do not denote the same object.") ^ (htP ("In " ^ htStrong (nameMKTD1 ^ "-system") ^ ", " ^ htCode ("X " ^ g_not_equal_to ^ " Y") ^ " is logically equivalent to " ^ htCode (g_not_sign ^ "(X = Y)") ^ ". In particular, the empty set and the universal class are provably distinct: " ^ htCode (g_empty_set ^ " " ^ g_not_equal_to ^ " " ^ g_math_script_cap_v) ^ ".")),
   (g_empty_set ^ " " ^ g_not_equal_to ^ " " ^ g_math_script_cap_v),
   [("eq-pred.html", "Equality Predicate ="), ("neg-conn.html", ("Negation Connective " ^ g_not_sign ^ " (TpNeg)")), rel_entry "thm_extensionality", rel_entry "def_universal_class"]),

  ("sub-pred.html", g_subset_of_or_equal_to, "\\subseteq", ("Subclass Inclusion Predicate (" ^ g_subset_of_or_equal_to ^ ", AST Constructor: TpSymbol \"Sub\")"), kind_binary_rel, sig_binary_rel,
   ("Binary subclass inclusion predicate " ^ htCode ("X " ^ g_subset_of_or_equal_to ^ " Y") ^ " defined by " ^ htCode (g_for_all ^ "(z:Class)((z" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " (z" ^ g_element_of ^ "Y))") ^ " (Entry ") ^ ref_entry "def_subclass" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPSub of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:679" ^ "). Takes two class arguments " ^ htCode ("(X : Class, Y : Class)") ^ ".")),
   (g_for_all ^ "(X:Class)" ^ g_for_all ^ "(Y:Class)((X " ^ g_subset_of_or_equal_to ^ " Y) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(z:Class)((z " ^ g_element_of ^ " X) " ^ g_rightwards_arrow ^ " (z " ^ g_element_of ^ " Y))))"),
   [rel_entry "def_subclass", ("in-pred.html", ("Membership " ^ g_element_of ^ " (TpIn)"))]),

  ("set-pred.html", "set", "\\mathrm{set}", "Sethood Predicate (set, AST Constructor: TpSymbol \"set\")", kind_unary_postfix_pred, sig_unary_pred,
   "Unary sethood predicate " ^ htCode ("X set") ^ " asserting that class " ^ htCode "X" ^ " is an element of some class " ^ htCode "Y" ^ " (Entry " ^ ref_entry "def_is_set" ^ "). Variables always keep default type " ^ htCode "Class" ^ "; sethood is always a predicate on " ^ htCode "Class" ^ ".",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"set\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPSet" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (g_for_all ^ "(X:Class)((X set) " ^ g_long_left_right_arrow ^ " (" ^ g_there_exists ^ "(Y:Class)(X " ^ g_element_of ^ " Y)))"),
   [rel_entry "def_is_set", ("proper-pred.html", "Proper Class Predicate proper")]),

  ("proper-pred.html", "proper", "\\mathrm{proper}", "Proper Class Predicate (proper, AST Constructor: TpSymbol \"proper\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("K proper") ^ " asserting that class " ^ htCode "K" ^ " is not a set: " ^ htCode (g_not_sign ^ "(K set)") ^ " (Entry ") ^ ref_entry "def_is_proper_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"proper\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPProper" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("K : Class") ^ ".")),
   (g_for_all ^ "(K:Class)((K proper) " ^ g_long_left_right_arrow ^ " (" ^ g_not_sign ^ "(K set)))"),
   [rel_entry "def_is_proper_class", ("set-pred.html", "Sethood Predicate set")]),

  ("emptyset-const.html", g_empty_set, "\\emptyset", ("Empty Class Constant (" ^ g_empty_set ^ ", AST Constructor: CpSymbol \"EmptySet\")"), kind_constant, sig_constant,
   ("0-ary class constant " ^ htCode (g_empty_set ^ " = {x | " ^ g_up_tack ^ "}") ^ " denoting the unique empty class/set (Entry ") ^ ref_entry "def_empty_set" ^ ") and the ordinal " ^ htCode "0" ^ ".",
   (htP ("This constant takes no arguments.")),
   (g_empty_set ^ " = {x | " ^ g_up_tack ^ "}"),
   [rel_entry "def_empty_set", rel_entry "thm_empty_set_is_subclass"]),

  ("universal-class-const.html", "V", "\\mathrm{V}", "Universal Class of All Sets (V, AST Constructor: CpSymbol \"Sets\")", kind_constant, sig_constant,
   ("0-ary class constant " ^ htCode ("V = {x | " ^ g_down_tack ^ "}") ^ " denoting the proper class of all sets (Entry ") ^ ref_entry "def_universal_class" ^ ").",
   (htP ("This constant takes no arguments.")),
   (g_math_script_cap_v ^ " = {x | " ^ g_down_tack ^ "}"),
   [rel_entry "def_universal_class", ("class-comprehension.html", ("Class Comprehension {x|" ^ g_math_bold_small_phi ^ "} (CpKappa)"))]),

  ("power-op.html", g_math_script_cap_p, "\\mathcal{P}", ("Powerclass / Powerset Functional Symbol (" ^ g_math_script_cap_p ^ ", AST Constructor: CpSymbol \"Power\")"), kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode (g_math_script_cap_p ^ "(X) = {y | y " ^ g_subset_of_or_equal_to ^ " X}") ^ " mapping any class " ^ htCode "X" ^ " to the class of all its subsets (Entry ") ^ ref_entry "def_power_class" ^ ").",
   (htP ("It takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (g_for_all ^ "(X:Class)(" ^ g_math_script_cap_p ^ "(X) = {y | y " ^ g_subset_of_or_equal_to ^ " X})"),
   [rel_entry "axm_exponent", rel_entry "def_powerful_class"]),

  ("trans-pred.html", "Tr", "\\mathrm{Tr}", "Transitive Class Predicate (Tr, AST Constructor: TpSymbol \"Tr\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate " ^ htCode "Tr(X)" ^ " asserting that every element of " ^ htCode "X" ^ " is a subclass of " ^ htCode "X" ^ " (Entry " ^ ref_entry "def_transitive_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Tr\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPTrans" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (g_for_all ^ "(X:Class)(Tr(X) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(y:Class)((y " ^ g_element_of ^ " X) " ^ g_rightwards_arrow ^ " (y " ^ g_subset_of_or_equal_to ^ " X))))"),
   [rel_entry "def_transitive_class", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("ord-pred.html", "Ord", "\\mathrm{Ord}", "Ordinal Class Predicate (Ord, AST Constructor: TpSymbol \"Ord\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate " ^ htCode "Ord(X)" ^ " asserting that " ^ htCode "X" ^ " is transitive and all its elements are transitive (Entry " ^ ref_entry "def_ordinal_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Ord\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPOrd" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (g_for_all ^ "(X:Class)(Ord(X) " ^ g_long_left_right_arrow ^ " (Tr(X) " ^ g_logical_and ^ " (" ^ g_for_all ^ "(y:Class)((y " ^ g_element_of ^ " X) " ^ g_rightwards_arrow ^ " Tr(y)))))"),
   [rel_entry "def_ordinal_class", ("on-const.html", "Ordinal Class On")]),

  ("on-const.html", "On", "\\mathrm{On}", "Class of All Ordinals Constant (On, AST Constructor: CpSymbol \"On\")", kind_constant, sig_constant,
   "0-ary class constant " ^ htCode ("On = {x | Ord(x)}") ^ " denoting the proper class of all ordinal sets (Entry " ^ ref_entry "def_class_of_ordinals" ^ ").",
   (htP ("This constant takes no arguments.")),
   "On = {x | Ord(x)}",
   [rel_entry "def_class_of_ordinals", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("bigunion-op.html", g_n_ary_union, "\\bigcup", ("Unary Class Union Functional Symbol (" ^ g_n_ary_union ^ ", AST Constructor: CpSymbol \"Union\")"), kind_unary_op, sig_unary_op,
   ("Unary union functional symbol " ^ htCode (g_n_ary_union ^ "X = {z | " ^ g_there_exists ^ "(y:Class)((z" ^ g_element_of ^ "y) " ^ g_logical_and ^ " (y" ^ g_element_of ^ "X))}") ^ " (Entry ") ^ ref_entry "def_unary_union" ^ ").",
   (htP ("It takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (g_for_all ^ "(X:Class)(" ^ g_n_ary_union ^ "X = {z | " ^ g_there_exists ^ "(y:Class)((z " ^ g_element_of ^ " y) " ^ g_logical_and ^ " (y " ^ g_element_of ^ " X))})"),
   [rel_entry "def_unary_union", rel_entry "def_binary_union"]),

  ("biginter-op.html", g_n_ary_intersection, "\\bigcap", ("Unary Class Intersection Functional Symbol (" ^ g_n_ary_intersection ^ ", AST Constructor: CpSymbol \"Inter\")"), kind_unary_op, sig_unary_op,
   ("Unary intersection functional symbol " ^ htCode (g_n_ary_intersection ^ "X = {z | " ^ g_for_all ^ "(y:Class)((y" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " (z" ^ g_element_of ^ "y))}") ^ " (Entry ") ^ ref_entry "def_unary_intersection" ^ ").",
   (htP ("It takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (g_for_all ^ "(X:Class)(" ^ g_n_ary_intersection ^ "X = {z | " ^ g_for_all ^ "(y:Class)((y " ^ g_element_of ^ " X) " ^ g_rightwards_arrow ^ " (z " ^ g_element_of ^ " y))})"),
   [rel_entry "def_unary_intersection", ("bigunion-op.html", ("Unary Union " ^ g_n_ary_union ^ ""))]),

  ("binunion-op.html", g_union, "\\cup", ("Binary Class Union Functional Symbol (" ^ g_union ^ ", AST Constructor: CpSymbol \"BinUnion\")"), kind_binary_op, sig_binary_op,
   ("Binary class union functional symbol " ^ htCode ("A " ^ g_union ^ " B = {x | (x" ^ g_element_of ^ "A) " ^ g_logical_or ^ " (x" ^ g_element_of ^ "B)}") ^ " (Entry ") ^ ref_entry "def_binary_union" ^ ").",
   (htP ("It takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   (g_for_all ^ "(A:Class)" ^ g_for_all ^ "(B:Class)((A " ^ g_union ^ " B) = {x | (x " ^ g_element_of ^ " A) " ^ g_logical_or ^ " (x " ^ g_element_of ^ " B)})"),
   [rel_entry "def_binary_union", ("bininter-op.html", ("Binary Intersection " ^ g_intersection ^ ""))]),

  ("bininter-op.html", g_intersection, "\\cap", ("Binary Class Intersection Functional Symbol (" ^ g_intersection ^ ", AST Constructor: CpSymbol \"BinInter\")"), kind_binary_op, sig_binary_op,
   ("Binary class intersection functional symbol " ^ htCode ("A " ^ g_intersection ^ " B = {x | (x" ^ g_element_of ^ "A) " ^ g_logical_and ^ " (x" ^ g_element_of ^ "B)}") ^ " (Entry ") ^ ref_entry "def_binary_intersection" ^ ").",
   (htP ("It takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   (g_for_all ^ "(A:Class)" ^ g_for_all ^ "(B:Class)((A " ^ g_intersection ^ " B) = {x | (x " ^ g_element_of ^ " A) " ^ g_logical_and ^ " (x " ^ g_element_of ^ " B)})"),
   [rel_entry "def_binary_intersection", ("binunion-op.html", ("Binary Union " ^ g_union ^ ""))]),

  ("dom-op.html", "Dom", "\\mathrm{Dom}", "Domain Functional Symbol (Dom, AST Constructor: CpSymbol \"Dom\")", kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode ("Dom(F) = {x | " ^ g_there_exists ^ "(y:Class)((x,y) " ^ g_element_of ^ " F)}") ^ " returning the domain class of relation " ^ htCode "F" ^ " (Entry ") ^ ref_entry "def_big_domain" ^ ").",
   (htP ("It takes one class argument " ^ htCode ("F : Class") ^ ".")),
   ("Dom(F) = {x | " ^ g_there_exists ^ "(y:Class)((x,y) " ^ g_element_of ^ " F)}"),
   [rel_entry "def_big_domain", ("valof-op.html", "Value Operator valOf")]),

  ("valof-op.html", "F(a)", "F(a)", "Value at an argument", kind_binary_op, sig_binary_op,
   ("In " ^ nameMKTD1 ^ ", F(a) is defined for any classes F and a."),
   htP ("If there is a class s with (a,s) in F, take the union of the class of all sets s with (a,s) in F. That union is F(a). If there is no such class, F(a) is the universal class. See " ^ ref_entry "def_value_at_arg" ^ ".") ^
   htP ("If exactly one class s satisfies (a,s) in F and s is a set, then F(a) equals s. See " ^ ref_entry "thm_evaluation_at_unique_pair" ^ ".") ^
   htP ("In " ^ ref_entry "def_von_neumann_stage_laws" ^ ", V is a variable ranging over candidate classes. The separate class-function hypothesis occurs in " ^ ref_entry "def_von_neumann_stage_graph" ^ "."),
   "F(a)", [rel_entry "def_value_at_arg", rel_entry "thm_evaluation_at_unique_pair", rel_entry "def_von_neumann_stage_laws", rel_entry "def_von_neumann_stage_graph", ("dom-op.html", "Domain of a relation")]),

  ("image-op.html", "f[A]", "f[A]", "Relational Image Functional Symbol (f[A], AST Constructor: CpSymbol \"Image\")", kind_binary_op, sig_binary_op,
   ("Binary functional symbol " ^ htCode ("f[A] = {y | " ^ g_there_exists ^ "(x" ^ g_element_of ^ "A)(y = f(x))}") ^ " returning the image of class " ^ htCode "A" ^ " under " ^ htCode "f" ^ " (Entry ") ^ ref_entry "def_relational_image" ^ ").",
   (htP ("It takes two class arguments " ^ htCode ("(f : Class, A : Class)") ^ ".")),
   ("f[A] = {y | " ^ g_there_exists ^ "(x " ^ g_element_of ^ " A)(y = f(x))}"),
   [rel_entry "def_relational_image", ("valof-op.html", "Value Operator valOf")]),

  ("singleton-op.html", "{a}", "\\{a\\}", "Singleton Class Functional Symbol ({a}, AST Constructor: CpSymbol \"Singleton\")", kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode ("{a} = {x | (a set) " ^ g_rightwards_arrow ^ " (x = a)}") ^ " (Entry ") ^ ref_entry "def_singleton_set" ^ "). Clicking " ^ htCode "{" ^ " or " ^ htCode "}" ^ " in a 1-element brace expression " ^ htCode "{a}" ^ " navigates to this page.",
   (htP ("It takes one class argument " ^ htCode ("a : Class") ^ ".")),
   ("{a} = {x | (a set) " ^ g_rightwards_arrow ^ " (x = a)}"),
   [rel_entry "def_singleton_set", ("singleton-pred.html", "Singleton Predicate singleton"), ("upair-op.html", "Unordered Pair {a,b}")]),

  ("singleton-pred.html", "singleton", "\\mathrm{singleton}", "Singleton Class Predicate (singleton, AST Constructor: TpSymbol \"singleton\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary postfix predicate symbol " ^ htCode ("(s singleton) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(y:Class)((y set) " ^ g_logical_and ^ " (s = {y}))") ^ " (Entry ") ^ ref_entry "def_is_singleton" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"singleton\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPSingleton" ^ " in " ^ htCode "02_globvars.ML" ^ "). Printed in postfix notation " ^ htCode ("(s singleton)") ^ " by " ^ htCode "03_printers.ML" ^ ". Takes one class term argument " ^ htCode ("s : Class.Expression") ^ " to form a formula " ^ htCode ("(s singleton) : Fm") ^ ".")),
   (g_for_all ^ "(s:Class)((s singleton) " ^ g_long_left_right_arrow ^ " (" ^ g_there_exists ^ "(y:Class)((y set) " ^ g_logical_and ^ " (s = {y}))))"),
   [rel_entry "def_is_singleton", ("singleton-op.html", "Singleton Operator {a}")]),

  ("upair-op.html", "{a, b}", "\\{a, b\\}", "Unordered Pair Functional Symbol ({a, b}, AST Constructor: CpSymbol \"UPair\")", kind_binary_op, sig_binary_op,
   ("Binary functional symbol " ^ htCode ("{a, b} = {a} " ^ g_union ^ " {b}") ^ " (Entry ") ^ ref_entry "def_unordered_pair" ^ "). Clicking " ^ htCode "{" ^ " or " ^ htCode "}" ^ " in a 2-element pair expression " ^ htCode ("{a, b}") ^ " navigates to this page.",
   (htP ("It takes two class arguments " ^ htCode ("(a : Class, b : Class)") ^ ".")),
   ("{a, b} = {a} " ^ g_union ^ " {b}"),
   [rel_entry "def_unordered_pair", rel_entry "def_pairful_class"]),

  ("opair-op.html", "(a, b)", "(a, b)", "Ordered class pair", kind_binary_op, sig_binary_op,
   ("In " ^ nameMKTD1 ^ ", (a,b) constructs the Dunaev ordered pair of the classes a and b."),
   htP ("For example, " ^ htCode ("(a,s) " ^ g_element_of ^ " F") ^
        " says that this pair belongs to F. Its two components can be recovered by the first and second projections.") ^
   htP ("The Kuratowski pair has its own notation " ^ htCode "opairK(a,b)" ^ "."),
   "(a,b)", [rel_entry "def_dunaev_ordered_pair", rel_entry "thm_projections_of_pair", rel_entry "def_kuratowski_pair"]),

  ("set-valued-pred.html", "set-valued", "\\text{set-valued}", "Set-Valued Relation Predicate (set-valued, AST Constructor: TpSymbol \"set-valued\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary hyphenated postfix predicate symbol " ^ htCode ("(F set-valued) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x:Class)(x " ^ g_element_of ^ " Dom(F) " ^ g_long_rightwards_arrow ^ " (F(x) set))") ^ " (Entry ") ^ ref_entry "def_is_set_valued" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"set-valued\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPSetValued" ^ " in " ^ htCode "02_globvars.ML" ^ "). Printed in postfix syntax " ^ htCode ("(F set-valued)") ^ " as a single hyphenated predicate symbol taking one class term " ^ htCode ("F : Class.Expression") ^ " and producing a formula in " ^ htCode "Fm" ^ ".")),
   (g_for_all ^ "(F:Class)((F set-valued) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(x:Class)((x " ^ g_element_of ^ " Dom(F)) " ^ g_long_rightwards_arrow ^ " (F(x) set))))"),
   [rel_entry "def_is_set_valued", ("family-pred.html", "Family Predicate family")]),

  ("concentrated-pred.html", "concentrated set values", "\\mathsf{concentrated\\ set\\ values}", "Concentrated Set Values Multi-Word Predicate Symbol (concentrated set values, AST Constructor: TpSymbol \"concentrated set values\")", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", sig_unary_pred,
   ("Single indivisible multi-word unary postfix predicate symbol " ^ htCode ("(F concentrated set values)") ^ " asserting that for every " ^ htCode ("x " ^ g_element_of ^ " Dom(F)") ^ ", if " ^ htCode "F(x)" ^ " is a set then the fiber " ^ htCode ("{y | (x,y)" ^ g_element_of ^ "F}") ^ " is a singleton (Entry ") ^ ref_entry "def_has_concentrated_values" ^ ").",
   htP (htCode "(F concentrated set values)" ^ " applies one unary predicate to F. Its full name is concentrated set values."),
   (g_for_all ^ "(F:Class)((F concentrated set values) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(x:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) set)) " ^ g_long_rightwards_arrow ^ " ({y | (x,y) " ^ g_element_of ^ " F} singleton))))"),
   [rel_entry "def_has_concentrated_values", rel_entry "def_family", ("flat-pred.html", "Flat Proper Values Predicate flat proper values"), ("family-pred.html", "Family Predicate family")]),

  ("flat-pred.html", "flat proper values", "\\mathsf{flat\\ proper\\ values}", "Flat Proper Values Multi-Word Predicate Symbol (flat proper values, AST Constructor: TpSymbol \"flat proper values\")", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", sig_unary_pred,
   "Single indivisible multi-word unary postfix predicate symbol " ^ htCode ("(F flat proper values)") ^ " asserting that proper-class fibers of " ^ htCode "F" ^ " are stored directly via their elements (Entry " ^ ref_entry "def_flat_values" ^ ").",
   (htP (htStrong ("SML AST Constructor &amp; Multi-Word Symbol Architecture:") ^ " " ^ htCode ("HP (TpSymbol (\"flat proper values\", true, [F]))") ^ ", built by " ^ htCode "HPFlat" ^ " in " ^ htCode "02_globvars.ML" ^ " and printed after its argument as " ^ htCode ("(F flat proper values)") ^ ". Just like " ^ htCode ("concentrated set values") ^ ", the three-word phrase " ^ htCode ("flat proper values") ^ " is " ^ htStrong ("one single unary postfix predicate symbol") ^ " of syntactic signature " ^ htCode ("Class.Expression " ^ g_rightwards_arrow ^ " Fm") ^ " (and semantic signature " ^ htCode ("Class " ^ g_rightwards_arrow ^ " Bool") ^ "), not three separate tokens (the word " ^ htCode "proper" ^ " inside it is part of this single symbol's name, not a separate invocation of " ^ htCode ("TpSymbol \"proper\"") ^ ").")),
   (g_for_all ^ "(F:Class)((F flat proper values) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(x:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) proper)) " ^ g_long_rightwards_arrow ^ " (" ^ g_for_all ^ "(y:Class)(((x,y) " ^ g_element_of ^ " F) " ^ g_long_left_right_arrow ^ " (y " ^ g_element_of ^ " F(x)))))))"),
   [rel_entry "def_flat_values", rel_entry "def_family", ("concentrated-pred.html", "Concentrated Set Values Predicate concentrated set values"), ("family-pred.html", "Family Predicate family")]),

  ("family-pred.html", "family", "\\mathrm{family}", "Set-and-Class-Valued Family Predicate (family, AST Constructor: TpSymbol \"family\")", kind_unary_postfix_pred, sig_unary_pred,
   "A family is a pure graph with concentrated set values and flat proper values.",
   htP ("For the three conditions together, see " ^ ref_entry "def_family" ^ "."),
   "family(F)",
   [rel_entry "def_family", ("concentrated-pred.html","Concentrated set values"), ("flat-pred.html","Flat proper values")]),

  ("class-func-pred.html", "class-function", "\\text{class-function}", "Class-Function Predicate (class-function, AST Constructor: TpSymbol \"class-function\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary hyphenated postfix predicate symbol " ^ htCode ("(F class-function) " ^ g_long_left_right_arrow ^ " ((F family) " ^ g_logical_and ^ " (F set-valued))") ^ " (Entry ") ^ ref_entry "def_class_function" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPClassFunc of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:676" ^ "), printed in postfix syntax " ^ htCode ("(F class-function)") ^ ". Takes one class term argument " ^ htCode ("F : Class.Expression") ^ " to construct a formula in " ^ htCode "Fm" ^ ".")),
   (g_for_all ^ "(F:Class)((F class-function) " ^ g_long_left_right_arrow ^ " ((F family) " ^ g_logical_and ^ " (F set-valued)))"),
   [rel_entry "def_class_function", ("func-pred.html", "Set-Sized Function Predicate function")]),

  ("injective-pred.html", "injective", "\\mathrm{injective}", "Injective Class-Function Predicate (injective, AST Constructor: TpSymbol \"injective\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate asserting that " ^ htCode "F" ^ " is a class-function that is one-to-one on " ^ htCode "Dom(F)" ^ " (Entry " ^ ref_entry "def_injective_class_function" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"injective\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPInjective" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("F : Class") ^ ".")),
   (g_for_all ^ "(F:Class)((F injective) " ^ g_long_left_right_arrow ^ " ((F class-function) " ^ g_logical_and ^ " " ^ g_for_all ^ "(x:Class)" ^ g_for_all ^ "(y:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " ((y " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) = F(y)))) " ^ g_long_rightwards_arrow ^ " (x = y))))"),
   [rel_entry "def_injective_class_function", ("class-func-pred.html", "Class-Function class-function"), ("card-leq-pred.html", ("Cardinality Order " ^ s_less_eq ^ ""))]),

  ("func-pred.html", "function", "\\mathrm{function}", "Set-Sized Function Predicate (function, AST Constructor: TpSymbol \"function\")", kind_unary_pred, sig_unary_pred,
   ("Unary postfix predicate symbol " ^ htCode ("(f function) " ^ g_long_left_right_arrow ^ " ((f class-function) " ^ g_logical_and ^ " (f set))") ^ " (Entry ") ^ ref_entry "def_set_function" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPFunc of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:678" ^ "), printed in postfix notation " ^ htCode ("(f function)") ^ ".")),
   (g_for_all ^ "(f:Class)((f function) " ^ g_long_left_right_arrow ^ " ((f class-function) " ^ g_logical_and ^ " (f set)))"),
   [rel_entry "def_set_function", ("class-func-pred.html", "Class-Function class-function")]),

  ("semi-singleton-pred.html", "semi-singleton", "\\text{semi-singleton}", "Semi-Singleton Class Predicate (semi-singleton, Entry " ^ ref_entry "def_semi_singleton" ^ ")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate asserting that class " ^ htCode "X" ^ " has at most one element: " ^ htCode (g_for_all ^ "(u" ^ g_element_of ^ "X)" ^ g_for_all ^ "(v" ^ g_element_of ^ "X)(u=v)") ^ " (Entry ") ^ ref_entry "def_semi_singleton" ^ ").",
   htP (htStrong ("SML AST Constructor:") ^ " Defined unary class predicate in Entry " ^ ref_entry "def_semi_singleton" ^ " (" ^ htCode "SemiSingleton_def_entry" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ "."),
   (g_for_all ^ "(s:Class)((s semi-singleton) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(u:Class)" ^ g_for_all ^ "(v:Class)(((u " ^ g_element_of ^ " s) " ^ g_logical_and ^ " (v " ^ g_element_of ^ " s)) " ^ g_long_rightwards_arrow ^ " (u = v)))"),
   [rel_entry "def_semi_singleton", ("sss-pred.html", "Semi-Singleton Subclass sss (Entry " ^ ref_entry "def_semi_singleton_subclass" ^ ")")]),

  ("sss-pred.html", "sss", "\\mathrm{sss}", "Semi-Singleton Subclass Relation (sss, Entry " ^ ref_entry "def_semi_singleton_subclass" ^ ")", kind_binary_rel, sig_binary_rel,
   "Binary relation " ^ htCode ("s sss t") ^ " used to uniformly encode both set-valued and proper-class-valued fibers in lambda families (Entry " ^ ref_entry "def_semi_singleton_subclass" ^ ").",
   htP (htStrong ("SML AST Constructor:") ^ " Defined binary class predicate in Entry " ^ ref_entry "def_semi_singleton_subclass" ^ " (" ^ htCode "Sss_def_entry" ^ "). Takes two class arguments " ^ htCode ("(s : Class, t : Class)") ^ "."),
   ("(s sss A) " ^ g_long_left_right_arrow ^ " ((s semi-singleton) " ^ g_logical_and ^ " (s " ^ g_subset_of_or_equal_to ^ " A))"),
   [rel_entry "def_semi_singleton_subclass", rel_entry "thm_family_evaluation"]),

  ("card-leq-pred.html", s_less_eq, "\\preccurlyeq", ("Cardinality Injection Order Predicate (" ^ s_less_eq ^ ", AST Constructor: TpSymbol \"LessEq\")"), kind_binary_rel, sig_binary_rel,
   ("Binary cardinality preorder " ^ htCode ("A " ^ s_less_eq ^ " B") ^ " asserting existence of an injective class-function from " ^ htCode "A" ^ " into " ^ htCode "B" ^ " (Entry ") ^ ref_entry "thm_pi_predicate_model" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPLessEq of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:681" ^ "). Takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   (g_for_all ^ "(A:Class)" ^ g_for_all ^ "(B:Class)((A " ^ s_less_eq ^ " B) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(f:Class)((f injective) " ^ g_logical_and ^ " ((A " ^ g_subset_of_or_equal_to ^ " Dom(f)) " ^ g_logical_and ^ " (f[A] " ^ g_subset_of_or_equal_to ^ " B))))"),
   [rel_entry "def_card_less_eq", ("card-lt-pred.html", ("Strict Cardinality Order " ^ g_precedes ^ "")), ("card-op.html", "Cardinality Operator |C|")]),

  ("card-lt-pred.html", g_precedes, "\\prec", ("Strict Cardinality Order Predicate (" ^ g_precedes ^ ", AST Constructor: TpSymbol \"Less\")"), kind_binary_rel, sig_binary_rel,
   ("Binary strict cardinality relation " ^ htCode ("(A " ^ g_precedes ^ " B) " ^ g_long_left_right_arrow ^ " " ^ g_not_sign ^ "(B " ^ s_less_eq ^ " A)") ^ " (Entry ") ^ ref_entry "def_card_less" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPLess of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:680" ^ "). Takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   ("(A " ^ g_precedes ^ " B) " ^ g_long_left_right_arrow ^ " " ^ g_not_sign ^ "(B " ^ s_less_eq ^ " A)"),
   [rel_entry "def_card_less", ("card-leq-pred.html", ("Cardinality Order " ^ s_less_eq ^ ""))]),

  ("card-op.html", "|C|", "|C|", "Cardinality Functional Symbol (|C|, AST Constructor: CpSymbol \"Cardinality\")", kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode ("|C| = " ^ g_n_ary_intersection ^ "{w | (w" ^ g_element_of ^ "On) " ^ g_logical_and ^ " (C " ^ s_less_eq ^ " w)}") ^ " mapping a class " ^ htCode "C" ^ " to its initial ordinal cardinal (Entry ") ^ ref_entry "def_cardinality" ^ ").",
   (htP ("It takes one class argument " ^ htCode ("C : Class") ^ ". Vertical bars " ^ htCode "|C|" ^ " outside comprehension braces resolve to this functional symbol.")),
   ("|C| = " ^ g_n_ary_intersection ^ "{w | (w " ^ g_element_of ^ " On) " ^ g_logical_and ^ " (C " ^ s_less_eq ^ " w)}"),
   [rel_entry "def_cardinality", ("card-pred.html", "Cardinal Predicate Card")]),

  ("card-pred.html", "Card", "\\mathrm{Card}", "Cardinal Class Predicate (Card, AST Constructor: TpSymbol \"Card\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Card(K) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(C:Class)(|C| = K)") ^ " asserting that " ^ htCode "K" ^ " is the cardinality of some class (Entry ") ^ ref_entry "thm_omega_in_ordinals" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Card\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPCard" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("K : Class") ^ ".")),
   ("Card(K) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(C:Class)(|C| = K)"),
   [rel_entry "def_is_cardinal", ("card-op.html", "Cardinality Operator |C|")]),

  ("hereditary-pred.html", "Hereditary", "\\mathrm{Hereditary}", "Hereditary Class Predicate (Hereditary, AST Constructor: TpSymbol \"Hereditary\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Hereditary(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)((" ^ g_math_script_cap_p ^ "(x) " ^ g_intersection ^ " " ^ g_math_script_cap_v ^ ") " ^ g_subset_of_or_equal_to ^ " U)") ^ " asserting closure under subsets (Entry ") ^ ref_entry "def_hereditary_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Hereditary\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPHereditary" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   ("Hereditary(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)((" ^ g_math_script_cap_p ^ "(x) " ^ g_intersection ^ " " ^ g_math_script_cap_v ^ ") " ^ g_subset_of_or_equal_to ^ " U)"),
   [rel_entry "def_hereditary_class", ("class-universe-pred.html", "Class-universe predicate")]),

  ("powerful-pred.html", "Powerful", "\\mathrm{Powerful}", "Power-Closed Class Predicate (Powerful, AST Constructor: TpSymbol \"Powerful\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Powerful(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)(" ^ g_math_script_cap_p ^ "(x) " ^ g_element_of ^ " U)") ^ " asserting closure under power sets (Entry ") ^ ref_entry "def_powerful_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Powerful\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPPowerful" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   ("Powerful(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)(" ^ g_math_script_cap_p ^ "(x) " ^ g_element_of ^ " U)"),
   [rel_entry "def_powerful_class", ("class-universe-pred.html", "Class-universe predicate")]),

  ("pairful-pred.html", "Pairful", "\\mathrm{Pairful}", "Pair-Closed Class Predicate (Pairful, AST Constructor: TpSymbol \"Pairful\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Pairful(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)" ^ g_for_all ^ "(y" ^ g_element_of ^ "U)({x,y} " ^ g_element_of ^ " U)") ^ " asserting closure under unordered pairs (Entry ") ^ ref_entry "def_pairful_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Pairful\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPPairful" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   ("Pairful(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)" ^ g_for_all ^ "(y" ^ g_element_of ^ "U)({x,y} " ^ g_element_of ^ " U)"),
   [rel_entry "def_pairful_class", ("class-universe-pred.html", "Class-universe predicate")]),

  ("tight-pred.html", "Tight", "\\mathrm{Tight}", "Tight Class Predicate (Tight, AST Constructor: TpSymbol \"Tight\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate " ^ htCode "Tight(U)" ^ ": a subclass of " ^ htCode "U" ^ " is smaller than " ^ htCode "U" ^ " exactly when it is an element of " ^ htCode "U" ^ " (Entry " ^ ref_entry "def_tight_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Tight\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPTight" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   (g_for_all ^ "(U:Class)(Tight(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(B:Class)((B " ^ g_subset_of_or_equal_to ^ " U) " ^ g_long_rightwards_arrow ^ " ((B " ^ s_less ^ " U) " ^ g_long_left_right_arrow ^ " (B " ^ g_element_of ^ " U))))"),
   [rel_entry "def_tight_class", ("class-universe-pred.html", "Class-universe predicate")]),

  ("class-universe-pred.html", "class-universe", "\\text{class-universe}", "Class-universe predicate", kind_unary_pred, sig_unary_pred,
   "A class-universe contains omega and is transitive, hereditary, powerful, tight and pairful.",
   htP (htCode "HPClassUniverse" ^ " constructs the postfix predicate " ^ htCode "(U class-universe)" ^ "."),
   "(V class-universe)",
   [rel_entry "def_class_universe", rel_entry "thm_universal_class_is_class_universe", ("universe-pred.html", "Universe predicate")]),

  ("universe-pred.html", "universe", "\\mathrm{universe}", "Universe predicate", kind_unary_pred, sig_unary_pred,
   "A universe is a class-universe that is a set.",
   htP (htCode "HPUniverse" ^ " constructs the postfix predicate " ^ htCode "(U universe)" ^ "."),
   ("(U universe) " ^ g_long_left_right_arrow ^ " ((U class-universe) " ^ g_logical_and ^ " (U set))"),
   [rel_entry "def_universe", rel_entry "axm_tarski_universes", ("class-universe-pred.html", "Class-universe predicate")]),

  ("mark-op.html", "mark", "\\mathrm{mark}", "Dunaev Class-List Tagging Functional Symbol (mark, Entries " ^ ref_entry "def_class_lists" ^ " &amp; " ^ ref_entry "def_dunaev_ordered_pair" ^ ")", kind_binary_op, sig_binary_op,
   "Binary tagging operator tagging elements of an arbitrary class " ^ htCode "A" ^ " with index " ^ htCode "n" ^ " so proper classes can be paired: in canonical 3-layer unordered-set form (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ("), " ^ htCode ("M_3(A, n) = {{0, n}} " ^ g_union ^ " {{{{{a}}}, n} | a " ^ g_element_of ^ " A}") ^ "; in schematic 2-layer list form (Entry ") ^ ref_entry "def_class_lists" ^ ("), " ^ htCode ("mark(A, n) = {{0, n}} " ^ g_union ^ " {({{{a}}, n}:Class) | a " ^ g_element_of ^ " A}") ^ "."),
   htP (htStrong ("Canonical 3-Layer Unordered-Set Payload (" ^ htCode (entry_num "def_dunaev_ordered_pair") ^ ") vs. Schematic List Overview (" ^ htCode (entry_num "def_class_lists") ^ "):")) ^ htUl (htLiOpen ^ htStrongOpen ^ "Canonical 3-Layer Unordered Payload (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ (")" ^ htStrongClose ^ ": Uses only unordered set braces " ^ htCode ("S_3(a) = {{{a}}}") ^ " and " ^ htCode ("M_3(A, n) = {{0, n}} " ^ g_union ^ " {{S_3(a), n} | a " ^ g_element_of ^ " A}") ^ " so that the 3-layer singleton " ^ htCode "S_3(a)" ^ " (rank " ^ g_greater_than_or_equal_to ^ " 3) never collides with " ^ htCode ("0 = " ^ g_empty_set) ^ " or tags " ^ htCode ("1 = {0}") ^ ", " ^ htCode ("2 = {1}") ^ "." ^ htLiClose) ^ htLi (htStrong ("Schematic List Entry (Entry " ^ ref_entry "def_class_lists" ^ ")") ^ ": Introduces " ^ htCode "mark" ^ ", " ^ htCode "pr1" ^ ", and " ^ htCode "pr2" ^ " for finite lists of proper classes before " ^ htCode (entry_num "def_dunaev_ordered_pair") ^ "&ndash;" ^ htCode (entry_num "thm_dunaev_second_projection") ^ " expand the primitive unordered-set encoding verified by the kernel.")),
   (g_for_all ^ "(A:Class)" ^ g_for_all ^ "(n:Class)(mark(A, n) = ({{0, n}} " ^ g_union ^ " {{{{{a}}}, n} | a " ^ g_element_of ^ " A}))"),
   [rel_entry "def_class_lists", rel_entry "def_dunaev_ordered_pair", ("opair-op.html", "Dunaev ordered pair (A,B)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")")]),

  ("pr1-op.html", "pr1", "\\mathrm{pr}_1", "First Projection of a Dunaev Pair (pr1, Entry " ^ ref_entry "def_first_projection" ^ ")", kind_unary_op, sig_unary_op,
   ("Defined unary operator " ^ htCode ("pr1(L) = {a | {{{{a}}}, {" ^ g_empty_set ^ "}} " ^ g_element_of ^ " L}") ^ " (Entry ") ^ ref_entry "def_first_projection" ^ "). On a Dunaev pair it returns the first component: " ^ htCode "pr1((A, B)) = A" ^ " (" ^ ref_entry "thm_projections_of_pair" ^ ", from " ^ ref_entry "thm_dunaev_first_projection" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_pr1_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ ". Holds for arbitrary classes, including proper-class and empty components."),
   (g_for_all ^ "(L:Class)(pr1(L) = {a | {{{{a}}}, {" ^ g_empty_set ^ "}} " ^ g_element_of ^ " L})"),
   [rel_entry "def_first_projection", rel_entry "thm_projections_of_pair", rel_entry "thm_dunaev_first_projection", rel_entry "def_dunaev_ordered_pair", ("pr2-op.html", "Second Projection pr2")]),

  ("pr2-op.html", "pr2", "\\mathrm{pr}_2", "Second Projection of a Dunaev Pair (pr2, Entry " ^ ref_entry "def_second_projection" ^ ")", kind_unary_op, sig_unary_op,
   ("Defined unary operator " ^ htCode ("pr2(L) = {b | {{{{b}}}, {" ^ g_empty_set ^ ", {" ^ g_empty_set ^ "}}} " ^ g_element_of ^ " L}") ^ " (Entry ") ^ ref_entry "def_second_projection" ^ "). On a Dunaev pair it returns the second component: " ^ htCode "pr2((A, B)) = B" ^ " (" ^ ref_entry "thm_projections_of_pair" ^ ", from " ^ ref_entry "thm_dunaev_second_projection" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_pr2_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ ". Holds for arbitrary classes, including proper-class and empty components."),
   (g_for_all ^ "(L:Class)(pr2(L) = {b | {{{{b}}}, {" ^ g_empty_set ^ ", {" ^ g_empty_set ^ "}}} " ^ g_element_of ^ " L})"),
   [rel_entry "def_second_projection", rel_entry "thm_projections_of_pair", rel_entry "thm_dunaev_second_projection", rel_entry "def_dunaev_ordered_pair", ("pr1-op.html", "First Projection pr1")]),

   ("nat-model-pred.html", "NatModel", "\\mathsf{NatModel}", "Set-Theoretic Natural Number Model Predicate (NatModel, AST Constructor: TpSymbol (\"NatModel\", false, ...))", kind_unary_pred, sig_unary_pred,
    ("Unary predicate " ^ htCode ("NatModel(M) " ^ g_long_left_right_arrow ^ " ((" ^ g_empty_set ^ g_element_of ^ "M) " ^ g_logical_and ^ " " ^ g_for_all ^ "(n:Class)((n" ^ g_element_of ^ "M)" ^ g_rightwards_arrow ^ "((n" ^ g_union ^ "{n})" ^ g_element_of ^ "M)))") ^ " characterizing a set-theoretic model of natural numbers (Entry ") ^ ref_entry "def_natural_number_models" ^ ").",
    htPOpen ^ htStrongOpen ^ "Formal Conservative Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("NatModel(M) " ^ g_long_left_right_arrow ^ " ((" ^ g_empty_set ^ g_element_of ^ "M) " ^ g_logical_and ^ " " ^ g_for_all ^ "(n:Class)((n" ^ g_element_of ^ "M)" ^ g_rightwards_arrow ^ "((n" ^ g_union ^ "{n})" ^ g_element_of ^ "M)))") ^ ". Registered via " ^ htCode "KernelDefinitions" ^ "." ^ htPClose),
    ("NatModel(M) " ^ g_long_left_right_arrow ^ " ((" ^ g_empty_set ^ " " ^ g_element_of ^ " M) " ^ g_logical_and ^ " " ^ g_for_all ^ "(n:Class)((n " ^ g_element_of ^ " M) " ^ g_rightwards_arrow ^ " ((n " ^ g_union ^ " {n}) " ^ g_element_of ^ " M)))"),
    [rel_entry "def_natural_number_models", ("ind-pred.html", "Inductive Predicate Ind"), ("omega-const.html", ("Smallest Inductive Ordinal " ^ g_greek_small_omega ^ ""))]),

  ("ind-pred.html", "Ind", "\\mathrm{Ind}", "Successor-Inductive Class Predicate (Ind, AST Constructor: TpSymbol \"Ind\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Ind(X) " ^ g_long_left_right_arrow ^ " ((" ^ g_empty_set ^ g_element_of ^ "X) " ^ g_logical_and ^ " " ^ g_for_all ^ "(a:Class)((a" ^ g_element_of ^ "X)" ^ g_rightwards_arrow ^ "((a" ^ g_union ^ "{a})" ^ g_element_of ^ "X)))") ^ " expressing the narrowest Peano successor-inductive property (Entry ") ^ ref_entry "def_inductive_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Ind\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPInd" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   ("Ind(X) " ^ g_long_left_right_arrow ^ " ((" ^ g_empty_set ^ " " ^ g_element_of ^ " X) " ^ g_logical_and ^ " " ^ g_for_all ^ "(a:Class)((a " ^ g_element_of ^ " X) " ^ g_rightwards_arrow ^ " ((a " ^ g_union ^ " {a}) " ^ g_element_of ^ " X)))"),
   [rel_entry "def_inductive_class", ("omega-const.html", ("Smallest Inductive Ordinal " ^ g_greek_small_omega ^ ""))]),

  ("omega-const.html", g_greek_small_omega, "\\omega", ("Smallest Successor-Inductive Ordinal Constant (" ^ g_greek_small_omega ^ ", AST Constructor: CpSymbol \"Omega\")"), kind_constant, sig_constant,
   ("0-ary class constant " ^ htCode g_greek_small_omega ^ " defined as the intersection of all successor-inductive classes " ^ htCode "Q" ^ " (Entry ") ^ ref_entry "def_inductive_class" ^ ("), making " ^ htCode g_greek_small_omega ^ " both the smallest successor-inductive ordinal and the " ^ htCode g_subset_of_or_equal_to ^ "-minimal successor-inductive class."),
   (htP ("This constant takes no arguments.")),
   (g_for_all ^ "(x:Class)((x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ") " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(Q:Class)(Ind(Q) " ^ g_rightwards_arrow ^ " (x " ^ g_element_of ^ " Q)))"),
   [rel_entry "def_omega", rel_entry "axm_omega_is_set", ("ind-pred.html", "Inductive Predicate Ind")]),

  ("class-if-then-else.html", ("IF " ^ g_math_bold_small_psi ^ " THEN A ELSE B FI"), "\\mathrm{IF}\\;\\psi\\;\\mathrm{THEN}\\;A\\;\\mathrm{ELSE}\\;B\\;\\mathrm{FI}", "Class Conditional Functional Symbol (IF..THEN..ELSE..FI, AST Constructor: EIf)", "Functional Symbol (3-ary Mixfix Class Operator)", ("Bool/Fm " ^ g_multiplication_sign ^ " Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Class"),
   ("3-ary mixfix class conditional " ^ htCode ("IF " ^ g_math_bold_small_psi ^ " THEN A ELSE B FI") ^ " defined by class comprehension (Entry ") ^ ref_entry "def_class_conditional" ^ "). Clicking any of " ^ htCode "IF" ^ ", " ^ htCode "THEN" ^ ", " ^ htCode "ELSE" ^ ", or " ^ htCode "FI" ^ " navigates to this single symbol page.",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("EIf of (Truth_Expre sion * 'a_expre sion * 'a_expre sion)") ^ " in " ^ htCode ("'a expression") ^ " (" ^ htCode "typetheory.ML:562" ^ "). Takes 3 arguments: condition " ^ htCode (g_math_bold_small_psi ^ " : Fm/Bool") ^ ", true-branch " ^ htCode ("A : Class") ^ ", and false-branch " ^ htCode ("B : Class") ^ ".")),
   (g_math_left_white_square_bracket ^ "IF " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " THEN A ELSE B FI" ^ g_math_right_white_square_bracket ^ " = {" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ " | (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " " ^ g_logical_and ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ g_element_of ^ "A)) " ^ g_logical_or ^ " ((" ^ g_not_sign ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ g_element_of ^ "B))}"),
   [rel_entry "def_class_conditional", ("simple-if.html", "Polymorphic Conditional simple_if (Entry " ^ ref_entry "thm_simple_conditional_true" ^ ")"), ("conditionals-if-dep.html", "Dependent Conditional " ^ s_if_dep ^ " (Entry " ^ ref_entry "thm_dependent_conditional_true" ^ ")")]),

  ("simple-if.html", "simple_if", "\\mathrm{simple\\_if}", "Polymorphic Non-Dependent Conditional Functional Symbol (simple_if, AST Constructor: EIf)", "Functional Symbol (Polymorphic Conditional Operator)", ("(T : Type) " ^ g_multiplication_sign ^ " Bool " ^ g_multiplication_sign ^ " T " ^ g_multiplication_sign ^ " T " ^ g_rightwards_arrow ^ " T"),
   ("Polymorphic non-dependent conditional " ^ htCode ("simple_if(T" ^ g_latin_subscript_small_e ^ ", b, t" ^ g_subscript_one ^ ", t" ^ g_subscript_two ^ ")") ^ " returning " ^ htCode ("t" ^ g_subscript_one) ^ " when " ^ htCode ("b = " ^ g_down_tack) ^ " and " ^ htCode ("t" ^ g_subscript_two) ^ " when " ^ htCode ("b = " ^ g_up_tack) ^ " (Entry ") ^ ref_entry "thm_simple_conditional_true" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("EIf of (UCol * 'Truth_EXP * 'a * 'a)") ^ " in " ^ htCode "typetheory.ML:806" ^ ". Takes target type " ^ htCode ("T" ^ g_latin_subscript_small_e ^ " : Type") ^ ", boolean condition " ^ htCode ("b : Bool") ^ ", and branches " ^ htCode ("t" ^ g_subscript_one ^ ", t" ^ g_subscript_two ^ " : T" ^ g_latin_subscript_small_e) ^ ".")),
   ("(simple_if(T" ^ g_latin_subscript_small_e ^ ", " ^ g_down_tack ^ ", t" ^ g_subscript_one ^ ", t" ^ g_subscript_two ^ ") = t" ^ g_subscript_one ^ ") " ^ g_logical_and ^ " (simple_if(T" ^ g_latin_subscript_small_e ^ ", " ^ g_up_tack ^ ", t" ^ g_subscript_one ^ ", t" ^ g_subscript_two ^ ") = t" ^ g_subscript_two ^ ")"),
   [rel_entry "thm_simple_conditional_true", ("conditionals-if-dep.html", "Dependent Conditional " ^ s_if_dep ^ " (Entry " ^ ref_entry "thm_dependent_conditional_true" ^ ")")]),

  ("let-binder.html",
   "let x = t in e",
   "\\mathsf{let}\\;x = t\\;\\mathsf{in}\\;e",
   "Explicit let-binder (ELet)",
   "Binder (Explicit Let)",
   ("(x : Variable) " ^ g_multiplication_sign ^ " (t : Class.Expression) " ^ g_multiplication_sign ^ " (e : B.Expression) " ^ g_rightwards_arrow ^ " B.Expression"),
   (htCode ("let x = t in e") ^ " is a node of the syntax (" ^ htCode "ELet" ^ ", every sort) that binds " ^ htCode "x" ^ " to the value of " ^ htCode "t" ^ " in " ^ htCode "e" ^ "; " ^ htCode "x" ^ " is bound in " ^ htCode "e" ^ " and not in " ^ htCode "t" ^ ". The kernel rule " ^ htCode "ZetaAx" ^ " removes it: " ^ htCode ("(let x = t in " ^ g_math_bold_small_phi ^ ") " ^ g_left_right_arrow ^ " " ^ g_there_exists ^ "(x:Class)((x = t) " ^ g_logical_and ^ " " ^ g_math_bold_small_phi ^ ")") ^ " when " ^ htCode "x" ^ " is not free in " ^ htCode "t" ^ " (class version " ^ htCode "ZetaClassAx" ^ ")."),
   (htP ("Let binds a value, substitution changes the syntax. On object-level formulas they agree: " ^ htCode ("(let x = t in " ^ g_math_bold_small_phi ^ ") " ^ g_left_right_arrow ^ " " ^ g_math_bold_small_phi ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket) ^ " (derived theorem " ^ htCode "LetSubst.let_iff_subst" ^ "). The keywords " ^ htCode "let" ^ " and " ^ htCode "in" ^ " are parts of this one symbol.")),
   ("let x = " ^ g_empty_set ^ " in {x}"),
   [("where-let.html", ("Implicit Let " ^ g_math_bold_small_phi ^ " where x = t")),
    ("explicit-substitution.html", ("Explicit Substitution " ^ g_math_bold_small_alpha ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket)),
    ("binders.html", "Binders")]),
  ("fst-op.html", "fst", "\\mathrm{fst}", "Dependent Pair First Projection Functional Symbol (fst, Entry " ^ ref_entry "thm_sigma_model" ^ ")", "Functional Symbol (Unary Projection Operator)", (g_greek_cap_sigma ^ "(x:A), B(x) " ^ g_rightwards_arrow ^ " A"),
   ("First projection functional symbol " ^ htCode "fst(p)" ^ " for dependent pairs in " ^ htCode (g_greek_cap_sigma ^ "(x:A), B(x)") ^ "."),
   (htPOpen ^ htStrong ("SML AST Constructor:") ^ " Projection on dependent sum " ^ htCode g_greek_cap_sigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ") and Dunaev class-pair " ^ htCode "pr1" ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ")." ^ htPClose,
   "fst((a, b)) = a",
   [("sigma-binder.html", ("Dependent Sum " ^ g_greek_cap_sigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ")"), ("pr1-op.html", "Class-Pair First Projection pr1 (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ")")]),

  ("snd-op.html", "snd", "\\mathrm{snd}", "Dependent Pair Second Projection Functional Symbol (snd, Entry " ^ ref_entry "thm_sigma_model" ^ ")", "Functional Symbol (Unary Projection Operator)", ("p : " ^ g_greek_cap_sigma ^ "(x:A), B(x) " ^ g_rightwards_arrow ^ " B(fst(p))"),
   ("Second projection functional symbol " ^ htCode "snd(p)" ^ " for dependent pairs in " ^ htCode (g_greek_cap_sigma ^ "(x:A), B(x)") ^ "."),
   (htPOpen ^ htStrong ("SML AST Constructor:") ^ " Projection on dependent sum " ^ htCode g_greek_cap_sigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ") and Dunaev class-pair " ^ htCode "pr2" ^ " (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")." ^ htPClose,
   "snd((a, b)) = b",
   [("sigma-binder.html", ("Dependent Sum " ^ g_greek_cap_sigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ")"), ("pr2-op.html", "Class-Pair Second Projection pr2 (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")")]),

  ("turnstile-derivability.html", g_right_tack, "\\vdash", ("Formal Derivability Turnstile Predicate Symbol (" ^ g_right_tack ^ ", AST Constructor: TpHolds)"), "Predicate Symbol (Ternary Metatheoretic Derivability Judgment)", ("Stmt.Expression " ^ g_rightwards_arrow ^ " Fm   (Holds of a quoted statement, TpHolds)"),
   ("Ternary metatheoretic derivability predicate " ^ htCode ("(" ^ g_math_sans_serif_italic_cap_w ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")") ^ " asserting that syntactic formula " ^ htCode (g_math_bold_small_phi ^ " : Fm") ^ " is formally derivable in object theory " ^ htCode (g_math_sans_serif_italic_cap_w ^ " : Theory") ^ " from hypothesis context " ^ htCode (g_greek_cap_gamma ^ " : Ctx") ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:682" ^ "). Takes 3 arguments: theory " ^ htCode (g_math_sans_serif_italic_cap_w ^ " : Theory") ^ ", context " ^ htCode (g_greek_cap_gamma ^ " : Ctx") ^ ", and formula " ^ htCode (g_math_bold_small_phi ^ " : Fm") ^ ".")),
   ("(" ^ g_math_sans_serif_italic_cap_f ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_psi ^ ") " ^ g_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "axm_meta_instantiation", rel_entry "axm_meta_generalisation", rel_entry "axm_meta_conecessitation"]),

  ("fv-op.html", "FV", "\\mathrm{FV}", "Type-Qualified Free-Variables Metatheoretic Operator (Fm.FV, Ctx.FV, ClassTerm.FV, AST Constructor: CpFV / CpCtxFV)", "Functional Symbol (Metatheoretic Hygiene Operator)", ("A.Expression " ^ g_rightwards_arrow ^ " Class"),
   ("Type-qualified metatheoretic operator " ^ htCode ("Fm.FV(" ^ g_math_bold_small_psi ^ ")") ^ ", " ^ htCode ("Ctx.FV(" ^ g_greek_cap_gamma ^ ")") ^ ", " ^ htCode "ClassTerm.FV(k)" ^ " returning the class of encoded variable names occurring free in a syntactic expression (note: the binary predicate " ^ htCode ("Fm.IFV(v, " ^ g_math_bold_small_psi ^ ")") ^ " / " ^ htCode ("Ctx.IFV(v, " ^ g_greek_cap_gamma ^ ")") ^ " is preferred over " ^ htCode ("x " ^ g_element_of ^ " Fm.FV(" ^ g_math_bold_small_psi ^ ")") ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HC (CpFV of 'Large_Obj_Term_EXPRESSION)") ^ " and " ^ htCode ("HC (CpCtxFV of 'Ctx_EXPRESSION)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:599-600" ^ "). Operates strictly on syntactic expressions (metalevel 1 side conditions), never on semantic " ^ htCode "Class" ^ " or " ^ htCode "Bool" ^ ".")),
   ("Fm.FV(" ^ g_math_bold_small_psi ^ ") , Ctx.FV(" ^ g_greek_cap_gamma ^ ") , ClassTerm.FV(k)"),
   [rel_entry "def_class_conditional", rel_entry "axm_meta_generalisation", ("ifv-pred.html", "Binary Free-Variable Predicate IFV (Fm.IFV / Ctx.IFV)"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ifv-pred.html", "IFV", "\\mathrm{IFV}", "Binary Free-Variable Occurrence Predicate (Fm.IFV, Ctx.IFV, ClassTerm.IFV, AST Constructor: TpIFV / TpCtxIFV)", kind_side_condition, ("Variable " ^ g_multiplication_sign ^ " A.Expression " ^ g_rightwards_arrow ^ " Fm (= Bool.Expression; evaluates to Bool)"),
   ("Metalevel-1 type-qualified binary syntactic hygiene predicate " ^ htCode ("Fm.IFV(v, " ^ g_math_bold_small_psi ^ ")") ^ ", " ^ htCode ("Ctx.IFV(v, " ^ g_greek_cap_gamma ^ ")") ^ ", " ^ htCode ("ClassTerm.IFV(v, k)") ^ " taking two arguments and asserting that variable " ^ htCode "v" ^ " occurs free in the formula " ^ htCode g_math_bold_small_psi ^ ", context " ^ htCode g_greek_cap_gamma ^ ", or class term " ^ htCode "k" ^ " (used instead of " ^ htCode ("x " ^ g_element_of ^ " Fm.FV(" ^ g_math_bold_small_psi ^ ")") ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " Stage 1a: " ^ htCode ("TpIFV of ('Variable_EXPRESSION * 'TERM)") ^ " and " ^ htCode ("TpCtxIFV of ('Variable_EXPRESSION * 'VALUE)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:806-811" ^ "); Stage 1b: " ^ htCode "HPIFV" ^ " / " ^ htCode "HPCtxIFV" ^ "; Stage 1c: " ^ htCode "FIFV" ^ " / " ^ htCode ("FCtxIFV : Variable.Expression * Large.Term.Expression ==&gt; Fm") ^ " (" ^ htCode "02_globvars.ML:371-372" ^ ").")),
   ("(" ^ g_not_sign ^ "Fm.IFV(v, " ^ g_math_bold_small_psi ^ ")) , (" ^ g_not_sign ^ "Ctx.IFV(v, " ^ g_greek_cap_gamma ^ "))"),
   [rel_entry "def_class_conditional", rel_entry "axm_meta_generalisation", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ffi-pred.html", "FFI", "\\mathrm{FFI}", "Type-Qualified Free-For-Instantiation Hygiene Predicate (Fm.FFI, ClassTerm.FFI, AST Constructor: TpFFI)", kind_side_condition, ("X.Expression " ^ g_multiplication_sign ^ " Variable " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm (= Bool.Expression; evaluates to Bool)"),
   ("Metalevel-1 type-qualified syntactic hygiene predicate " ^ htCode ("Fm.FFI((t:X.Expression), x, " ^ g_math_bold_small_phi ^ ")") ^ " (qualified by " ^ htCode "Fm." ^ " when its 3rd surface argument is a formula, or " ^ htCode "ClassTerm.FFI" ^ " when its 3rd surface argument is a class term) asserting that no free variable of term expression " ^ htCode "t" ^ " becomes captured when substituted for free occurrences of variable " ^ htCode "x" ^ " in " ^ htCode g_math_bold_small_phi ^ "."),
   (htP (htStrong ("SML AST Constructor &amp; Argument Order:") ^ " Stage 1a: " ^ htCode ("TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:798" ^ "); Stage 1b: " ^ htCode ("HPFFI = HP o TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Truth.Expre") ^ "; Stage 1c: " ^ htCode ("FFFI = Fm_id o EInject o HPFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Fm") ^ " (" ^ htCode "02_globvars.ML:278,370" ^ "), together with the surface-order wrapper " ^ htCode ("FFFI_Term_Variable_Term_Truth_Expression (t, x, " ^ g_math_bold_small_phi ^ ") = FFFI (" ^ g_math_bold_small_phi ^ ", t, x)") ^ " (" ^ htCode "02_globvars.ML:414" ^ "). In the underlying constructor " ^ htCode ("TpFFI (" ^ g_math_bold_small_phi ^ ", t, x)") ^ ", the 3 tuple slots are " ^ htCode ("(where_in = " ^ g_math_bold_small_phi ^ ", with_what = t, instead_of = x)") ^ ", which the printer " ^ htCode "dStr" ^ " (" ^ htCode "03_printers.ML:2606" ^ ") projects to the 3-argument surface display " ^ htCode ("Fm.FFI((t:X.Expression), x, " ^ g_math_bold_small_phi ^ ")") ^ ".")),
   ("Fm.FFI((t:X.Expression), x, " ^ g_math_bold_small_phi ^ ")"),
   [rel_entry "rul_forall_instantiation", rel_entry "rul_exists_instantiation", rel_entry "axm_meta_class_comprehension", ("ifv-pred.html", "Binary Free-Variable Predicate IFV")]),

  ("nfv-pred.html", "NFV", "\\mathrm{NFV}", "Non-Free-Variable Hygiene Predicate (NFV, AST Constructor: NFV)", kind_side_condition, ("Type " ^ g_multiplication_sign ^ " Variable " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm (= Bool.Expression; evaluates to Bool)"),
   ("Metalevel-1 syntactic hygiene predicate " ^ htCode ("NFV(X, x, (" ^ g_math_bold_small_beta ^ ":Fm))") ^ " asserting that variable " ^ htCode "x" ^ " of sort " ^ htCode "X" ^ " does not occur free in formula " ^ htCode (g_math_bold_small_beta ^ " : Fm") ^ "."),
   htP ("The abstraction rules use the side condition " ^ htCode "NFV" ^ " to test whether a variable occurs free."),
   ("NFV(X, x, (" ^ g_math_bold_small_beta ^ ":Fm))"),
   [rel_entry "rul_forall_abstraction", rel_entry "rul_exists_abstraction", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("fresh-pred.html", "Fresh", "\\mathrm{Fresh}", "Variable Freshness Hygiene Predicate (Fresh)", kind_side_condition, ("Variable " ^ g_multiplication_sign ^ " A.Expression " ^ g_rightwards_arrow ^ " Bool"),
   "Metalevel-1 syntactic hygiene predicate asserting that a variable name does not occur in a given syntactic expression or context.",
   (htP (htStrong "Semantics:" ^ " Ensures absence of variable collisions when introducing fresh binder variables in metatheoretic rules.")),
   ("Fresh(v, " ^ g_math_bold_small_phi ^ ")"),
   [("fv-op.html", "Free Variables Operator FV"), ("nfv-pred.html", "Non-Free-Variable Guard NFV")]),

  ("variable-sort.html", "Variable", "\\mathsf{Variable}", "The sort of variables", "Metatheoretic AST Sorts", "Syntactic Sort (Variable Identifiers)",
   ("The syntactic sort " ^ htCode "Variable" ^ " of variable identifiers in the kernel AST. Distinct from " ^ htCode "Class" ^ " (semantic collections) and " ^ htCode "Class.Expression" ^ " (syntactic class terms)."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("OpConstructor UVariable") ^ " (" ^ htCode "TVariable" ^ ") in " ^ htCode "typetheory.ML" ^ ". A metavariable " ^ htCode ("v : Variable") ^ " is a " ^ htStrong ("variable-name variable") ^ " (or variable variable), whereas " ^ htCode ("x : Class") ^ " is a " ^ htStrong ("class variable") ^ ".")),
   "(x : Variable)",
   [("name-sort.html", "Syntactic Name Sort Name"), ("expression-sort.html", "Syntactic Expression Functor .Expression"), ("variables.html", "Alphabet Variables Reference")]),

  ("expression-sort.html", "Expression", "\\mathsf{Expression}", "The expressions of a sort (A.Expression)", "Metatheoretic AST Sorts", ("Sort Constructor (A " ^ g_rightwards_arrow ^ " A.Expression)"),
   ("Postfix sort constructor " ^ htCode "A.Expression" ^ " mapping any semantic sort " ^ htCode "A" ^ " (such as " ^ htCode "Class" ^ ", " ^ htCode "Bool" ^ ", " ^ htCode "Ctx" ^ ") to the syntactic sort of its AST expressions (e.g., " ^ htCode "Class.Expression" ^ ", " ^ htCode ("Bool.Expression = Fm") ^ ")."),
   (htP (htStrong ("SML AST Representation:") ^ " Enforces the off-by-one metalevel invariant between semantic values (" ^ htCode "A" ^ ") and checkable syntactic AST expressions (" ^ htCode "A.Expression" ^ ").")),
   "(t : X.Expression)",
   [("variable-sort.html", "Variable Sort Variable"), ("fm-sort.html", "Formula Sort Fm (= Bool.Expression)"), ("quotation.html", ("Quotation Brackets " ^ g_single_left_pointing_angle_quotation_mark ^ "..." ^ g_single_right_pointing_angle_quotation_mark))]),

  ("name-sort.html", "Name", "\\mathsf{Name}", "The sort of variable names", "Metatheoretic AST Sorts", "Syntactic Sort (Raw Variable Names)",
   ("The underlying syntactic sort " ^ htCode "Name" ^ " of variable name tokens lifted into " ^ htCode "Variable" ^ " via " ^ htCode "IVariable_t" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "TName" ^ " / " ^ htCode "IName_Expre" ^ " in " ^ htCode "typetheory.ML" ^ ". Used in judgments such as " ^ htCode ("(x : Name)") ^ " in " ^ htCode "axm_class_comprehension" ^ ".")),
   ("[(x : Name), (" ^ g_math_bold_small_phi ^ " : Fm)]"),
   [rel_entry "axm_class_comprehension", ("variable-sort.html", "Variable Sort Variable")]),

  ("bool-sort.html", "Bool", "\\mathsf{Bool}", "Semantic Truth-Value Type (Bool, Constructor: UTruth)", "Conglomerate Types &amp; Sorts", "Semantic Type (2-Element Truth-Value Conglomerate)",
   ("The semantic truth-value type " ^ htCode "Bool" ^ " inhabited by truth values (" ^ htCode g_down_tack ^ ", " ^ htCode g_up_tack ^ "), distinct from the syntactic formula sort " ^ htCode ("Fm = Bool.Expression") ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("OpConstructor UTruth") ^ " (" ^ htCode "TTruth" ^ ") in " ^ htCode "typetheory.ML" ^ ". Because " ^ htCode "Bool" ^ " is a semantic type, it cannot contain free or bound variables; Greek formula metavariables always have sort " ^ htCode ("Fm = Bool.Expression") ^ ".")),
   (g_for_all ^ "(b : Bool)((b = " ^ g_down_tack ^ ") " ^ g_logical_or ^ " (b = " ^ g_up_tack ^ "))"),
   [rel_entry "thm_simple_conditional_true", rel_entry "thm_dependent_conditional_true", ("fm-sort.html", "Syntactic Formula Sort Fm")]),

  ("prop-sort.html", "Prop", "\\mathsf{Prop}", ("Propositions-as-Types Universe (Prop, " ^ nameMKTD3 ^ "-system)"), "Conglomerate Types &amp; Sorts", ("Type Universe (" ^ nameMKTD3 ^ "-system Propositions-as-Types)"),
   ("The propositions-as-types universe " ^ htCode "Prop" ^ (" in " ^ nameMKTD3 ^ "-system, where each proposition ") ^ htCode ("A : Prop") ^ " is a type whose inhabitants are proof terms " ^ htCode ("p : A") ^ "."),
   (htP (htStrong "Semantics:" ^ (" In " ^ nameMKTD3 ^ "-system (") ^ htCode "nbg_compiler.ML" ^ "), logical connectives and quantifiers construct dependent types in " ^ htCode "Prop" ^ ".")),
   (g_greek_cap_pi ^ "(A : Prop), A " ^ g_rightwards_arrow ^ " A"),
   [("bool-sort.html", "Semantic Truth-Value Type Bool"), ("fm-sort.html", "Syntactic Formula Sort Fm"), ("prf-sort.html", "Proof Sort Prf")]),

  ("lcewip-sort.html", "Term", "\\mathsf{Term}", "The sort of terms", "Metatheoretic AST Sorts", "Polymorphic Term Sort (Constructors: UTerm / TTerm_Expression / OpWoInPr)",
   ("Polymorphic metatheoretic term sort " ^ htCode "Term" ^ " (and its stored syntactic expression sort " ^ htCode "Term.Expression" ^ ", formerly placeholder " ^ htCode "LCEWIP" ^ ") for general large term expressions in " ^ htCode "newchecker.ML" ^ " (such as " ^ htCode "[t@Term.Expression]" ^ " in quantifier instantiation schemas)."),
   (htP (htStrong ("SML AST Representation:") ^ " Represented by " ^ htCode "UTerm" ^ " (" ^ htCode ("TTerm = hugf UTerm") ^ ", " ^ htCode ("TTerm_Expression = addexpr TTerm") ^ ") and " ^ htCode "Large.Term.Expression" ^ " in " ^ htCode "typetheory.ML" ^ " and " ^ htCode "03_printers.ML" ^ ".")),
   "Term.Expression",
   [("expression-sort.html", "Parameterized Expression Sort .Expression"), ("type-sort.html", "Sort of all types Type"), ("class-type.html", "Default Type Class")]),

  ("empty-list-const.html", "[]", "[\\,]", "Empty Hypothesis Context ([])", "Metatheoretic &amp; Structural Constant", "Ctx",
   ("Denotes the empty hypothesis context " ^ htCode ("[] : Ctx") ^ " in sequent judgments " ^ htCode ("(" ^ g_math_sans_serif_italic_cap_w ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")") ^ " . It is never a class: the empty Dunaev class list is written " ^ htCode "nil" ^ " (= " ^ g_empty_set ^ ", Entry ") ^ ref_entry "def_class_lists" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("XCtx []") ^ " in " ^ htCode "Ctx_p" ^ " (" ^ htCode "typetheory.ML" ^ ").")),
   ("(" ^ g_math_sans_serif_italic_cap_f ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_psi ^ ") " ^ g_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "def_class_lists", ("ctx-sort.html", "Context Sort Ctx")]),

  ("model-const.html", "Model", "\\mathsf{Model}", "Inner Set Model Constant (Model)", ("Metatheory Notation (book; not a symbol of the " ^ nameMKTD1 ^ " or " ^ nameMKTD3 ^ " language)"), "Class",
   "Constant denoting a set model of the base theory constructed in metatheoretic consistency and reflection theorems.",
   (htP (htStrong "Semantics:" ^ " Used in metatheoretic reflection and consistency entries.")),
   "Model",
   [rel_entry "rul_soundness_of_full_theory", ("theory-sort.html", "Theory Sort Theory")]),

  ("numeral-0.html", "0", "0", ("Von Neumann Ordinal Numeral Zero (0 = " ^ g_empty_set ^ ")"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal zero " ^ htCode ("0 = " ^ g_empty_set) ^ ", base element of " ^ htCode g_greek_small_omega ^ " and initial index in Dunaev class-list marking (Entry ") ^ ref_entry "def_natural_number_models" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("0 = " ^ g_empty_set) ^ "." ^ htPClose),
   ("0 = " ^ g_empty_set),
   [rel_entry "def_natural_number_models", ("emptyset-const.html", ("Empty Set " ^ g_empty_set)), ("numeral-1.html", "Ordinal Numeral 1")]),

  ("numeral-1.html", "1", "1", ("Von Neumann Ordinal Numeral One (1 = 0 " ^ g_union ^ " {0})"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal one " ^ htCode ("1 = 0 " ^ g_union ^ " {0} = {" ^ g_empty_set ^ "}") ^ ", used as the first-component tag index in Dunaev ordered pairs " ^ htCode "pr1" ^ " (Entries ") ^ ref_entry "def_natural_number_models" ^ ", " ^ ref_entry "def_dunaev_ordered_pair" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("1 = 0 " ^ g_union ^ " {0}") ^ "." ^ htPClose),
   ("1 = 0 " ^ g_union ^ " {0}"),
   [rel_entry "def_natural_number_models", rel_entry "def_dunaev_ordered_pair", ("numeral-0.html", "Ordinal Numeral 0"), ("numeral-2.html", "Ordinal Numeral 2")]),

  ("numeral-2.html", "2", "2", ("Von Neumann Ordinal Numeral Two (2 = 1 " ^ g_union ^ " {1})"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal two " ^ htCode ("2 = 1 " ^ g_union ^ " {1} = {0, 1}") ^ ", used as the second-component tag index in Dunaev ordered pairs " ^ htCode "pr2" ^ " (Entries ") ^ ref_entry "def_natural_number_models" ^ ", " ^ ref_entry "def_dunaev_ordered_pair" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("2 = 1 " ^ g_union ^ " {1}") ^ "." ^ htPClose),
   ("2 = 1 " ^ g_union ^ " {1}"),
   [rel_entry "def_natural_number_models", rel_entry "def_dunaev_ordered_pair", ("numeral-1.html", "Ordinal Numeral 1"), ("numeral-3.html", "Ordinal Numeral 3")]),

  ("numeral-3.html", "3", "3", ("Von Neumann Ordinal Numeral Three (3 = 2 " ^ g_union ^ " {2})"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal three " ^ htCode ("3 = 2 " ^ g_union ^ " {2} = {0, 1, 2}") ^ " (Entry ") ^ ref_entry "def_natural_number_models" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("3 = 2 " ^ g_union ^ " {2}") ^ "." ^ htPClose),
   ("3 = 2 " ^ g_union ^ " {2}"),
   [rel_entry "def_natural_number_models", ("numeral-2.html", "Ordinal Numeral 2"), ("omega-const.html", ("Smallest Inductive Ordinal " ^ g_greek_small_omega))]),

  ("theory-tau.html", g_math_sans_serif_italic_cap_t, "\\mathcal{T}", ("Recursively Enumerable Base Object Theory Constant (" ^ g_math_sans_serif_italic_cap_t ^ ", Tau)"), "Metatheoretic Theory Constant", "Theory",
   ("Constant " ^ htCode (g_math_sans_serif_italic_cap_t ^ " : Theory") ^ " denoting the recursively enumerable base object theory, subtheory of the non-r.e. theory of the intended model " ^ htCode g_math_sans_serif_italic_cap_f ^ "."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "Tau" ^ " in " ^ htCode "Theory_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Governed by Entry " ^ ref_entry "stm_base_subtheory_of_full" ^ "."),
   ("(" ^ g_math_sans_serif_italic_cap_t ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ") " ^ g_rightwards_arrow ^ " (" ^ g_math_sans_serif_italic_cap_f ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")"),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "stm_base_subtheory_of_full", ("theory-fau.html", ("Full Theory " ^ g_math_sans_serif_italic_cap_f)), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-fau.html", g_math_sans_serif_italic_cap_f, "\\mathcal{F}", ("Theory of the Intended Model, Constant (" ^ g_math_sans_serif_italic_cap_f ^ ", Fau)"), "Metatheoretic Theory Constant", "Theory",
   ("Constant " ^ htCode (g_math_sans_serif_italic_cap_f ^ " : Theory") ^ " denoting the non-r.e. theory of the intended model satisfying reflection " ^ htCode ("(" ^ g_math_sans_serif_italic_cap_f ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_psi ^ ") " ^ g_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket) ^ "."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "Fau" ^ " in " ^ htCode "Theory_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Governed by Entry " ^ ref_entry "rul_soundness_of_full_theory" ^ "."),
   ("(" ^ g_math_sans_serif_italic_cap_f ^ ", [] " ^ g_right_tack ^ " " ^ g_math_bold_small_psi ^ ") " ^ g_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "axm_meta_conecessitation", ("theory-tau.html", ("Base Theory " ^ g_math_sans_serif_italic_cap_t)), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-eau.html", g_math_sans_serif_italic_cap_e, "\\mathcal{E}", ("Unspecified Elementary Metatheory Constant (" ^ g_math_sans_serif_italic_cap_e ^ ", Eau)"), "Metatheoretic Theory Constant", "Theory",
   ("Constant " ^ htCode (g_math_sans_serif_italic_cap_e ^ " : Theory") ^ " denoting the unspecified elementary metatheory ranging over " ^ htCode ("{I" ^ g_greek_cap_sigma ^ g_subscript_one ^ ", PA, " ^ g_math_sans_serif_italic_cap_t ^ ", NBG, MK}") ^ ". Earlier formulations of entries 5.01 thm_loeb and 5.02 thm_second_incompleteness used this constant. The current entries are unchecked postulates stated in " ^ htCode g_math_sans_serif_italic_cap_f ^ "."),
   htP ("The theory constant is represented by " ^ htCode "Eau" ^ ". The current index statements can be read on their individual pages."),
   (g_math_sans_serif_italic_cap_e ^ " " ^ g_element_of ^ " {I" ^ g_greek_cap_sigma ^ g_subscript_one ^ ", PA, " ^ g_math_sans_serif_italic_cap_t ^ ", NBG, MK}"),
   [("../proofs/thm_loeb.html", "Current statement of entry 5.01 thm_loeb"),
    ("../proofs/thm_second_incompleteness.html", "Current statement of entry 5.02 thm_second_incompleteness"), ("theory-tau.html", ("Base Theory " ^ g_math_sans_serif_italic_cap_t)), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-wau.html", g_math_sans_serif_italic_cap_w, "\\mathcal{W}", ("Schematic Formal Theory Variable (" ^ g_math_sans_serif_italic_cap_w ^ ", Wau)"), "Metatheoretic Theory Variable", "Theory",
   ("Schematic variable " ^ htCode (g_math_sans_serif_italic_cap_w ^ " : Theory") ^ " ranging over formal theories in metatheoretic inference rules and sequent judgments " ^ htCode ("(" ^ g_math_sans_serif_italic_cap_w ^ ", G " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")") ^ "."),
   (htP (htStrong ("SML AST Representation:") ^ " Theory metavariable " ^ htCode ("vW : Theory.Expression") ^ " in " ^ htCode "foundations.ML" ^ ".")),
   (g_for_all ^ "(" ^ g_math_sans_serif_italic_cap_w ^ " : Theory)" ^ g_for_all ^ "(G : Ctx.Expression)" ^ g_for_all ^ "(" ^ g_math_bold_small_phi ^ " : Fm)((" ^ g_math_sans_serif_italic_cap_w ^ ", G " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ") " ^ g_long_rightwards_arrow ^ " (" ^ g_math_sans_serif_italic_cap_w ^ ", G " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ "))"),
   [rel_entry "axm_meta_instantiation", rel_entry "axm_meta_generalisation", ("theory-sort.html", "Theory Sort Theory")]),

  ("ordered-pair.html", "opairK(a, b)", "\\mathrm{opairK}(a, b)", "Kuratowski Set-Level Ordered Pair Functional Symbol (opairK, Entry " ^ ref_entry "def_kuratowski_pair" ^ ")", kind_binary_op, sig_binary_op,
   "Binary functional symbol " ^ htCode ("opairK(a, b) = {{a, a}, {a, b}}") ^ " defining the classical Kuratowski set-level ordered pair (Entry " ^ ref_entry "def_kuratowski_pair" ^ "), contrasted with the 3-layer marker-tagged Dunaev class pair " ^ htCode ("(A, B)") ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ").",
   (htPOpen ^ htStrong ("SML AST Constructor &amp; Syntactic Type:") ^ " Binary functional symbol of syntactic formation signature " ^ htCode ("Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression") ^ " (and semantic interpretation type " ^ htCode ("Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Class") ^ ") defined in Entry ") ^ ref_entry "def_kuratowski_pair" ^ (" (" ^ htCode ("3.51 def_kuratowski_pair") ^ "). While " ^ htCode ("opairK(a, b) = {{a, a}, {a, b}}") ^ " is injective when " ^ htCode ("(a set) " ^ g_logical_and ^ " (b set)") ^ ", it collapses on proper classes (since " ^ htCode ("{V} = " ^ g_empty_set) ^ "); therefore Obelisk uses the 3-layer marker-tagged Dunaev ordered pair " ^ htCode ("(A, B)") ^ " (" ^ htAA [htAttr "href" "opair-op.html", htAttr "class" "sym-link"] (htCode "symbols/opair-op.html") ^ ", Entry ") ^ ref_entry "def_dunaev_ordered_pair" ^ ") for general class pairs and relations." ^ htPClose,
   (g_for_all ^ "(a:Class)" ^ g_for_all ^ "(b:Class)(opairK(a, b) = {{a, a}, {a, b}})"),
   [rel_entry "def_kuratowski_pair", rel_entry "def_dunaev_ordered_pair", ("opair-op.html", "Dunaev Ordered Class-Pair (A, B)"), ("upair-op.html", "Unordered Pair {a, b}")]),

  ("definitional-eq.html", g_identical_to, "\\equiv", ("Definitional / Syntactic Identity Symbol (" ^ g_identical_to ^ ")"), ("Metatheory Notation (book; not a symbol of the " ^ nameMKTD1 ^ " or " ^ nameMKTD3 ^ " language)"), "Syntactic / Definitional Equivalence",
   ("Denotes definitional identity or syntactic abbreviation " ^ htCode ("M " ^ g_identical_to ^ " N") ^ (", distinct from " ^ nameMKTD1 ^ " extensional equality ") ^ htCode ("X = Y") ^ " (" ^ htAA [htAttr "href" "eq-pred.html", htAttr "class" "sym-link"] (htCode "symbols/eq-pred.html") ^ ")."),
   (htP (htStrong "Semantics:" ^ " Asserts that two expressions are definitionally or syntactically identical.")),
   ("Fm " ^ g_identical_to ^ " Bool.Expression"),
   [("eq-pred.html", "Extensional Equality ="), ("iff-conn.html", ("Logical Equivalence " ^ g_long_left_right_arrow ^ " (TpIff)"))]),

  ("limit-ord-pred.html", "LimitOrd", "\\mathrm{LimitOrd}", "Nonzero Limit Ordinal Predicate Symbol (LimitOrd)", kind_unary_pred, sig_unary_pred,
   ("Asserts that class " ^ htCode "A" ^ " is a nonzero limit ordinal: " ^ htCode ("Ord(A) " ^ g_logical_and ^ " (" ^ g_empty_set ^ " " ^ g_element_of ^ " A) " ^ g_logical_and ^ " " ^ g_for_all ^ "(B:Class)((B " ^ g_element_of ^ " A) " ^ g_long_rightwards_arrow ^ " ((B " ^ g_union ^ " {B}) " ^ g_element_of ^ " A))") ^ " (Entry ") ^ ref_entry "def_limit_ordinal" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_limit_ordinal" ^ "):") ^ " Certified via " ^ htCode "def_limit_ord_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("LimitOrd(A) " ^ g_long_left_right_arrow ^ " (Ord(A) " ^ g_logical_and ^ " ((" ^ g_empty_set ^ " " ^ g_element_of ^ " A) " ^ g_logical_and ^ " " ^ g_for_all ^ "(B:Class)((B " ^ g_element_of ^ " A) " ^ g_long_rightwards_arrow ^ " ((B " ^ g_union ^ " {B}) " ^ g_element_of ^ " A))))"),
   [rel_entry "def_limit_ordinal", rel_entry "thm_universe_inter_on_is_limit_ordinal", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("indexed-union-closed-pred.html", "IndexedUnionClosed", "\\mathrm{IndexedUnionClosed}", "Indexed-Union Closure Predicate Symbol (IndexedUnionClosed)", kind_unary_pred, sig_unary_pred,
   "Asserts that class " ^ htCode "U" ^ " is closed under unions of families indexed by elements of " ^ htCode "U" ^ " (Entry " ^ ref_entry "def_indexed_union_closed" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_indexed_union_closed" ^ "):") ^ " Certified via " ^ htCode "def_indexed_union_closed_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("IndexedUnionClosed(U) " ^ g_rightwards_arrow ^ " " ^ g_for_all ^ "(x:Class)((x " ^ g_element_of ^ " U) " ^ g_rightwards_arrow ^ " (" ^ g_n_ary_union ^ "(x) " ^ g_element_of ^ " U))"),
   [rel_entry "def_indexed_union_closed", rel_entry "thm_universe_union_closed_from_indexed_union", ("class-universe-pred.html", "Class-universe predicate")]),

  ("v-stage-laws-pred.html", "VStageLaws", "\\mathrm{VStageLaws}", "Von Neumann Cumulative Hierarchy Stage Laws Predicate (VStageLaws)", kind_unary_pred, sig_unary_pred,
   ("For a candidate class " ^ htCode "V" ^ ", this predicate states the base, successor and limit equations of the cumulative hierarchy, and requires every ordinal to be zero, a successor or a limit (Entry ") ^ ref_entry "def_von_neumann_stage_laws" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_von_neumann_stage_laws" ^ "):") ^ " Certified via " ^ htCode "def_v_stage_laws_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("VStageLaws(V) " ^ g_rightwards_arrow ^ " (V(" ^ g_empty_set ^ ") = " ^ g_empty_set ^ ")"),
   [rel_entry "def_von_neumann_stage_laws", rel_entry "def_von_neumann_stage_graph", ("v-stage-graph-const.html", "Canonical Hierarchy Graph VStageGraph")]),

  ("v-stage-graph-const.html", "VStageGraph", "\\mathrm{VStageGraph}", "Canonical Von Neumann Cumulative Hierarchy Graph Constant (VStageGraph)", kind_constant, sig_constant,
   ("Canonical class graph of the von Neumann cumulative hierarchy " ^ htCode ("V_" ^ g_greek_small_alpha) ^ ", defined as " ^ htCode ("{z : Class | forall (V : Class), ((V class-function) " ^ g_logical_and ^ " VStageLaws(V)) --> z in V}") ^ " (Entry ") ^ ref_entry "def_von_neumann_stage_graph" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_von_neumann_stage_graph" ^ "):") ^ " Certified via " ^ htCode "def_v_stage_graph_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("VStageGraph = " ^ "{z : Class | forall (V : Class), ((V class-function) " ^ g_logical_and ^ " VStageLaws(V)) --> z in V}"),
   [rel_entry "def_von_neumann_stage_graph", rel_entry "thm_universe_eq_von_neumann_stage_inter_on", ("v-stage-laws-pred.html", "Stage Laws VStageLaws")]),

  ("set-rank-laws-pred.html", "SetRankLaws", "\\mathrm{SetRankLaws}", "Mirimanoff-Von Neumann Set Rank Laws Predicate (SetRankLaws)", kind_binary_rel, sig_binary_rel,
   "Characterizes the Mirimanoff-von Neumann set rank operator graph " ^ htCode "R" ^ " relative to cumulative hierarchy graph " ^ htCode "V" ^ " (Entry " ^ ref_entry "def_set_rank_laws" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_set_rank_laws" ^ "):") ^ " Certified via " ^ htCode "def_rank_laws_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   "SetRankLaws(R, V)",
   [rel_entry "def_set_rank_laws", rel_entry "def_set_rank_graph", ("set-rank-graph-const.html", "Canonical Rank Graph SetRankGraph")]),

  ("set-rank-graph-const.html", "SetRankGraph", "\\mathrm{SetRankGraph}", "Canonical Mirimanoff-Von Neumann Set Rank Graph Constant (SetRankGraph)", kind_constant, sig_constant,
   ("Canonical class graph of the Mirimanoff-von Neumann set rank operator, defined as " ^ htCode ("{z : Class | forall (R : Class), ((R class-function) " ^ g_logical_and ^ " SetRankLaws(R, VStageGraph)) --> z in R}") ^ " (Entry ") ^ ref_entry "def_set_rank_graph" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_set_rank_graph" ^ "):") ^ " Certified via " ^ htCode "def_rank_graph_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("SetRankGraph = " ^ "{z : Class | forall (R : Class), ((R class-function) " ^ g_logical_and ^ " SetRankLaws(R, VStageGraph)) --> z in R}"),
   [rel_entry "def_set_rank_graph", rel_entry "thm_universe_sub_von_neumann_stage", ("set-rank-laws-pred.html", "Rank Laws SetRankLaws")]),

  ("restrict-op.html", "Restrict", "\\mathrm{Restrict}", "Domain Restriction Operator on Class Relations and Functions (Restrict)", kind_binary_op, sig_binary_op,
   ("Restricts a class relation or function " ^ htCode "F" ^ " to pairs whose first Dunaev projection belongs to domain class " ^ htCode "A" ^ ": " ^ htCode ("Restrict(F, A) = {z : Class | (z " ^ g_element_of ^ " F) " ^ g_logical_and ^ " (pr1(z) " ^ g_element_of ^ " A)}") ^ " (Entry ") ^ ref_entry "def_domain_restriction" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_domain_restriction" ^ ("):" ^ htStrongClose ^ " Certified via " ^ htCode "def_domain_restriction_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ (". In NBG / " ^ nameMKTD1 ^ "-theory, when ") ^ htCode "F" ^ " is a class-function on " ^ htCode "On" ^ " and " ^ htCode (g_greek_small_alpha ^ " " ^ g_element_of ^ " On") ^ ", " ^ htCode ("Restrict(F, " ^ g_greek_small_alpha ^ ") = F " ^ g_upwards_harpoon_with_barb_rightwards ^ " " ^ g_greek_small_alpha) ^ " is a set by Replacement/Separation and equals " ^ htCode ("Restrict(g_" ^ g_greek_small_alpha ^ ", " ^ g_greek_small_alpha ^ ")") ^ " for the ordinal approximation " ^ htCode ("g_" ^ g_greek_small_alpha) ^ "." ^ htPClose),
   ("Restrict(F, A) = {z : Class | (z " ^ g_element_of ^ " F) " ^ g_logical_and ^ " (pr1(z) " ^ g_element_of ^ " A)}"),
   [rel_entry "def_domain_restriction", rel_entry "def_transfinite_approximation", rel_entry "thm_transfinite_recursion_equation", ("pr1-op.html", "First Projection pr1"), ("dom-op.html", "Domain Operator Dom")]),

  ("transfinite-approx-pred.html", "TransfiniteApprox", "\\mathrm{TransfiniteApprox}", "Transfinite Recursion Ordinal Approximation Predicate (TransfiniteApprox)", kind_binary_rel, sig_binary_rel,
   ("Asserts that " ^ htCode "g" ^ " is a set-sized function with ordinal domain " ^ htCode ("Dom(g) " ^ g_element_of ^ " On") ^ " satisfying the transfinite step equation " ^ htCode ("g(B) = G(Restrict(g, B))") ^ " for all " ^ htCode ("B " ^ g_element_of ^ " Dom(g)") ^ " (Entry ") ^ ref_entry "def_transfinite_approximation" ^ ").",
   htPOpen ^ htStrong ("Formal Definition (" ^ ref_entry "def_transfinite_approximation" ^ "):") ^ " Certified via " ^ htCode "def_transfinite_approx_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". Because " ^ htCode ("(g function)") ^ " implies " ^ htCode ("(g set)") ^ " (Entry " ^ ref_entry "def_set_function" ^ ("), predicative comprehension in NBG forms the class " ^ htCode (g_math_script_cap_a ^ "(G) = {g : Class | TransfiniteApprox(G, g)}") ^ " of all approximations (proved in " ^ htCode "thm_approx_is_set" ^ " and " ^ htCode "thm_in_approx_class_iff" ^ ")." ^ htPClose),
   ("TransfiniteApprox(G, g) " ^ g_long_left_right_arrow ^ " ((g function) " ^ g_logical_and ^ " ((Dom(g) " ^ g_element_of ^ " On) " ^ g_logical_and ^ " " ^ g_for_all ^ "(B:Class)" ^ g_for_all ^ "(X:Class)(((B " ^ g_element_of ^ " Dom(g)) " ^ g_logical_and ^ " (X = Restrict(g, B))) " ^ g_rightwards_arrow ^ " (g(B) = G(X)))))"),
   [rel_entry "def_transfinite_approximation", rel_entry "def_transfinite_recursion_graph", rel_entry "thm_transfinite_approx_coherence", ("restrict-op.html", "Domain Restriction Restrict"), ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec")]),

  ("transfinite-rec-op.html", "TransfiniteRec", "\\mathrm{TransfiniteRec}", "Canonical Transfinite Recursion Class-Function Graph Operator (TransfiniteRec)", kind_unary_op, sig_unary_op,
   ("Constructs the global transfinite recursion class-function " ^ htCode ("F = TransfiniteRec(G) = " ^ g_n_ary_union ^ "{g : Class | TransfiniteApprox(G, g)}") ^ " on " ^ htCode "On" ^ " for generator class-function " ^ htCode "G" ^ " (Entry ") ^ ref_entry "def_transfinite_recursion_graph" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_transfinite_recursion_graph" ^ "):") ^ " Certified via " ^ htCode "def_transfinite_rec_graph_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". By Step 1 coherence (" ^ ref_entry "thm_transfinite_approx_coherence" ^ ") and Step 2/3 union inclusion (" ^ ref_entry "thm_transfinite_recursion_equation" ^ ("), " ^ htCode ("F = TransfiniteRec(G)") ^ " is the unique class-function on " ^ htCode "On" ^ " satisfying " ^ htCode ("F(A) = G(Restrict(F, A))") ^ " for all " ^ htCode ("A " ^ g_element_of ^ " On") ^ " (") ^ ref_entry "thm_transfinite_recursion_uniqueness" ^ ")."),
   ("TransfiniteRec(G) = " ^ g_n_ary_union ^ "{g : Class | TransfiniteApprox(G, g)}"),
   [rel_entry "def_transfinite_recursion_graph", rel_entry "thm_transfinite_recursion_equation", rel_entry "thm_transfinite_recursion_uniqueness", ("transfinite-approx-pred.html", "Approximation Predicate TransfiniteApprox"), ("restrict-op.html", "Domain Restriction Restrict")]),

  ("von-neumann-step-g-op.html", "VonNeumannStepG", "\\mathrm{VonNeumannStepG}", "Von Neumann Cumulative Hierarchy Transfinite Step Generator (VonNeumannStepG)", kind_unary_op, sig_unary_op,
   ("Maps any set-sized function " ^ htCode "f" ^ " to " ^ htCode ("VonNeumannStepG(f) = " ^ g_n_ary_union ^ "{Y : Class | " ^ g_there_exists ^ "(B:Class)((B " ^ g_element_of ^ " Dom(f)) " ^ g_logical_and ^ " (Y = " ^ g_math_script_cap_p ^ "(f(B))))}") ^ ", generating the von Neumann cumulative hierarchy " ^ htCode ("V_A = " ^ g_n_ary_union ^ "_{B " ^ g_element_of ^ " A} " ^ g_math_script_cap_p ^ "(V_B)") ^ " via transfinite recursion on " ^ htCode "On" ^ " (Entries ") ^ ref_entry "def_von_neumann_step_generator" ^ " and " ^ ref_entry "thm_von_neumann_hierarchy_by_transfinite_recursion" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_von_neumann_step_generator" ^ ("):" ^ htStrongClose ^ " Certified via " ^ htCode "def_von_neumann_step_g_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". When " ^ htCode ("Dom(f) = " ^ g_empty_set) ^ ", " ^ htCode ("VonNeumannStepG(f) = " ^ g_empty_set) ^ " (proved in " ^ htCode "thm_von_neumann_step_g_empty" ^ "), yielding base stage " ^ htCode ("V_0 = " ^ g_empty_set) ^ ", successor stage " ^ htCode ("V_{A+1} = " ^ g_math_script_cap_p ^ "(V_A)") ^ ", and limit stage " ^ htCode ("V_" ^ g_greek_small_lamda ^ " = " ^ g_n_ary_union ^ "_{B " ^ g_element_of ^ " " ^ g_greek_small_lamda ^ "} V_B") ^ "." ^ htPClose),
   ("VonNeumannStepG(f) = " ^ g_n_ary_union ^ "{Y : Class | " ^ g_there_exists ^ "(B:Class)((B " ^ g_element_of ^ " Dom(f)) " ^ g_logical_and ^ " (Y = " ^ g_math_script_cap_p ^ "(f(B))))}"),
   [rel_entry "def_von_neumann_step_generator", rel_entry "thm_von_neumann_hierarchy_by_transfinite_recursion", rel_entry "def_von_neumann_stage_laws", ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec"), ("power-op.html", ("Powerclass Operator " ^ g_math_script_cap_p))]),

  ("arrow-op.html", "Arrow", "\\mathrm{Arrow}", "Function Space Arrow(A, X) (Entry " ^ ref_entry "def_function_space" ^ ")", kind_binary_op, sig_binary_op,
   ("The class of set functions from " ^ htCode "A" ^ " to " ^ htCode "X" ^ ": sets of pairs " ^ htCode "(u, v)" ^ " with " ^ htCode ("u " ^ g_element_of ^ " A") ^ " and " ^ htCode ("v " ^ g_element_of ^ " X") ^ " that give every element of " ^ htCode "A" ^ " exactly one value (Entry ") ^ ref_entry "def_function_space" ^ "). The non-dependent case of " ^ htCode (g_greek_cap_pi ^ "(B)") ^ "; used for the subtrees of a W-type node.",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_arrow_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"Arrow\", ...))" ^ ")."),
   ("Arrow(A, X) = {f | (every element of f is a pair (u, v) with u " ^ g_element_of ^ " A and v " ^ g_element_of ^ " X) " ^ g_logical_and ^ " (f gives every u " ^ g_element_of ^ " A exactly one value)}"),
   [rel_entry "def_function_space", rel_entry "def_w_closed", ("pi-binder.html", ("Dependent Product " ^ g_greek_cap_pi))]),

  ("w-closed-pred.html", "WClosed", "\\mathrm{WClosed}", "Closed under Tree Formation WClosed(B, X) (Entry " ^ ref_entry "def_w_closed" ^ ")", kind_binary_rel, sig_binary_rel,
   ("Says that the class " ^ htCode "X" ^ " contains every tree " ^ htCode "(r, s)" ^ " whose label " ^ htCode ("r " ^ g_element_of ^ " Dom(B)") ^ " and whose subtree function " ^ htCode ("s " ^ g_element_of ^ " Arrow(B(r), X)") ^ " maps the branches of " ^ htCode "r" ^ " into " ^ htCode "X" ^ " (Entry ") ^ ref_entry "def_w_closed" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_wclosed_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HP (TpSymbol (\"WClosed\", ...))" ^ ")."),
   ("WClosed(B, X) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "r " ^ g_for_all ^ "s (((r " ^ g_element_of ^ " Dom(B)) " ^ g_logical_and ^ " (s " ^ g_element_of ^ " Arrow(B(r), X))) " ^ g_rightwards_arrow ^ " ((r, s) " ^ g_element_of ^ " X))"),
   [rel_entry "def_w_closed", rel_entry "def_w_type", rel_entry "thm_w_type_induction", ("w-type-op.html", "W-type WType(B)")]),

  ("m-type-op.html", "MType", "\\mathrm{M}", "M-type of coinductive polynomial trees", kind_unary_op, sig_unary_op,
   "A tree records a label at every valid finite address. Its root determines the branch indices, and removing a first letter gives the subtree at that branch.",
   htP ("For one branch at each label, observation gives the head and tail of a stream. The book proves finality by unfolding a state at each finite address. " ^ htAA [htAttr "href" "../../foundations.pdf"] "Foundations"),
   "A tree has a root in Dom(B) and a subtree in MType(B) at each enabled branch.",
   [rel_entry "def_m_paths", rel_entry "def_m_tail", rel_entry "def_m_invariant", rel_entry "def_m_type", rel_entry "thm_m_root", rel_entry "thm_m_branch", rel_entry "thm_m_bisimulation", rel_entry "thm_m_corecursion_unique"]),

  ("w-type-op.html", "WType", "\\mathrm{W}", "W-type WType(B) (Entry " ^ ref_entry "def_w_type" ^ ")", kind_unary_op, sig_unary_op,
   ("Class model of the W-type of well-founded trees: " ^ htCode ("WType(B) = {w | " ^ g_for_all ^ "X (WClosed(B, X) " ^ g_rightwards_arrow ^ " (w " ^ g_element_of ^ " X))}") ^ ", the least class closed under forming trees, defined like " ^ htCode (g_greek_small_omega) ^ " in " ^ ref_entry "def_omega" ^ " (Entry ") ^ ref_entry "def_w_type" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_w_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"WType\", ...))" ^ "). Introduction: " ^ ref_entry "thm_w_type_introduction" ^ "; induction: " ^ ref_entry "thm_w_type_induction" ^ "; inversion: " ^ ref_entry "thm_w_type_inversion" ^ ". The recursion rule with its computation equation is not yet formalised."),
   ("((a " ^ g_element_of ^ " Dom(B)) " ^ g_logical_and ^ " (f " ^ g_element_of ^ " Arrow(B(a), WType(B)))) " ^ g_rightwards_arrow ^ " ((a, f) " ^ g_element_of ^ " WType(B))"),
   [rel_entry "def_w_type", rel_entry "thm_w_type_introduction", rel_entry "thm_w_type_induction", rel_entry "thm_w_type_inversion", ("w-closed-pred.html", "Tree Closure WClosed"), ("arrow-op.html", "Function Space Arrow")]),

  ("subst-var-op.html", "SubstVar", "\\mathrm{SubstVar}", "Reduced Variable-Substitution Operator on Classes (SubstVar)", "Functional Symbol (Ternary Class Operator)", ("Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression   |   Class " ^ g_multiplication_sign ^ " Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Class"),
   ("Class conditional " ^ htCode ("SubstVar(t, x, v) = {u : Class | ((v = x " ^ g_logical_and ^ " u " ^ g_element_of ^ " t) " ^ g_logical_or ^ " (" ^ g_not_sign ^ "(v = x) " ^ g_logical_and ^ " u " ^ g_element_of ^ " v))}") ^ " taking (1) what is being substituted (" ^ htCode "t" ^ "), (2) instead of what (" ^ htCode "x" ^ "), and (3) where (" ^ htCode "v" ^ ") (Entries ") ^ ref_entry "def_reduced_var_subst" ^ " and " ^ ref_entry "thm_reduced_var_subst_laws" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_reduced_var_subst" ^ ("):" ^ htStrongClose ^ " Certified via " ^ htCode "def_reduced_var_subst_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". The hit and miss laws (" ^ htCode "thm_reduced_var_subst_laws" ^ ", entry 4.08 thm_reduced_var_subst_laws) state " ^ htCode ("(v = x) " ^ g_rightwards_arrow ^ " (SubstVar(t, x, v) = t)") ^ " and " ^ htCode ("(" ^ g_not_sign ^ "(v = x)) " ^ g_rightwards_arrow ^ " (SubstVar(t, x, v) = v)") ^ " inside " ^ htCode (nameMKTD1 ^ "-theory") ^ "." ^ htPClose),
   ("SubstVar(t, x, v) = {u : Class | ((v = x) " ^ g_logical_and ^ " (u " ^ g_element_of ^ " t)) " ^ g_logical_or ^ " ((" ^ g_not_sign ^ "(v = x)) " ^ g_logical_and ^ " (u " ^ g_element_of ^ " v))}"),
   [rel_entry "def_reduced_var_subst", rel_entry "thm_reduced_var_subst_laws", ("ffi-pred.html", "Free-For-Instantiation Predicate FFI"), ("implicit-substitution.html", "Local Substitution let")])
];

(* Kernel AST Constructor, Arguments, Binder Classification, and Minimal Defining Law Entry Matchers for Symbol Pages *)
use "symbol_ontology_registry.ML";

fun symbol_page_kernel_metadata slug =
  SymbolOntologyRegistry.project_kernel_metadata slug;

fun find_matching_kernel_entries [] = []
  | find_matching_kernel_entries wanted_titles =
      List.filter (fn ((num, title, _, _, _, _), _) =>
        let
          val clean_t = clean_plain_text title
          val ename = lookup_entry_name (clean_plain_text num)
        in
          List.exists (fn w => clean_t = w orelse ename = w) wanted_titles
        end
      ) all_kernel_entries;

fun symbol_page_theory_info (slug, _, _) =
  let val sys = case #2 (symbol_role_info slug) of InBoth => nameMKTD1 | sy => system_text sy
  in
    ("Symbol page &mdash; formal system: " ^ htStrong sys,
     "Specification &mdash; " ^ sys)
  end;

fun clean_symbol_page_title (t: string) : string =
  let
    val len = String.size t
    fun find_last_open i best =
      if i >= len then best
      else if i + 2 <= len andalso String.substring(t, i, 2) = " (" then
        find_last_open (i + 1) (SOME i)
      else find_last_open (i + 1) best
  in
    case find_last_open 0 NONE of
        SOME idx =>
          let val suffix = String.extract(t, idx, NONE)
          in
            if String.isSubstring "AST Constructor" suffix orelse
               String.isSubstring "Constructor:" suffix orelse
               String.isSubstring "AST Constructors" suffix
            then String.substring(t, 0, idx)
            else t
          end
      | NONE => t
  end;

(* Formation-rule combinators: defined once in SymbolOntologyRegistry (symbol_ontology_registry.ML),
   which documents the convention: rules of the MKTD1 language are grammar over syntactic sorts. *)
val sBar = SymbolOntologyRegistry.sBar;
val sTurn = SymbolOntologyRegistry.sTurn;
val mk_j = SymbolOntologyRegistry.mk_j;
val mk_hyp_j = SymbolOntologyRegistry.mk_hyp_j;
val mk_form_nullary = SymbolOntologyRegistry.mk_form_nullary;
val mk_form_unary = SymbolOntologyRegistry.mk_form_unary;
val mk_form_binary = SymbolOntologyRegistry.mk_form_binary;
val mk_form_ternary = SymbolOntologyRegistry.mk_form_ternary;
val mk_form_quaternary = SymbolOntologyRegistry.mk_form_quaternary;
val mk_form_class_binder = SymbolOntologyRegistry.mk_form_class_binder;
val mk_form_quantifier = SymbolOntologyRegistry.mk_form_quantifier;
val mk_form_typed_binder = SymbolOntologyRegistry.mk_form_typed_binder;

(* Algorithmic cleanup of Binder Status so it never duplicates or contradicts Metatype / Signature *)
fun strip_duplicate_sig_from_binder_status (s: string) : string =
  let
    val len = String.size s
    fun find_sub pat i =
      let val plen = String.size pat
      in
        if i + plen > len then NONE
        else if String.substring(s, i, plen) = pat then SOME i
        else find_sub pat (i + 1)
      end
  in
    case find_sub " (Syntactic Signature:" 0 of
        SOME idx => String.substring(s, 0, idx)
      | NONE =>
          (case find_sub ", Syntactic Signature:" 0 of
               SOME idx =>
                 let
                   val prefix = String.substring(s, 0, idx)
                 in
                   if String.isSubstring "(" prefix andalso not (String.isSubstring ")" prefix)
                   then prefix ^ ")"
                   else prefix
                 end
             | NONE => s)
  end;

val formation_rule_index : (string * string * string * string * string) list = [
  ("FormQuantifier", "F.01", "Quantifier Formula Formation Rule",
   mk_form_quantifier ("A", "Type.Expression", "x", g_math_bold_small_phi, "Fm", ("(" ^ g_for_all ^ "(x : A)" ^ g_math_bold_small_phi ^ ")"), "Fm"),
   ("Quantifier formation rule (grammar): from a type expression A : Type.Expression (default Class), a variable x : Variable and a formula " ^ g_math_bold_small_phi ^ " : Fm, the quantified formula (" ^ g_for_all ^ "(x : A)" ^ g_math_bold_small_phi ^ "), (" ^ g_there_exists ^ "(x : A)" ^ g_math_bold_small_phi ^ "), (!(x : A)" ^ g_math_bold_small_phi ^ "), or (" ^ g_there_exists ^ "!(x : A)" ^ g_math_bold_small_phi ^ ") is well-formed of sort Fm (= Truth.Expression).")),
  ("FormClassComprehension", "F.02", "Class Comprehension Term Formation Rule",
   mk_form_class_binder ("x", g_math_bold_small_phi, "Fm", ("{x : Class | " ^ g_math_bold_small_phi ^ "}"), "Class.Expression"),
   ("Class-comprehension formation rule (grammar): from a variable x : Variable and a formula " ^ g_math_bold_small_phi ^ " : Fm, the comprehension term {x : Class | " ^ g_math_bold_small_phi ^ "} is a class expression (Class.Expression); x ranges over the default type Class, never Set.")),
  ("FormDescriptionBinder", "F.03", "Description & Choice Term-Binder Formation Rule",
   mk_form_class_binder ("x", g_math_bold_small_phi, "Fm", ("(" ^ g_greek_small_iota ^ "(x : Class)" ^ g_math_bold_small_phi ^ ")"), "Class.Expression"),
   ("Description and choice formation rule (grammar): from a variable x : Variable and a formula " ^ g_math_bold_small_phi ^ " : Fm, the definite description (" ^ g_greek_small_iota ^ "(x : Class)" ^ g_math_bold_small_phi ^ ") or choice term (" ^ g_greek_small_epsilon ^ "(x : Class)" ^ g_math_bold_small_phi ^ ") is a class expression (Class.Expression).")),
  ("FormDependentBinder", "F.04", "Lambda, Dependent Sum & Dependent Product Formation Rule",
   mk_form_typed_binder ("A", "Type", "x", "B(x)", "Type", ("(" ^ g_greek_cap_pi ^ "(x : A), B(x))"), "Type"),
   ("HoTT Book (Appendix A.2.4) dependent type and function abstraction formation rule: from a domain type A : Type and a type family B(x) : Type indexed by (x : A), form the dependent product (" ^ g_greek_cap_pi ^ "(x : A), B(x)) : Type and dependent sum (" ^ g_greek_cap_sigma ^ "(x : A), B(x)) : Type (or from a class family B : Class, form the internal class models " ^ g_greek_cap_pi ^ "(B) : Class and " ^ g_greek_cap_sigma ^ "(B) : Class).")),
  ("FormLet", "F.05", "Explicit Let-Binder Formation Rule",
   mk_form_ternary (("x", "Variable"), ("t", "Class.Expression"), ("e", "B.Expression"), "(let x = t in e)", "B.Expression"),
   "Explicit let formation rule (grammar): from a variable x : Variable, a class expression t and a body e : B.Expression, the let-expression (let x = t in e) is a B.Expression (ELet); x is bound in e and not in t. Its meaning is given by the rule ZetaAx."),
  ("FormNullaryFormulaConst", "F.06", "0-ary Propositional Formula Constant Formation Rule",
   mk_form_nullary (g_down_tack, "Fm"),
   ("HoTT-style 0-ary formula constant formation rule: with zero premises above the horizontal inference bar, the canonical propositional constants " ^ g_down_tack ^ " (verum) and " ^ g_up_tack ^ " (falsum) are well-formed formulas of sort Fm (= Bool.Expression).")),
  ("FormUnaryConnective", "F.07", "Unary Logical Connective Formation Rule",
   mk_form_unary ((g_math_bold_small_alpha, "Fm"), ("(" ^ g_not_sign ^ g_math_bold_small_alpha ^ ")"), "Fm"),
   ("Unary logical connective formation rule: from a well-formed formula " ^ g_math_bold_small_alpha ^ " : Fm, construct the negated formula (" ^ g_not_sign ^ g_math_bold_small_alpha ^ ") : Fm.")),
  ("FormBinaryConnective", "F.08", "Binary Logical Connective Formation Rule",
   mk_form_binary ((g_math_bold_small_alpha, "Fm"), (g_math_bold_small_beta, "Fm"), ("(" ^ g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ")"), "Fm"),
   ("Binary logical connective formation rule: from well-formed formulas " ^ g_math_bold_small_alpha ^ " : Fm and " ^ g_math_bold_small_beta ^ " : Fm, construct the compound formula (" ^ g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ "), (" ^ g_math_bold_small_alpha ^ " " ^ g_long_left_right_arrow ^ " " ^ g_math_bold_small_beta ^ "), (" ^ g_math_bold_small_alpha ^ " " ^ g_logical_and ^ " " ^ g_math_bold_small_beta ^ "), or (" ^ g_math_bold_small_alpha ^ " " ^ g_logical_or ^ " " ^ g_math_bold_small_beta ^ ") of sort Fm.")),
  ("FormNullaryClassConst", "F.09", "0-ary Class Constant Formation Rule",
   mk_form_nullary (g_empty_set, "Class.Expression"),
   ("HoTT-style 0-ary class constant formation rule: with zero premises above the horizontal inference bar, a 0-ary class constant (" ^ g_empty_set ^ ", " ^ g_math_script_cap_v ^ ", On, " ^ g_greek_small_omega ^ ", 0, 1, 2, 3, VStageGraph, SetRankGraph) is a class expression (Class.Expression).")),
  ("FormUnaryClassOp", "F.10", "Unary Class Functional Symbol Formation Rule",
   mk_form_unary (("K", "Class.Expression"), (g_math_script_cap_p ^ "(K)"), "Class.Expression"),
   ("Unary class functional symbol formation rule: from a class expression K : Class.Expression, construct the unary class expression " ^ g_math_script_cap_p ^ "(K), (" ^ g_n_ary_union ^ "K), (" ^ g_n_ary_intersection ^ "K), Dom(K), {K}, |K|, pr1(K), pr2(K), TransfiniteRec(K), or VonNeumannStepG(K) : Class.Expression.")),
  ("FormBinaryClassOp", "F.11", "Binary Class Functional Symbol Formation Rule",
   mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), ("(A " ^ g_union ^ " B)"), "Class.Expression"),
   ("Binary class functional symbol formation rule: from class expressions A, B : Class.Expression, construct the binary class expression (A " ^ g_union ^ " B), (A " ^ g_intersection ^ " B), A(B), A[B], {A, B}, (A, B), opairK(A, B), mark(A, B), or Restrict(A, B) : Class.Expression.")),
  ("FormTernaryClassOp", "F.12", "Ternary & Conditional Functional Symbol Formation Rule",
   mk_form_ternary ((g_math_bold_small_psi, "Fm"), ("A", "Class.Expression"), ("B", "Class.Expression"), ("(IF " ^ g_math_bold_small_psi ^ " THEN A ELSE B FI)"), "Class.Expression"),
   ("Ternary class functional symbol formation rule: from a condition " ^ g_math_bold_small_psi ^ " : Fm and branches A, B : Class.Expression (or three class expressions t, x, v : Class.Expression for SubstVar), construct a class expression (Class.Expression).")),
  ("FormUnaryClassPred", "F.13", "Unary Class Predicate Symbol Formation Rule",
   mk_form_unary (("X", "Class.Expression"), "(X set)", "Fm"),
   "Unary class predicate formation rule: from a class expression X : Class.Expression, construct the atomic or defined unary predicate formula (X set), (X proper), Tr(X), Ord(X), Ind(X), Card(X), (X universe), etc. of sort Fm."),
  ("FormBinaryClassPred", "F.14", "Binary Class Predicate Symbol Formation Rule",
   mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), ("(x " ^ g_element_of ^ " Y)"), "Fm"),
   ("Binary class predicate formation rule: from class expressions x, Y : Class.Expression, construct the relational formula (x " ^ g_element_of ^ " Y), (x " ^ g_not_an_element_of ^ " Y), (x = Y), (x " ^ g_not_equal_to ^ " Y), (x " ^ g_subset_of_or_equal_to ^ " Y), (x " ^ s_less_eq ^ " Y), (x " ^ g_precedes ^ " Y), etc. of sort Fm.")),
  ("FormTypeConstructor", "F.15", "Conglomerate Type, Variable & Sort Formation Rule",
   mk_form_binary (("A", "Type"), ("B", "Type"), ("(A " ^ g_rightwards_arrow ^ " B)"), "Type"),
   ("HoTT Book type and sort formation rule: governs foundational sorts (Class, Bool, Prop, Type, Unit, Void, Fm, Stmt, Ctx, Theory, Prf, Variable) and type constructors (A " ^ g_rightwards_arrow ^ " B, A " ^ g_multiplication_sign ^ " B, A " ^ g_left_right_arrow ^ " B, A.Expression).")),
  ("FormMetaHygiene", "F.16", "Metatheoretic Reflection, Derivability & Hygiene Formation Rule",
   mk_form_ternary (("t", "X.Expression"), ("x", "Variable"), (g_math_bold_small_phi, "Fm"), ("Fm.FFI(t, x, " ^ g_math_bold_small_phi ^ ")"), "Fm"),
   ("Metalevel-1 syntactic hygiene, reflection, and derivability formation rule: from reified syntactic arguments (t : X.Expression, x : Variable, " ^ g_math_bold_small_phi ^ " : Fm), construct the metatheoretic formula Fm.FFI(t, x, " ^ g_math_bold_small_phi ^ ") : Fm, Fm.IFV(v, " ^ g_math_bold_small_phi ^ ") : Fm, NFV(X, x, " ^ g_math_bold_small_beta ^ ") : Fm, (" ^ g_math_sans_serif_italic_cap_w ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ") : Fm, or coding term Enc(u) : Class.")),
  ("FormExplicitSubstitution", "F.17", "Explicit Substitution Formation Rule",
   mk_form_ternary (("e", "B.Expression"), ("t", "Class.Expression"), ("x", "Variable"), ("e" ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket), "B.Expression"),
   ("Explicit substitution formation rule (grammar): from a body e : B.Expression, a class expression t and a variable x : Variable, the explicit substitution e" ^ g_z_notation_left_image_bracket ^ "t/x" ^ g_z_notation_right_image_bracket ^ " is a B.Expression (ESubst); x is bound in e. Its meaning is given by the rule SigmaAx.")),
  ("FormEval", "F.18", "Evaluation Formation and Typing Rule",
   mk_form_unary (("u", "A.Expression"), "eval(u)", "A"),
   "Evaluation rule: if u is an expression whose value is an expression of sort A (u : A.Expression), then eval(u) : A; its value is the value of the expression that u denotes, under the current assignment.")
];

fun lookup_formation_index form_id =
  case List.find (fn (id, _, _, _, _) => id = form_id) formation_rule_index of
      SOME r => r
    | NONE => raise Fail ("Unknown formation rule: " ^ form_id);

fun symbol_formation_rule_info slug =
  SymbolOntologyRegistry.project_formation_rule_info lookup_formation_index slug;

val _ = SymbolOntologyRegistry.verify_symbol_ontology_consistency
  (List.filter SymbolOntologyRegistry.has_documented_projection (List.map #1 personal_symbol_pages));

fun formation_rule_metalevel_badge form_id =
  if form_id = "FormDependentBinder" orelse form_id = "FormTypeConstructor" orelse form_id = "FormEval" then
    (htSpanA [htAttr "style" "color: #c084fc; font-weight: 600;"] (("Typing rule (judgements t : A), not grammar of the " ^ nameMKTD1 ^ " language")))
  else if form_id = "FormMetaHygiene" then
    (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the rule builds a formula"] "1" ^ " " ^ htSpanA [htAttr "style" "color: #c084fc; font-weight: 600;"] ("Like every formula; the formula is reflective (stratum above 0: it speaks about syntax), so comprehension and definitions do not admit it"))
  else
    (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the rule builds an expression"] "1" ^ " " ^ htSpanA [htAttr "style" "color: #c084fc; font-weight: 600;"] ("Builds an expression (a class term or a formula)"));

fun render_formation_rule_page (form_id, form_num, form_title, form_rule_uni, form_desc) =
  let
    val html_formula = format_unicode_html_base ("../" ^ entries_page) form_rule_uni
    val latex_formula = format_latex_linked_base ("../" ^ entries_page) form_rule_uni
    val ansii_formula = format_ansii_html_base ("../" ^ entries_page) form_rule_uni
    val ml_badge_html = formation_rule_metalevel_badge form_id
    val hdr = make_html_header (
      form_id ^ " (" ^ form_num ^ ", Formation Rule): " ^ html_escape form_title,
      (("Formation rule (grammar of the " ^ nameMKTD1 ^ " language) &mdash; ") ^ htAA [htAttr "href" "../symbols/index.html", htAttr "style" "color: #38bdf8;"] ("All Symbol Pages") ^ " | " ^ htAA [htAttr "href" ("../" ^ entries_page), htAttr "style" "color: #38bdf8;"] ("All Entries")),
      "../",
      false
    )
    val row_html =
      "      " ^ htTrA [htAttr "id" form_id, htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htSpanA [htAttr "id" ("item-" ^ form_num)] "" ^ htAA [htAttr "href" ("#" ^ form_id), htAttr "class" "num-anchor"] form_num) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Title" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (html_escape form_title ^ " " ^ htCode ("#" ^ form_id)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" "badge badge-rule"] ("Formation Rule")) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Metalevel" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ml_badge_html ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formation Rule (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] (htDivA [htAttr "class" "formula-unicode"] html_formula) ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formation Rule (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] (htDivA [htAttr "class" "formula-latex"] ("\\(" ^ latex_formula ^ "\\)")) ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formation Rule (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] (htDivA [htAttr "class" "formula-ansii"] ansii_formula) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Grammar") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (html_escape form_desc) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Verification" ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] ("Syntactic Formation Rule (Enforced by SML AST Datatypes in " ^ htCode "program/types/typetheory.ML" ^ ", " ^ htCode "program/newchecker/01_core_ast.ML" ^ ", and " ^ htCode "program/newchecker/02_globvars.ML" ^ ")") ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "sec-formation"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 (form_id ^ " (" ^ form_num ^ ") &mdash; " ^ html_escape form_title) ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Syntactic SML AST constructor formation rule governing well-formed expressions and formulas in " ^ htStrong (nameMKTD1 ^ "-system") ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("Formal Formation Rule Specification") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ row_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer_sub
  end;

fun render_detailed_symbol_page (slug, sym_uni, sym_ltx, raw_title, category, sig_str, summary, body_html, example_uni, related_links) =
  let
    val title = clean_symbol_page_title raw_title
    val sym_ansii = trim_spaces (unicode_str_to_ansii sym_uni)
    val (form_id, form_num, form_title, sym_form_rule_uni, _) = symbol_formation_rule_info slug
    val form_uni_linked = format_unicode_html_base ("../" ^ entries_page) sym_form_rule_uni
    val form_ltx = format_latex_linked_base ("../" ^ entries_page) sym_form_rule_uni
    val form_ansii_linked = format_ansii_html_base ("../" ^ entries_page) sym_form_rule_uni
    val (sub_theory_label, col_theory_label) = symbol_page_theory_info (slug, title, category)
    val hdr = make_html_header (
      "Symbol Reference: " ^ html_escape sym_uni ^ " &mdash; " ^ title,
      sub_theory_label ^ " &mdash; " ^ htAA [htAttr "href" "index.html", htAttr "style" "color: #38bdf8;"] ("All Symbol Pages") ^ " | " ^ htAA [htAttr "href" "../symbols.html", htAttr "style" "color: #38bdf8;"] ("Full Symbol Registry"),
      "../",
      false
    )
    val (ast_ctor, ctor_args, raw_binder_status, wanted_titles) = symbol_page_kernel_metadata slug
    val binder_status = strip_duplicate_sig_from_binder_status raw_binder_status
    val effective_titles =
      case wanted_titles of
          _ :: _ => wanted_titles
        | [] => List.mapPartial (fn (rhref, _) =>
            if String.isPrefix ("../" ^ entries_page ^ "#") rhref
            then SOME (String.extract(rhref, String.size ("../" ^ entries_page ^ "#"), NONE))
            else NONE) related_links
    val matching_entries = find_matching_kernel_entries effective_titles
    val form_law_item_html =
      htLi (htSpanA [htAttr "class" "badge badge-rule"] ("Formation Rule") ^ " " ^ htAA [htAttr "href" ("../proofs/" ^ form_id ^ ".html"), htAttr "class" "sym-link"] (htStrong (form_id ^ " (" ^ form_num ^ "): " ^ html_escape form_title))) ^ "\n"
    val deductive_laws_items_html =
      String.concat (List.map (fn ((num, etitle, estatus, _, _, _), _) =>
        let
          val cnum = clean_plain_text num
          val ename = lookup_entry_name cnum
          val ctitle = clean_plain_text etitle
          val cstatus = clean_plain_text estatus
          val b_cls = badge_class cstatus
        in
          htLi (htSpanA [htAttr "class" ("badge " ^ b_cls)] (html_escape cstatus) ^ " " ^ htAA [htAttr "href" ("../proofs/" ^ ename ^ ".html"), htAttr "class" "sym-link"] (htStrong (html_escape ename ^ " (" ^ cnum ^ "): " ^ html_escape ctitle)) ^ " (" ^ htAA [htAttr "href" (("../" ^ entries_page ^ "#") ^ ename), htAttr "class" "sym-link"] (htCode ("#" ^ ename)) ^ ")") ^ "\n"
        end
      ) matching_entries)
    val minimal_laws_list_html =
      htOlA [htAttr "style" "margin: 0; padding-left: 1.35rem; line-height: 1.75;"] ("\n" ^ form_law_item_html ^ deductive_laws_items_html)
    val rendered_defining_entries_section =
      case (if has_laws slug then matching_entries else []) of
          [] => ""
        | es =>
            "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-defining-axioms"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Minimal Defining &amp; Axiomatizing Laws (Rendered Directly from Kernel Entries)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Minimal necessary formal definitions, axioms, or inference rules for this symbol, linking to each law's page under " ^ htCode "generated/proofs/" ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("Formal Entity Specification") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat (List.map (render_entry_row_base ("../" ^ entries_page)) es) ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
    val rel_items = String.concat (List.map (fn (rhref, rlabel) =>
      htLi (htAA [htAttr "href" rhref, htAttr "class" "sym-link"] rlabel) ^ "\n"
    ) related_links)
    val content =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-personal-page"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] summary ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "Field" ^ "\n            " ^ htThA [htAttr "class" "col-entity"] col_theory_label ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n          " ^ htTrA [htAttr "class" "external-row row-unicode"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Symbol (Unicode)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode", htAttr "style" "font-size: 1.25rem; font-weight: 700;"] (html_escape sym_uni) ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-latex"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Symbol (LaTeX)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-latex", htAttr "style" "font-size: 1.25rem;"] ("\\(" ^ sym_ltx ^ "\\) &nbsp; " ^ htCodeA [htAttr "style" "font-size: 0.9rem; color: #94a3b8;"] (html_escape sym_ltx)) ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-ansii"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Symbol (ASCII)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-ansii", htAttr "style" "font-size: 1.15rem; font-weight: 700;"] (htCode (html_escape sym_ansii)) ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] "Theory" ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htStrong (case #2 (symbol_role_info slug) of InBoth => nameMKTD1 | sy => system_text sy)) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Kind of Symbol") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (symbol_kind_html slug) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] "Category" ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htSpanA [htAttr "class" "badge badge-def"] category) ^ "\n          ") ^ "\n" ^ (if has_laws slug then
      "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] "Metalevel" ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (formation_rule_metalevel_badge form_id) ^ "\n          ") ^ "\n" else "") ^ "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("SML AST Constructor") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape ast_ctor)) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Constructor Arguments") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (html_escape ctor_args) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Metatype / Signature") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape sig_str)) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Binder Status") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htStrong (html_escape binder_status)) ^ "\n          ") ^ "\n" ^ (if has_laws slug then
      "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Defining &amp; Formation Laws") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] minimal_laws_list_html ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-unicode"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Formation Rule (Unicode)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] (htDivA [htAttr "class" "formula-unicode"] form_uni_linked) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-latex"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Formation Rule (LaTeX)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] (htDivA [htAttr "class" "formula-latex"] ("\\(" ^ form_ltx ^ "\\)")) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-ansii"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Formation Rule (ASCII)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] (htDivA [htAttr "class" "formula-ansii"] form_ansii_linked) ^ "\n          ") ^ "\n" else "") ^ "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("How to Understand It") ^ "\n            " ^ htTdA [htAttr "class" "external-entity", htAttr "style" "line-height: 1.65;"] body_html ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Related Symbols &amp; Kernel Entries") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htUlA [htAttr "style" "margin: 0; padding-left: 1.25rem;"] ("\n" ^ rel_items)) ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n" ^ rendered_defining_entries_section
  in
    hdr ^ content ^ html_footer_sub
  end;

fun symbol_reference_header title label =
  let val page_title = title ^ " &mdash; " ^ label
      val index = htAA [htAttr "class" "nav-link", htAttr "href" "index.html"] "Symbol index"
  in make_html_head (page_title, "../") ^
     htHeader (htNavA [htAttr "class" "nav-bar"] index ^ htH1 page_title) ^
     htMainOpen ^ "\n"
  end;

fun render_personal_symbol_page page =
  let val (slug, _, _, title, _, _, summary, body, _, links) = page
      val system = case #2 (symbol_role_info slug) of InBoth => InMKTD1 | sys => sys
      fun related (href,label) = htLi (htAA [htAttr "href" href] label)
  in if has_laws slug andalso slug <> "valof-op.html" andalso slug <> "opair-op.html" andalso
        SymbolOntologyRegistry.has_documented_projection slug then render_detailed_symbol_page page
     else symbol_reference_header (clean_symbol_page_title title) (system_text system) ^
          htSectionA [htAttr "class" "entries-section"]
            (htP summary ^ body ^
             (if List.null links then "" else htUl (String.concat (List.map related links)))) ^
          html_footer_sub
  end;

(* [WHY] One row of the symbol index is one symbol. Pages that survey a family of symbols or
   explain the letters used as variables are not symbols; they are listed separately, unnumbered
   (GitLab #8102). Kind and formal system come from symbol_roles. *)
fun is_overview_symbol_page slug =
  List.exists (fn r => r = RoleOverview) (#1 (symbol_role_info slug));

fun symbol_language slug = system_text (#2 (symbol_role_info slug));

fun theory_choices prefix slug =
  String.concatWith " &middot; " (List.map (fn sys =>
    htAA [htAttr "href" (prefix ^ theory_slug sys slug)] (system_text sys)) [InMKTD1, InMKTD3]);

fun render_personal_symbols_index sys =
  let
    val personal_symbol_pages = List.filter (fn (slug,_,_,_,_,_,_,_,_,_) =>
      let val owner = #2 (symbol_role_info slug)
      in owner = sys orelse owner = InBoth orelse owner = InNeither end) personal_symbol_pages
    fun number_list _ [] = []
      | number_list i (x :: xs) = (i, x) :: number_list (i + 1) xs
    (* [WHY] the index is a compact table; signature, laws, summary and the three renderings are
       on each symbol's own page and are not repeated here (#8107) *)
    fun render_row (idx, (slug, sym_uni, _, raw_title, _, _, _, _, _, _)) =
      let
        val title = clean_symbol_page_title raw_title
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym_uni)
        val num_str = if idx < 10 then "0" ^ Int.toString idx else Int.toString idx
      in
        "          " ^ htTrA [htAttr "id" ("psym-" ^ num_str)] ("\n            " ^ htTdA [htAttr "class" "col-num"] (htAA [htAttr "href" slug, htAttr "class" "num-anchor"] num_str) ^ "\n            " ^ htTd (htAA [htAttr "href" slug, htAttr "class" "sym-link"] (html_escape sym_uni)) ^ "\n            " ^ htTd (htCode (html_escape sym_ansii)) ^ "\n            " ^ htTd (htAA [htAttr "href" slug, htAttr "class" "sym-link"] title) ^ "\n            " ^ htTd (if #2 (symbol_role_info slug) = InBoth then system_text sys else symbol_language slug) ^ "\n            " ^ htTd (String.concatWith ", " (List.map role_short (#1 (symbol_role_info slug)))) ^ "\n          ") ^ "\n"
      end
    val symbol_pages_only = List.filter (fn (slug, _, _, _, _, _, _, _, _, _) => not (is_overview_symbol_page slug)) personal_symbol_pages
    val overview_pages = List.filter (fn (slug, _, _, _, _, _, _, _, _, _) => is_overview_symbol_page slug) personal_symbol_pages
    val rows = List.map render_row (number_list 1 symbol_pages_only)
    val overview_items =
      String.concat (List.map (fn (slug, _, _, raw_title, _, _, _, _, _, _) =>
        "        " ^ htLi (htAA [htAttr "href" slug, htAttr "class" "sym-link"] (htStrong (clean_symbol_page_title raw_title)) ^ " (" ^ htCode slug ^ ")") ^ "\n") overview_pages)
    val hdr = symbol_reference_header "Symbol index" (system_text sys)
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "personal-symbols-index"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Symbol Pages (" ^ Int.toString (List.length symbol_pages_only) ^ " Symbols)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("One row per symbol; the page of a symbol gives its signature, its laws and its LaTeX form. " ^ htEm "Kind" ^ (": theory = a predicate, operation or constant of " ^ nameMKTD1 ^ "; logical = connective, quantifier or type former; reflective = speaks about syntax or derivability; judgement = forms a judgement, not a formula; notation = punctuation or part of a binder; sort = name of a sort or type; annotation = only in displayed schemata of types; metatheory = in neither formal language (") ^ htAA [htAttr "href" "../glossary.html#symbol", htAttr "class" "sym-link"] ("what \"symbol\" means") ^ ").") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "No." ^ "\n            " ^ htTh "Symbol" ^ "\n            " ^ htTh "ASCII" ^ "\n            " ^ htTh "Page" ^ "\n            " ^ htTh ("Formal system") ^ "\n            " ^ htTh "Kind" ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-overviews"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Overview Pages (not symbols)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Surveys of a family of symbols and the letters used as variables.") ^ "\n    ") ^ "\n    " ^ htUl ("\n" ^ overview_items ^ "    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer_sub
  end;

fun generate_all_personal_symbol_pages () =
  let
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/symbols") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/proofs") handle _ => ())
    val _ = List.app (fn f_rec =>
      let
        val (form_id, _, _, _, _) = f_rec
        val f_html = render_formation_rule_page f_rec
      in
        write_both ("proofs/" ^ form_id ^ ".html") f_html
      end) formation_rule_index
    val _ = write_both "symbols/index.html" (theory_html InMKTD1 true (render_personal_symbols_index InMKTD1))
    val _ = List.app (fn page =>
      let val (slug, glyph, _, _, _, _, _, _, _, _) = page
          fun write sys path html = write_both ("symbols/" ^ path) (theory_html sys true html)
      in case #2 (symbol_role_info slug) of
           InBoth =>
             (write InMKTD1 (theory_slug InMKTD1 slug) (render_personal_symbol_page page);
              write_both ("symbols/" ^ slug)
                (symbol_reference_header (html_escape glyph) "Choose a theory" ^
                 htSectionA [htAttr "class" "entries-section"] (htP (theory_choices "" slug)) ^ html_footer_sub))
         | InNeither => write_both ("symbols/" ^ slug) (render_personal_symbol_page page)
         | InMKTD3 => if slug = "mktd3-application.html" then write InMKTD3 slug (render_personal_symbol_page page) else ()
         | InMKTD1 => write InMKTD1 slug (render_personal_symbol_page page)
      end) personal_symbol_pages
  in
    ()
  end;

(* ========================================================================= *)
(* THREE DIFFERENTLY STRUCTURED KERNEL TABLES (Directive 17):                *)
(*   1) Symbols Table (Kind, Metatype, Explanation, Defining Axiom/Def Links)*)
(*   2) Types Table (Formation, Intro, Elim, Computation/Beta, Uniqueness/Eta)*)
(*   3) Variables Table (Category, Metatype, Hygiene/FV, Canonical Entries)  *)
(* ========================================================================= *)

val structured_symbols_rows : (string * string * string * string * string * string * string * (string * string) list) list = [
  ("sym-impl", (g_long_rightwards_arrow ^ " / " ^ g_rightwards_arrow), "\\longrightarrow / \\rightarrow", "Logical Connective &amp; Function Arrow (Primitive)", ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm  |  Type " ^ g_multiplication_sign ^ " Type " ^ g_rightwards_arrow ^ " Type"),
   (htStrong ("[Primitive / Undefinable] Natural-Language Definition:") ^ (" In " ^ nameMKTD1 ^ "-system, material implication on formulas ") ^ htCode (g_math_bold_small_alpha ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta) ^ " (LaTeX " ^ htCode "\\longrightarrow" ^ ", ASCII " ^ htCode "--&gt;" ^ ("); in " ^ nameMKTD3 ^ "-system, the non-dependent function type constructor ") ^ htCode ("A " ^ g_rightwards_arrow ^ " B " ^ g_identical_to ^ " " ^ g_greek_cap_pi ^ "(_:A), B") ^ " (LaTeX " ^ htCode "\\rightarrow" ^ ", ASCII " ^ htCode "-&gt;" ^ "). Characterized axiomatically by A01 (Weakening), A02 (Frege's distribution), and Rule ") ^ ref_entry "rul_modus_ponens" ^ " (Modus Ponens).",
   "symbols/impl-conn.html",
   [tbl_entry ("axm_prop_weakening", "A01 Weakening"), tbl_entry ("axm_prop_frege", "A02 Frege"), tbl_entry ("rul_modus_ponens", "Modus Ponens")]),
  ("sym-iff", g_long_left_right_arrow, "\\longleftrightarrow", "Logical Connective (Defined / Axiomatic)", ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm  |  Bool " ^ g_multiplication_sign ^ " Bool " ^ g_rightwards_arrow ^ " Bool"),
   (htStrong ("[Defined] Formal &amp; Natural-Language Definition:") ^ " Logical bi-implication (equivalence, " ^ g_left_double_quotation_mark ^ g_math_bold_small_alpha ^ " if and only if " ^ g_math_bold_small_beta ^ g_right_double_quotation_mark ^ "), formally defined as mutual implication: " ^ htCode ("(" ^ g_math_bold_small_alpha ^ " " ^ g_long_left_right_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_identical_to ^ " ((" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_logical_and ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ "))") ^ "."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_conj_left", (g_logical_and ^ " Rules")), tbl_entry ("axm_class_comprehension", ("Extensionality " ^ g_long_left_right_arrow))]),
  ("sym-and", g_logical_and, "\\land", "Logical Connective (Axiomatic)", ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm  |  Bool " ^ g_multiplication_sign ^ " Bool " ^ g_rightwards_arrow ^ " Bool"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language Definition:") ^ " Logical conjunction (" ^ g_left_double_quotation_mark ^ "both " ^ g_math_bold_small_alpha ^ " and " ^ g_math_bold_small_beta ^ " hold simultaneously" ^ g_right_double_quotation_mark ^ ("); in " ^ nameMKTD3 ^ "-system, the non-dependent product proposition ") ^ htCode ("A " ^ g_multiplication_sign ^ " B") ^ ". Characterized by A03 (left projection), A04 (right projection), and A05 (pairing introduction)."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_conj_left", ("A03 " ^ g_logical_and ^ "-Elim 1")), tbl_entry ("axm_prop_conj_right", ("A04 " ^ g_logical_and ^ "-Elim 2")), tbl_entry ("axm_prop_conj_intro", ("A05 " ^ g_logical_and ^ "-Intro"))]),
  ("sym-or", g_logical_or, "\\lor", "Logical Connective (Axiomatic)", ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm  |  Bool " ^ g_multiplication_sign ^ " Bool " ^ g_rightwards_arrow ^ " Bool"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language Definition:") ^ " Inclusive logical disjunction (" ^ g_left_double_quotation_mark ^ "at least one of " ^ g_math_bold_small_alpha ^ " or " ^ g_math_bold_small_beta ^ " holds" ^ g_right_double_quotation_mark ^ ("); in " ^ nameMKTD3 ^ "-system, the sum / coproduct proposition. Characterized by A06 (left injection), A07 (right injection), and A08 (case analysis).")),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_disj_left", ("A06 " ^ g_logical_or ^ "-Intro 1")), tbl_entry ("axm_prop_disj_right", ("A07 " ^ g_logical_or ^ "-Intro 2")), tbl_entry ("axm_prop_disj_elim", ("A08 " ^ g_logical_or ^ "-Elim"))]),
  ("sym-neg", g_not_sign, "\\neg", "Logical Connective (Axiomatic / Defined)", ("Fm " ^ g_rightwards_arrow ^ " Fm  |  Bool " ^ g_rightwards_arrow ^ " Bool"),
   (htStrong ("[Axiomatic / Defined] Formal &amp; Natural-Language Definition:") ^ " Logical negation (" ^ g_left_double_quotation_mark ^ "it is not the case that " ^ g_math_bold_small_alpha ^ " holds" ^ g_right_double_quotation_mark ^ "), characterized by A09 " ^ htCode ("(" ^ g_not_sign ^ g_math_bold_small_alpha ^ ") " ^ g_rightwards_arrow ^ " (" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_up_tack ^ ")") ^ ", A10 " ^ htCode ("(" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_rightwards_arrow ^ " ((" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_not_sign ^ g_math_bold_small_beta ^ ") " ^ g_rightwards_arrow ^ " " ^ g_not_sign ^ g_math_bold_small_alpha ^ ")") ^ ", and A12 " ^ htCode (g_math_bold_small_alpha ^ " " ^ g_logical_or ^ " (" ^ g_not_sign ^ g_math_bold_small_alpha ^ ")") ^ " (equivalent to " ^ htCode (g_not_sign ^ g_math_bold_small_alpha ^ " " ^ g_long_left_right_arrow ^ " (" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_up_tack ^ ")") ^ ")."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_neg_elim", "A09"), tbl_entry ("axm_prop_neg_intro", "A10"), tbl_entry ("axm_prop_excluded_middle", "A12 LEM")]),
  ("sym-top-bot", (g_down_tack ^ " / " ^ g_up_tack), "\\top / \\bot", "Logical Constants (0-ary)", ("Bool  |  Fm (when quoted " ^ g_single_left_pointing_angle_quotation_mark ^ g_down_tack ^ g_single_right_pointing_angle_quotation_mark ^ ", " ^ g_single_left_pointing_angle_quotation_mark ^ g_up_tack ^ g_single_right_pointing_angle_quotation_mark ^ ")"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Verum " ^ htCode g_down_tack ^ " is the unconditionally true proposition / canonical true value of " ^ htCode "Bool" ^ ", postulated unconditionally by Axiom A13 (" ^ htCodeOpen) ^ ref_entry "axm_prop_verum" ^ (": " ^ g_down_tack ^ htCodeClose ^ "). Falsum " ^ htCode g_up_tack ^ " is the absurd / unconditionally false proposition, governed by Axiom A11 (" ^ htCodeOpen) ^ ref_entry "axm_prop_ex_falso" ^ (": " ^ g_up_tack ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ htCodeClose ^ ", Ex Falso Quodlibet)."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_ex_falso", ("A11 " ^ g_up_tack ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_alpha)), tbl_entry ("axm_prop_verum", ("A13 " ^ g_down_tack ^ " Verum Axiom")), tbl_entry ("axm_discourse_non_empty", ("(" ^ g_there_exists ^ "(K:Class)" ^ g_down_tack)), tbl_entry ("def_universal_class", (g_math_script_cap_v ^ " = {x|" ^ g_down_tack ^ "}"))]),
  ("sym-in", g_element_of, "\\in", "Binary Predicate Symbol (Kernel Primitive)", ("Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Bool  |  Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm"),
   (htStrong ("[Primitive / Undefinable] Natural-Language Definition:") ^ " The fundamental undefinable binary relation of class theory, read " ^ g_left_double_quotation_mark ^ "class " ^ htCode "x" ^ " is a member (element) of class " ^ htCode "Y" ^ g_right_double_quotation_mark ^ ". Because it is the primitive membership relation at the root of the ontology, it is not defined in terms of prior notions; instead, it is governed by Class Comprehension (") ^ ref_entry "axm_class_comprehension" ^ " / " ^ ref_entry "axm_meta_class_comprehension" ^ "), Sethood (" ^ ref_entry "def_is_set" ^ (": " ^ htCode ("x set " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(Y:Class)(x " ^ g_element_of ^ " Y)") ^ ", i.e., only sets can be members of classes), and Extensionality (") ^ ref_entry "thm_extensionality" ^ "). Never used for typing (use " ^ htCode ":" ^ ").",
   "symbols/typing-colon.html",
   [tbl_entry ("axm_class_comprehension", "Comprehension Rule"), tbl_entry ("def_is_set", "Sethood Def"), tbl_entry ("thm_extensionality", "Extensionality"), tbl_entry ("axm_meta_class_comprehension", "Comprehension Schema")]),
  ("sym-eq", "=", "=", "Binary Predicate Symbol (Primitive / Extensional)", (g_greek_cap_pi ^ "(A:Type). A " ^ g_multiplication_sign ^ " A " ^ g_rightwards_arrow ^ " Bool"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Identity / equality of objects of the same type (" ^ g_left_double_quotation_mark ^ htCode "X" ^ " and " ^ htCode "Y" ^ " denote the exact same mathematical entity" ^ g_right_double_quotation_mark ^ "). On classes, characterized by Left/Right Soundness of Membership (") ^ ref_entry "axm_left_in_sound" ^ ", " ^ ref_entry "axm_right_in_sound" ^ ": equal classes have the same elements and belong to the same classes), Class Extensionality (" ^ ref_entry "thm_extensionality" ^ (": " ^ htCode ("(" ^ g_for_all ^ "(z:Class)((z" ^ g_element_of ^ "X)" ^ g_long_left_right_arrow ^ "(z" ^ g_element_of ^ "Y))) " ^ g_rightwards_arrow ^ " (X=Y)") ^ "), and Intensionality (") ^ ref_entry "thm_intensionality" ^ ").",
   "symbols/eq-pred.html",
   [tbl_entry ("axm_left_in_sound", ("Left " ^ g_element_of ^ "-Soundness")), tbl_entry ("axm_right_in_sound", ("Right " ^ g_element_of ^ "-Soundness")), tbl_entry ("thm_extensionality", "Extensionality"), tbl_entry ("thm_intensionality", "Intensionality")]),
  ("sym-set-pred", "set / proper", "\\mathsf{set} / \\mathsf{proper}", "Unary Postfix Predicate Symbols (Defined)", sig_unary_pred,
   (htStrong ("[Defined] Formal Definition:") ^ " " ^ htCode (g_for_all ^ "(X:Class)((X set) " ^ g_long_left_right_arrow ^ " (" ^ g_there_exists ^ "(Y:Class)(X " ^ g_element_of ^ " Y)))") ^ " (") ^ ref_entry "def_is_set" ^ (": a class is a set iff it belongs to some class) and " ^ htCode (g_for_all ^ "(K:Class)((K proper) " ^ g_long_left_right_arrow ^ " (" ^ g_not_sign ^ "(K set)))") ^ " (") ^ ref_entry "def_is_proper_class" ^ ": a class is a proper class iff it is not a set).",
   "symbols/class-type.html",
   [tbl_entry ("def_is_set", "Set Predicate Def"), tbl_entry ("def_is_proper_class", "Proper Class Def")]),
  ("sym-emptyset-v", (g_empty_set ^ " / " ^ g_math_script_cap_v ^ " / On / " ^ g_greek_small_omega), "\\emptyset / \\mathcal{V} / \\mathbf{On} / \\omega", "0-ary Functional Symbols / Class Constants (Defined)", "Class.Expression (0-ary)  |  Class",
   (htStrong ("[Defined] Formal Definitions:") ^ " Empty set " ^ htCode (g_empty_set ^ " = {x | " ^ g_up_tack ^ "}") ^ " (") ^ ref_entry "def_empty_set" ^ ("); Universal class of all sets " ^ htCode (g_math_script_cap_v ^ " = {x | " ^ g_down_tack ^ "}") ^ " (") ^ ref_entry "def_universal_class" ^ "); Class of all ordinals " ^ htCode ("On = {x | Ord(x)}") ^ " (" ^ ref_entry "def_class_of_ordinals" ^ ("); Smallest successor-inductive class/ordinal " ^ htCode (g_for_all ^ "(x:Class)((x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ") " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(Q:Class)(Ind(Q) " ^ g_rightwards_arrow ^ " (x " ^ g_element_of ^ " Q))))") ^ " (") ^ ref_entry "def_inductive_class" ^ ").",
   "symbols/class-type.html",
   [tbl_entry ("def_empty_set", (g_empty_set ^ " Def")), tbl_entry ("def_universal_class", (g_math_script_cap_v ^ " Def")), tbl_entry ("def_class_of_ordinals", "On Def"), tbl_entry ("def_inductive_class", (g_greek_small_omega ^ " Def"))]),
  ("sym-class-ops", (g_subset_of_or_equal_to ^ " / " ^ g_union ^ " / " ^ g_intersection ^ " / " ^ g_n_ary_union ^ " / " ^ g_n_ary_intersection ^ " / " ^ g_math_script_cap_p), "\\subseteq / \\cup / \\cap / \\bigcup / \\bigcap / \\mathcal{P}", "Class Functional &amp; Predicate Symbols (Defined)", ("Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression  |  Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Fm/Class.Expression"),
   (htStrong ("[Defined] Formal Definitions:") ^ " Subclass " ^ htCode ("(X " ^ g_subset_of_or_equal_to ^ " Y) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(z:Class)((z" ^ g_element_of ^ "X)" ^ g_rightwards_arrow ^ "(z" ^ g_element_of ^ "Y))") ^ " (") ^ ref_entry "def_subclass" ^ ("); Unary union " ^ htCode (g_n_ary_union ^ "X = {z | " ^ g_there_exists ^ "(y:Class)((z" ^ g_element_of ^ "y)" ^ g_logical_and ^ "(y" ^ g_element_of ^ "X))}") ^ " (") ^ ref_entry "def_unary_union" ^ ("); Unary intersection " ^ htCode (g_n_ary_intersection ^ "X = {z | " ^ g_for_all ^ "(y:Class)((y" ^ g_element_of ^ "X)" ^ g_rightwards_arrow ^ "(z" ^ g_element_of ^ "y))}") ^ " (") ^ ref_entry "def_unary_intersection" ^ ("); Binary union " ^ htCode ("A " ^ g_union ^ " B = {x | (x" ^ g_element_of ^ "A)" ^ g_logical_or ^ "(x" ^ g_element_of ^ "B)}") ^ " (") ^ ref_entry "def_binary_union" ^ ("); Binary intersection " ^ htCode ("A " ^ g_intersection ^ " B = {x | (x" ^ g_element_of ^ "A)" ^ g_logical_and ^ "(x" ^ g_element_of ^ "B)}") ^ " (") ^ ref_entry "def_binary_intersection" ^ ("); Powerclass " ^ htCode (g_math_script_cap_p ^ "(X) = {y | y " ^ g_subset_of_or_equal_to ^ " X}") ^ " (") ^ ref_entry "axm_exponent" ^ ").",
   "symbols/class-type.html",
   [tbl_entry ("def_subclass", (g_subset_of_or_equal_to ^ " Def")), tbl_entry ("axm_exponent", (g_math_script_cap_p ^ " Axiom")), tbl_entry ("def_unary_union", (g_n_ary_union ^ " Def")), tbl_entry ("def_unary_intersection", (g_n_ary_intersection ^ " Def")), tbl_entry ("def_binary_union", (g_union ^ " Def")), tbl_entry ("def_binary_intersection", (g_intersection ^ " Def"))]),
  ("sym-family-multiword", "concentrated set values / flat proper values / family / set-valued / class-function / injective / function", "\\mathsf{concentrated\\ set\\ values} / \\mathsf{flat\\ proper\\ values} / \\mathsf{family} / \\mathsf{class\\text{-}function}", "Multi-Word &amp; Postfix Unary Predicate Symbols (Defined)", sig_unary_pred,
   (htStrong ("[Defined Indivisible Multi-Word &amp; Postfix Predicate Symbols] Formal Definitions:") ^ " In mathematical logic, a 1-ary predicate symbol is a single syntactic operator of formation signature " ^ htCode ("Class.Expression " ^ g_rightwards_arrow ^ " Fm") ^ " regardless of whether its surface notation contains spaces or hyphens. Specifically, " ^ htCode ("(F concentrated set values)") ^ " (" ^ htCode ("TpSymbol \"concentrated set values\"") ^ ", ") ^ ref_entry "def_has_concentrated_values" ^ ") and " ^ htCode ("(F flat proper values)") ^ " (" ^ htCode ("TpSymbol \"flat proper values\"") ^ ", " ^ ref_entry "def_flat_values" ^ ") are each " ^ htStrong ("one single indivisible multi-word unary postfix predicate symbol") ^ " (NOT three separate word tokens), and Entry " ^ ref_entry "def_family" ^ (" defines " ^ htCode ("(F family) " ^ g_long_left_right_arrow ^ " ((F concentrated set values) " ^ g_logical_and ^ " (F flat proper values))") ^ ". Likewise " ^ htCode ("(F set-valued)") ^ " (") ^ ref_entry "def_is_set_valued" ^ "), " ^ htCode ("(F class-function)") ^ " (" ^ ref_entry "def_class_function" ^ "), " ^ htCode ("(F injective)") ^ " (" ^ ref_entry "def_injective_class_function" ^ "), and " ^ htCode ("(f function)") ^ " (" ^ ref_entry "def_set_function" ^ ") are single unary postfix predicate symbols.",
   "symbols/family-pred.html",
   [tbl_entry ("def_has_concentrated_values", "concentrated set values"), tbl_entry ("def_flat_values", "flat proper values"), tbl_entry ("def_family", "family"), tbl_entry ("def_is_set_valued", "set-valued"), tbl_entry ("def_class_function", "class-function"), tbl_entry ("def_injective_class_function", "injective"), tbl_entry ("def_set_function", "function")]),
  ("sym-conditionals", "IF..FI / simple_if / " ^ s_if_dep, "\\mathbf{IF..FI} / \\mathsf{simple\\_if} / \\mathsf{if}_{\\mathsf{dep}}", "Conditional Functional Symbols (Defined)", ("Fm " ^ g_multiplication_sign ^ " Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Class  |  " ^ g_greek_cap_pi ^ "(b:Bool). T(b)"),
   (htStrong ("[Defined] Formal Definitions:") ^ " Class conditional " ^ htCode (g_math_left_white_square_bracket ^ "IF " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " THEN A ELSE B FI" ^ g_math_right_white_square_bracket ^ " = {" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ " | (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " " ^ g_logical_and ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ g_element_of ^ "A)) " ^ g_logical_or ^ " ((" ^ g_not_sign ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ g_element_of ^ "B))}") ^ " where " ^ htCode (g_not_sign ^ "(Enc(" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ ") " ^ g_element_of ^ " FV(" ^ g_math_bold_small_psi ^ ":Fm))") ^ " (") ^ ref_entry "def_class_conditional" ^ ("); polymorphic " ^ htCode ("simple_if(T" ^ g_latin_subscript_small_e ^ "," ^ g_down_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_one ^ " " ^ g_logical_and ^ " simple_if(T" ^ g_latin_subscript_small_e ^ "," ^ g_up_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_two) ^ " (") ^ ref_entry "thm_simple_conditional_true" ^ "); dependent " ^ htCodeOpen ^ s_if_dep ^ ("(" ^ g_down_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_one ^ " " ^ g_logical_and ^ " ") ^ s_if_dep ^ ("(" ^ g_up_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_two ^ htCodeClose ^ " (") ^ ref_entry "thm_dependent_conditional_true" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("def_class_conditional", "IF-THEN-ELSE-FI"), tbl_entry ("thm_simple_conditional_true", "simple_if"), tbl_entry ("thm_dependent_conditional_true", "" ^ s_if_dep ^ "")]),
  ("sym-quote-anti", (g_single_left_pointing_angle_quotation_mark ^ "..." ^ g_single_right_pointing_angle_quotation_mark ^ " / " ^ g_math_left_white_square_bracket ^ "..." ^ g_math_right_white_square_bracket ^ " / " ^ g_left_white_curly_bracket ^ "..." ^ g_right_white_curly_bracket), "\\langle\\dots\\rangle / [\\![\\dots]\\!] / \\lbrace\\!\\!\\lvert\\dots\\rvert\\!\\!\\rbrace", "Kernel Quotation &amp; Antiquotation Operators (Primitive)", ("A " ^ g_rightwards_arrow ^ " A.Expression  |  A.Expression " ^ g_rightwards_arrow ^ " A"),
   (htStrong ("[Primitive / Undefinable Reflection Operators] Natural-Language Definition:") ^ " Explicit syntax quotation " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ "e" ^ g_single_right_pointing_angle_quotation_mark) ^ " suspends evaluation of an expression " ^ htCode "e:A" ^ " and returns its syntactic AST object of type " ^ htCode "A.Expression" ^ " (e.g., " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ g_math_bold_small_phi ^ g_single_right_pointing_angle_quotation_mark ^ " : Fm = Bool.Expression") ^ "). Antiquotation / evaluation " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ " splices or evaluates a syntactic expression " ^ htCode "u:A.Expression" ^ " back into semantic level " ^ htCode "A" ^ ". Binder-variable splice " ^ htCode (g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket) ^ " injects a metavariable " ^ htCode "v:Variable" ^ " into a binding site."),
   "symbols/quotation.html",
   [tbl_entry ("def_class_conditional", "Quotation in Class Conditional"), tbl_entry ("axm_meta_instantiation", "Meta-Instantiation"), tbl_entry ("axm_meta_class_comprehension", "Comprehension Schema"), tbl_entry ("thm_loeb", ("L" ^ g_latin_small_o_with_diaeresis ^ "b's Theorem"))]),
  ("sym-enc-dec", ("Enc / Dec / Emb / " ^ g_greek_small_mu ^ "_A / eval"), "\\mathsf{Enc} / \\mathsf{Dec} / \\mathsf{Emb} / \\mu_A / \\mathsf{eval}", "Kernel Reflection &amp; Coding Symbols (Primitive)", ("A.Expression " ^ g_rightwards_arrow ^ " Class  |  Type.Expression " ^ g_rightwards_arrow ^ " Type"),
   (htStrong ("[Primitive / Undefinable Metatheoretic Operators] Natural-Language Definition:") ^ " " ^ htCode "Enc" ^ " is the injective G" ^ g_latin_small_o_with_diaeresis ^ ("del-Dunaev coding mapping syntactic AST objects into " ^ nameMKTD1 ^ " classes; ") ^ htCode "Dec" ^ " is its partial inverse decoding class codes back into syntax; " ^ htCode "Emb" ^ " embeds lower-level objects into higher sorts; " ^ htCode (g_greek_small_mu ^ "_A") ^ " / " ^ htCode "eval" ^ " interprets syntactic expressions into their semantic denotation in model/conglomerate " ^ htCode "A" ^ "."),
   "symbols/enc.html",
   [tbl_entry ("def_class_conditional", "Enc in FV guard"), tbl_entry ("rul_soundness_of_full_theory", ("Soundness of " ^ g_math_sans_serif_italic_cap_f)), tbl_entry ("axm_meta_instantiation", "eval(A).Expression"), tbl_entry ("axm_meta_generalisation", "Generalisation")]),
  ("sym-fv-ffi", "FV / Ctx.FV / FFI / NFV", "\\mathsf{FV} / \\mathsf{Ctx.FV} / \\mathsf{FFI} / \\mathsf{NFV}", "Kernel Syntactic Hygiene Symbols (Primitive)", ("A.Expression " ^ g_rightwards_arrow ^ " Class  |  A.Expression " ^ g_multiplication_sign ^ " Variable " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Bool"),
   (htStrong ("[Primitive Syntactic Hygiene Operators] Natural-Language Definition:") ^ " " ^ htCode "FV(e:A.Expression)" ^ " returns the class of encoded free variables occurring unbound in syntactic expression " ^ htCode "e" ^ " (strictly requiring " ^ htCode ".Expression" ^ " sort such as " ^ htCode "Fm" ^ " or " ^ htCode "Class.Expression" ^ ", never semantic " ^ htCode "Bool" ^ "). " ^ htCode ("FFI((t:X.Expression),x,(" ^ g_math_bold_small_phi ^ ":Fm))") ^ " holds iff no free variable of " ^ htCode "t" ^ " becomes captured when substituted for free occurrences of " ^ htCode "x" ^ " in " ^ htCode g_math_bold_small_phi ^ ". " ^ htCode ("NFV(X,x,(" ^ g_math_bold_small_beta ^ ":Fm))") ^ " asserts that " ^ htCode "x:X" ^ " does not occur free in " ^ htCode (g_math_bold_small_beta ^ ":Fm") ^ "."),
   "symbols/ffi-pred.html",
   [tbl_entry ("rul_forall_instantiation", "Forall Instantiation"), tbl_entry ("rul_forall_abstraction", "Forall Abstraction"), tbl_entry ("def_class_conditional", ("FV(" ^ g_math_bold_small_psi ^ ":Fm")), tbl_entry ("axm_meta_generalisation", ("Ctx.FV(" ^ g_greek_cap_gamma)), tbl_entry ("axm_meta_class_comprehension", ("FFI((k:Class.Expression)," ^ g_single_left_pointing_angle_quotation_mark ^ "x" ^ g_single_right_pointing_angle_quotation_mark ^ ",(" ^ g_math_bold_small_phi ^ ":Fm)"))]),
  ("sym-binders", (g_for_all ^ " / " ^ g_there_exists ^ " / " ^ g_there_exists ^ "! / ! / {x|" ^ g_math_bold_small_phi ^ "} / " ^ g_greek_small_lamda ^ " / " ^ g_greek_cap_pi ^ " / " ^ g_greek_cap_sigma), "\\forall / \\exists / \\exists! / ! / \\{x\\mid\\varphi\\} / \\lambda / \\Pi / \\Sigma", "Variable-Binding Operators (Binders)", ("(Variable : Type) " ^ g_multiplication_sign ^ " Body " ^ g_rightwards_arrow ^ " Term/Fm"),
   (htStrong ("[Primitive &amp; Defined Binders] Formal &amp; Natural-Language Definitions:") ^ " Universal " ^ htCode (g_for_all ^ "(x:A)," ^ g_math_bold_small_phi) ^ " and Existential " ^ htCode (g_there_exists ^ "(x:A)," ^ g_math_bold_small_phi) ^ " are primitive quantifiers governed by FI/FA/EI/EA (") ^ ref_entry "rul_forall_instantiation" ^ ", " ^ ref_entry "rul_exists_instantiation" ^ ", " ^ ref_entry "rul_forall_abstraction" ^ ", " ^ ref_entry "rul_exists_abstraction" ^ ("); Bounded quantifiers are defined macros: " ^ htCode (g_for_all ^ "(x" ^ g_element_of ^ "Y)," ^ g_math_bold_small_phi ^ " " ^ g_identical_to ^ " " ^ g_for_all ^ "(x:Class),((x" ^ g_element_of ^ "Y)" ^ g_rightwards_arrow ^ g_math_bold_small_phi ^ ")") ^ " and " ^ htCode (g_there_exists ^ "(x" ^ g_element_of ^ "Y)," ^ g_math_bold_small_phi ^ " " ^ g_identical_to ^ " " ^ g_there_exists ^ "(x:Class),((x" ^ g_element_of ^ "Y)" ^ g_logical_and ^ g_math_bold_small_phi ^ ")") ^ "; At-most-one " ^ htCode ("!(x:A)," ^ g_math_bold_small_phi) ^ " (") ^ ref_entry "def_at_most_one_binder" ^ (") and Unique existence " ^ htCode (g_there_exists ^ "!(x:A)," ^ g_math_bold_small_phi ^ " " ^ g_long_left_right_arrow ^ " (" ^ g_there_exists ^ "(x:A)," ^ g_math_bold_small_phi ^ ")" ^ g_logical_and ^ "(!(x:A)," ^ g_math_bold_small_phi ^ ")") ^ " (") ^ ref_entry "def_exists_unique_binder" ^ (") are defined; Class comprehension " ^ htCode ("{x|" ^ g_math_bold_small_phi ^ "}") ^ " (" ^ g_greek_small_kappa ^ "-binder) is the primitive class-forming binder governed by ") ^ ref_entry "axm_class_comprehension" ^ " / " ^ ref_entry "axm_meta_class_comprehension" ^ ("; " ^ htCode g_greek_cap_sigma ^ " (") ^ ref_entry "thm_sigma_model" ^ (") and " ^ htCode (g_greek_cap_pi ^ " / " ^ g_greek_small_lamda) ^ " (") ^ ref_entry "thm_sigma_model" ^ ") are defined over set-valued families.",
   "symbols/binders.html",
   [tbl_entry ("rul_forall_instantiation", (g_for_all ^ " Rules")), tbl_entry ("rul_exists_instantiation", (g_there_exists ^ " Rules")), tbl_entry ("thm_sigma_model", (g_greek_cap_sigma ^ " Type")), tbl_entry ("thm_sigma_model", (g_greek_cap_pi ^ " &amp; " ^ g_greek_small_lamda)), tbl_entry ("def_at_most_one_binder", "! Def"), tbl_entry ("def_exists_unique_binder", (g_there_exists ^ "! Def")), tbl_entry ("axm_meta_class_comprehension", ("{x|" ^ g_math_bold_small_phi ^ "} Schema"))])
];

val structured_types_rows : (string * string * string * string * string * (string * string) list * (string * string) list * (string * string) list * (string * string) list * (string * string) list) list = [
  ("type-class", "Class", "\\mathsf{Class}", ("Huge_Col (Default Object Type; Constant-True Conglomerate " ^ g_greek_small_lamda ^ "(C:Class). " ^ g_down_tack ^ ")"),
   "symbols/class-type.html",
   [tbl_entry ("axm_discourse_non_empty", "Non-emptiness"), tbl_entry ("axm_class_comprehension", "Class Equality")],
   [tbl_entry ("def_empty_set", g_empty_set), tbl_entry ("def_universal_class", "V"), tbl_entry ("axm_meta_class_comprehension", ("Comprehension {x|" ^ g_math_bold_small_phi ^ "}"))],
   [tbl_entry ("axm_class_comprehension", ("Membership x " ^ g_element_of ^ " Y")), tbl_entry ("axm_size_limitation", "Global Choice")],
   [tbl_entry ("axm_meta_class_comprehension", (g_greek_small_kappa ^ "-Beta: k " ^ g_element_of ^ " {x|" ^ g_math_bold_small_phi ^ "} " ^ g_left_right_double_arrow ^ " (k set) " ^ g_logical_and ^ " " ^ g_math_bold_small_phi ^ "[k/x]"))],
   [tbl_entry ("axm_class_comprehension", ("Extensionality: " ^ g_for_all ^ "z(z" ^ g_element_of ^ "X " ^ g_left_right_double_arrow ^ " z" ^ g_element_of ^ "Y) " ^ g_rightwards_arrow ^ " X=Y"))]),
  ("type-bool", "Bool  (Truth)", "\\mathsf{Bool}", "Small_Col / Huge_Col (Two-Element Truth Value Type)",
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_weakening", "Propositional Basis"), tbl_entry ("def_class_conditional", "Bool Formation")],
   [tbl_entry ("axm_prop_ex_falso", (g_down_tack ^ " / true")), tbl_entry ("axm_prop_neg_intro", (g_up_tack ^ " / false"))],
   [tbl_entry ("thm_dependent_conditional_true", "simple_if"), tbl_entry ("thm_dependent_conditional_true", "" ^ s_if_dep ^ " Dependent Elim")],
   [tbl_entry ("thm_dependent_conditional_true", ("simple_if(" ^ g_down_tack ^ ")=t" ^ g_subscript_one ^ ", simple_if(" ^ g_up_tack ^ ")=t" ^ g_subscript_two)), ((entries_page ^ "#") ^ "thm_dependent_conditional_true", "" ^ ref_entry "thm_dependent_conditional_true" ^ " (" ^ s_if_dep ^ ("(" ^ g_down_tack ^ ")=t" ^ g_subscript_one ^ ", ") ^ s_if_dep ^ ("(" ^ g_up_tack ^ ")=t" ^ g_subscript_two ^ ")"))],
   [tbl_entry ("axm_prop_neg_intro", "Two-Valued Exhaustiveness / DNE")]),
  ("type-fm", "Fm  (= Bool.Expression)", "\\mathsf{Fm}", "Huge_Col (Syntactic Formula Expression Type; UExpression TTruth)",
   "symbols/fm-sort.html",
   [tbl_entry ("rul_soundness_of_full_theory", "Syntactic Formula Sort"), tbl_entry ("axm_meta_instantiation", "Fm Quantification")],
   [tbl_entry ("thm_simple_conditional_true", ("Quotation " ^ g_single_left_pointing_angle_quotation_mark ^ "..." ^ g_single_right_pointing_angle_quotation_mark ^ " : Fm")), tbl_entry ("axm_meta_generalisation", (g_single_left_pointing_angle_quotation_mark ^ g_for_all ^ "(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ g_single_right_pointing_angle_quotation_mark))],
   [tbl_entry ("thm_simple_conditional_true", ("Antiquotation " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " &amp; FV(" ^ g_math_bold_small_psi ^ ":Fm")), tbl_entry ("rul_soundness_of_full_theory", ("Soundness " ^ g_math_left_white_square_bracket ^ g_greek_small_psi ^ g_math_right_white_square_bracket))],
   [tbl_entry ("axm_meta_instantiation", ("let v = t in " ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket)), tbl_entry ("axm_meta_class_comprehension", "Substitution under FFI")],
   [tbl_entry ("stm_base_subtheory_of_full", "Injectivity of Enc on Fm")]),
  ("type-sigma", (g_greek_cap_sigma ^ "(a:A), B(a)"), "\\Sigma(a:A), B(a)", "Dependent Sum Conglomerate / Pair Type (" ^ ref_entry "thm_sigma_model" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("thm_sigma_model", (g_greek_cap_sigma ^ " Formation over Family B"))],
   [tbl_entry ("thm_sigma_model", ("Dependent Pair " ^ g_math_left_angle_bracket ^ "a, b" ^ g_math_right_angle_bracket ^ " : " ^ g_greek_cap_sigma ^ "(a:A), B(a"))],
   [tbl_entry ("thm_sigma_model", "Projections fst(p) : A, snd(p) : B(fst(p)")],
   [tbl_entry ("thm_sigma_model", (g_greek_cap_sigma ^ "-Beta: fst(" ^ g_math_left_angle_bracket ^ "a,b" ^ g_math_right_angle_bracket ^ ")=a " ^ g_logical_and ^ " snd(" ^ g_math_left_angle_bracket ^ "a,b" ^ g_math_right_angle_bracket ^ ")=b"))],
   [tbl_entry ("thm_sigma_model", (g_greek_cap_sigma ^ "-Eta: " ^ g_math_left_angle_bracket ^ "fst(p), snd(p)" ^ g_math_right_angle_bracket ^ " = p"))]),
  ("type-pi", (g_greek_cap_pi ^ "(a:A), B(a)"), "\\Pi(a:A), B(a)", "Dependent Product Conglomerate / Function Type (" ^ ref_entry "def_dependent_product" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("def_dependent_product", (g_greek_cap_pi ^ " Formation over Family B")), tbl_entry ("thm_dependent_product_characterization", "Function Characterization")],
   [tbl_entry ("thm_dependent_product_abstraction", ("Abstraction " ^ g_greek_small_lamda ^ "(a:A). F(a) : " ^ g_greek_cap_pi ^ "(a:A), B(a"))],
   [tbl_entry ("def_value_at_arg", "Evaluation valOf(f, a"), tbl_entry ("thm_dependent_product_application", "Application f(a) : B(a")],
   [tbl_entry ("thm_dependent_product_abstraction", (g_greek_cap_pi ^ "-Beta: (" ^ g_greek_small_lamda ^ "(a:A). F(a))(x) = F(x"))],
   [tbl_entry ("thm_dependent_product_extensionality", (g_greek_cap_pi ^ "-Eta: FamEq(f, g, Dom(B)) " ^ g_rightwards_arrow ^ " f = g"))]),
  ("type-nat-omega", ("Nat  /  " ^ g_greek_small_omega), "\\mathsf{Nat} / \\omega", "Peano Natural Numbers / Smallest Successor-Inductive Ordinal (" ^ ref_entry "def_natural_number_models" ^ ", " ^ ref_entry "def_omega" ^ ")",
   "symbols/class-type.html",
   [tbl_entry ("def_inductive_class", "Ind Predicate"), tbl_entry ("def_omega", (g_greek_small_omega ^ " Def")), tbl_entry ("axm_omega_is_set", ("Axiom of Infinity: " ^ g_greek_small_omega ^ " set"))],
   [tbl_entry ("def_natural_number_models", ("0 = " ^ g_empty_set ^ ", n+1 = n " ^ g_union ^ " {n}")), tbl_entry ("thm_omega_inductive", ("Ind(" ^ g_greek_small_omega))],
   [tbl_entry ("def_omega", (g_subset_of_or_equal_to ^ "-Minimality / Peano Induction: Ind(Q) " ^ g_rightwards_arrow ^ " " ^ g_greek_small_omega ^ " " ^ g_subset_of_or_equal_to ^ " Q"))],
   [tbl_entry ("def_natural_number_models", "Peano Recursion Base &amp; Step")],
   [tbl_entry ("thm_omega_in_ordinals", (g_greek_small_omega ^ " " ^ g_element_of ^ " On: Ordinal Extensionality"))]),
  ("type-meta-sorts", "Ctx / Theory / Stmt / Prf / Variable / Type", "\\mathsf{Ctx}, \\mathsf{Theory}, \\mathsf{Stmt}, \\mathsf{Prf}, \\mathsf{Variable}, \\mathsf{Type}", "Kernel Metatheoretic &amp; Reflection Sorts",
   "symbols/theory-sort.html",
   [tbl_entry ("rul_soundness_of_full_theory", "Sequent &amp; Theory Sorts"), tbl_entry ("axm_meta_instantiation", "Type, Ctx, Variable Sorts")],
   [tbl_entry ("stm_base_subtheory_of_full", ("Sequent (" ^ g_math_sans_serif_italic_cap_w ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi))],
   [tbl_entry ("rul_soundness_of_full_theory", ("Soundness of " ^ g_math_sans_serif_italic_cap_f)), tbl_entry ("axm_meta_conecessitation", "CoNecessitation")],
   [tbl_entry ("axm_meta_instantiation", "eval(A) Type Evaluation")],
   [tbl_entry ("thm_loeb", ("L" ^ g_latin_small_o_with_diaeresis ^ "b")), tbl_entry ("thm_second_incompleteness", ("G" ^ g_latin_small_o_with_diaeresis ^ "del 2nd Incompleteness"))])
];

val structured_variables_rows : (string * string * string * string * string * string * string * (string * string) list) list = [
  ("var-formula-greek", (g_math_bold_small_alpha ^ ", " ^ g_math_bold_small_beta ^ ", " ^ g_math_bold_small_gamma ^ ", " ^ g_math_bold_small_phi ^ ", " ^ g_math_bold_small_psi ^ ", " ^ g_math_bold_small_chi), "\\boldsymbol{\\alpha}, \\boldsymbol{\\beta}, \\boldsymbol{\\gamma}, \\boldsymbol{\\varphi}, \\boldsymbol{\\psi}, \\boldsymbol{\\chi}",
   "Syntactic Formula Variables (Greek Letters)", "Fm  (= Bool.Expression)",
   ("Greek letters are strictly reserved for syntactic formulas of type Fm (= Bool.Expression), NEVER semantic Bool. Because they have type Fm, free-variable operators FV(" ^ g_math_bold_small_psi ^ ":Fm) and substitution guards FFI((t:X.Expression), x, (" ^ g_math_bold_small_phi ^ ":Fm)) are well-typed on them."),
   "symbols/formula-metavariables.html",
   [tbl_entry ("axm_prop_weakening", (g_math_bold_small_alpha ^ ", " ^ g_math_bold_small_beta)), tbl_entry ("rul_forall_instantiation", (g_math_bold_small_phi ^ ":Fm")), tbl_entry ("thm_simple_conditional_true", (g_math_bold_small_psi ^ ":Fm in FV(" ^ g_math_bold_small_psi ^ ":Fm")), tbl_entry ("axm_meta_class_comprehension", (g_math_bold_small_phi ^ ":Fm in FFI"))]),
  ("var-set-lowercase", "x, y, z, a, b, c, u, w", "x, y, z, a, b, c, u, w",
   "Lowercase Class Variables (Set-Intended Class Variables)", "Class  (or Class.Expression when quoted)",
   "Class variables (having binder, bound, or free occurrences; note that a Class itself cannot be free or bound) of default type Class that typically range over elements of classes (and hence sets by " ^ ref_entry "def_is_set" ^ "). Always typed as ': Class', never ': Set'.",
   "symbols/variables.html",
   [tbl_entry ("axm_class_comprehension", "Extensionality"), tbl_entry ("def_is_set", "Sethood"), tbl_entry ("axm_meta_class_comprehension", "Comprehension Bound Variable")]),
  ("var-class-uppercase", "A, B, C, K, Q, X, Y, Z", "A, B, C, K, Q, X, Y, Z",
   "Uppercase Object Variables (General Class / Conglomerate Variables)", "Class  |  Type  |  Prop",
   "Variables ranging over arbitrary classes (including proper classes such as V, On), successor-inductive classes Q (" ^ ref_entry "def_omega" ^ "), or conglomerate types A : Type (" ^ ref_entry "axm_meta_instantiation" ^ ").",
   "symbols/variables.html",
   [tbl_entry ("def_subclass", ("Subclass A " ^ g_subset_of_or_equal_to ^ " B")), tbl_entry ("thm_simple_conditional_true", "Branches A, B : Class"), tbl_entry ("def_omega", "Ind(Q"), tbl_entry ("axm_meta_instantiation", "A : Type")]),
  ("var-func-family", "F, R, f, g, s", "F, R, f, g, s",
   "Relation, Family &amp; Class-Function Variables", ("Class  |  Family  |  " ^ g_greek_cap_pi ^ "(a:A), B(a)"),
   "Variables denoting relations, set-valued families, class-functions, or dependent functions.",
   "symbols/variables.html",
   [tbl_entry ("def_value_at_arg", "valOf(F, x"), tbl_entry ("def_class_function", "family(F"), tbl_entry ("def_injective_class_function", "class-function(F")]),
  ("var-meta-syntax", "v, k, t", "v, k, t",
   "Syntactic Variable-Name &amp; Term-Expression Variables", "Variable  |  Name  |  Class.Expression  |  eval(A).Expression",
   "Metatheoretic variables ranging over syntactic variable identifiers (v : Variable, x : Name) and object-language term expressions (k : Class.Expression, t : eval(A).Expression).",
   "symbols/variable-sort.html",
   [tbl_entry ("thm_simple_conditional_true", "v : Variable"), tbl_entry ("axm_meta_instantiation", "t : eval(A).Expression"), tbl_entry ("axm_meta_class_comprehension", "k : Class.Expression")]),
  ("var-dep-branches", s_te ^ ", " ^ st1 ^ ", " ^ st2, "T_{e}, t_{1}, t_{2}",
   "Subscripted Type-Family &amp; Conditional Branch Variables", ("Type  |  (Bool " ^ g_rightwards_arrow ^ " Type)  |  " ^ g_math_left_white_square_bracket) ^ s_te ^ g_math_right_white_square_bracket,
   "Type-expression / family parameter " ^ s_te ^ " and true/false branch witnesses " ^ st1 ^ ", " ^ st2 ^ " in simple_if (" ^ ref_entry "thm_dependent_conditional_true" ^ ") and " ^ s_if_dep ^ " (" ^ ref_entry "thm_dependent_conditional_true" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("thm_dependent_conditional_true", "simple_if"), tbl_entry ("thm_dependent_conditional_true", "" ^ s_if_dep ^ "")]),
  ("var-ctx-theory", (g_greek_cap_gamma ^ ", G, " ^ g_math_sans_serif_italic_cap_t ^ ", " ^ g_math_sans_serif_italic_cap_f ^ ", " ^ g_math_sans_serif_italic_cap_e ^ ", " ^ g_math_sans_serif_italic_cap_w), "\\Gamma, G, \\mathcal{T}, \\mathcal{F}, \\mathcal{E}, \\mathcal{W}",
   "Sequent Context &amp; Formal Theory Variables/Constants", "Ctx  |  Ctx.Expression  |  Theory",
   ("Context variables (" ^ g_greek_cap_gamma ^ " : Ctx, G : Ctx.Expression) and formal theories: r.e. base theory " ^ g_math_sans_serif_italic_cap_t ^ ", non-r.e. theory of the intended model " ^ g_math_sans_serif_italic_cap_f ^ ", unspecified elementary metatheory " ^ g_math_sans_serif_italic_cap_e ^ " " ^ g_element_of ^ " {I") ^ s_sigma_1 ^ (", PA, " ^ g_math_sans_serif_italic_cap_t ^ ", NBG, MK}, and arbitrary theory " ^ g_math_sans_serif_italic_cap_w ^ "."),
   "symbols/theory-sort.html",
   [tbl_entry ("rul_soundness_of_full_theory", (g_math_sans_serif_italic_cap_t ^ ", " ^ g_math_sans_serif_italic_cap_f)), tbl_entry ("axm_meta_instantiation", (g_math_sans_serif_italic_cap_w ^ ", G:Ctx.Expression")), tbl_entry ("thm_loeb", (g_math_sans_serif_italic_cap_e ^ ", " ^ g_math_sans_serif_italic_cap_t ^ " in L" ^ g_latin_small_o_with_diaeresis ^ "b")), tbl_entry ("thm_second_incompleteness", "2nd Incompleteness")])
];

fun render_link_chips links =
  String.concatWith " &middot; " (List.map (fn (h, lbl) =>
    htAA [htAttr "href" h, htAttr "class" "sym-link"] lbl
  ) links);

fun render_three_structured_tables () =
  let
    val sym_rows_html = String.concat (List.map (fn (row_id, sym_u, sym_l, kind, mtype, expl, ppage, def_links) =>
      let
        val sym_a = trim_spaces (unicode_str_to_ansii sym_u)
      in
      "          " ^ htTrA [htAttr "id" row_id, htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (html_escape sym_u)) ^ "\n              " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ ppage ^ "}{" ^ sym_l ^ "}\\)") ^ "\n              " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (htCode (html_escape sym_a))) ^ "\n            ") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htSpanA [htAttr "class" "badge badge-def"] kind) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape mtype)) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (expl ^ " (" ^ htAA [htAttr "href" ppage, htAttr "class" "sym-link"] "Page" ^ ")") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips def_links) ^ "\n          ") ^ "\n"
      end
    ) structured_symbols_rows)

    val type_rows_html = String.concat (List.map (fn (row_id, ty_u, ty_l, mtype, ppage, form_l, intro_l, elim_l, comp_l, uniq_l) =>
      let
        val ty_a = trim_spaces (unicode_str_to_ansii ty_u)
      in
      "          " ^ htTrA [htAttr "id" row_id, htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (html_escape ty_u)) ^ "\n              " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ ppage ^ "}{" ^ ty_l ^ "}\\)") ^ "\n              " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (htCode (html_escape ty_a))) ^ "\n            ") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape mtype) ^ " (" ^ htAA [htAttr "href" ppage, htAttr "class" "sym-link"] ("Symbol Page") ^ ")") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips form_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips intro_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips elim_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips comp_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips uniq_l) ^ "\n          ") ^ "\n"
      end
    ) structured_types_rows)

    val var_rows_html = String.concat (List.map (fn (row_id, var_u, var_l, cat, mtype, expl, ppage, use_links) =>
      let
        val var_a = trim_spaces (unicode_str_to_ansii var_u)
      in
      "          " ^ htTrA [htAttr "id" row_id, htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (html_escape var_u)) ^ "\n              " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ ppage ^ "}{" ^ var_l ^ "}\\)") ^ "\n              " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (htCode (html_escape var_a))) ^ "\n            ") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htSpanA [htAttr "class" "badge badge-thm"] cat) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape mtype)) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (expl ^ " (" ^ htAA [htAttr "href" ppage, htAttr "class" "sym-link"] ("Symbol Page") ^ ")") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips use_links) ^ "\n          ") ^ "\n"
      end
    ) structured_variables_rows)
  in
    "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-architecture"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("0. Formal Logic Architecture of Symbols: Functional Symbols, Predicate Symbols, Binders &amp; Syntactic Types") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Standard mathematical logic (Mendelson, Enderton, Shoenfield, Rautenberg, Bourbaki) and logical framework (Edinburgh LF) classification of symbols in " ^ htStrong (nameMKTD1 ^ "-system") ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "note-box", htAttr "style" "margin-bottom: 1.5rem; line-height: 1.65;"] ("\n      " ^ htUlA [htAttr "style" "margin: 0.25rem 0; padding-left: 1.35rem;"] ("\n        " ^ htLi (htStrong ("What a Symbol Is in Formal Logic (vs. Whitespace Lexemes)") ^ ": In mathematical logic, a " ^ htEm "symbol" ^ " of a formal language is an atomic syntactic constructor of the abstract syntax tree (AST) with a fixed arity and syntactic formation signature &mdash; " ^ htStrong "not" ^ " merely a whitespace-delimited English word. Consequently, multi-word postfix predicates such as " ^ htCode ("concentrated set values") ^ " (AST constructor " ^ htCode ("TpSymbol \"concentrated set values\"") ^ ", Entry " ^ ref_entry "def_has_concentrated_values" ^ ") and " ^ htCode ("flat proper values") ^ " (AST constructor " ^ htCode ("TpSymbol \"flat proper values\"") ^ ", Entry " ^ ref_entry "def_flat_values" ^ ("), which define " ^ htCode ("(F family) " ^ g_long_left_right_arrow ^ " ((F concentrated set values) " ^ g_logical_and ^ " (F flat proper values))") ^ " in Entry ") ^ ref_entry "def_family" ^ ", are each " ^ htStrong ("one single indivisible unary predicate symbol") ^ ", tokenized and hyperlinked as a single unit across Unicode, LaTeX, and ASCII.") ^ "\n" ^ ("        " ^ htLi (htStrong ("Syntactic Formation Types vs. Semantic Interpretation Types") ^ ": Every symbol carries two complementary type signatures: (1) its " ^ htStrong ("Syntactic Formation Type (Arity / AST Sort Signature)") ^ " specifying how it constructs a syntactic term or formula (e.g., " ^ htCode ("Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression") ^ " for a unary functional symbol, " ^ htCode ("Class.Expression " ^ g_rightwards_arrow ^ " Fm") ^ " for a unary predicate symbol, " ^ htCode ("Fm " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Fm") ^ " for a binary logical connective, and " ^ htCode ("Variable " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Class.Expression") ^ " for the class comprehension binder " ^ htCode ("{x | " ^ g_math_bold_small_phi ^ "}") ^ "), and (2) its " ^ htStrong ("Semantic Interpretation Type") ^ " under Tarski valuation " ^ htCode (g_math_left_white_square_bracket ^ g_middle_dot ^ g_math_right_white_square_bracket) ^ " (e.g., " ^ htCode ("Class " ^ g_rightwards_arrow ^ " Class") ^ " or " ^ htCode ("Class " ^ g_rightwards_arrow ^ " Bool") ^ ").") ^ "\n") ^ ("        " ^ htLi (htStrong ("The Four Non-Variable Symbol Classes") ^ ": (a) " ^ htStrong ("Functional Symbols") ^ " (0-ary constants " ^ htCode (g_empty_set ^ ", " ^ g_math_script_cap_v ^ ", On, " ^ g_greek_small_omega ^ " : Class.Expression") ^ "; unary/binary/mixfix term constructors " ^ htCode (g_math_script_cap_p ^ "(X), " ^ g_n_ary_union ^ "X, " ^ g_n_ary_intersection ^ "X, Dom(F), A" ^ g_union ^ "B, A" ^ g_intersection ^ "B, F(x), f[A], {a}, {a,b}, (A,B), |C|, Restrict(F,A), TransfiniteRec(G)") ^ "); (b) " ^ htStrong ("Predicate Symbols") ^ " (primitive " ^ htCode (g_element_of ^ ", =") ^ " and defined prefix/infix/postfix relation constructors " ^ htCode (g_subset_of_or_equal_to ^ ", " ^ s_less_eq ^ ", " ^ g_precedes ^ ", set, proper, singleton, set-valued, concentrated set values, flat proper values, family, class-function, injective, function, Tr, Ord, Card, Ind, Hereditary, Powerful, Pairful, Tight, universe") ^ " producing formulas in " ^ htCode "Fm" ^ "); (c) " ^ htStrong ("Logical Connectives") ^ " (" ^ htCode (g_not_sign ^ ", " ^ g_logical_and ^ ", " ^ g_logical_or ^ ", " ^ g_long_rightwards_arrow ^ ", " ^ g_long_left_right_arrow ^ ", " ^ g_down_tack ^ ", " ^ g_up_tack) ^ " on " ^ htCode "Fm" ^ "); and (d) " ^ htStrong ("Variable-Binding Operators (Binders)") ^ " (quantifiers " ^ htCode (g_for_all ^ ", " ^ g_there_exists ^ ", " ^ g_there_exists ^ "!, !") ^ ", class comprehension " ^ htCode ("{x | " ^ g_math_bold_small_phi ^ "}") ^ ", descriptors " ^ htCode (g_greek_small_iota ^ ", " ^ g_greek_small_epsilon) ^ ", abstraction " ^ htCode (g_greek_small_lamda ^ ", " ^ g_greek_cap_pi ^ ", " ^ g_greek_cap_sigma) ^ ", and explicit substitution " ^ htCode ("let v = t in " ^ g_math_bold_small_phi) ^ ").") ^ "\n") ^ "      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbols-table"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("1. Kernel &amp; Object Symbols Table (Constants, Functions, Predicates, Connectives &amp; Binders)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] (("Structured by Symbol Kind, Metatype/Signature, Semantic Explanation in " ^ nameMKTD1 ^ "-system and " ^ nameMKTD3 ^ "-system, and Direct Hyperlinks to Defining Axioms &amp; Definitions.")) ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htTh "Symbol" ^ "\n            " ^ htTh ("Symbol Kind") ^ "\n            " ^ htTh ("Metatype / Signature") ^ "\n            " ^ htTh ("Kernel Meaning &amp; Semantics") ^ "\n            " ^ htTh ("Defining Axioms, Rules &amp; Definitions") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ sym_rows_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "types-table"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("2. Types, Conglomerates &amp; Kernel Sorts Table (Formation, Intro, Elim, Computation &amp; Uniqueness Rules)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Structured type-theoretically: each conglomerate type or syntactic sort is indexed with hyperlinks to its Formation, Introduction, Elimination, Computation (&beta;), and Uniqueness (&eta;/Extensionality) rules.") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htTh ("Type / Sort") ^ "\n            " ^ htTh ("Metatype / Conglomerate Meaning") ^ "\n            " ^ htTh "Formation" ^ "\n            " ^ htTh ("Introduction (Constructors)") ^ "\n            " ^ htTh ("Elimination (Destructors)") ^ "\n            " ^ htTh ("Computation (&beta;)") ^ "\n            " ^ htTh ("Uniqueness (&eta; / Ext)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ type_rows_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "variables-table"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("3. Variables &amp; Metavariables Table (Sorts, Free-Variable Hygiene &amp; Scoping Conventions)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Structured by Variable Category, Default Type/Metatype (e.g., Greek letters strictly have type " ^ htCode ("Fm = Bool.Expression") ^ ", never " ^ htCode "Bool" ^ "), Hygiene Rules (" ^ htCode "FV" ^ ", " ^ htCode "NFV" ^ ", " ^ htCode "FFI" ^ "), and Canonical Entries.") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htTh "Variables" ^ "\n            " ^ htTh ("Variable Category") ^ "\n            " ^ htTh ("Metatype / Default Type") ^ "\n            " ^ htTh ("Scoping &amp; Free-Variable (FV / FFI) Semantics") ^ "\n            " ^ htTh ("Canonical Entries") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ var_rows_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  end;

(* Explicit Formal Definition or Natural-Language Primitive Specification for every token *)
fun symbol_formal_or_natural_def (sym: string, href: string, desc: string) : string =
  (* [WHY] an if-chain, not a case: the keys are built from named characters (unicodedefs.ML) *)
    if sym = g_element_of then (
        (htStrong ("[Primitive / Undefinable] Natural-Language Definition:") ^ " Binary class-membership relation (" ^ g_left_double_quotation_mark ^ "class " ^ htCode "x" ^ " is an element/member of class " ^ htCode "Y" ^ g_right_double_quotation_mark ^ "). Undefinable primitive at the root of the class-theoretic ontology; governed by Class Comprehension (") ^ ref_entry "axm_class_comprehension" ^ " / " ^ ref_entry "axm_meta_class_comprehension" ^ "), Sethood (" ^ ref_entry "def_is_set" ^ "), and Extensionality (" ^ ref_entry "thm_extensionality" ^ "). Never used for typing (use " ^ htCode ":" ^ ")."
    ) else if sym = g_not_an_element_of then (
        (htStrong ("[Defined Relation] Natural-Language &amp; Formal Definition:") ^ " Negated class membership relation (" ^ g_left_double_quotation_mark ^ "class " ^ htCode "x" ^ " is not an element of class " ^ htCode "Y" ^ g_right_double_quotation_mark ^ "), defined as " ^ htCode ("(x " ^ g_not_an_element_of ^ " Y) " ^ g_long_left_right_arrow ^ " " ^ g_not_sign ^ "(x " ^ g_element_of ^ " Y)") ^ ".")
    ) else if sym = "=" then (
        (htStrong ("[Primitive / Extensional] Natural-Language Definition:") ^ " Identity relation (" ^ g_left_double_quotation_mark ^ htCode "X" ^ " and " ^ htCode "Y" ^ " denote the same object" ^ g_right_double_quotation_mark ^ "); on classes, characterized by Left/Right " ^ g_element_of ^ "-Soundness (") ^ ref_entry "axm_left_in_sound" ^ ", " ^ ref_entry "axm_right_in_sound" ^ ("), Extensionality " ^ htCode ("(" ^ g_for_all ^ "(z:Class)((z" ^ g_element_of ^ "X)" ^ g_long_left_right_arrow ^ "(z" ^ g_element_of ^ "Y)))" ^ g_rightwards_arrow ^ "(X=Y)") ^ " (") ^ ref_entry "thm_extensionality" ^ "), and Intensionality (" ^ ref_entry "thm_intensionality" ^ ")."
    ) else if sym = g_not_equal_to then (
        (htStrong ("[Defined Relation] Natural-Language &amp; Formal Definition:") ^ " Negated identity relation (" ^ g_left_double_quotation_mark ^ htCode "X" ^ " and " ^ htCode "Y" ^ " denote distinct objects" ^ g_right_double_quotation_mark ^ "), defined as " ^ htCode ("(X " ^ g_not_equal_to ^ " Y) " ^ g_long_left_right_arrow ^ " " ^ g_not_sign ^ "(X = Y)") ^ ".")
    ) else if sym = ":" then (
        (htStrong ("[Primitive Kernel Judgment] Natural-Language Definition:") ^ " Typing / conglomerate sort annotation (" ^ g_left_double_quotation_mark ^ "term or variable " ^ htCode "t" ^ " has type/conglomerate " ^ htCode "A" ^ g_right_double_quotation_mark ^ "). Each type " ^ htCode ("A : Type") ^ " is a predicate on the conglomerate of all classes; " ^ htCode "Class" ^ " is the constant-true predicate " ^ htCode (g_greek_small_lamda ^ "(C:Class)." ^ g_down_tack) ^ ".")
    ) else if sym = g_down_tack then (
        (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Verum / logical truth constant (" ^ g_left_double_quotation_mark ^ "the unconditionally true proposition / canonical truth value in " ^ htCode "Bool" ^ g_right_double_quotation_mark ^ "), postulated as a theorem by Axiom A13 (" ^ htCodeOpen) ^ ref_entry "axm_prop_verum" ^ (": " ^ g_down_tack ^ htCodeClose ^ ").")
    ) else if sym = g_up_tack then (
        (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Falsum / logical absurdity (" ^ g_left_double_quotation_mark ^ "the unconditionally false proposition / canonical false value in " ^ htCode "Bool" ^ g_right_double_quotation_mark ^ "), characterized by Axiom A11 (" ^ htCodeOpen) ^ ref_entry "axm_prop_ex_falso" ^ (": " ^ g_up_tack ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ htCodeClose ^ ", Ex Falso Quodlibet).")
    ) else if sym = g_rightwards_arrow then (
        (htStrong ("[Primitive Connective] Natural-Language Definition:") ^ " Material implication (" ^ g_left_double_quotation_mark ^ "if " ^ g_math_bold_small_alpha ^ " then " ^ g_math_bold_small_beta ^ g_right_double_quotation_mark ^ ") and function type arrow, characterized by A01 (Weakening), A02 (Frege distribution), and Rule ") ^ ref_entry "rul_modus_ponens" ^ " (Modus Ponens)."
    ) else if sym = g_long_left_right_arrow then (
        (htStrong ("[Defined Connective] Formal Definition:") ^ " Logical equivalence (" ^ g_left_double_quotation_mark ^ g_math_bold_small_alpha ^ " if and only if " ^ g_math_bold_small_beta ^ g_right_double_quotation_mark ^ "): " ^ htCode ("(" ^ g_math_bold_small_alpha ^ " " ^ g_long_left_right_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_identical_to ^ " ((" ^ g_math_bold_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ") " ^ g_logical_and ^ " (" ^ g_math_bold_small_beta ^ " " ^ g_rightwards_arrow ^ " " ^ g_math_bold_small_alpha ^ "))") ^ ".")
    ) else if sym = g_logical_and then (
        (htStrong ("[Primitive / Axiomatic Connective] Natural-Language Definition:") ^ " Logical conjunction (" ^ g_left_double_quotation_mark ^ "both " ^ g_math_bold_small_alpha ^ " and " ^ g_math_bold_small_beta ^ " hold" ^ g_right_double_quotation_mark ^ "), characterized by A03 (left projection), A04 (right projection), and A05 (conjunction introduction).")
    ) else if sym = g_logical_or then (
        (htStrong ("[Primitive / Axiomatic Connective] Natural-Language Definition:") ^ " Inclusive logical disjunction (" ^ g_left_double_quotation_mark ^ "at least one of " ^ g_math_bold_small_alpha ^ " or " ^ g_math_bold_small_beta ^ " holds" ^ g_right_double_quotation_mark ^ "), characterized by A06, A07 (injections), and A08 (case analysis).")
    ) else if sym = g_not_sign then (
        (htStrong ("[Axiomatic / Defined Connective] Formal &amp; Natural-Language Definition:") ^ " Logical negation (" ^ g_left_double_quotation_mark ^ "not " ^ g_math_bold_small_alpha ^ g_right_double_quotation_mark ^ "), characterized by A09 " ^ htCode ("(" ^ g_not_sign ^ g_math_bold_small_alpha ^ ")" ^ g_rightwards_arrow ^ "(" ^ g_math_bold_small_alpha ^ g_rightwards_arrow ^ g_up_tack ^ ")") ^ ", A10, and A12 " ^ htCode (g_math_bold_small_alpha ^ g_logical_or ^ "(" ^ g_not_sign ^ g_math_bold_small_alpha ^ ")") ^ ".")
    ) else if sym = g_for_all then (
        (htStrong ("[Primitive Binder &amp; Defined Bounded Macro] Definition:") ^ " Universal quantifier (" ^ g_left_double_quotation_mark ^ "for all " ^ htCode "x:A" ^ ", " ^ htCode (g_math_bold_small_phi ^ "(x)") ^ " holds" ^ g_right_double_quotation_mark ^ "), governed by Rules ") ^ ref_entry "rul_forall_instantiation" ^ " (FI) and " ^ ref_entry "rul_forall_abstraction" ^ (" (FA). Bounded form is a defined macro: " ^ htCode (g_for_all ^ "(x" ^ g_element_of ^ "Y)," ^ g_math_bold_small_phi ^ " " ^ g_identical_to ^ " " ^ g_for_all ^ "(x:Class),((x" ^ g_element_of ^ "Y)" ^ g_rightwards_arrow ^ g_math_bold_small_phi ^ ")") ^ ".")
    ) else if sym = g_there_exists then (
        (htStrong ("[Primitive Binder &amp; Defined Bounded Macro] Definition:") ^ " Existential quantifier (" ^ g_left_double_quotation_mark ^ "there exists at least one " ^ htCode "x:A" ^ " such that " ^ htCode (g_math_bold_small_phi ^ "(x)") ^ " holds" ^ g_right_double_quotation_mark ^ "), governed by Rules ") ^ ref_entry "rul_exists_instantiation" ^ " (EI) and " ^ ref_entry "rul_exists_abstraction" ^ (" (EA). Bounded form is a defined macro: " ^ htCode (g_there_exists ^ "(x" ^ g_element_of ^ "Y)," ^ g_math_bold_small_phi ^ " " ^ g_identical_to ^ " " ^ g_there_exists ^ "(x:Class),((x" ^ g_element_of ^ "Y)" ^ g_logical_and ^ g_math_bold_small_phi ^ ")") ^ ".")
    ) else if sym = "!" then (
        htStrongOpen ^ "[Defined Binder] Formal Definition (" ^ ref_entry "def_at_most_one_binder" ^ ("):" ^ htStrongClose ^ " At-most-one binder: " ^ htCode ("(!(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ") " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(v" ^ g_subscript_one ^ ":A)" ^ g_for_all ^ "(v" ^ g_subscript_two ^ ":A)((" ^ g_math_bold_small_phi ^ "[v" ^ g_subscript_one ^ "/v] " ^ g_logical_and ^ " " ^ g_math_bold_small_phi ^ "[v" ^ g_subscript_two ^ "/v]) " ^ g_rightwards_arrow ^ " (v" ^ g_subscript_one ^ " = v" ^ g_subscript_two ^ "))") ^ ".")
    ) else if sym = (g_there_exists ^ "!") then (
        htStrongOpen ^ "[Defined Binder] Formal Definition (" ^ ref_entry "def_exists_unique_binder" ^ ("):" ^ htStrongClose ^ " Unique existence binder: " ^ htCode ("(" ^ g_there_exists ^ "!(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ") " ^ g_long_left_right_arrow ^ " ((" ^ g_there_exists ^ "(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (!(v:A)" ^ g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ "))") ^ ".")
    ) else if sym = "set" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_is_set" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(X:Class)((X set) " ^ g_long_left_right_arrow ^ " (" ^ g_there_exists ^ "(Y:Class)(X " ^ g_element_of ^ " Y)))") ^ " " ^ g_em_dash ^ " a class is a set iff it is an element of some class.")
    ) else if sym = "Set" then (
        htStrongOpen ^ "[Defined Predicate / Restricted Domain] Formal Definition (" ^ ref_entry "def_is_set" ^ ("):" ^ htStrongClose ^ " Denotes sethood " ^ htCode ("(X set) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(Y:Class)(X " ^ g_element_of ^ " Y)") ^ "; note that variables in binders always use the default type " ^ htCode "Class" ^ ", never " ^ htCode "Set" ^ ".")
    ) else if sym = "proper" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_is_proper_class" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(K:Class)((K proper) " ^ g_long_left_right_arrow ^ " (" ^ g_not_sign ^ "(K set)))") ^ " " ^ g_em_dash ^ " a class is a proper class iff it is not a set.")
    ) else if sym = g_empty_set then (
        htStrongOpen ^ "[Defined Constant] Formal Definition (" ^ ref_entry "def_empty_set" ^ ("):" ^ htStrongClose ^ " Empty set/class: " ^ htCode (g_empty_set ^ " = {x | " ^ g_up_tack ^ "}") ^ " " ^ g_em_dash ^ " the unique class containing no elements.")
    ) else if sym = "V" then (
        htStrongOpen ^ "[Defined Constant] Formal Definition (" ^ ref_entry "def_universal_class" ^ ("):" ^ htStrongClose ^ " Universal class of all sets: " ^ htCode (g_math_script_cap_v ^ " = {x | " ^ g_down_tack ^ "}") ^ " " ^ g_em_dash ^ " the proper class whose elements are all sets.")
    ) else if sym = g_subset_of_or_equal_to then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_subclass" ^ ("):" ^ htStrongClose ^ " Subclass inclusion: " ^ htCode (g_for_all ^ "(X:Class)" ^ g_for_all ^ "(Y:Class)((X " ^ g_subset_of_or_equal_to ^ " Y) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(z:Class)((z" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " (z" ^ g_element_of ^ "Y))))") ^ ".")
    ) else if sym = g_math_script_cap_p then (
        htStrongOpen ^ "[Defined / Axiomatic Operator] Formal Specification (" ^ ref_entry "axm_exponent" ^ ("):" ^ htStrongClose ^ " Powerclass / exponent operator: " ^ htCode (g_math_script_cap_p ^ "(X) = {y | y " ^ g_subset_of_or_equal_to ^ " X}") ^ "; by Axiom ") ^ ref_entry "axm_exponent" ^ (", if " ^ htCode "x" ^ " is a set then " ^ htCode (g_math_script_cap_p ^ "(x)") ^ " is a set.")
    ) else if sym = "Tr" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_transitive_class" ^ ("):" ^ htStrongClose ^ " Transitive class predicate: " ^ htCode (g_for_all ^ "(X:Class)(Tr(X) " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(y:Class)((y" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " (y " ^ g_subset_of_or_equal_to ^ " X))))") ^ ".")
    ) else if sym = "Ord" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_ordinal_class" ^ ("):" ^ htStrongClose ^ " Ordinal class predicate: " ^ htCode (g_for_all ^ "(X:Class)(Ord(X) " ^ g_long_left_right_arrow ^ " (Tr(X) " ^ g_logical_and ^ " (" ^ g_for_all ^ "(y:Class)((y" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " Tr(y)))))") ^ ".")
    ) else if sym = "On" then (
        htStrong ("[Defined Constant] Formal Definition (" ^ ref_entry "def_class_of_ordinals" ^ "):") ^ " Class of all ordinal sets: " ^ htCode ("On = {x | Ord(x)}") ^ "."
    ) else if sym = g_n_ary_union then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_unary_union" ^ ("):" ^ htStrongClose ^ " Unary union: " ^ htCode (g_for_all ^ "(X:Class)(" ^ g_n_ary_union ^ "X = {z | " ^ g_there_exists ^ "(y:Class)((z" ^ g_element_of ^ "y) " ^ g_logical_and ^ " (y" ^ g_element_of ^ "X))})") ^ ".")
    ) else if sym = g_n_ary_intersection then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_unary_intersection" ^ ("):" ^ htStrongClose ^ " Unary intersection: " ^ htCode (g_for_all ^ "(X:Class)(" ^ g_n_ary_intersection ^ "X = {z | " ^ g_for_all ^ "(y:Class)((y" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " (z" ^ g_element_of ^ "y))})") ^ ".")
    ) else if sym = g_union then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_binary_union" ^ ("):" ^ htStrongClose ^ " Binary union: " ^ htCode (g_for_all ^ "(A:Class)" ^ g_for_all ^ "(B:Class)((A " ^ g_union ^ " B) = {x | (x" ^ g_element_of ^ "A) " ^ g_logical_or ^ " (x" ^ g_element_of ^ "B)})") ^ ".")
    ) else if sym = g_intersection then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_binary_intersection" ^ ("):" ^ htStrongClose ^ " Binary intersection: " ^ htCode (g_for_all ^ "(A:Class)" ^ g_for_all ^ "(B:Class)((A " ^ g_intersection ^ " B) = {x | (x" ^ g_element_of ^ "A) " ^ g_logical_and ^ " (x" ^ g_element_of ^ "B)})") ^ ".")
    ) else if sym = "Ind" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_inductive_class" ^ ("):" ^ htStrongClose ^ " Narrowest Peano successor-inductive class predicate: " ^ htCode (g_for_all ^ "(X:Class)(Ind(X) " ^ g_long_left_right_arrow ^ " ((" ^ g_empty_set ^ g_element_of ^ "X) " ^ g_logical_and ^ " (" ^ g_for_all ^ "(a:Class)((a" ^ g_element_of ^ "X) " ^ g_rightwards_arrow ^ " ((a" ^ g_union ^ "{a})" ^ g_element_of ^ "X)))))") ^ ".")
    ) else if sym = g_greek_small_omega then (
        htStrongOpen ^ "[Defined Constant] Formal Definition (" ^ ref_entry "def_inductive_class" ^ ("):" ^ htStrongClose ^ " Smallest successor-inductive ordinal and " ^ g_subset_of_or_equal_to ^ "-minimal successor-inductive class: " ^ htCode (g_for_all ^ "(x:Class)((x" ^ g_element_of ^ g_greek_small_omega ^ ") " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(Q:Class)(Ind(Q) " ^ g_rightwards_arrow ^ " (x" ^ g_element_of ^ "Q))))") ^ ".")
    ) else if sym = "Dom" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_big_domain" ^ ("):" ^ htStrongClose ^ " Domain of a class relation: " ^ htCode ("Dom(F) = {x | " ^ g_there_exists ^ "(y:Class)((x,y) " ^ g_element_of ^ " F)}") ^ ".")
    ) else if sym = "valOf" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dependent_conditional_true" ^ ("):" ^ htStrongClose ^ " Value / fiber evaluation of a class relation at argument " ^ htCode "x" ^ ": " ^ htCode ("F(x) = " ^ g_n_ary_union ^ "{y | (x,y) " ^ g_element_of ^ " F}") ^ ".")
    ) else if sym = "singleton" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm)] Formal Definition (") ^ ref_entry "def_is_singleton" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(s:Class)((s singleton) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(y:Class)((y set) " ^ g_logical_and ^ " (s = {y})))") ^ ".")
    ) else if sym = "set-valued" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm)] Formal Definition (") ^ ref_entry "def_is_set_valued" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(F:Class)((F set-valued) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x:Class)((x " ^ g_element_of ^ " Dom(F)) " ^ g_long_rightwards_arrow ^ " (F(x) set)))") ^ ".")
    ) else if sym = "concentrated set values" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"concentrated set values\")] Formal Definition (") ^ ref_entry "def_has_concentrated_values" ^ ("):" ^ htStrongClose ^ " Single indivisible multi-word predicate symbol: " ^ htCode (g_for_all ^ "(F:Class)((F concentrated set values) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) set)) " ^ g_long_rightwards_arrow ^ " ({y | (x,y) " ^ g_element_of ^ " F} singleton)))") ^ ".")
    ) else if sym = "concentrated" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"concentrated set values\")] Formal Definition (") ^ ref_entry "def_has_concentrated_values" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(F:Class)((F concentrated set values) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) set)) " ^ g_long_rightwards_arrow ^ " ({y | (x,y) " ^ g_element_of ^ " F} singleton)))") ^ ".")
    ) else if sym = "flat proper values" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"flat proper values\")] Formal Definition (") ^ ref_entry "def_flat_values" ^ ("):" ^ htStrongClose ^ " Single indivisible multi-word predicate symbol: " ^ htCode (g_for_all ^ "(F:Class)((F flat proper values) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) proper)) " ^ g_long_rightwards_arrow ^ " " ^ g_for_all ^ "(y:Class)(((x,y) " ^ g_element_of ^ " F) " ^ g_long_left_right_arrow ^ " (y " ^ g_element_of ^ " F(x)))))") ^ ".")
    ) else if sym = "flat" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"flat proper values\")] Formal Definition (") ^ ref_entry "def_flat_values" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(F:Class)((F flat proper values) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) proper)) " ^ g_long_rightwards_arrow ^ " " ^ g_for_all ^ "(y:Class)(((x,y) " ^ g_element_of ^ " F) " ^ g_long_left_right_arrow ^ " (y " ^ g_element_of ^ " F(x)))))") ^ ".")
    ) else if sym = "family" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"family\")] Formal Definition (") ^ ref_entry "def_family" ^ ("):" ^ htStrongClose ^ " Set-and-class-valued family defined via the two multi-word predicate symbols: " ^ htCode (g_for_all ^ "(F:Class)((F family) " ^ g_long_left_right_arrow ^ " ((F concentrated set values) " ^ g_logical_and ^ " (F flat proper values)))") ^ ".")
    ) else if sym = "Family" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"family\")] Formal Definition (") ^ ref_entry "def_family" ^ ("):" ^ htStrongClose ^ " Set-and-class-valued family: " ^ htCode (g_for_all ^ "(F:Class)((F family) " ^ g_long_left_right_arrow ^ " ((F concentrated set values) " ^ g_logical_and ^ " (F flat proper values)))") ^ ".")
    ) else if sym = "class-function" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"class-function\")] Formal Definition (") ^ ref_entry "def_class_function" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(F:Class)((F class-function) " ^ g_long_left_right_arrow ^ " ((F family) " ^ g_logical_and ^ " (F set-valued)))") ^ ".")
    ) else if sym = "injective" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"injective\")] Formal Definition (") ^ ref_entry "def_injective_class_function" ^ ("):" ^ htStrongClose ^ " " ^ htCode (g_for_all ^ "(F:Class)((F injective) " ^ g_long_left_right_arrow ^ " ((F class-function) " ^ g_logical_and ^ " " ^ g_for_all ^ "(x:Class)" ^ g_for_all ^ "(y:Class)(((x " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " ((y " ^ g_element_of ^ " Dom(F)) " ^ g_logical_and ^ " (F(x) = F(y)))) " ^ g_long_rightwards_arrow ^ " (x = y))))") ^ ".")
    ) else if sym = "function" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"function\")] Formal Definition (") ^ ref_entry "def_set_function" ^ ("):" ^ htStrongClose ^ " Set-sized function: " ^ htCode (g_for_all ^ "(f:Class)((f function) " ^ g_long_left_right_arrow ^ " ((f class-function) " ^ g_logical_and ^ " (f set)))") ^ ".")
    ) else if sym = "Func" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm, AST Constructor: TpSymbol \"function\")] Formal Definition (") ^ ref_entry "def_set_function" ^ ("):" ^ htStrongClose ^ " Set-sized function: " ^ htCode (g_for_all ^ "(f:Class)((f function) " ^ g_long_left_right_arrow ^ " ((f class-function) " ^ g_logical_and ^ " (f set)))") ^ ".")
    ) else if sym = "semi-singleton" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ g_rightwards_arrow ^ " Fm)] Formal Definition (") ^ ref_entry "def_semi_singleton" ^ ("):" ^ htStrongClose ^ " At-most-one-element class: " ^ htCode (g_for_all ^ "(s:Class)((s semi-singleton) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(u:Class)" ^ g_for_all ^ "(v:Class)(((u " ^ g_element_of ^ " s) " ^ g_logical_and ^ " (v " ^ g_element_of ^ " s)) " ^ g_long_rightwards_arrow ^ " (u = v)))") ^ ".")
    ) else if sym = "opairK" then (
        (htStrongOpen ^ "[Defined Binary Functional Symbol (Syntactic Type: Class.Expression " ^ g_multiplication_sign ^ " Class.Expression " ^ g_rightwards_arrow ^ " Class.Expression)] Formal Definition (") ^ ref_entry "def_kuratowski_pair" ^ ("):" ^ htStrongClose ^ " Kuratowski set-level ordered pair: " ^ htCode (g_for_all ^ "(a:Class)" ^ g_for_all ^ "(b:Class)(opairK(a, b) = {{a, a}, {a, b}})") ^ ".")
    ) else if sym = "sss" then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_semi_singleton_subclass" ^ ("):" ^ htStrongClose ^ " Semi-singleton subclass relation: " ^ htCode ("(s sss A) " ^ g_long_left_right_arrow ^ " ((s semi-singleton) " ^ g_logical_and ^ " (s " ^ g_subset_of_or_equal_to ^ " A))") ^ ".")
    ) else if sym = g_greek_cap_sigma then (
        htStrongOpen ^ "[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "thm_sigma_model" ^ ("):" ^ htStrongClose ^ " Dependent sum over a family " ^ htCode "B" ^ ": " ^ htCode ("(x,y) " ^ g_element_of ^ " " ^ g_greek_cap_sigma ^ "(B) " ^ g_long_left_right_arrow ^ " ((x" ^ g_element_of ^ "Dom(B)) " ^ g_logical_and ^ " (y" ^ g_element_of ^ "B(x)))") ^ ".")
    ) else if sym = g_greek_cap_pi then (
        htStrongOpen ^ "[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "thm_sigma_model" ^ ("):" ^ htStrongClose ^ " Dependent product over a family " ^ htCode "B" ^ ": " ^ htCode ("(f : " ^ g_greek_cap_pi ^ "(B)) " ^ g_long_left_right_arrow ^ " ((f is a family) " ^ g_logical_and ^ " (Dom(f)=Dom(B)) " ^ g_logical_and ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "Dom(B))(f(x)" ^ g_element_of ^ "B(x)))") ^ ".")
    ) else if sym = g_greek_small_lamda then (
        htStrongOpen ^ "[Defined / Primitive Binder] Formal Definition (" ^ ref_entry "thm_sigma_model" ^ ("):" ^ htStrongClose ^ " Function / family abstraction " ^ htCode ("(" ^ g_greek_small_lamda ^ "(x:A). t(x))") ^ "; on classes, " ^ htCode ("(" ^ g_greek_small_lamda ^ "x. t) = {(x,s) | s sss t}") ^ " satisfying " ^ htCode ("(" ^ g_greek_small_lamda ^ "x. t)(x) = t") ^ " (") ^ ref_entry "thm_family_evaluation" ^ ")."
    ) else if sym = s_less_eq then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_card_less_eq" ^ ("):" ^ htStrongClose ^ " Cardinality injection order: " ^ htCode ("(A " ^ s_less_eq ^ " B) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(f:Class)((f is injective) " ^ g_logical_and ^ " (A" ^ g_subset_of_or_equal_to ^ "Dom(f)) " ^ g_logical_and ^ " (f[A]" ^ g_subset_of_or_equal_to ^ "B))") ^ ".")
    ) else if sym = g_precedes then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_card_less" ^ ("):" ^ htStrongClose ^ " Strict cardinality order: " ^ htCode ("(A " ^ g_precedes ^ " B) " ^ g_long_left_right_arrow ^ " " ^ g_not_sign ^ "(B " ^ s_less_eq ^ " A)") ^ ".")
    ) else if sym = "Card" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_is_cardinal" ^ ("):" ^ htStrongClose ^ " Initial-ordinal cardinal predicate: " ^ htCode ("Card(K) " ^ g_long_left_right_arrow ^ " " ^ g_there_exists ^ "(C:Class)(|C| = K)") ^ " where " ^ htCode ("|C| = " ^ g_n_ary_intersection ^ "{w | (w" ^ g_element_of ^ "On) " ^ g_logical_and ^ " (C " ^ s_less_eq ^ " w)}") ^ " (") ^ ref_entry "def_cardinality" ^ ")."
    ) else if sym = "Hereditary" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_hereditary_class" ^ ("):" ^ htStrongClose ^ " Subclass-closed class: " ^ htCode ("Hereditary(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)((" ^ g_math_script_cap_p ^ "(x) " ^ g_intersection ^ " " ^ g_math_script_cap_v ^ ") " ^ g_subset_of_or_equal_to ^ " U)") ^ ".")
    ) else if sym = "Powerful" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_powerful_class" ^ ("):" ^ htStrongClose ^ " Power-set-closed class: " ^ htCode ("Powerful(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)(" ^ g_math_script_cap_p ^ "(x) " ^ g_element_of ^ " U)") ^ ".")
    ) else if sym = "Pairful" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_pairful_class" ^ ("):" ^ htStrongClose ^ " Unordered-pair-closed class: " ^ htCode ("Pairful(U) " ^ g_long_left_right_arrow ^ " " ^ g_for_all ^ "(x" ^ g_element_of ^ "U)" ^ g_for_all ^ "(y" ^ g_element_of ^ "U)({x,y} " ^ g_element_of ^ " U)") ^ ".")
    ) else if sym = "Tight" then (
        "For each subclass B of U, B belongs to U exactly when B is strictly smaller than U. See " ^
        ref_entry "def_tight_class" ^ "."
    ) else if sym = "class-universe" then (
        "The six class-universe conditions are defined in " ^ ref_entry "def_class_universe" ^ "."
    ) else if sym = "universe" then (
        "The conjunction of class-universe and sethood is defined in " ^ ref_entry "def_universe" ^ "."
    ) else if sym = "mark" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " Dunaev class-list index tagging operator: " ^ htCode ("mark(A,n) = ({{0,n}} " ^ g_union ^ " {({{{a}},n}:Class) | a" ^ g_element_of ^ "A})") ^ ", enabling lists and ordered pairs of arbitrary proper classes.")
    ) else if sym = "pr1" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_dunaev_ordered_pair" ^ ("):" ^ htStrongClose ^ " First projection of a Dunaev class-pair: " ^ htCode ("pr1(L) = {a | ({{{a}},1} " ^ g_element_of ^ " L)}") ^ ", satisfying " ^ htCode ("pr1((A,B)) = A") ^ " for all classes " ^ htCode "A,B:Class" ^ ".")
    ) else if sym = "pr2" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dunaev_first_projection" ^ ("):" ^ htStrongClose ^ " Second projection of a Dunaev class-pair: " ^ htCode ("pr2(L) = {b | ({{{b}},2} " ^ g_element_of ^ " L)}") ^ ", satisfying " ^ htCode ("pr2((A,B)) = B") ^ " for all classes " ^ htCode "A,B:Class" ^ ".")
    ) else if sym = "Restrict" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_domain_restriction" ^ ("):" ^ htStrongClose ^ " Domain restriction of a class relation or function " ^ htCode "F" ^ " to class " ^ htCode "A" ^ ": " ^ htCode ("Restrict(F, A) = {z : Class | (z " ^ g_element_of ^ " F) " ^ g_logical_and ^ " (pr1(z) " ^ g_element_of ^ " A)}") ^ ".")
    ) else if sym = "TransfiniteApprox" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_transfinite_approximation" ^ ("):" ^ htStrongClose ^ " Transfinite recursion approximation predicate on ordinal domains: " ^ htCode ("TransfiniteApprox(G, g) " ^ g_long_left_right_arrow ^ " ((g function) " ^ g_logical_and ^ " (Dom(g) " ^ g_element_of ^ " On) " ^ g_logical_and ^ " " ^ g_for_all ^ "(B:Class)" ^ g_for_all ^ "(X:Class)(((B " ^ g_element_of ^ " Dom(g)) " ^ g_logical_and ^ " (X = Restrict(g, B))) " ^ g_rightwards_arrow ^ " (g(B) = G(X))))") ^ ".")
    ) else if sym = "TransfiniteRec" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_transfinite_recursion_graph" ^ ("):" ^ htStrongClose ^ " Canonical transfinite recursion class-function graph on " ^ htCode "On" ^ ": " ^ htCode ("TransfiniteRec(G) = " ^ g_n_ary_union ^ "{g : Class | TransfiniteApprox(G, g)}") ^ ".")
    ) else if sym = "VonNeumannStepG" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_von_neumann_step_generator" ^ ("):" ^ htStrongClose ^ " Von Neumann cumulative hierarchy transfinite step generator: " ^ htCode ("VonNeumannStepG(f) = " ^ g_n_ary_union ^ "{Y : Class | " ^ g_there_exists ^ "(B:Class)((B " ^ g_element_of ^ " Dom(f)) " ^ g_logical_and ^ " (Y = " ^ g_math_script_cap_p ^ "(f(B))))}") ^ ".")
    ) else if sym = "IF" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Class conditional " ^ htCode (g_math_left_white_square_bracket ^ "IF " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " THEN A ELSE B FI" ^ g_math_right_white_square_bracket ^ " = {" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ " | (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " " ^ g_logical_and ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ g_element_of ^ "A)) " ^ g_logical_or ^ " ((" ^ g_not_sign ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ g_element_of ^ "B))}") ^ " where " ^ htCode (g_not_sign ^ "(Enc(" ^ g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket ^ ") " ^ g_element_of ^ " FV(" ^ g_math_bold_small_psi ^ ":Fm))") ^ ".")
    ) else if sym = "THEN" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Then-branch delimiter of class conditional " ^ htCode (g_math_left_white_square_bracket ^ "IF " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " THEN A ELSE B FI" ^ g_math_right_white_square_bracket) ^ ".")
    ) else if sym = "ELSE" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Else-branch delimiter of class conditional " ^ htCode (g_math_left_white_square_bracket ^ "IF " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " THEN A ELSE B FI" ^ g_math_right_white_square_bracket) ^ ".")
    ) else if sym = "FI" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Closing delimiter of class conditional " ^ htCode (g_math_left_white_square_bracket ^ "IF " ^ g_math_left_white_square_bracket ^ g_math_bold_small_psi ^ g_math_right_white_square_bracket ^ " THEN A ELSE B FI" ^ g_math_right_white_square_bracket) ^ ".")
    ) else if sym = "simple_if" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_simple_conditional_true" ^ ("):" ^ htStrongClose ^ " Polymorphic non-dependent conditional over " ^ htCode ("T" ^ g_latin_subscript_small_e ^ ":Type") ^ ": " ^ htCode ("simple_if(T" ^ g_latin_subscript_small_e ^ "," ^ g_down_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_one ^ " " ^ g_logical_and ^ " simple_if(T" ^ g_latin_subscript_small_e ^ "," ^ g_up_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_two) ^ ".")
    ) else if sym = "if_dep" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dependent_conditional_true" ^ ("):" ^ htStrongClose ^ " Dependent conditional over type family " ^ htCode ("T" ^ g_latin_subscript_small_e ^ ":Bool" ^ g_rightwards_arrow ^ "Type") ^ ": " ^ htCodeOpen ^ "(") ^ s_if_dep ^ ("(b,t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ "):" ^ g_math_left_white_square_bracket ^ "T" ^ g_latin_subscript_small_e ^ "(b)" ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (") ^ s_if_dep ^ ("(" ^ g_down_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_one ^ ") " ^ g_logical_and ^ " (") ^ s_if_dep ^ ("(" ^ g_up_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_two ^ ")" ^ htCodeClose ^ ".")
    ) else if sym = g_single_left_pointing_angle_quotation_mark then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left syntactic quotation bracket " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ "e" ^ g_single_right_pointing_angle_quotation_mark) ^ " reifying an object-language formula or term " ^ htCode "e:A" ^ " into its syntactic AST representation of sort " ^ htCode "A.Expression" ^ " (e.g., " ^ htCode ("Fm = Bool.Expression") ^ ").")
    ) else if sym = g_single_right_pointing_angle_quotation_mark then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right syntactic quotation bracket " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ "e" ^ g_single_right_pointing_angle_quotation_mark) ^ " closing a quoted syntactic expression of sort " ^ htCode "A.Expression" ^ ".")
    ) else if sym = g_math_left_angle_bracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left angle bracket: syntactic " ^ htEm "quotation" ^ " " ^ htCode (g_math_left_angle_bracket ^ g_greek_small_phi ^ g_math_right_angle_bracket) ^ " (LaTeX " ^ htCode "\\langle\\varphi\\rangle" ^ "; Unicode form " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ g_greek_small_phi ^ g_single_right_pointing_angle_quotation_mark) ^ ", NOTATION.txt), constructor " ^ htCode ("HQuote : A " ^ g_rightwards_arrow ^ " A.Expression") ^ ". With a comma, " ^ htCode (g_math_left_angle_bracket ^ "a, b" ^ g_math_right_angle_bracket) ^ " is an ordered or dependent pair. Angle brackets are never antiquotation brackets; antiquotation is " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ ".")
    ) else if sym = g_math_right_angle_bracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right angle bracket closing a quotation " ^ htCode (g_math_left_angle_bracket ^ g_greek_small_phi ^ g_math_right_angle_bracket) ^ " or a pair " ^ htCode (g_math_left_angle_bracket ^ "a, b" ^ g_math_right_angle_bracket) ^ " (see the left bracket).")
    ) else if sym = g_math_left_white_square_bracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left antiquotation bracket " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ " (constructor " ^ htCode "EAnti" ^ ", NOTATION.txt): takes " ^ htCode ("u : A.Expression") ^ " one metalevel down to " ^ htCode "A" ^ " by splicing it into the surrounding quotation. Evaluation is the separate constructor " ^ htCode "EEval" ^ ", written " ^ htCode "eval(u)" ^ ". Dual of quotation " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ " " ^ g_single_right_pointing_angle_quotation_mark) ^ " / " ^ htCode (g_math_left_angle_bracket ^ " " ^ g_math_right_angle_bracket) ^ ".")
    ) else if sym = g_math_right_white_square_bracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right antiquotation bracket closing " ^ htCode (g_math_left_white_square_bracket ^ "u" ^ g_math_right_white_square_bracket) ^ ".")
    ) else if sym = g_left_white_curly_bracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left binder-variable splice bracket " ^ htCode (g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket) ^ " injecting a metavariable " ^ htCode "v:Variable" ^ " into a binding site or bound occurrence.")
    ) else if sym = g_right_white_curly_bracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right binder-variable splice bracket " ^ htCode (g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket) ^ ".")
    ) else if sym = g_z_notation_left_image_bracket then (
        (htStrong ("[Primitive Metalevel Delimiter] Natural-Language Definition:") ^ " Left metalevel substitution / grouping delimiter " ^ htCode (g_z_notation_left_image_bracket ^ "..." ^ g_z_notation_right_image_bracket) ^ ".")
    ) else if sym = g_z_notation_right_image_bracket then (
        (htStrong ("[Primitive Metalevel Delimiter] Natural-Language Definition:") ^ " Right metalevel substitution / grouping delimiter " ^ htCode (g_z_notation_left_image_bracket ^ "..." ^ g_z_notation_right_image_bracket) ^ ".")
    ) else if sym = "Enc" then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Injective G" ^ g_latin_small_o_with_diaeresis ^ "del-Dunaev encoding mapping syntactic expressions " ^ htCode "u:A.Expression" ^ (" into " ^ nameMKTD1 ^ " classes ") ^ htCode "Enc(u):Class" ^ ".")
    ) else if sym = "Dec" then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Partial inverse decoding operator mapping class codes back into typed syntactic expressions " ^ htCode "A.Expression" ^ ".")
    ) else if sym = "Emb" then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Structure-preserving syntactic/semantic embedding of a lower-level sort or subtheory into a richer sort or theory.")
    ) else if sym = g_rightwards_arrow_with_hook then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Syntactic/semantic theory embedding arrow (" ^ htCode "Emb" ^ ").")
    ) else if sym = (g_greek_small_mu ^ "_A") then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit Tarski-Dunaev valuation / interpretation mapping a syntactic expression of sort " ^ htCode "A.Expression" ^ " to its semantic denotation in " ^ htCode "A" ^ ".")
    ) else if sym = "mu_A" then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit Tarski-Dunaev valuation / interpretation mapping a syntactic expression of sort " ^ htCode "A.Expression" ^ " to its semantic denotation in " ^ htCode "A" ^ ".")
    ) else if sym = (g_greek_small_mu ^ "_Variable") then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit valuation for the syntactic " ^ htCode "Variable" ^ " sort.")
    ) else if sym = (g_greek_small_mu ^ "_Nat") then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit valuation for the " ^ htCode "Nat" ^ " sort.")
    ) else if sym = "eval" then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Type-expression and formula evaluation mapping " ^ htCode "A:Type.Expression" ^ " to " ^ htCode "eval(A):Type" ^ " and " ^ htCode (g_math_bold_small_phi ^ ":Fm") ^ " to " ^ htCode (g_math_left_white_square_bracket ^ g_math_bold_small_phi ^ g_math_right_white_square_bracket ^ ":Bool") ^ ".")
    ) else if sym = "FV" then (
        (htStrong ("[Primitive Syntactic Hygiene Operator] Natural-Language Definition:") ^ " Type-qualified operator (" ^ htCode "Fm.FV" ^ ", " ^ htCode "Ctx.FV" ^ ", " ^ htCode "ClassTerm.FV" ^ ") returning the class of encoded free variables occurring unbound in a syntactic expression (note: the 2-argument predicate " ^ htCode ("Fm.IFV(x," ^ g_math_bold_small_psi ^ ")") ^ " is preferred over " ^ htCode ("x " ^ g_element_of ^ " Fm.FV(" ^ g_math_bold_small_psi ^ ")") ^ ").")
    ) else if sym = "IFV" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " Type-qualified 2-argument predicate (" ^ htCode ("Fm.IFV(x," ^ g_math_bold_small_psi ^ ")") ^ ", " ^ htCode ("Ctx.IFV(v," ^ g_greek_cap_gamma ^ ")") ^ ", " ^ htCode "ClassTerm.IFV(x,k)" ^ ") asserting that a variable occurs free in a formula, context, or class term.")
    ) else if sym = "FFI" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " Type-qualified 3-argument predicate " ^ htCode ("Fm.FFI((t:X.Expression),x," ^ g_math_bold_small_phi ^ ")") ^ " (" ^ g_left_double_quotation_mark ^ "Free For Instantiation" ^ g_right_double_quotation_mark ^ ") holding iff no free variable of term expression " ^ htCode "t" ^ " becomes bound when substituted for free occurrences of variable " ^ htCode "x" ^ " in formula " ^ htCode g_math_bold_small_phi ^ ".")
    ) else if sym = "NFV" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " " ^ htCode ("NFV(X,x,(" ^ g_math_bold_small_beta ^ ":Fm))") ^ " asserts that variable " ^ htCode "x" ^ " of sort " ^ htCode "X" ^ " does not occur free in syntactic formula " ^ htCode (g_math_bold_small_beta ^ ":Fm") ^ ".")
    ) else if sym = "Fresh" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " Variable freshness predicate asserting that a variable does not occur in a given syntactic expression or context.")
    ) else if sym = g_right_tack then (
        (htStrong ("[Primitive Metatheoretic Judgment] Natural-Language Definition:") ^ " Formal derivability turnstile " ^ htCode ("(" ^ g_math_sans_serif_italic_cap_w ^ ", " ^ g_greek_cap_gamma ^ " " ^ g_right_tack ^ " " ^ g_math_bold_small_phi ^ ")") ^ " asserting that syntactic formula " ^ htCode (g_math_bold_small_phi ^ ":Fm") ^ " is formally derivable in theory " ^ htCode (g_math_sans_serif_italic_cap_w ^ ":Theory") ^ " from hypothesis context " ^ htCode (g_greek_cap_gamma ^ ":Ctx") ^ ".")
    ) else if sym = "Class" then (
        (htStrong ("[Primitive Default Type / Conglomerate] Natural-Language Definition:") ^ " The default object type of all classes (both sets and proper classes); in conglomerate semantics, the constant-true predicate " ^ htCode (g_greek_small_lamda ^ "(C:Class)." ^ g_down_tack) ^ ".")
    ) else if sym = "Bool" then (
        (htStrong ("[Primitive Semantic Type] Natural-Language Definition:") ^ " The 2-element semantic truth-value conglomerate inhabited by truth values (" ^ htCode (g_down_tack ^ "/true") ^ ", " ^ htCode (g_up_tack ^ "/false") ^ ") and eliminated by " ^ htCode "simple_if" ^ " (") ^ ref_entry "thm_simple_conditional_true" ^ ") and " ^ htCode s_if_dep ^ " (" ^ ref_entry "thm_dependent_conditional_true" ^ ")."
    ) else if sym = "Fm" then (
        (htStrong ("[Primitive Syntactic Sort] Formal &amp; Natural-Language Definition:") ^ " " ^ htCode ("Fm " ^ g_identical_to ^ " Bool.Expression") ^ " " ^ g_em_dash ^ " the syntactic sort of object-language formula ASTs, inhabited by Greek formula variables (" ^ htCode (g_math_bold_small_alpha ^ "," ^ g_math_bold_small_beta ^ "," ^ g_math_bold_small_gamma ^ "," ^ g_math_bold_small_phi ^ "," ^ g_math_bold_small_psi ^ "," ^ g_math_bold_small_chi ^ ":Fm") ^ ") and quoted formulas " ^ htCode (g_single_left_pointing_angle_quotation_mark ^ "..." ^ g_single_right_pointing_angle_quotation_mark) ^ ".")
    ) else if sym = "Prop" then (
        (htStrong ("[Primitive Curry-Howard Universe] Natural-Language Definition:") ^ (" In " ^ nameMKTD3 ^ "-system, the universe of propositions-as-types where each formula ") ^ htCode "A:Prop" ^ " is the type of its proof terms " ^ htCode "p:A" ^ ".")
    ) else if sym = "Type" then (
        (htStrong ("[Primitive Metasort] Natural-Language Definition:") ^ (" The sort of all types. It is not itself a type; an " ^ nameMKTD1 ^ " type annotation is a large type (a predicate on the classes)."))
    ) else (
        if sym = s_if_dep then
          htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dependent_conditional_true" ^ ("):" ^ htStrongClose ^ " Dependent conditional over type family " ^ htCode ("T" ^ g_latin_subscript_small_e ^ ":Bool" ^ g_rightwards_arrow ^ "Type") ^ ": " ^ htCodeOpen ^ "(") ^ s_if_dep ^ ("(b,t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ "):" ^ g_math_left_white_square_bracket ^ "T" ^ g_latin_subscript_small_e ^ "(b)" ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (") ^ s_if_dep ^ ("(" ^ g_down_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_one ^ ") " ^ g_logical_and ^ " (") ^ s_if_dep ^ ("(" ^ g_up_tack ^ ",t" ^ g_subscript_one ^ ",t" ^ g_subscript_two ^ ")=t" ^ g_subscript_two ^ ")" ^ htCodeClose ^ ".")
        else if String.isSubstring "symbols/variables.html" href orelse String.isSubstring "symbols/formula-metavariables.html" href orelse String.isSubstring "symbols/variable-sort.html" href then
          htStrong ("[Typed Variable / Metavariable] Natural-Language Definition:") ^ " " ^ html_escape desc ^ " &mdash; bound or free schematic variable governed by capture-avoiding substitution (" ^ htCode "FFI" ^ ") and free-variable hygiene (" ^ htCode "FV" ^ "); see " ^ htAA [htAttr "href" href, htAttr "class" "sym-link"] (htCode (html_escape href)) ^ "."
        else if String.isSubstring "symbols/" href then
          htStrong ("[Primitive / Structural Kernel Symbol] Natural-Language Definition:") ^ " " ^ html_escape desc ^ " &mdash; see linked " ^ htAA [htAttr "href" href, htAttr "class" "sym-link"] ("Symbol Page") ^ " for full typing rules and formal semantics."
        else
          htStrong ("[Defined / Axiomatic Kernel Symbol] Formal Specification:") ^ " " ^ html_escape desc ^ " &mdash; formally specified at " ^ htAA [htAttr "href" (entries_page ^ href), htAttr "class" "sym-link"] (htCode (entries_page ^ href)) ^ "."
    )
;
