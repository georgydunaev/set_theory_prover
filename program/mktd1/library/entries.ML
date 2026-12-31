(** Example: "
fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_data        = DShow (_show),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

" **)


(*** 1) Propositional logic ***)

fun A01_axm_entry () : Entry = (
{
  field_title       = "A01",
  field_yty         = YAxm,
  field_data        = DFm (A01_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A02_axm_entry () : Entry = (
{
  field_title       = "A02",
  field_yty         = YAxm,
  field_data        = DFm (A02_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A03_axm_entry () : Entry = (
{
  field_title       = "A03",
  field_yty         = YAxm,
  field_data        = DFm (A03_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A04_axm_entry () : Entry = (
{
  field_title       = "A04",
  field_yty         = YAxm,
  field_data        = DFm (A04_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A05_axm_entry () : Entry = (
{
  field_title       = "A05",
  field_yty         = YAxm,
  field_data        = DFm (A05_axm_fm),
  field_opt_comment = SOME ("Conjunction Introduction (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_logical_and ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ "))). The biconditional is introduced by axm_prop_iff_intro and eliminated by axm_prop_iff_forward and axm_prop_iff_backward."),
  field_cmd         = Unit_id
});


fun A06_axm_entry () : Entry = (
{
  field_title       = "A06",
  field_yty         = YAxm,
  field_data        = DFm (A06_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A07_axm_entry () : Entry = (
{
  field_title       = "A07",
  field_yty         = YAxm,
  field_data        = DFm (A07_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A08_axm_entry () : Entry = (
{
  field_title       = "A08",
  field_yty         = YAxm,
  field_data        = DFm (A08_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A09_axm_entry () : Entry = (
{
  field_title       = "A09",
  field_yty         = YAxm,
  field_data        = DFm (A09_axm_fm),
  field_opt_comment = SOME ("Negation Elimination (Contradiction to Bottom): (" ^ g_not_sign ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ ") " ^ g_long_rightwards_arrow ^ " (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_up_tack ^ ")."),
  field_cmd         = Unit_id
});


fun A10_axm_entry () : Entry = (
{
  field_title       = "A10",
  field_yty         = YAxm,
  field_data        = DFm (A10_axm_fm),
  field_opt_comment = SOME ("Negation Introduction (Reductio Ad Absurdum): (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ ") " ^ g_long_rightwards_arrow ^ " ((" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_not_sign ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ ") " ^ g_long_rightwards_arrow ^ " " ^ g_not_sign ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ ")."),
  field_cmd         = Unit_id
});


fun A11_axm_entry () : Entry = (
{
  field_title       = "A11",
  field_yty         = YAxm,
  field_data        = DFm (A11_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A12_axm_entry () : Entry = (
{
  field_title       = "A12",
  field_yty         = YAxm,
  field_data        = DFm (A12_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun A13_axm_entry () : Entry = (
{
  field_title       = "A13",
  field_yty         = YAxm,
  field_data        = DFm (A13_axm_fm),
  field_opt_comment = SOME ("Verum / Truth Introduction Axiom (" ^ s_derives ^ " " ^ s_top ^ ")."),
  field_cmd         = Unit_id
});


fun MP_rul_entry () : Entry =
{
  field_title       = "Modus Ponens",
  field_yty         = YRul,
  field_data        = DRul (MP_rul),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun iff_fwd_axm_entry () : Entry =
{
  field_title       = "Biconditional elimination, forward",
  field_yty         = YAxm,
  field_data        = DFm (iff_fwd_fm),
  field_opt_comment = SOME ("With axm_prop_iff_backward and axm_prop_iff_intro it governs the biconditional using implication only (pedestal axiom IffFwd)."),
  field_cmd         = Unit_id
};

fun iff_bwd_axm_entry () : Entry =
{
  field_title       = "Biconditional elimination, backward",
  field_yty         = YAxm,
  field_data        = DFm (iff_bwd_fm),
  field_opt_comment = SOME ("Pedestal axiom IffBwd: from a biconditional, its right side implies its left side."),
  field_cmd         = Unit_id
};

fun iff_intro_axm_entry () : Entry =
{
  field_title       = "Biconditional introduction",
  field_yty         = YAxm,
  field_data        = DFm (iff_intro_fm),
  field_opt_comment = SOME ("Pedestal axiom IffIntro: two implications in opposite directions give the biconditional."),
  field_cmd         = Unit_id
};

fun iff_def_entry () : Entry =
{
  field_title       = "Biconditional as a conjunction of implications",
  field_yty         = YThm,
  field_data        = DFm (iff_def_fm),
  field_opt_comment = SOME ("Proved from axm_prop_iff_forward, axm_prop_iff_backward and axm_prop_iff_intro (the biconditional itself is given by these three axioms, which use implication only): the biconditional (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_long_left_right_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ ") is equivalent to the conjunction of mutual implications ((" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ ") " ^ g_logical_and ^ " (" ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket ^ " " ^ g_long_rightwards_arrow ^ " " ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ "))."),
  field_cmd         = Unit_id
};

(*** 2) Predicate logic ***)

fun D1_axm_entry () : Entry =
{
  field_title       = "Discourse domain is non-empty (admissible)",
  field_yty         = YAxm,
  field_data        = DFm (D1_axm_fm),
  field_opt_comment = SOME ("Admissible axiom: retained as an axiom for structural clarity, though derivable in the pedestal from axm_prop_verum (" ^ g_down_tack ^ ") and rul_exists_instantiation (Exists Introduction) using a free class variable K : Class (or constant " ^ g_empty_set ^ " : Class) as witness."),
  field_cmd         = Unit_id
};


fun FI_rul_entry () : Entry =
{
  field_title       = "Forall Instantiation",
  field_yty         = YRul,
  field_data        = DRul (FI_rul),
  field_opt_comment = SOME ("Pedestal rule ForaL (the sequent left rule), shown for theorems: from a derivation of " ^ g_math_bold_small_phi ^ "[t/x] " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ " derive (" ^ g_for_all ^ "(x:X)" ^ g_math_bold_small_phi ^ ") " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_beta ^ ". Until 2026-12-05 shown as the premise-free Hilbert-style schema of Universal Instantiation ((" ^ g_for_all ^ "(x:X)" ^ g_math_bold_small_phi ^ ") " ^ g_long_rightwards_arrow ^ " " ^ g_math_bold_small_phi ^ "[t/x], i.e., ((forall (x:X) phi) -> phi[t/x])) with substitution side condition Fm.FFI((t:X.Expression), x, " ^ g_math_bold_small_phi ^ ")."),
  field_cmd         = Unit_id
};


fun EI_rul_entry () : Entry =
{
  field_title       = "Exists Introduction",
  field_yty         = YRul,
  field_data        = DRul (EI_rul),
  field_opt_comment = SOME ("Pedestal rule ExisR (the sequent right rule): from a derivation of " ^ g_math_bold_small_phi ^ "[t/x] derive " ^ g_there_exists ^ "(x:X)" ^ g_math_bold_small_phi ^ ". Until 2026-12-05 shown as the premise-free Hilbert-style schema of Existential Introduction (" ^ g_math_bold_small_phi ^ "[t/x] " ^ g_long_rightwards_arrow ^ " (" ^ g_there_exists ^ "(x:X)" ^ g_math_bold_small_phi ^ "), i.e., (phi[t/x] -> (exists (x:X) phi))) with substitution side condition Fm.FFI((t:X.Expression), x, " ^ g_math_bold_small_phi ^ "). Dual to Universal Instantiation."),
  field_cmd         = Unit_id
};


fun FA_rul_entry () : Entry =
{
  field_title       = "Forall Abstraction",
  field_yty         = YRul,
  field_data        = DRul (FA_rul),
  field_opt_comment = SOME (("Bernays' first quantifier rule, stated for theorems (empty context " ^ s_context_variable ^ " = []). With a non-empty context " ^ s_context_variable ^ " the pedestal rule ForaR also requires " ^ g_not_sign ^ "Ctx.IFV(x, " ^ s_context_variable ^ ").")),
  field_cmd         = Unit_id
};


fun EA_rul_entry () : Entry =
{
  field_title       = "Exists Abstraction",
  field_yty         = YRul,
  field_data        = DRul (EA_rul),
  field_opt_comment = SOME (("Bernays' second quantifier rule, stated for theorems (empty context " ^ s_context_variable ^ " = []). With a non-empty context " ^ s_context_variable ^ " the pedestal rule ExisL also requires " ^ g_not_sign ^ "Ctx.IFV(x, " ^ s_context_variable ^ ").")),
  field_cmd         = Unit_id
};

fun Generalisation_rul_entry () : Entry =
{
  field_title       = (
      "Generalisation (admissible rule)"
    ),
  field_yty         = YRul,
  field_data        = DRul (Generalisation_rul),
  field_opt_comment = SOME (("Stated for theorems (empty context, where " ^ g_not_sign ^ "Ctx.IFV(x, []) holds trivially). It is derivable from axm_prop_verum and rul_forall_abstraction with " ^ g_math_bold_small_beta ^ " := " ^ g_down_tack ^ ". With a non-empty context " ^ s_context_variable ^ " the pedestal rule ForaR also requires " ^ g_not_sign ^ "Ctx.IFV(x, " ^ s_context_variable ^ ").")),
  field_cmd         = Unit_id
};


(*** 3) Set/class-theoretic foundations of mathematics ***)


fun comprehension_elim_axm_entry () : Entry =
{
  field_title       = "Comprehension: a member satisfies the formula",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.ComprElimAx_closed GlobVar.vx)),
  field_opt_comment = SOME ("Impredicative (Morse-Kelley): " ^ g_math_bold_small_phi ^ " may quantify over classes. Inside {x | " ^ g_math_bold_small_phi ^ "} the binder x binds the x of " ^ g_math_bold_small_phi ^ ". With axm_comprehension_intro it gives thm_class_comprehension."),
  field_cmd         = Unit_id
};

fun comprehension_intro_axm_entry () : Entry =
{
  field_title       = "Comprehension: a set that satisfies the formula is a member",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.ComprIntroAx_closed GlobVar.vx)),
  field_opt_comment = SOME ("Only sets are members: without the assumption (x set) the class {x | ~ (x " ^ g_element_of ^ " x)} would be a member of itself exactly when it is not."),
  field_cmd         = Unit_id
};

fun class_comprehension_thm_entry () : Entry =
{
  field_title       = "Class comprehension",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (ComprIff_closed GlobVar.vx)),
  field_opt_comment = SOME ("Derived from axm_comprehension_elim, axm_comprehension_intro and def_is_set (a member of a class is a set). At an arbitrary class k, thm_class_comprehension_at_class gives (k " ^ g_element_of ^ " {x | " ^ g_math_bold_small_phi ^ "}) " ^ g_long_left_right_arrow ^ " ((k set) " ^ g_logical_and ^ " (let x = k in " ^ g_math_bold_small_phi ^ "))."),
  field_cmd         = Unit_id
};

fun isSet_def_entry () : Entry = (
{
  field_title       = (
        (strquote "Is a set")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (isSet_def_fm),
  field_opt_comment = SOME ("A conservative definition: the new predicate is introduced by an equivalence whose right-hand side has no other free variables."),
  field_cmd         = Unit_id
});


fun isProper_def_entry () : Entry = (
{
  field_title       = (
        (strquote "Is a proper class")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (isProper_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun empty_set_def_entry () : Entry = (
{
  field_title       = "Empty set",
  field_yty         = YDef,
  field_data        = DFm (empty_set_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});


fun universal_class_def_entry () : Entry =
{
  field_title       = "Universal class",
  field_yty         = YDef,
  field_data        = DFm (universal_class_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun subclass_def_entry () : Entry =
{
  field_title       = (
      "Subclass relation"
    ),
  field_yty         = YDef,
  field_data        = DFm (subclass_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun emptyset_is_subclass_thm_entry () : Entry =
{
  field_title       = (
      "Example: "
    ^ (strquote "The empty class is a subclass of any class")
    ^ " statement"
    ),
  field_yty         = YThm,
  field_data        = DFm (emptyset_is_subclass_thm_fm),
  field_opt_comment = SOME ("Derived theorem in " ^ nameMKTD1A ^ " from def_subclass, def_empty_set, and axm_prop_ex_falso; checked in " ^ nameMKTD3 ^ " as thm_emptyset_is_subclass and thm_emptyset_subset_all."),
  field_cmd         = Unit_id
};


fun left_in_sound_thm_entry () : Entry =
{
  field_title       = strquote "Membership respects equality in right argument (container class)",
  field_yty         = YThm,
  field_data        = DFm (left_in_sound_axm_fm),
  field_opt_comment = SOME ("Derived from def_class_eq and def_subclass. Its name refers to X = Y on the left of " ^ g_long_rightwards_arrow ^ ", not to the side of " ^ g_element_of ^ " on which X and Y stand."),
  field_cmd         = Unit_id
};


fun equal_elements_axm_entry () : Entry =
{
  field_title       = "Equal classes are members of the same classes",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.EqElemAx_closed)),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun right_in_sound_thm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Membership respects equality in left argument (element)"
      )
    ),
  field_yty         = YThm,
  field_data        = DFm (right_in_sound_axm_fm),
  field_opt_comment = SOME ("Derived from axm_equal_elements, used at X, Y and at Y, X. The names thm_left_in_sound and thm_right_in_sound do not refer to the side of " ^ g_element_of ^ " on which X and Y stand."),
  field_cmd         = Unit_id
};


fun extensionality_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Extensionality"
      )
    ),
  field_yty         = YThm,
  field_data        = DFm (extensionality_axm_fm),
  field_opt_comment = SOME (("Derived from the definition of class equality, (A = B) " ^ g_long_left_right_arrow ^ " ((A " ^ g_subset_of_or_equal_to ^ " B) " ^ g_logical_and ^ " (B " ^ g_subset_of_or_equal_to ^ " A)), and def_subclass. Its converse is thm_left_in_sound.")),
  field_cmd         = Unit_id
};


fun intensionality_axm_entry () : Entry =
{
  field_title       = (
        (strquote
          "Intensionality"
        )
      ^ "(admissible)"
    ),
  field_yty         = YThm,
  field_data        = DFm (intensionality_axm_fm),
  field_opt_comment = SOME (("Take W := {u | u = X}. X is a set, so X " ^ g_element_of ^ " W; hence Y " ^ g_element_of ^ " W, that is Y = X.")),
  field_cmd         = Unit_id
};


fun heredity_axm_entry () : Entry =
{
  field_title       = (
        (strquote
        "Heredity"
        )
      ^ "(a subclass of a set is also a set)"
    ),
  field_yty         = YAxm,
  field_data        = DFm (heredity_axm_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun exponent_axm_entry () : Entry =
{
  field_title       = (
        (strquote
          "Exponent"
        )
      ^ "(powerclass of a set is also a set)"
    ),
  field_yty         = YAxm,
  field_data        = DFm (exponent_axm_fm),
  field_opt_comment = SOME (("The power class " ^ g_math_script_cap_p ^ "(A) is defined in def_power_class.")),
  field_cmd         = Unit_id
};

fun power_class_def_entry () : Entry =
{
  field_title       = "Powerclass operator",
  field_yty         = YDef,
  field_data        = DFm (power_class_def_fm),
  field_opt_comment = SOME ((g_math_script_cap_p ^ "(K) consists of the sets x " ^ g_subset_of_or_equal_to ^ " K (a comprehension class has only sets as elements). For a set K it is a set by axm_exponent.")),
  field_cmd         = Unit_id
};


fun regularity_axm_entry () : Entry =
{
  field_title       = (
        (strquote
          (g_element_of ^ "-induction")
        )
      ^ " (Obelisk's form of regularity: any class containing its powerclass contains all sets)"
    ),
  field_yty         = YAxm,
  field_data        = DFm (regularity_axm_fm),
  field_opt_comment = SOME (("Induction over the cumulative hierarchy. Equivalent to the usual form of regularity (thm_epsilon_induction_iff_regularity): every non-empty class A has an element x with x " ^ g_intersection ^ " A = " ^ g_empty_set ^ ". It follows that V is the only class X with " ^ g_math_script_cap_p ^ "(X) " ^ g_subset_of_or_equal_to ^ " X.")),
  field_cmd         = Unit_id
};


fun hereditary_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is hereditary")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (hereditary_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun powerful_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is powerful")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (powerful_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun pairful_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is pairful")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (pairful_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun tight_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is tight")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (tight_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun on_def_entry () : Entry =
{
  field_title       = (
      "Class of all ordinal sets(ordinal numbers)"(*"sets"*)
    ),
  field_yty         = YDef,
  field_data        = DFm (on_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun on_ord_thm_entry () : Entry =
{
  field_title       = (
      "The class of all ordinals is an ordinal class"
    ),
  field_yty         = YThm,
  field_data        = DFm (on_ord_thm_entry_fm),
  field_opt_comment = SOME "Pedestal proof term (thm_on_is_ordinal and thm_on_is_transitive : Thm); combined with thm_not_in_self, this directly yields the Burali-Forti properness theorem (thm_burali_forti_on_proper : Proper(ON)).",
  field_cmd         = Unit_id
};


fun big_domain_def_entry () : Entry =
{
  field_title       = (
      "Domain (includes arguments with proper class values)"
    ),
  field_yty         = YDef,
  field_data        = DFm (big_domain_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun class_if_then_else_def_entry () : Entry =
{
  field_title       = (
      "CIF-THEN-ELSE-FI (Class conditional with NFV side condition and context turnstile)"
    ),
  field_yty         = YDef,
  field_data        = DFm (class_if_then_else_def_entry_fm),
  field_opt_comment = SOME ("The pedestal rule IfDef for a Boolean variable and two class variables. The rule also gives this equation for every object-level formula in the place of p and class terms in the places of A and B, if the bound variable is not free in them."),
  field_cmd         = Unit_id
};


fun simple_if_then_else_def_entry () : Entry =
{
  field_title       = (
      "simple_if at true (polymorphic non-dependent conditional over Type)"
    ),
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "thm_simple_conditional_true")),
  field_opt_comment = SOME ((("The polymorphic conditional simple_if(T, b, t1, t2) on the elements of a type T: in " ^ nameMKTD1A ^ " a type is a class and Bool is {") ^ g_down_tack ^ ", " ^ g_up_tack ^ "}, so its computation rules are those of the class conditional def_class_conditional. This is the rule for b = " ^ g_down_tack ^ " (the rule for b = " ^ g_up_tack ^ " is thm_simple_conditional_false), derived from rule IfDef (#8183).")),
  field_cmd         = Unit_id
};


fun simple_if_false_entry () : Entry =
{
  field_title       = (
      "simple_if at false (polymorphic non-dependent conditional over Type)"
    ),
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "thm_simple_conditional_false")),
  field_opt_comment = SOME ("The second computation rule of the polymorphic conditional (the first is thm_simple_conditional_true): with b = " ^ g_up_tack ^ " the conditional selects its second branch; derived from rule IfDef (#8183)."),
  field_cmd         = Unit_id
};


fun if_dep_def_entry () : Entry =
{
  field_title       = (
      s_if_dep ^ (" at true (dependent conditional over (Bool " ^ g_rightwards_arrow ^ " Type))")
    ),
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "thm_dependent_conditional_true")),
  field_opt_comment = SOME ("The dependent version of thm_simple_conditional_true: the type T(b) of the result depends on the Boolean b. For the family T(" ^ g_down_tack ^ ") = X, T(" ^ g_up_tack ^ ") = Y the selected element lies in the selected type CIF b THEN X ELSE Y FI; derived from rule IfDef (#8183)."),
  field_cmd         = Unit_id
};

val dependent_if_then_else_def_entry = if_dep_def_entry;

fun if_dep_false_entry () : Entry =
{
  field_title       = (
      s_if_dep ^ (" at false (dependent conditional over (Bool " ^ g_rightwards_arrow ^ " Type))")
    ),
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "thm_dependent_conditional_false")),
  field_opt_comment = SOME ("The second branch of the dependent conditional (the first is thm_dependent_conditional_true): for b = " ^ g_up_tack ^ " the selected element y lies in the selected type CIF " ^ g_up_tack ^ " THEN X ELSE Y FI = Y; derived from rule IfDef (#8183)."),
  field_cmd         = Unit_id
};


fun value_def_entry () : Entry =
{
  field_title       = (
      "Evaluation of a [function|class-function|family]"
    ),
  field_yty         = YDef,
  field_data        = DFm (value_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun image_def_entry () : Entry =
{
  field_title       = (
      "Image class"
    ),
  field_yty         = YDef,
  field_data        = DFm (image_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun is_singleton_def_entry () : Entry =
{
  field_title       = (
       (strquote "Has exactly one element")
      ^ " predicate"
    )  
  ,
  field_yty         = YDef,
  field_data        = DFm (is_singleton_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun is_set_valued_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is set-valued")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (is_set_valued_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun has_concentrated_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Has concentrated set values")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (has_concentrated_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun flat_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Has flat proper values")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (flat_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun family_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is a family")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (family_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun class_function_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is a class-function")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (class_function_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun injective_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is injective")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (injective_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun function_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is a function")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (function_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun semi_singleton_def_entry () : Entry =
{
  field_title       = (
      (strquote "Semi-singleton")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (semi_singleton_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun sss_def_entry () : Entry =
{
  field_title       = (
      (strquote "Semi-singleton subset")
      ^ " relation"
    ),
  field_yty         = YDef,
  field_data        = DFm (sss_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun family_eval_thm_entry () : Entry =
{
  field_title       = "Evaluation on the domain is the union of the fibre",
  field_yty         = YThm,
  field_data        = DFm (family_eval_thm_entry_fm),
  field_opt_comment = SOME ("For every class F, x " ^ g_element_of ^ " Dom(F) supplies a witness s with (x, s) " ^ g_element_of ^ " F by def_big_domain. The conditional in def_value_at_arg therefore selects the union of the fibre at x."),
  field_cmd         = Unit_id
};


fun sigma_model_def_entry () : Entry =
{
  field_title       = (
      (strquote "Dependent Sum (Sigma-Type)")
      ^ " model over a family"
    ),
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_sigma_model")),
  field_opt_comment = SOME (("This is the explicit comprehension construction. The membership criterion for the named class Sigma(F) appears in thm_dependent_sum_pairs for arbitrary F. (" ^ g_rightwards_arrow ^ ") x and y are sets, so (x, y) is a set and lies in the comprehension class with a := x, b := y. (" ^ g_leftwards_arrow ^ ") Comprehension gives (x, y) = (a, b), and injectivity of the Dunaev pair (thm_dunaev_first_projection, thm_dunaev_second_projection) gives x = a and y = b.")),
  field_cmd         = Unit_id
};


(* pi_predicate_model_def_entry removed 2026-12-10: replaced by thm_dependent_product_characterization *)


fun tagged_projection_def_entry () : Entry =
{
  field_title       = "Projection at a tag",
  field_yty         = YDef,
  field_data        = DFm (tagged_projection_def_entry_fm),
  field_opt_comment = SOME "The projection at s collects the sets whose s-tagged elements belong to L.",
  field_cmd         = Unit_id
};


fun first_projection_def_entry () : Entry =
{
  field_title       = "First projection pr1 of a Dunaev pair",
  field_yty         = YDef,
  field_data        = DFm (first_projection_def_entry_fm),
  field_opt_comment = SOME "The first projection specializes def_tagged_projection to set1.",
  field_cmd         = Unit_id
};


fun second_projection_def_entry () : Entry =
{
  field_title       = "Second projection pr2 of a Dunaev pair",
  field_yty         = YDef,
  field_data        = DFm (second_projection_def_entry_fm),
  field_opt_comment = SOME "The second projection specializes def_tagged_projection to set2.",
  field_cmd         = Unit_id
};


fun projections_of_pair_thm_entry () : Entry =
{
  field_title       = "Projections of a Dunaev pair: pr1((A, B)) = A and pr2((A, B)) = B",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_projections_of_pair")),
  field_opt_comment = SOME "Conjoin thm_dunaev_first_projection and thm_dunaev_second_projection for the same classes A and B.",
  field_cmd         = Unit_id
};


fun dependent_sum_def_entry () : Entry =
{
  field_title       = "Dependent sum Sigma(B): the class model of the Sigma-type",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_dependent_sum")),
  field_opt_comment = SOME ("Conservative definition (def_dependent_sum, mktd1/theories/dependent_sums.mktd1). Sigma(F) is the class of pairs (a, b) with a in Dom(F) and b in F(a); it names the class of thm_sigma_model. F is an arbitrary class; for a family F it reads as the sum of the classes F(a) over a in Dom(F)."),
  field_cmd         = Unit_id
};


fun dependent_sum_pairs_thm_entry () : Entry =
{
  field_title       = "Pairs in Sigma(B): introduction of the Sigma-type and its converse",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_sigma_pair")),
  field_opt_comment = SOME ("Pedestal proof lem_sigma_pair. (->) x and y are sets, so (x, y) is a set and lies in Sigma(F) with a := x, b := y. (<-) Sigma(F) gives (x, y) = (a, b), and injectivity of the Dunaev pair gives x = a, y = b. Same statement as thm_sigma_model, without the family hypothesis and about the named class Sigma(F)."),
  field_cmd         = Unit_id
};


fun dependent_sum_projections_thm_entry () : Entry =
{
  field_title       = "Projections out of Sigma(B): elimination and eta of the Sigma-type",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_sigma_proj")),
  field_opt_comment = SOME ("Pedestal proof lem_sigma_proj. An element p of Sigma(F) is a pair (a, b); by thm_projections_of_pair pr1(p) = a and pr2(p) = b, so pr1(p) is in Dom(F), pr2(p) is in F(pr1(p)), and p = (pr1(p), pr2(p)). Beta of the Sigma-type is thm_projections_of_pair."),
  field_cmd         = Unit_id
};


fun evaluation_at_unique_pair_thm_entry () : Entry =
{
  field_title       = "Value f(x) when (x, y) is the only pair in f with first coordinate x",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_eval_unique_pair")),
  field_opt_comment = SOME ("Pedestal proof lem_eval_unique_pair. The condition of def_value_at_arg holds with witness y (conditional law, derived from IfDef), so f(x) is the union of { s | (x, s) in f } = {y}, which is y. y must be a set: a proper class is not a member of { s | ... }."),
  field_cmd         = Unit_id
};


fun dependent_product_def_entry () : Entry =
{
  field_title       = "Dependent product Pi(B): the class model of the Pi-type",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_dependent_product")),
  field_opt_comment = SOME ("Conservative definition (def_dependent_product, mktd1/theories/function_types.mktd1). Pi(F) is the class of sets f contained in Sigma(F) that give every x in Dom(F) exactly one value, characterized in thm_dependent_product_characterization as set functions f with FamIn(f, F)."),
  field_cmd         = Unit_id
};


fun dependent_product_application_thm_entry () : Entry =
{
  field_title       = "Application of an element of Pi(B): elimination of the Pi-type",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_pi_app")),
  field_opt_comment = SOME ("Pedestal proof lem_pi_app. For x in Dom(F), totality gives a pair (x, y) in f; f " ^ g_subset_of_or_equal_to ^ " Sigma(F) gives y in F(x); single-valuedness and thm_evaluation_at_unique_pair give f(x) = y."),
  field_cmd         = Unit_id
};


fun dependent_product_lambda_thm_entry () : Entry =
{
  field_title       = "Lambda abstraction into Pi(B) and beta: introduction and computation of the Pi-type",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_pi_lambda")),
  field_opt_comment = SOME ("Let L = t " ^ g_intersection ^ " Sigma(F). TotalOn(L, Dom(F)) supplies a pair (x, y) in L at every index x. Membership in Sigma(F) gives y in F(x). Since t is single-valued and contains L, both L(x) and t(x) equal y. Thus L belongs to Pi(F) and FamEqOver(L, t, Dom(F)) holds."),
  field_cmd         = Unit_id
};


fun function_space_def_entry () : Entry =
{
  field_title       = "Function space Arrow(A, X): set functions from A to X",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_function_space")),
  field_opt_comment = SOME ("Conservative definition (def_function_space, mktd1/theories/function_types.mktd1). The non-dependent case of Pi: sets of pairs (u, v) with u in A and v in X, giving every element of A exactly one value. Used for the subtrees of a W-type node."),
  field_cmd         = Unit_id
};


fun w_closed_def_entry () : Entry =
{
  field_title       = "WClosed(B, X): X is closed under forming trees (r, s)",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_w_closed")),
  field_opt_comment = SOME ("Conservative definition (def_w_closed, mktd1/theories/w_types.mktd1). For every label r in Dom(B) and every set function s from the branch class B(r) into X, the tree (r, s) is in X."),
  field_cmd         = Unit_id
};


fun def_m_paths_entry () : Entry = {field_title="Finite address words built from nil and cons", field_yty=YDef,
  field_data=DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_m_paths")), field_opt_comment=NONE, field_cmd=Unit_id};
fun def_m_tail_entry () : Entry = {field_title="Restrict a tree to a first letter", field_yty=YDef,
  field_data=DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_m_tail")), field_opt_comment=NONE, field_cmd=Unit_id};
fun def_m_keys_enabled_entry () : Entry = {field_title="Trees whose nonempty keys start with an enabled letter", field_yty=YDef,
  field_data=DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_m_keys_enabled")),
  field_opt_comment=SOME "Conservative definition (def_m_keys_enabled, PPedestalDef_prf): MKeysEnabled(F, t) holds iff every key of t is a finite word that is empty or starts with a letter (t(empty), i) with i in F(t(empty)). Used in def_m_invariant.", field_cmd=Unit_id};
fun def_m_invariant_entry () : Entry = {field_title="Collections of valid polynomial trees closed under branch observation", field_yty=YDef,
  field_data=DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_m_invariant")), field_opt_comment=NONE, field_cmd=Unit_id};
fun def_m_type_entry () : Entry = {field_title="MType(B): coinductive polynomial trees", field_yty=YDef,
  field_data=DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_m_type")), field_opt_comment=NONE, field_cmd=Unit_id};
fun thm_m_root_entry () : Entry = {field_title="The root of an M-tree has an admissible label", field_yty=YThm,
  field_data=DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_m_root")), field_opt_comment=NONE, field_cmd=Unit_id};
fun thm_m_branch_entry () : Entry = {field_title="Every enabled branch of an M-tree is an M-tree", field_yty=YThm,
  field_data=DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_m_branch")), field_opt_comment=NONE, field_cmd=Unit_id};
fun w_type_def_entry () : Entry =
{
  field_title       = "W-type WType(B): the class model of well-founded trees",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_w_type")),
  field_opt_comment = SOME ("Conservative definition (def_w_type, mktd1/theories/w_types.mktd1). WType(F) is the intersection of all WClosed classes, defined like def_omega omega with a quantifier over classes (Morse-Kelley comprehension). A label a has branches F(a); a tree is (a, f) with f giving a subtree for every branch. Only set-sized branch classes contribute trees, since f must be a set."),
  field_cmd         = Unit_id
};


fun w_type_introduction_thm_entry () : Entry =
{
  field_title       = "Trees (a, f) are in WType(B): introduction of the W-type (sup)",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_w_intro")),
  field_opt_comment = SOME ("Pedestal proof lem_w_intro. (a, f) is a set (Dunaev pair of sets). For any WClosed class X, WType(F) " ^ g_subset_of_or_equal_to ^ " X, so f is also a set function from F(a) into X, and closure of X gives (a, f) in X. Hence WType(F) itself is WClosed."),
  field_cmd         = Unit_id
};


fun w_type_induction_thm_entry () : Entry =
{
  field_title       = "Induction over WType(B): elimination of the W-type into propositions",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_w_induction")),
  field_opt_comment = SOME ("Pedestal proof lem_w_induction: unfold def_w_type. A property P that holds of (a, f) whenever f maps the branches of a into P holds of every element of WType(F). The recursion rule with its computation equation is thm_w_type_recursion."),
  field_cmd         = Unit_id
};


fun w_type_inversion_thm_entry () : Entry =
{
  field_title       = "Every element of WType(B) is a tree (a, f): inversion of the W-type",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_w_inversion")),
  field_opt_comment = SOME ("Pedestal proof lem_w_inversion. The class Q of elements of WType(F) that have the stated form is WClosed (by thm_w_type_introduction), so WType(F) " ^ g_subset_of_or_equal_to ^ " Q by thm_w_type_induction. Injectivity of the tree constructor (a, f) is injectivity of the Dunaev pair (thm_dunaev_first_projection, thm_dunaev_second_projection)."),
  field_cmd         = Unit_id
};


fun lesseq_def_entry () : Entry =
{
  field_title       = (
        (strquote 
          "Is not strictly larger than"
        )
      ^ " binary relation"
    ),
  field_yty         = YDef,
  field_data        = DFm (lesseq_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun less_def_entry () : Entry =
{
  field_title       = (
        ""
      ^ (strquote 
        "Is strictly smaller than"
        )
      ^ " binary relation"
    ),
  field_yty         = YDef,
  field_data        = DFm (less_def_entry_fm),
  field_opt_comment = SOME (("With global choice, thm_card_less_order connects this order with cardinalities (def_cardinality): (|A| " ^ g_precedes ^ " |B|) " ^ g_long_left_right_arrow ^ " (A " ^ g_precedes ^ " B).")),
  field_cmd         = Unit_id
};


fun size_limitation_elim_axm_entry () : Entry =
{
  field_title       = "Limitation of size: a set is smaller than V",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.SizeLimElimAx_closed)),
  field_opt_comment = SOME ("Here |V| = ON (thm_ordinals_cardinal)."),
  field_cmd         = Unit_id
};

fun size_limitation_intro_axm_entry () : Entry =
{
  field_title       = "Limitation of size: a class smaller than V is a set",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.SizeLimIntroAx_closed)),
  field_opt_comment = SOME ("Here |V| = ON (thm_ordinals_cardinal)."),
  field_cmd         = Unit_id
};

fun size_limitation_thm_entry () : Entry =
{
  field_title       = "Limitation of size",
  field_yty         = YThm,
  field_data        = DFm (size_limitation_axm_entry_fm),
  field_opt_comment = SOME ("Derived from axm_size_limitation_elim and axm_size_limitation_intro."),
  field_cmd         = Unit_id
};


fun singleton_def_entry () : Entry =
{
  field_title       = (
      "Singleton set"
    ),
  field_yty         = YDef,
  field_data        = DFm (singleton_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun nat_num_models_entry () : Entry =
{
  field_title       = "Set-theoretic models of natural numbers",
  field_yty         = YDef,
  field_data        = DFm (natural_number_models_def_fm),
  field_opt_comment = SOME (("isNatModel(M): M contains " ^ g_empty_set ^ " and is closed under the successor n " ^ g_rightwards_arrow_from_bar ^ " n " ^ g_union ^ " {n}. It says the same as isIndClass(M) of def_inductive_class, up to renaming of bound variables; isNatModel is kept as a separate prefix symbol for statements about models.")),
  field_cmd         = Unit_id
};


fun mark_entry () : Entry =
{
  field_title       = "Coordinate marker of a class",
  field_yty         = YDef,
  (* [WHY] the formula comes from the pedestal definition def_mark_cert
     (mktd1/pedestal/06_definitions.ML); DShow exported only a placeholder text (#8123). *)
  field_data        = DFm (mark_def_entry_fm),
  field_opt_comment = SOME (("mark(A, n) tags each element a " ^ g_element_of ^ " A as TaggedElement(a,n) and also contains {set0, n}, also when A is a proper class. The ordered pair is made of two marks: def_dunaev_ordered_pair.")),
  field_cmd         = Unit_id
};


fun dunaev_opair_def_entry () : Entry =
{
  field_title       = "Ordered pair(Dunaev's tagged class pair)",
  field_yty         = YDef,
  field_data        = DFm (dunaev_opair_def_entry_fm),
  field_opt_comment = SOME ("(A, B) = mark(A, set1) " ^ g_union ^ " mark(B, set2) (def_mark, def_set1, def_set2). Only the distinctness of the tags set0, set1, set2 matters. This is the ordered pair (A, B) used in all definitions on classes (thm_sigma_model, thm_dunaev_first_projection, thm_dunaev_second_projection, def_domain_restriction)."),
  field_cmd         = Unit_id
};


fun dunaev_pr1_thm_entry () : Entry =
{
  field_title       = "First projection of Dunaev's tagged ordered pair",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm DunaevPair.first_of_pair),
  field_opt_comment = SOME (("The first component is recovered by the tag set1, also when A and B are proper classes. With thm_dunaev_second_projection this gives thm_dunaev_opair_injective.")),
  field_cmd         = Unit_id
};


fun dunaev_pr2_thm_entry () : Entry =
{
  field_title       = "Second projection of Dunaev's tagged ordered pair",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm DunaevPair.second_of_pair),
  field_opt_comment = SOME (("The second component is recovered by the tag set2; see thm_dunaev_first_projection.")),
  field_cmd         = Unit_id
};


fun named_definition title cert () : Entry = {
  field_title = title, field_yty = YDef,
  field_data = DFm (fn () => PedestalDefinitions.def_formula cert),
  field_opt_comment = NONE, field_cmd = Unit_id
};

fun indexed_union_closed_def_entry () : Entry =
{
  field_title       = "Indexed-union closure predicate",
  field_yty         = YDef,
  field_data        = DFm (indexed_union_closed_def_entry_fm),
  field_opt_comment = SOME ("The index class D is an element of U, hence a set."),
  field_cmd         = Unit_id
};


fun v_stage_laws_def_entry () : Entry =
{
  field_title       = "Von Neumann cumulative hierarchy recursion laws",
  field_yty         = YDef,
  field_data        = DFm (v_stage_laws_def_entry_fm),
  field_opt_comment = SOME (("isVStageSequence(V) states the single recursion law V(A) = " ^ g_n_ary_union ^ "{P(V(B)) | B " ^ g_element_of ^ " A} for every ordinal A. The equations at zero, at a successor and at a limit are the theorems thm_von_neumann_stage_zero, thm_von_neumann_stage_successor and thm_von_neumann_stage_limit. Here and in def_von_neumann_stage_graph, def_set_rank_laws, thm_von_neumann_stage_sub_universe, thm_universe_sub_von_neumann_stage, thm_von_neumann_hierarchy_by_transfinite_recursion the bound class variable V is a candidate stage operator, applied as V(A); it is not the universal class V of def_universal_class.")),
  field_cmd         = Unit_id
};


fun v_stage_graph_def_entry () : Entry =
{
  field_title       = "Canonical von Neumann cumulative hierarchy graph",
  field_yty         = YDef,
  field_data        = DFm (v_stage_graph_def_entry_fm),
  field_opt_comment = SOME (("VStageGraph is the intersection of all class functions V with isVStageSequence(V). For A in the domain, the class-function hypothesis (def_class_function) makes V(A) a set and ensures a unique y with (A, y) " ^ g_element_of ^ " V (def_is_set_valued, def_has_concentrated_values). Evaluate V(A) by def_value_at_arg. thm_von_neumann_stage_sub_universe, thm_universe_sub_von_neumann_stage and thm_universe_eq_von_neumann_stage_inter_on assume isVStageSequence(VStageGraph) as a hypothesis, and thm_von_neumann_stage_graph_laws states it without one; thm_von_neumann_hierarchy_by_transfinite_recursion constructs the hierarchy by transfinite recursion.")),
  field_cmd         = Unit_id
};


fun set_rank_laws_def_entry () : Entry =
{
  field_title       = "Mirimanoff-von Neumann set rank recursion laws",
  field_yty         = YDef,
  field_data        = DFm (set_rank_laws_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_set_rank_laws, PPedestalDef_prf): SetRankLaws(R, V) characterizes the set rank operator valOf(R, x) and its cumulative-stage bounding law x in valOf(V, valOf(R, x) u {valOf(R, x)}) for every set x.",
  field_cmd         = Unit_id
};


fun set_rank_graph_def_entry () : Entry =
{
  field_title       = "Canonical Mirimanoff-von Neumann set rank graph",
  field_yty         = YDef,
  field_data        = DFm (set_rank_graph_def_entry_fm),
  field_opt_comment = SOME (("SetRankGraph is the intersection of all class functions R with SetRankLaws(R, VStageGraph). For x in its domain, the class-function hypothesis makes R(x) a set and ensures a unique y with (x, y) " ^ g_element_of ^ " R. thm_universe_sub_von_neumann_stage and thm_universe_eq_von_neumann_stage_inter_on assume SetRankLaws(R, V) as a hypothesis.")),
  field_cmd         = Unit_id
};


fun universe_inter_on_ord_thm_entry () : Entry =
{
  field_title       = "The ordinal trace of a class-universe is an ordinal",
  field_yty         = YThm,
  field_data        = DFm (step0_universe_inter_on_ord_thm_entry_fm),
  field_opt_comment = SOME (("A class-universe U is transitive and ON is an ordinal, so U " ^ g_intersection ^ " ON is a transitive class of ordinals, hence an ordinal. A companion lemma gives " ^ g_empty_set ^ " " ^ g_element_of ^ " U " ^ g_intersection ^ " ON, so U " ^ g_intersection ^ " ON is not empty.")),
  field_cmd         = Unit_id
};


fun universe_union_closed_from_indexed_union_thm_entry () : Entry =
{
  field_title       = "A transitive class closed under indexed unions is closed under unary union",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "thm_universe_union_closed_from_indexed_union")),
  field_opt_comment = SOME "Apply indexed-union closure to the identity class-function on V. Its image of x is x.",
  field_cmd         = Unit_id
};


fun universe_inter_on_is_limit_ord_thm_entry () : Entry =
{
  field_title       = "The ordinal trace of a class-universe is a nonempty limit ordinal",
  field_yty         = YThm,
  field_data        = DFm (step1c_kappa_is_limit_ord_thm_entry_fm),
  field_opt_comment = SOME "The trace contains zero. For each ordinal a in the trace, thm_transitive_successor_sub_power bounds its successor by the power class of a. Power closure and heredity put this successor in U, and it is an ordinal.",
  field_cmd         = Unit_id
};


fun v_stage_sub_universe_thm_entry () : Entry =
{
  field_title       = "The limit stage at the ordinal trace lies inside a transitive class containing the earlier stages",
  field_yty         = YThm,
  field_data        = DFm (step2_v_kappa_sub_u_thm_entry_fm),
  field_opt_comment = SOME (("The limit clause gives V(U " ^ g_intersection ^ " ON) = " ^ g_n_ary_union ^ "{V(B) | B " ^ g_element_of ^ " U " ^ g_intersection ^ " ON}. Each V(B) is in U, and U is transitive, so V(U " ^ g_intersection ^ " ON) " ^ g_subset_of_or_equal_to ^ " U.")),
  field_cmd         = Unit_id
};


fun universe_sub_v_stage_thm_entry () : Entry =
{
  field_title       = "Stage and rank bounds put every member of a class in its limit stage",
  field_yty         = YThm,
  field_data        = DFm (step3_u_sub_v_kappa_thm_entry_fm),
  field_opt_comment = SOME (("Every a " ^ g_element_of ^ " U has its rank R(a) in U " ^ g_intersection ^ " ON, so R(a) " ^ g_union ^ " {R(a)} " ^ g_element_of ^ " U " ^ g_intersection ^ " ON (a limit ordinal), and a " ^ g_element_of ^ " V(R(a) " ^ g_union ^ " {R(a)}) " ^ g_subset_of_or_equal_to ^ " V(U " ^ g_intersection ^ " ON). Hence U " ^ g_subset_of_or_equal_to ^ " V(U " ^ g_intersection ^ " ON).")),
  field_cmd         = Unit_id
};


fun universe_eq_v_stage_inter_on_thm_entry () : Entry =
{
  field_title       = "A class-universe with stage and rank bounds equals the canonical stage at its ordinal trace",
  field_yty         = YThm,
  field_data        = DFm (universe_eq_canonical_v_inter_on_thm_entry_fm),
  field_opt_comment = SOME "Apply thm_von_neumann_stage_sub_universe and thm_universe_sub_von_neumann_stage at the nonempty limit ordinal given by thm_universe_inter_on_is_limit_ordinal. The two inclusions give equality by extensionality.",
  field_cmd         = Unit_id
};


fun domain_restriction_def_entry () : Entry =
{
  field_title       = "Restriction of a class relation or function to a domain class",
  field_yty         = YDef,
  field_data        = DFm (domain_restriction_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_domain_restriction, PPedestalDef_prf): Restrict(F, A) = { z : Class | (z in F) /\\ (pr1(z) in A) } restricts a class relation or function F to arguments whose first Dunaev projection belongs to A.",
  field_cmd         = Unit_id
};


fun transfinite_approx_def_entry () : Entry =
{
  field_title       = "Transfinite recursion approximation predicate on ordinal domains",
  field_yty         = YDef,
  field_data        = DFm (transfinite_approx_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_transfinite_approximation, PPedestalDef_prf): TransfiniteApprox(G, g) holds iff g is a set-sized function whose domain Dom(g) belongs to ON and for all B in Dom(g) and X = Restrict(g, B), valOf(g, B) = valOf(G, X).",
  field_cmd         = Unit_id
};


fun successor_def_entry () : Entry =
{
  field_title       = "Successor Succ(a) = a " ^ g_union ^ " {a}",
  field_yty         = YDef,
  field_data        = DFm (successor_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_successor, PPedestalDef_prf) of the von Neumann successor. Used in def_natural_number_models, def_inductive_class, def_limit_ordinal, def_von_neumann_stage_laws and def_set_rank_laws instead of writing a twice; proofs unfold it by equality substitution.",
  field_cmd         = Unit_id
};


fun total_on_def_entry () : Entry =
{
  field_title       = "A class of pairs has a value at every point of a class",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_total_on")),
  field_opt_comment = SOME "Conservative definition (def_total_on, PPedestalDef_prf): TotalOn(f, A) holds iff for every x in A some pair (x, y) is in f. Used in def_dependent_product and def_function_space.",
  field_cmd         = Unit_id
};


fun single_valued_def_entry () : Entry =
{
  field_title       = "A class of pairs has at most one value at each point",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_single_valued")),
  field_opt_comment = SOME "Conservative definition (def_single_valued, PPedestalDef_prf): isSingleValued(f) holds iff (x, y) in f and (x, z) in f give y = z. Used in def_dependent_product and def_function_space.",
  field_cmd         = Unit_id
};


fun maps_into_def_entry () : Entry =
{
  field_title       = "A class function maps a class into a class",
  field_yty         = YDef,
  field_data        = DFm (maps_into_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_maps_into, PPedestalDef_prf): MapsInto(F, A, U) holds iff F(x) is in U for every x in A. Used in thm_von_neumann_stage_sub_universe, thm_universe_sub_von_neumann_stage and thm_universe_eq_von_neumann_stage_inter_on instead of writing the condition out.",
  field_cmd         = Unit_id
};


fun set0_def_entry () : Entry =
{
  field_title       = "The numeral set0",
  field_yty         = YDef,
  field_data        = DFm (set0_def_entry_fm),
  field_opt_comment = SOME ("set0 = " ^ g_empty_set ^ ". The numerals set0, set1, set2, ... are used where only the distinctness of sets matters: the tags of mark (def_mark), of the Dunaev pair and of the codes of syntax (axm_enc_bot and the other Enc equations)."),
  field_cmd         = Unit_id
};


fun set1_def_entry () : Entry =
{
  field_title       = "The numeral set1",
  field_yty         = YDef,
  field_data        = DFm (set1_def_entry_fm),
  field_opt_comment = SOME "set1 = Succ(set0); it equals {set0} (thm_set1_singleton in mktd1/library/numerals.ML).",
  field_cmd         = Unit_id
};


fun set2_def_entry () : Entry =
{
  field_title       = "The numeral set2",
  field_yty         = YDef,
  field_data        = DFm (set2_def_entry_fm),
  field_opt_comment = SOME "set2 = Succ(set1); it equals {set0, set1} (thm_set2_pair in mktd1/library/numerals.ML).",
  field_cmd         = Unit_id
};


(* set3, set4, ...: the numeral k is the tag of the codes of the former number k *)
fun numeral_def_entry (k: int) : string * (unit -> Entry) =
  let val name = "set" ^ Int.toString k
      val former = List.nth (enc_formers, k)
  in
    ("def_" ^ name, fn () =>
      {field_title       = "The numeral " ^ name,
       field_yty         = YDef,
       field_data        = DFm (fn () => PedestalDefinitions.def_formula (List.nth (numeral_certs, k))),
       field_opt_comment = SOME (name ^ " = Succ(set" ^ Int.toString (k - 1) ^ "). It is the tag of the codes in axm_enc_" ^ former ^ "."),
       field_cmd         = Unit_id})
  end;


(* the function with the given bits (one, two or four digits) and its certificate *)
fun bits_def_entry (count: int, k: int, cert) : string * (unit -> Entry) =
  let val ds = bits_digits count k
      val listed = String.concatWith ", " (List.map String.str (String.explode ds))
      val symbol = (if count = 1 then "Bit" else "Bits") ^ ds
      val name = (if count = 1 then "def_bit_" else "def_bits_") ^ ds
  in
    (name, fn () =>
      {field_title       = "The " ^ (if count = 1 then "bit " else "bits ") ^ listed ^ " in front of a list",
       field_yty         = YDef,
       field_data        = DFm (fn () => PedestalDefinitions.def_formula cert),
       field_opt_comment = SOME ("Conservative definition (" ^ name ^ ", PPedestalDef_prf): " ^ symbol ^ "(n) is the list n with the "
                                 ^ (if count = 1 then "bit " else "bits ") ^ listed ^ " in front."
                                 ^ (if count = 4 then " Two of these functions write one character of a name in the axm_enc_ equations."
                                    else " The functions for more bits are composed of these.")),
       field_cmd         = Unit_id})
  end;


fun family_equality_over_def_entry () : Entry =
{
  field_title       = "Agreement of two families on a specified class",
  field_yty         = YDef,
  field_data        = DFm (family_equality_over_def_entry_fm),
  field_opt_comment = SOME "FamEqOver(F, G, A) means F(x) = G(x) for every x in A.",
  field_cmd         = Unit_id
};


fun family_equality_def_entry () : Entry =
{
  field_title       = "Agreement of two families with the same domain",
  field_yty         = YDef,
  field_data        = DFm (family_equality_def_entry_fm),
  field_opt_comment = SOME "FamEq(F, G) means Dom(F) = Dom(G) and F(x) = G(x) for every x in both domains.",
  field_cmd         = Unit_id
};


fun family_membership_over_def_entry () : Entry =
{
  field_title       = "Fibrewise membership on a specified class",
  field_yty         = YDef,
  field_data        = DFm (family_membership_over_def_entry_fm),
  field_opt_comment = SOME "FamInOver(F, G, A) means F(x) belongs to G(x) for every x in A.",
  field_cmd         = Unit_id
};


fun family_membership_def_entry () : Entry =
{
  field_title       = "Fibrewise membership of a family in a family with the same domain",
  field_yty         = YDef,
  field_data        = DFm (family_membership_def_entry_fm),
  field_opt_comment = SOME "FamIn(F, G) means Dom(F) = Dom(G) and F(x) belongs to G(x) for every x in both domains.",
  field_cmd         = Unit_id
};


fun graph_agreement_def_entry () : Entry =
{
  field_title       = "Graph membership equivalence under value agreement",
  field_yty         = YDef,
  field_data        = DFm (graph_agreement_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_graph_agreement, PPedestalDef_prf): GraphAgree(G, H) holds iff G(pr1(z)) = H(pr1(z)) implies (z in G <-> z in H) for every z. Used in thm_class_function_agreement, thm_transfinite_approx_coherence and thm_transfinite_recursion_uniqueness.",
  field_cmd         = Unit_id
};


fun recursion_solution_def_entry () : Entry =
{
  field_title       = "Global ordinal recursion solution on ON",
  field_yty         = YDef,
  field_data        = DFm (recursion_solution_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_recursion_solution, PPedestalDef_prf): RecSolution(G, F) holds iff F is a class-function with Dom(F) = ON satisfying RecursionLaw(F, G, ON). Used with at-most-one in thm_recursion_graph_unique and with exists-unique in thm_transfinite_recursion.",
  field_cmd         = Unit_id
};


fun m_coalgebra_hom_def_entry () : Entry =
{
  field_title       = "Coalgebra homomorphism into an M-type",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_m_coalgebra_hom")),
  field_opt_comment = SOME "Conservative definition (def_m_coalgebra_hom, PPedestalDef_prf): MCoalgHom(F, X, a, s, H) holds iff H maps every state x in X to an M-tree in MType(F) with root label a(x) and branch subtrees H(s(x)(b)). Used in thm_m_corecursion_unique.",
  field_cmd         = Unit_id
};


fun w_recursion_law_def_entry () : Entry =
{
  field_title       = "Law of recursion on a W-type",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_w_recursion_law")),
  field_opt_comment = SOME "Conservative definition (def_w_recursion_law, PPedestalDef_prf): WRecursionLaw(F, X, a, H) holds iff H((x, f)) = a((x, k)) whenever k(b) = H(f(b)) for every b in F(x), for x in Dom(F), f in Arrow(F(x), WType(F)) and k in Arrow(F(x), X). Used in def_w_algebra_hom.",
  field_cmd         = Unit_id
};


fun w_algebra_hom_def_entry () : Entry =
{
  field_title       = "Algebra homomorphism from a W-type",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_w_algebra_hom")),
  field_opt_comment = SOME "Conservative definition (def_w_algebra_hom, PPedestalDef_prf): WAlgHom(F, X, a, H) holds iff H maps WType(F) into X and WRecursionLaw(F, X, a, H). Used in thm_w_type_recursion.",
  field_cmd         = Unit_id
};


fun aleph_sequence_def_entry () : Entry =
{
  field_title       = "Sequence of the alephs",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_aleph_sequence")),
  field_opt_comment = SOME "Conservative definition (def_aleph_sequence, PPedestalDef_prf): isAlephSequence(A) holds iff for every ordinal b the members of A(b) are the members of omega and the members of SuccCard(A(c)) for c in b. Used in thm_infinite_cardinal_is_aleph.",
  field_cmd         = Unit_id
};


fun inaccessible_def_entry () : Entry =
{
  field_title       = "Strongly inaccessible cardinal",
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_inaccessible")),
  field_opt_comment = SOME "Conservative definition (def_inaccessible, PPedestalDef_prf): isInaccessible(k) holds iff k is a cardinal in ON with omega in k, P(a) is smaller than k for every a in k, and the union of every subclass of k that is smaller than k is in k. Used in thm_inaccessible_stage_is_class_universe.",
  field_cmd         = Unit_id
};


fun one_bit_longer_def_entry () : Entry =
{
  field_title       = "Class of the lists that are longer by one bit",
  field_yty         = YDef,
  field_data        = DFm (one_bit_longer_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_one_bit_longer, PPedestalDef_prf): OneBitLonger(N) is the class of the pairs (b, n) with b in 2 and n in N. Used in def_name_closed.",
  field_cmd         = Unit_id
};


fun name_closed_def_entry () : Entry =
{
  field_title       = "Class closed under lengthening names by a character",
  field_yty         = YDef,
  field_data        = DFm (name_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_name_closed, PPedestalDef_prf): isNameClosed(N) holds iff the empty set is in N and, with a list, N contains each list that is longer by one character, that is by eight bits: OneBitLonger, applied eight times to N, is a subclass of N. Used in def_name_codes.",
  field_cmd         = Unit_id
};


fun name_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of names",
  field_yty         = YDef,
  field_data        = DFm (name_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_name_codes, PPedestalDef_prf): NameCodes is the least class N with isNameClosed(N): the lists of bits, 8 for each character, as nested pairs ending in the empty set. These are the codes of names in the pedestal rule EncAx.",
  field_cmd         = Unit_id
};


fun variable_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of variables",
  field_yty         = YDef,
  field_data        = DFm (variable_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_variable_codes, PPedestalDef_prf): VariableCodes is the class of the pairs (8, n) with n in NameCodes. The tag 8 is the tag of class variables in the pedestal rule EncAx.",
  field_cmd         = Unit_id
};


fun unary_closed_def_entry () : Entry =
{
  field_title       = "Class closed under a former with one part",
  field_yty         = YDef,
  field_data        = DFm (unary_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_unary_closed, PPedestalDef_prf): UnaryClosed(k, A, R) holds iff for every p in A the pair (k, p) is in R. Used in def_syntax_closed and def_not_free_closed.",
  field_cmd         = Unit_id
};


fun binary_closed_def_entry () : Entry =
{
  field_title       = "Class closed under a former with two parts",
  field_yty         = YDef,
  field_data        = DFm (binary_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_binary_closed, PPedestalDef_prf): BinaryClosed(k, A, B, R) holds iff for p in A and q in B the code (k, (p, q)) is in R.",
  field_cmd         = Unit_id
};


fun ternary_closed_def_entry () : Entry =
{
  field_title       = "Class closed under a former with three parts",
  field_yty         = YDef,
  field_data        = DFm (ternary_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_ternary_closed, PPedestalDef_prf): TernaryClosed(k, A, B, C, R) holds iff for p in A, q in B and r in C the code (k, (p, (q, r))) is in R.",
  field_cmd         = Unit_id
};


fun connective_closed_def_entry () : Entry =
{
  field_title       = "Class closed under the connectives on codes",
  field_yty         = YDef,
  field_data        = DFm (connective_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_connective_closed, PPedestalDef_prf): ConnectiveClosed(F, R) holds iff R contains the codes of falsity and truth and, for parts in F, the codes of the negation, implication, conjunction, disjunction, equivalence and conditional formula. The tags are those of the pedestal rule EncAx.",
  field_cmd         = Unit_id
};


fun atom_closed_def_entry () : Entry =
{
  field_title       = "Class closed under atomic formulas on codes",
  field_yty         = YDef,
  field_data        = DFm (atom_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_atom_closed, PPedestalDef_prf): AtomClosed(T, L, R) holds iff R contains the code of a membership between two members of T, and the code of each predicate symbol, given by any name, applied to a list in L.",
  field_cmd         = Unit_id
};


fun list_closed_def_entry () : Entry =
{
  field_title       = "Class closed under lists of codes",
  field_yty         = YDef,
  field_data        = DFm (list_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_list_closed, PPedestalDef_prf): ListClosed(T, L, R) holds iff the empty set is in R and, for p in T and q in L, the pair (p, q) is in R.",
  field_cmd         = Unit_id
};


fun formula_binder_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the binders of formulas on codes",
  field_yty         = YDef,
  field_data        = DFm (formula_binder_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_binder_closed, PPedestalDef_prf): FormulaBinderClosed(T, F) holds iff F contains the codes of quantified formulas, of defined binders of formulas, and of explicit substitution and let with a body in F and a value in T or in F.",
  field_cmd         = Unit_id
};


fun term_binder_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the binders of class terms on codes",
  field_yty         = YDef,
  field_data        = DFm (term_binder_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_binder_closed, PPedestalDef_prf): TermBinderClosed(T, F) holds iff T contains the codes of comprehensions, of both choice terms, of defined binders of classes, and of explicit substitution and let with a body in T and a value in T or in F.",
  field_cmd         = Unit_id
};


fun syntax_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the formation steps of codes",
  field_yty         = YDef,
  field_data        = DFm (syntax_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_syntax_closed, PPedestalDef_prf): SyntaxClosed(T, F, L) holds iff T, F and L are closed under the formation steps of class terms, of formulas and of lists of class terms, on codes. The steps and tags are those of the pedestal rule EncAx; let and explicit substitution take a class or a formula as value. A symbol step takes any name and any list of terms: which symbols have a definition is no condition here. Used in def_term_codes, def_formula_codes and def_argument_codes.",
  field_cmd         = Unit_id
};


fun term_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of class terms",
  field_yty         = YDef,
  field_data        = DFm (term_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_codes, PPedestalDef_prf): TermCodes is the class of the sets that are in T for all T, F, L with SyntaxClosed(T, F, L). It is defined together with FormulaCodes and ArgumentCodes; the induction principle is thm_syntax_code_induction.",
  field_cmd         = Unit_id
};


fun formula_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of formulas",
  field_yty         = YDef,
  field_data        = DFm (formula_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_codes, PPedestalDef_prf): FormulaCodes is the class of the sets that are in F for all T, F, L with SyntaxClosed(T, F, L). It is defined together with TermCodes and ArgumentCodes; the induction principle is thm_syntax_code_induction.",
  field_cmd         = Unit_id
};


fun argument_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of lists of class terms",
  field_yty         = YDef,
  field_data        = DFm (argument_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_argument_codes, PPedestalDef_prf): ArgumentCodes is the class of the sets that are in L for all T, F, L with SyntaxClosed(T, F, L): the lists of codes of class terms, as nested pairs ending in the empty set. They are the argument lists of defined symbols.",
  field_cmd         = Unit_id
};


fun other_name_closed_def_entry () : Entry =
{
  field_title       = "Class closed under variables with another name",
  field_yty         = YDef,
  field_data        = DFm (other_name_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_other_name_closed, PPedestalDef_prf): OtherNameClosed(k, x, R) holds iff for every code of a name p that is not x the code (k, p) is in R. Used in def_not_free_closed.",
  field_cmd         = Unit_id
};


fun not_free_binder_closed_def_entry () : Entry =
{
  field_title       = "Rule for a name that is not free: a binder",
  field_yty         = YDef,
  field_data        = DFm (not_free_binder_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_binder_closed, PPedestalDef_prf): NotFreeBinderClosed(k, x, R) holds iff R contains the code (k, (y, p)), with the code of the variable y, for every name y and formula code p such that y is x or p is in R. Used in def_not_free_closed.",
  field_cmd         = Unit_id
};


fun not_free_named_binder_closed_def_entry () : Entry =
{
  field_title       = "Rule for a name that is not free: a defined binder",
  field_yty         = YDef,
  field_data        = DFm (not_free_named_binder_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_named_binder_closed, PPedestalDef_prf): NotFreeNamedBinderClosed(k, x, R) is NotFreeBinderClosed(k, x, R) for binders that a definition introduces: the code has the name of the binder as its first part. Used in def_not_free_closed.",
  field_cmd         = Unit_id
};


fun not_free_binding_closed_def_entry () : Entry =
{
  field_title       = "Rule for a name that is not free: let and explicit substitution",
  field_yty         = YDef,
  field_data        = DFm (not_free_binding_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_binding_closed, PPedestalDef_prf): NotFreeBindingClosed(k, x, V, S, R) holds iff R contains the code (k, (y, (v, p))), with the code of the variable y, for every name y, value v in V and body p in S such that y is x or p is in R. Only the body is in the scope of y. Used in def_not_free_closed.",
  field_cmd         = Unit_id
};


fun not_free_formula_binder_closed_def_entry () : Entry =
{
  field_title       = "Rules for a name that is not free: formulas that bind a variable",
  field_yty         = YDef,
  field_data        = DFm (not_free_formula_binder_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_formula_binder_closed, PPedestalDef_prf): NotFreeFormulaBinderClosed(x, R) holds iff R is closed under the rules for the quantifiers, the defined binders of formulas, and explicit substitution and let in formulas. Used in def_not_free_closed.",
  field_cmd         = Unit_id
};


fun not_free_term_binder_closed_def_entry () : Entry =
{
  field_title       = "Rules for a name that is not free: class terms that bind a variable",
  field_yty         = YDef,
  field_data        = DFm (not_free_term_binder_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_term_binder_closed, PPedestalDef_prf): NotFreeTermBinderClosed(x, R) holds iff R is closed under the rules for comprehension, both choice terms, the defined binders of classes, and explicit substitution and let in class terms. Used in def_not_free_closed.",
  field_cmd         = Unit_id
};


fun not_free_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the rules for a name that is not free",
  field_yty         = YDef,
  field_data        = DFm (not_free_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_closed, PPedestalDef_prf): NotFreeClosed(x, R) holds iff the class R is closed under the rules for codes in which the name with code x is not free: one rule for each formation step of codes. The code of a variable needs another name; under a binder of x nothing is required of the part in its scope. Used in def_not_free_codes.",
  field_cmd         = Unit_id
};


fun not_free_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes in which a name is not free",
  field_yty         = YDef,
  field_data        = DFm (not_free_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_codes, PPedestalDef_prf): NotFreeCodes(x) is the least class R with NotFreeClosed(x, R): the codes of terms, formulas and lists of terms in which the name with code x is not free. Being not free is defined, so the rules need no negation except the inequality of names.",
  field_cmd         = Unit_id
};


fun related_in_def_entry () : Entry =
{
  field_title       = "Two members of a class that a relation relates",
  field_yty         = YDef,
  field_data        = DFm (related_in_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_related_in, PPedestalDef_prf): RelatedIn(R, A, p, q) holds iff p and q are in A and the pair (p, q) is in R.",
  field_cmd         = Unit_id
};


fun tagged_related_def_entry () : Entry =
{
  field_title       = "Two codes with the same tag are related",
  field_yty         = YDef,
  field_data        = DFm (tagged_related_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_tagged_related, PPedestalDef_prf): TaggedRelated(R, k, c, d) holds iff the pair of the codes (k, c) and (k, d) is in R. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun nullary_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with a former without parts",
  field_yty         = YDef,
  field_data        = DFm (nullary_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_nullary_compatible, PPedestalDef_prf): NullaryCompatible(k, R) holds iff R relates the code with the tag k and no parts to itself. Used in def_connective_compatible.",
  field_cmd         = Unit_id
};


fun unary_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with a former with one part",
  field_yty         = YDef,
  field_data        = DFm (unary_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_unary_compatible, PPedestalDef_prf): UnaryCompatible(k, A, R) holds iff R relates (k, p) to (k, q) whenever RelatedIn(R, A, p, q). Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun binary_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with a former with two parts",
  field_yty         = YDef,
  field_data        = DFm (binary_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_binary_compatible, PPedestalDef_prf): BinaryCompatible(k, A, B, R) holds iff R relates two codes with the tag k whenever it relates their first parts in A and their second parts in B. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun ternary_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with a former with three parts",
  field_yty         = YDef,
  field_data        = DFm (ternary_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_ternary_compatible, PPedestalDef_prf): TernaryCompatible(k, A, B, C, R) holds iff R relates two codes with the tag k whenever it relates their parts in A, in B and in C. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun connective_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with the connectives on codes",
  field_yty         = YDef,
  field_data        = DFm (connective_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_connective_compatible, PPedestalDef_prf): isConnectiveCompatible(R) holds iff R relates the codes of falsity and of truth to themselves and is compatible with the connectives of formulas. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun variable_substitution_def_entry () : Entry =
{
  field_title       = "Substitution in the code of a variable",
  field_yty         = YDef,
  field_data        = DFm (variable_substitution_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_variable_substitution, PPedestalDef_prf): VariableSubstitution(k, x, s, S, R) holds iff R relates (k, x) to s, if x is a name and s is in S, and (k, p) to itself for every name p other than x. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun symbol_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with defined symbols on codes",
  field_yty         = YDef,
  field_data        = DFm (symbol_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_symbol_compatible, PPedestalDef_prf): SymbolCompatible(k, R) holds iff R relates (k, (n, p)) to (k, (n, q)) for every name n whenever it relates the argument lists p and q. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun list_compatible_def_entry () : Entry =
{
  field_title       = "Relation compatible with lists of codes",
  field_yty         = YDef,
  field_data        = DFm (list_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_list_compatible, PPedestalDef_prf): isListCompatible(R) holds iff R relates the empty list to itself, and two nonempty lists whenever it relates their first members and their rests. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun scope_substitution_def_entry () : Entry =
{
  field_title       = "Substitution in the scope of a bound variable",
  field_yty         = YDef,
  field_data        = DFm (scope_substitution_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_scope_substitution, PPedestalDef_prf): ScopeSubstitution(x, s, y, A, p, q, R) holds iff y is a name, p and q are in A, and either y is x and q is p, or y is not x, R relates p to q, and x is not free in p or y is not free in s. So nothing is captured. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun binder_compatible_def_entry () : Entry =
{
  field_title       = "Rule for substitution: a binder",
  field_yty         = YDef,
  field_data        = DFm (binder_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_binder_compatible, PPedestalDef_prf): BinderCompatible(k, x, s, R) holds iff R relates (k, (y, p)) to (k, (y, q)), with the code of the variable y, for formula codes p and q with ScopeSubstitution(x, s, y, FormulaCodes, p, q, R). Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun named_binder_compatible_def_entry () : Entry =
{
  field_title       = "Rule for substitution: a defined binder",
  field_yty         = YDef,
  field_data        = DFm (named_binder_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_named_binder_compatible, PPedestalDef_prf): NamedBinderCompatible(k, x, s, R) is BinderCompatible(k, x, s, R) for binders that a definition introduces: both codes have the name of the binder as first part. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun binding_compatible_def_entry () : Entry =
{
  field_title       = "Rule for substitution: let and explicit substitution",
  field_yty         = YDef,
  field_data        = DFm (binding_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_binding_compatible, PPedestalDef_prf): BindingCompatible(k, x, s, V, S, R) holds iff R relates (k, (y, (v, p))) to (k, (y, (w, q))), with the code of the variable y, for values v and w in V that R relates and bodies p and q with ScopeSubstitution(x, s, y, S, p, q, R). Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun formula_binder_compatible_def_entry () : Entry =
{
  field_title       = "Rules for substitution: formulas that bind a variable",
  field_yty         = YDef,
  field_data        = DFm (formula_binder_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_binder_compatible, PPedestalDef_prf): FormulaBinderCompatible(x, s, R) holds iff R is closed under the rules for the quantifiers, the defined binders of formulas, and explicit substitution and let in formulas. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun term_binder_compatible_def_entry () : Entry =
{
  field_title       = "Rules for substitution: class terms that bind a variable",
  field_yty         = YDef,
  field_data        = DFm (term_binder_compatible_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_binder_compatible, PPedestalDef_prf): TermBinderCompatible(x, s, R) holds iff R is closed under the rules for comprehension, both choice terms, the defined binders of classes, and explicit substitution and let in class terms. Used in def_substitution_closed.",
  field_cmd         = Unit_id
};


fun substitution_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the rules for substitution in codes",
  field_yty         = YDef,
  field_data        = DFm (substitution_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_substitution_closed, PPedestalDef_prf): SubstitutionClosed(x, s, R) holds iff the class R contains, for each formation step of codes, the pair of a code and the result of putting the code s for the name x in it. Under a binder of x nothing changes; under a binder of another name y, x is not free in the body or y is not free in s, so nothing is captured. Used in def_substitution_pairs.",
  field_cmd         = Unit_id
};


fun substitution_pairs_def_entry () : Entry =
{
  field_title       = "Class of the substitution pairs of codes",
  field_yty         = YDef,
  field_data        = DFm (substitution_pairs_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_substitution_pairs, PPedestalDef_prf): SubstitutionPairs(x, s) is the least class R with SubstitutionClosed(x, s, R): the pairs (c, d) where the code d is the result of putting the code s for the name x in the code c without capture. As in the pedestal, a substitution that would capture has no result; nothing is renamed.",
  field_cmd         = Unit_id
};


fun context_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under adding a formula code to a list",
  field_yty         = YDef,
  field_data        = DFm (context_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_context_closed, PPedestalDef_prf): isContextClosed(R) holds iff the empty set is in R and, for the code p of a formula and q in R, the pair (p, q) is in R. Used in def_context_codes.",
  field_cmd         = Unit_id
};


fun context_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of contexts",
  field_yty         = YDef,
  field_data        = DFm (context_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_context_codes, PPedestalDef_prf): ContextCodes is the least class R with isContextClosed(R): the lists of codes of formulas, as nested pairs ending in the empty set. They code the contexts of sequents.",
  field_cmd         = Unit_id
};


fun sequent_codes_def_entry () : Entry =
{
  field_title       = "Class of the codes of sequents",
  field_yty         = YDef,
  field_data        = DFm (sequent_codes_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_sequent_codes, PPedestalDef_prf): SequentCodes is the class of the pairs (p, q) with p in ContextCodes and q in FormulaCodes: the sequent with context p and conclusion q. The theory is not part of the code, because the derivability predicate of PLAN 10 is about one theory.",
  field_cmd         = Unit_id
};


fun context_member_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the rules for a formula in a context",
  field_yty         = YDef,
  field_data        = DFm (context_member_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_context_member_closed, PPedestalDef_prf): ContextMemberClosed(R) holds iff R contains the pair (p, (p, q)) for the code p of a formula and the code q of a context, and with (p, r) also (p, (q, r)) for the code q of a formula. Used in def_context_member_pairs.",
  field_cmd         = Unit_id
};


fun context_member_pairs_def_entry () : Entry =
{
  field_title       = "Class of the pairs of a formula and a context that contains it",
  field_yty         = YDef,
  field_data        = DFm (context_member_pairs_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_context_member_pairs, PPedestalDef_prf): ContextMemberPairs is the least class R with ContextMemberClosed(R): the pairs (p, g) with the formula code p in the list g.",
  field_cmd         = Unit_id
};


fun context_inclusion_def_entry () : Entry =
{
  field_title       = "Inclusion of codes of contexts",
  field_yty         = YDef,
  field_data        = DFm (context_inclusion_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_context_inclusion, PPedestalDef_prf): ContextInclusion(g, h) holds iff every formula code in the list g is in the list h. By it one rule on codes covers adding, repeating and reordering the formulas of a context.",
  field_cmd         = Unit_id
};


fun implication_code_def_entry () : Entry =
{
  field_title       = "Code of an implication",
  field_yty         = YDef,
  field_data        = DFm (implication_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_implication_code, PPedestalDef_prf): ImplicationCode(p, q) is the code of the implication from the formula with code p to the formula with code q: the pair of the tag of the implication and (p, q), as in EncAx.",
  field_cmd         = Unit_id
};


fun assumption_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: an assumption",
  field_yty         = YDef,
  field_data        = DFm (assumption_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_assumption_rule, PPedestalDef_prf): AssumptionRule(R) holds iff R contains (g, p) for each formula code p in the context code g.",
  field_cmd         = Unit_id
};


fun inclusion_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: a larger context",
  field_yty         = YDef,
  field_data        = DFm (inclusion_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_inclusion_rule, PPedestalDef_prf): InclusionRule(R) holds iff R contains with (g, p) also (h, p) for each context code h with ContextInclusion(g, h). It covers adding, repeating and reordering assumptions.",
  field_cmd         = Unit_id
};


fun detachment_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: modus ponens",
  field_yty         = YDef,
  field_data        = DFm (detachment_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_detachment_rule, PPedestalDef_prf): DetachmentRule(R) holds iff R contains (g, q) whenever it contains (g, ImplicationCode(p, q)) and (g, p).",
  field_cmd         = Unit_id
};


fun discharge_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: discharge of an assumption",
  field_yty         = YDef,
  field_data        = DFm (discharge_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_discharge_rule, PPedestalDef_prf): DischargeRule(R) holds iff R contains (g, ImplicationCode(p, q)) whenever it contains ((p, g), q).",
  field_cmd         = Unit_id
};


fun propositional_rules_def_entry () : Entry =
{
  field_title       = "Classes of sequents closed under the four propositional rules",
  field_yty         = YDef,
  field_data        = DFm (propositional_rules_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_propositional_rules, PPedestalDef_prf): PropositionalRules(R) holds iff AssumptionRule(R), InclusionRule(R), DetachmentRule(R) and DischargeRule(R). With the axioms for the connectives these rules give the pedestal rules for each connective.",
  field_cmd         = Unit_id
};


fun universal_code_def_entry () : Entry =
{
  field_title       = "Code of a universally quantified formula",
  field_yty         = YDef,
  field_data        = DFm (universal_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_universal_code, PPedestalDef_prf): UniversalCode(x, p) is the code of the formula that begins with the universal quantifier for the name with code x, before the formula with code p, as in EncAx.",
  field_cmd         = Unit_id
};


fun existential_code_def_entry () : Entry =
{
  field_title       = "Code of an existentially quantified formula",
  field_yty         = YDef,
  field_data        = DFm (existential_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_existential_code, PPedestalDef_prf): ExistentialCode(x, p) is the code of the formula that begins with the existential quantifier for the name with code x, before the formula with code p, as in EncAx.",
  field_cmd         = Unit_id
};


fun not_free_in_context_def_entry () : Entry =
{
  field_title       = "A name that is not free in a context",
  field_yty         = YDef,
  field_data        = DFm (not_free_in_context_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_not_free_in_context, PPedestalDef_prf): NotFreeInContext(y, g) holds iff the name with code y is free in no formula of the context with code g.",
  field_cmd         = Unit_id
};


fun term_instance_def_entry () : Entry =
{
  field_title       = "An instance of a formula at a term",
  field_yty         = YDef,
  field_data        = DFm (term_instance_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_instance, PPedestalDef_prf): TermInstance(x, s, p, q) holds iff x is the code of a name, s of a term, p and q of formulas, and (p, q) is in SubstitutionPairs(x, s).",
  field_cmd         = Unit_id
};


fun fresh_instance_def_entry () : Entry =
{
  field_title       = "An instance of a formula at a new name",
  field_yty         = YDef,
  field_data        = DFm (fresh_instance_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_fresh_instance, PPedestalDef_prf): FreshInstance(x, y, p, q) holds iff q is the instance of p at the variable with name y, and y is not free in UniversalCode(x, p). The rules with a new name use it.",
  field_cmd         = Unit_id
};


fun instance_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: an instance of a universal formula",
  field_yty         = YDef,
  field_data        = DFm (instance_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_instance_rule, PPedestalDef_prf): InstanceRule(R) holds iff R contains (g, q) whenever it contains (g, UniversalCode(x, p)) and q is the instance of p at a term s.",
  field_cmd         = Unit_id
};


fun generalization_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: a universal formula",
  field_yty         = YDef,
  field_data        = DFm (generalization_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_generalization_rule, PPedestalDef_prf): GeneralizationRule(R) holds iff R contains (g, UniversalCode(x, p)) whenever it contains (g, q) for an instance q of p at a new name that is not free in g.",
  field_cmd         = Unit_id
};


fun witness_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: a witness",
  field_yty         = YDef,
  field_data        = DFm (witness_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_witness_rule, PPedestalDef_prf): WitnessRule(R) holds iff R contains (g, ExistentialCode(x, p)) whenever it contains (g, q) for the instance q of p at a term s.",
  field_cmd         = Unit_id
};


fun choice_of_name_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: use of an existential formula",
  field_yty         = YDef,
  field_data        = DFm (choice_of_name_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_choice_of_name_rule, PPedestalDef_prf): ChoiceOfNameRule(R) holds iff R contains (g, r) whenever it contains (g, ExistentialCode(x, p)) and ((q, g), r) for an instance q of p at a new name that is free neither in g nor in r.",
  field_cmd         = Unit_id
};


fun quantifier_rules_def_entry () : Entry =
{
  field_title       = "Classes of sequents closed under the four quantifier rules",
  field_yty         = YDef,
  field_data        = DFm (quantifier_rules_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_quantifier_rules, PPedestalDef_prf): QuantifierRules(R) holds iff InstanceRule(R), GeneralizationRule(R), WitnessRule(R) and ChoiceOfNameRule(R).",
  field_cmd         = Unit_id
};


fun negation_code_def_entry () : Entry =
{
  field_title       = "Code of a negation",
  field_yty         = YDef,
  field_data        = DFm (negation_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_negation_code, PPedestalDef_prf): NegationCode(p) is the code of a negation of the formulas with the given codes, as in EncAx.",
  field_cmd         = Unit_id
};


fun conjunction_code_def_entry () : Entry =
{
  field_title       = "Code of a conjunction",
  field_yty         = YDef,
  field_data        = DFm (conjunction_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_conjunction_code, PPedestalDef_prf): ConjunctionCode(p, q) is the code of the conjunction of a list: p is the code of its first member and q the code of the conjunction of the other members, as in EncAx.",
  field_cmd         = Unit_id
};


fun disjunction_code_def_entry () : Entry =
{
  field_title       = "Code of a disjunction",
  field_yty         = YDef,
  field_data        = DFm (disjunction_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_disjunction_code, PPedestalDef_prf): DisjunctionCode(p, q) is the code of the disjunction of a list: p is the code of its first member and q the code of the disjunction of the other members, as in EncAx.",
  field_cmd         = Unit_id
};


fun empty_conjunction_code_def_entry () : Entry =
{
  field_title       = "Code of the conjunction of no formulas",
  field_yty         = YDef,
  field_data        = DFm (empty_conjunction_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_empty_conjunction_code, PPedestalDef_prf): EmptyConjunctionCode is the code of the conjunction of the empty list, as in EncAx (former and_empty). It ends the code of every conjunction.",
  field_cmd         = Unit_id
};


fun empty_disjunction_code_def_entry () : Entry =
{
  field_title       = "Code of the disjunction of no formulas",
  field_yty         = YDef,
  field_data        = DFm (empty_disjunction_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_empty_disjunction_code, PPedestalDef_prf): EmptyDisjunctionCode is the code of the disjunction of the empty list, as in EncAx (former or_empty). It ends the code of every disjunction.",
  field_cmd         = Unit_id
};


fun biconditional_code_def_entry () : Entry =
{
  field_title       = "Code of a biconditional",
  field_yty         = YDef,
  field_data        = DFm (biconditional_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_biconditional_code, PPedestalDef_prf): BiconditionalCode(p, q) is the code of a biconditional of the formulas with the given codes, as in EncAx.",
  field_cmd         = Unit_id
};


fun falsity_code_def_entry () : Entry =
{
  field_title       = "Code of the false formula",
  field_yty         = YDef,
  field_data        = DFm (falsity_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_falsity_code, PPedestalDef_prf): FalsityCode is the code of the false formula, as in EncAx.",
  field_cmd         = Unit_id
};


fun truth_code_def_entry () : Entry =
{
  field_title       = "Code of the true formula",
  field_yty         = YDef,
  field_data        = DFm (truth_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_truth_code, PPedestalDef_prf): TruthCode is the code of the true formula, as in EncAx.",
  field_cmd         = Unit_id
};


fun implication_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for implication",
  field_yty         = YDef,
  field_data        = DFm (implication_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_implication_axiom, PPedestalDef_prf): ImplicationAxiom(z) holds iff z is the code of an instance of A1 or A2.",
  field_cmd         = Unit_id
};


fun conjunction_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for conjunction",
  field_yty         = YDef,
  field_data        = DFm (conjunction_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_conjunction_axiom, PPedestalDef_prf): ConjunctionAxiom(z) holds iff z is the code of an instance of A3, A4 or A5.",
  field_cmd         = Unit_id
};


fun disjunction_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for disjunction",
  field_yty         = YDef,
  field_data        = DFm (disjunction_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_disjunction_axiom, PPedestalDef_prf): DisjunctionAxiom(z) holds iff z is the code of an instance of A6, A7 or A8.",
  field_cmd         = Unit_id
};


fun negation_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for negation, falsity and truth",
  field_yty         = YDef,
  field_data        = DFm (negation_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_negation_axiom, PPedestalDef_prf): NegationAxiom(z) holds iff z is the code of an instance of A9, A10, A11 or A12, or of A13.",
  field_cmd         = Unit_id
};


fun biconditional_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for the biconditional",
  field_yty         = YDef,
  field_data        = DFm (biconditional_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_biconditional_axiom, PPedestalDef_prf): BiconditionalAxiom(z) holds iff z is the code of an instance of IffFwd, IffBwd or IffIntro.",
  field_cmd         = Unit_id
};


fun propositional_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for the connectives",
  field_yty         = YDef,
  field_data        = DFm (propositional_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_propositional_axiom, PPedestalDef_prf): PropositionalAxiom(z) holds iff z is the code of an instance of one of the axioms A1 to A13, IffFwd, IffBwd and IffIntro. The pedestal states them for all formulas in one closed formula; that quantifier has no code, so each axiom is a schema here.",
  field_cmd         = Unit_id
};


fun sethood_name_def_entry () : Entry =
{
  field_title       = "Code of the name of the predicate 'is a set'",
  field_yty         = YDef,
  field_data        = DFm (sethood_name_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_sethood_name, PPedestalDef_prf): The list of the bits of the name, 8 for each character, highest first, as in EncAx.",
  field_cmd         = Unit_id
};


fun equality_name_def_entry () : Entry =
{
  field_title       = "Code of the name of the equality of classes",
  field_yty         = YDef,
  field_data        = DFm (equality_name_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_equality_name, PPedestalDef_prf): The list of the bits of the name, 8 for each character, highest first, as in EncAx.",
  field_cmd         = Unit_id
};


fun variable_code_def_entry () : Entry =
{
  field_title       = "Code of the variable with the name x",
  field_yty         = YDef,
  field_data        = DFm (variable_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_variable_code, PPedestalDef_prf): VariableCode(x) is the code of the variable with the name x, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun membership_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that says that s is a member of t",
  field_yty         = YDef,
  field_data        = DFm (membership_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_membership_code, PPedestalDef_prf): MembershipCode(s, t) is the code of the formula that says that s is a member of t, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun sethood_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that says that s is a set",
  field_yty         = YDef,
  field_data        = DFm (sethood_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_sethood_code, PPedestalDef_prf): SethoodCode(s) is the code of the formula that says that s is a set, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun equality_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that says that the classes s and t are equal",
  field_yty         = YDef,
  field_data        = DFm (equality_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_equality_code, PPedestalDef_prf): EqualityCode(s, t) is the code of the formula that says that the classes s and t are equal, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun comprehension_code_def_entry () : Entry =
{
  field_title       = "Code of the class of the sets x with p",
  field_yty         = YDef,
  field_data        = DFm (comprehension_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_comprehension_code, PPedestalDef_prf): ComprehensionCode(x, p) is the code of the class of the sets x with p, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun epsilon_code_def_entry () : Entry =
{
  field_title       = "Code of a chosen set x with p",
  field_yty         = YDef,
  field_data        = DFm (epsilon_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_epsilon_code, PPedestalDef_prf): EpsilonCode(x, p) is the code of a chosen set x with p, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun class_epsilon_code_def_entry () : Entry =
{
  field_title       = "Code of a chosen class x with p",
  field_yty         = YDef,
  field_data        = DFm (class_epsilon_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_class_epsilon_code, PPedestalDef_prf): ClassEpsilonCode(x, p) is the code of a chosen class x with p, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun formula_substitution_code_def_entry () : Entry =
{
  field_title       = "Code of the formula p with an explicit substitution of s for x",
  field_yty         = YDef,
  field_data        = DFm (formula_substitution_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_substitution_code, PPedestalDef_prf): FormulaSubstitutionCode(x, s, p) is the code of the formula p with an explicit substitution of s for x, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun term_substitution_code_def_entry () : Entry =
{
  field_title       = "Code of the term t with an explicit substitution of s for x",
  field_yty         = YDef,
  field_data        = DFm (term_substitution_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_substitution_code, PPedestalDef_prf): TermSubstitutionCode(x, s, t) is the code of the term t with an explicit substitution of s for x, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun formula_let_code_def_entry () : Entry =
{
  field_title       = "Code of the formula: let x = s in p",
  field_yty         = YDef,
  field_data        = DFm (formula_let_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_let_code, PPedestalDef_prf): FormulaLetCode(x, s, p) is the code of the formula: let x = s in p, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun term_let_code_def_entry () : Entry =
{
  field_title       = "Code of the term: let x = s in t",
  field_yty         = YDef,
  field_data        = DFm (term_let_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_let_code, PPedestalDef_prf): TermLetCode(x, s, t) is the code of the term: let x = s in t, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun conditional_code_def_entry () : Entry =
{
  field_title       = "Code of the term: if p then s else t",
  field_yty         = YDef,
  field_data        = DFm (conditional_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_conditional_code, PPedestalDef_prf): ConditionalCode(p, s, t) is the code of the term: if p then s else t, as in EncAx. A bound variable is given by its name.",
  field_cmd         = Unit_id
};


fun fresh_for_terms_def_entry () : Entry =
{
  field_title       = "A name that is not free in two terms",
  field_yty         = YDef,
  field_data        = DFm (fresh_for_terms_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_fresh_for_terms, PPedestalDef_prf): FreshForTerms(y, s, t) holds iff y is the code of a name, s and t are codes of terms, and y is not free in s or t.",
  field_cmd         = Unit_id
};


fun comprehension_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for comprehension",
  field_yty         = YDef,
  field_data        = DFm (comprehension_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_comprehension_axiom, PPedestalDef_prf): ComprehensionAxiom(z) holds iff z is the code of an instance of ComprElimAx or ComprIntroAx.",
  field_cmd         = Unit_id
};


fun choice_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for the chosen set and the chosen class",
  field_yty         = YDef,
  field_data        = DFm (choice_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_choice_axiom, PPedestalDef_prf): ChoiceAxiom(z) holds iff z is the code of an instance of EpsChoiceAx or EpsClassAx.",
  field_cmd         = Unit_id
};


fun formula_substitution_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for an explicit substitution in a formula",
  field_yty         = YDef,
  field_data        = DFm (formula_substitution_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_substitution_axiom, PPedestalDef_prf): FormulaSubstitutionAxiom(z) holds iff z is the code of an instance of SigmaAx.",
  field_cmd         = Unit_id
};


fun term_substitution_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for an explicit substitution in a term",
  field_yty         = YDef,
  field_data        = DFm (term_substitution_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_substitution_axiom, PPedestalDef_prf): TermSubstitutionAxiom(z) holds iff z is the code of an instance of SigmaClassAx.",
  field_cmd         = Unit_id
};


fun formula_let_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for let in a formula",
  field_yty         = YDef,
  field_data        = DFm (formula_let_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_let_axiom, PPedestalDef_prf): FormulaLetAxiom(z) holds iff z is the code of an instance of ZetaAx.",
  field_cmd         = Unit_id
};


fun term_let_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for let in a term",
  field_yty         = YDef,
  field_data        = DFm (term_let_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_let_axiom, PPedestalDef_prf): TermLetAxiom(z) holds iff z is the code of an instance of ZetaClassAx.",
  field_cmd         = Unit_id
};


fun conditional_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms for the conditional term",
  field_yty         = YDef,
  field_data        = DFm (conditional_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_conditional_axiom, PPedestalDef_prf): ConditionalAxiom(z) holds iff z is the code of an instance of IfDef.",
  field_cmd         = Unit_id
};


fun logical_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the axioms with a letter for a formula or a term",
  field_yty         = YDef,
  field_data        = DFm (logical_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_logical_axiom, PPedestalDef_prf): LogicalAxiom(z) holds iff z satisfies PropositionalAxiom, ComprehensionAxiom, ChoiceAxiom, FormulaSubstitutionAxiom, TermSubstitutionAxiom, FormulaLetAxiom, TermLetAxiom, ConditionalAxiom, AtMostOneAxiom, ExistsUniqueAxiom or DescriptionAxiom. An axiom without such a letter is one formula, whose code is given to DerivableSequents as a member of D.",
  field_cmd         = Unit_id
};


fun axiom_rule_def_entry () : Entry =
{
  field_title       = "Rule for sequents: an axiom",
  field_yty         = YDef,
  field_data        = DFm (axiom_rule_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_axiom_rule, PPedestalDef_prf): AxiomRule(D, R) holds iff R contains (g, p) for each context code g and each formula code p with LogicalAxiom(p) or p in D.",
  field_cmd         = Unit_id
};


fun derivation_rules_def_entry () : Entry =
{
  field_title       = "Classes of sequents closed under all rules",
  field_yty         = YDef,
  field_data        = DFm (derivation_rules_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derivation_rules, PPedestalDef_prf): DerivationRules(D, R) holds iff AxiomRule(D, R), PropositionalRules(R) and QuantifierRules(R).",
  field_cmd         = Unit_id
};


fun derivable_sequents_def_entry () : Entry =
{
  field_title       = "Codes of the derivable sequents",
  field_yty         = YDef,
  field_data        = DFm (derivable_sequents_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derivable_sequents, PPedestalDef_prf): DerivableSequents(D) is the least class R with DerivationRules(D, R). D holds the codes of the axioms that are single formulas and of the definitions.",
  field_cmd         = Unit_id
};


fun provable_def_entry () : Entry =
{
  field_title       = "Provability on codes",
  field_yty         = YDef,
  field_data        = DFm (provable_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_provable, PPedestalDef_prf): Provable(D, p) holds iff the sequent with the empty context and the conclusion p is in DerivableSequents(D).",
  field_cmd         = Unit_id
};


fun empty_set_code_def_entry () : Entry =
{
  field_title       = "Code of the term for the empty set",
  field_yty         = YDef,
  field_data        = DFm (empty_set_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_empty_set_code, PPedestalDef_prf): EmptySetCode is the code of the term for the empty set, by EncAx: the tag of an operator, the bits of its name, no arguments.",
  field_cmd         = Unit_id
};


fun numeral_code_def_entry () : Entry =
{
  field_title       = "Code of a numeral",
  field_yty         = YDef,
  field_data        = DFm (numeral_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_numeral_code, PPedestalDef_prf): NumeralCode(n) is the code of the numeral whose digits have the code n: of set1, set2, ... for the digits 1, 2, ..., by EncAx.",
  field_cmd         = Unit_id
};


fun pair_code_def_entry () : Entry =
{
  field_title       = "Code of a pair of terms",
  field_yty         = YDef,
  field_data        = DFm (pair_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_pair_code, PPedestalDef_prf): PairCode(s, t) is the code of the pair of the terms with the codes s and t, by EncAx.",
  field_cmd         = Unit_id
};


fun numeral_codes_1_to_6_def_entry () : Entry =
{
  field_title       = "Classes with the code terms of set1 to set6",
  field_yty         = YDef,
  field_data        = DFm (numeral_codes_1_to_6_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_numeral_codes_1_to_6, PPedestalDef_prf): hasNumeralCodes1To6(R) holds iff R contains the pair of each numeral from set1 to set6 and its code. Used in def_code_term_closed.",
  field_cmd         = Unit_id
};


fun numeral_codes_7_to_11_def_entry () : Entry =
{
  field_title       = "Classes with the code terms of set7 to set11",
  field_yty         = YDef,
  field_data        = DFm (numeral_codes_7_to_11_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_numeral_codes_7_to_11, PPedestalDef_prf): hasNumeralCodes7To11(R) holds iff R contains the pair of each numeral from set7 to set11 and its code. Used in def_code_term_closed.",
  field_cmd         = Unit_id
};


fun numeral_codes_12_to_16_def_entry () : Entry =
{
  field_title       = "Classes with the code terms of set12 to set16",
  field_yty         = YDef,
  field_data        = DFm (numeral_codes_12_to_16_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_numeral_codes_12_to_16, PPedestalDef_prf): hasNumeralCodes12To16(R) holds iff R contains the pair of each numeral from set12 to set16 and its code. Used in def_code_term_closed.",
  field_cmd         = Unit_id
};


fun numeral_codes_17_to_21_def_entry () : Entry =
{
  field_title       = "Classes with the code terms of set17 to set21",
  field_yty         = YDef,
  field_data        = DFm (numeral_codes_17_to_21_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_numeral_codes_17_to_21, PPedestalDef_prf): hasNumeralCodes17To21(R) holds iff R contains the pair of each numeral from set17 to set21 and its code. Used in def_code_term_closed.",
  field_cmd         = Unit_id
};


fun numeral_codes_22_to_26_def_entry () : Entry =
{
  field_title       = "Classes with the code terms of set22 to set26",
  field_yty         = YDef,
  field_data        = DFm (numeral_codes_22_to_26_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_numeral_codes_22_to_26, PPedestalDef_prf): hasNumeralCodes22To26(R) holds iff R contains the pair of each numeral from set22 to set26 and its code. Used in def_code_term_closed.",
  field_cmd         = Unit_id
};


fun code_term_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under the rules for code terms",
  field_yty         = YDef,
  field_data        = DFm (code_term_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_code_term_closed, PPedestalDef_prf): isCodeTermClosed(R) holds iff R contains the pair of the empty set and its code term and of each tag and its code term, and with (a, s) and (b, t) also ((a, b), PairCode(s, t)).",
  field_cmd         = Unit_id
};


fun code_term_pairs_def_entry () : Entry =
{
  field_title       = "Class of the pairs of a set and its code term",
  field_yty         = YDef,
  field_data        = DFm (code_term_pairs_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_code_term_pairs, PPedestalDef_prf): CodeTermPairs is the least class R with isCodeTermClosed(R): the pairs (c, t) with t the code of the closed term that denotes c and is built from the empty set, numerals and pairs.",
  field_cmd         = Unit_id
};


fun name_codes_code_def_entry () : Entry =
{
  field_title       = "Code of the class term NameCodes",
  field_yty         = YDef,
  field_data        = DFm (name_codes_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_name_codes_code, PPedestalDef_prf): NameCodesCode is the code of the class term NameCodes, by EncAx: the tag of an operator, the bits of its name, no arguments.",
  field_cmd         = Unit_id
};


fun variable_codes_code_def_entry () : Entry =
{
  field_title       = "Code of the class term VariableCodes",
  field_yty         = YDef,
  field_data        = DFm (variable_codes_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_variable_codes_code, PPedestalDef_prf): VariableCodesCode is the code of the class term VariableCodes, by EncAx: the tag of an operator, the bits of its name, no arguments.",
  field_cmd         = Unit_id
};


fun term_codes_code_def_entry () : Entry =
{
  field_title       = "Code of the class term TermCodes",
  field_yty         = YDef,
  field_data        = DFm (term_codes_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_term_codes_code, PPedestalDef_prf): TermCodesCode is the code of the class term TermCodes, by EncAx: the tag of an operator, the bits of its name, no arguments.",
  field_cmd         = Unit_id
};


fun formula_codes_code_def_entry () : Entry =
{
  field_title       = "Code of the class term FormulaCodes",
  field_yty         = YDef,
  field_data        = DFm (formula_codes_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_formula_codes_code, PPedestalDef_prf): FormulaCodesCode is the code of the class term FormulaCodes, by EncAx: the tag of an operator, the bits of its name, no arguments.",
  field_cmd         = Unit_id
};


fun argument_codes_code_def_entry () : Entry =
{
  field_title       = "Code of the class term ArgumentCodes",
  field_yty         = YDef,
  field_data        = DFm (argument_codes_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_argument_codes_code, PPedestalDef_prf): ArgumentCodesCode is the code of the class term ArgumentCodes, by EncAx: the tag of an operator, the bits of its name, no arguments.",
  field_cmd         = Unit_id
};


fun one_bit_longer_code_def_entry () : Entry =
{
  field_title       = "Code of the class term OneBitLonger(N)",
  field_yty         = YDef,
  field_data        = DFm (one_bit_longer_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_one_bit_longer_code, PPedestalDef_prf): OneBitLongerCode(t) is the code of the class term OneBitLonger(N), where t is the code of N.",
  field_cmd         = Unit_id
};


fun closed_term_code_def_entry () : Entry =
{
  field_title       = "Code of a term in which no name is free",
  field_yty         = YDef,
  field_data        = DFm (closed_term_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_closed_term_code, PPedestalDef_prf): isClosedTermCode(t) says that t is the code of a term and that no name is free in it.",
  field_cmd         = Unit_id
};


fun inclusion_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that every member of a is a member of b",
  field_yty         = YDef,
  field_data        = DFm (inclusion_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_inclusion_code, PPedestalDef_prf): InclusionCode(a, b) is the code of the formula \"for all p, if p is a member of a, then p is a member of b\", for the codes a and b of class terms.",
  field_cmd         = Unit_id
};


fun pair_step_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that a class contains the pairs",
  field_yty         = YDef,
  field_data        = DFm (pair_step_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_pair_step_code, PPedestalDef_prf): PairStepCode(a, b, r) is the code of the formula \"for all p and q, if p is a member of a, then, if q is a member of b, then (p, q) is a member of r\".",
  field_cmd         = Unit_id
};


fun unary_step_code_def_entry () : Entry =
{
  field_title       = "Code of the formula for a formation step with one part",
  field_yty         = YDef,
  field_data        = DFm (unary_step_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_unary_step_code, PPedestalDef_prf): UnaryStepCode(k, a, r) is the code of the formula \"for all p, if p is a member of a, then (k, p) is a member of r\".",
  field_cmd         = Unit_id
};


fun binary_step_code_def_entry () : Entry =
{
  field_title       = "Code of the formula for a formation step with two parts",
  field_yty         = YDef,
  field_data        = DFm (binary_step_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_binary_step_code, PPedestalDef_prf): BinaryStepCode(k, a, b, r) is the code of the formula \"for all p and q, if p is a member of a, then, if q is a member of b, then (k, (p, q)) is a member of r\".",
  field_cmd         = Unit_id
};


fun ternary_step_at_code_def_entry () : Entry =
{
  field_title       = "Code of the formula for a formation step with three given parts",
  field_yty         = YDef,
  field_data        = DFm (ternary_step_at_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_ternary_step_at_code, PPedestalDef_prf): TernaryStepAtCode(k, a, b, c, r, s, t, u) is the code of the formula \"if s is a member of a, then, if t is a member of b, then, if u is a member of c, then (k, (s, (t, u))) is a member of r\".",
  field_cmd         = Unit_id
};


fun derives_ternary_step_def_entry () : Entry =
{
  field_title       = "A formation step with three parts is provable",
  field_yty         = YDef,
  field_data        = DFm (derives_ternary_step_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_ternary_step, PPedestalDef_prf): DerivesTernaryStep(D, k, a, b, c, r) says that no name is free in the terms with the codes a, b, c and r, and that the formula with the code TernaryStepCode(k, a, b, c, r) is provable from D.",
  field_cmd         = Unit_id
};


fun ternary_step_code_def_entry () : Entry =
{
  field_title       = "Code of the formula for a formation step with three parts",
  field_yty         = YDef,
  field_data        = DFm (ternary_step_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_ternary_step_code, PPedestalDef_prf): TernaryStepCode(k, a, b, c, r) is the code of the formula that r contains (k, (p, (q, u))) for all members p, q and u of a, b and c.",
  field_cmd         = Unit_id
};


fun bit_step_code_def_entry () : Entry =
{
  field_title       = "Code of the formula about one bit more",
  field_yty         = YDef,
  field_data        = DFm (bit_step_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_bit_step_code, PPedestalDef_prf): BitStepCode is the code of the formula \"for all N, p and q, if p is a member of set2, then, if q is a member of N, then (p, q) is a member of OneBitLonger(N)\".",
  field_cmd         = Unit_id
};


fun derives_member_def_entry () : Entry =
{
  field_title       = "Provable membership of a set in a class",
  field_yty         = YDef,
  field_data        = DFm (derives_member_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_member, PPedestalDef_prf): DerivesMember(D, c, r) says that, for each code term t of c, the formula \"t is a member of r\" is provable from D.",
  field_cmd         = Unit_id
};


fun derives_name_steps_def_entry () : Entry =
{
  field_title       = "The steps for names are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_name_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_name_steps, PPedestalDef_prf): DerivesNameSteps(D) says that five closed formulas are provable from D: the empty set is the code of a name, the bits are members of set2, OneBitLonger(N) contains the pairs of a bit and a member of N, and a name with eight more bits is the code of a name.",
  field_cmd         = Unit_id
};


fun derives_variable_steps_def_entry () : Entry =
{
  field_title       = "The steps for variables are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_variable_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_variable_steps, PPedestalDef_prf): DerivesVariableSteps(D) says that the steps for names are provable from D, and that so is the formula that the pair of the tag of a variable and the code of a name is the code of a variable.",
  field_cmd         = Unit_id
};


fun derives_negation_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for falsity, truth, the empty conjunction, the empty disjunction and negations are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_negation_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_negation_steps, PPedestalDef_prf): DerivesNegationSteps(D) says that the closed formulas for the formation steps of falsity, truth, the empty conjunction, the empty disjunction and negations are provable from D.",
  field_cmd         = Unit_id
};


fun derives_connective_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for implications, conjunctions, disjunctions and biconditionals are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_connective_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_connective_steps, PPedestalDef_prf): DerivesConnectiveSteps(D) says that the closed formulas for the formation steps of implications, conjunctions, disjunctions and biconditionals are provable from D.",
  field_cmd         = Unit_id
};


fun derives_quantifier_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for membership, formula variables and the two quantifiers are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_quantifier_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_quantifier_steps, PPedestalDef_prf): DerivesQuantifierSteps(D) says that the closed formulas for the formation steps of membership, formula variables and the two quantifiers are provable from D.",
  field_cmd         = Unit_id
};


fun derives_predicate_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for predicate symbols, defined binders of formulas and conditional formulas are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_predicate_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_predicate_steps, PPedestalDef_prf): DerivesPredicateSteps(D) says that the closed formulas for the formation steps of predicate symbols, defined binders of formulas and conditional formulas are provable from D.",
  field_cmd         = Unit_id
};


fun derives_formula_binding_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for explicit substitution and let in formulas are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_formula_binding_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_formula_binding_steps, PPedestalDef_prf): DerivesFormulaBindingSteps(D) says that the closed formulas for the formation steps of explicit substitution and let in formulas are provable from D.",
  field_cmd         = Unit_id
};


fun derives_comprehension_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for variables, comprehensions and the two epsilon terms are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_comprehension_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_comprehension_steps, PPedestalDef_prf): DerivesComprehensionSteps(D) says that the closed formulas for the formation steps of variables, comprehensions and the two epsilon terms are provable from D.",
  field_cmd         = Unit_id
};


fun derives_operator_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for operator symbols, defined binders of terms and conditional terms are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_operator_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_operator_steps, PPedestalDef_prf): DerivesOperatorSteps(D) says that the closed formulas for the formation steps of operator symbols, defined binders of terms and conditional terms are provable from D.",
  field_cmd         = Unit_id
};


fun derives_term_binding_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for explicit substitution and let in terms are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_term_binding_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_term_binding_steps, PPedestalDef_prf): DerivesTermBindingSteps(D) says that the closed formulas for the formation steps of explicit substitution and let in terms are provable from D.",
  field_cmd         = Unit_id
};


fun derives_argument_steps_def_entry () : Entry =
{
  field_title       = "The formation steps for the empty list of terms and a list with one term more are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_argument_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_argument_steps, PPedestalDef_prf): DerivesArgumentSteps(D) says that the closed formulas for the formation steps of the empty list of terms and a list with one term more are provable from D.",
  field_cmd         = Unit_id
};


fun derives_syntax_steps_def_entry () : Entry =
{
  field_title       = "All formation steps are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_syntax_steps_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_syntax_steps, PPedestalDef_prf): DerivesSyntaxSteps(D) says that the closed formulas for the steps for names and variables and for all formation steps of terms, formulas and lists of terms are provable from D.",
  field_cmd         = Unit_id
};


fun bit_list_closed_def_entry () : Entry =
{
  field_title       = "Classes closed under one bit more",
  field_yty         = YDef,
  field_data        = DFm (bit_list_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_bit_list_closed, PPedestalDef_prf): isBitListClosed(R) says that R contains the empty set and, with n, the pair (b, n) for each b in set2.",
  field_cmd         = Unit_id
};


fun bit_lists_def_entry () : Entry =
{
  field_title       = "Lists of bits",
  field_yty         = YDef,
  field_data        = DFm (bit_lists_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_bit_lists, PPedestalDef_prf): BitLists is the least class R with isBitListClosed(R).",
  field_cmd         = Unit_id
};


fun pair_not_empty_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that a pair is not empty",
  field_yty         = YDef,
  field_data        = DFm (pair_not_empty_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_pair_not_empty_code, PPedestalDef_prf): PairNotEmptyCode is the code of the formula \"for all p and q, (p, q) is not equal to the empty set\".",
  field_cmd         = Unit_id
};


fun empty_not_pair_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that the empty set is no pair",
  field_yty         = YDef,
  field_data        = DFm (empty_not_pair_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_empty_not_pair_code, PPedestalDef_prf): EmptyNotPairCode is the code of the formula \"for all p and q, the empty set is not equal to (p, q)\".",
  field_cmd         = Unit_id
};


fun first_parts_differ_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that pairs with different first parts differ",
  field_yty         = YDef,
  field_data        = DFm (first_parts_differ_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_first_parts_differ_code, PPedestalDef_prf): FirstPartsDifferCode is the code of the formula \"for all p, q, u and v, if p is not equal to u, then (p, q) is not equal to (u, v)\".",
  field_cmd         = Unit_id
};


fun second_parts_differ_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that pairs with different second parts differ",
  field_yty         = YDef,
  field_data        = DFm (second_parts_differ_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_second_parts_differ_code, PPedestalDef_prf): SecondPartsDifferCode is the code of the formula \"for all p, q, u and v, if q is not equal to v, then (p, q) is not equal to (u, v)\".",
  field_cmd         = Unit_id
};


fun derives_pair_facts_def_entry () : Entry =
{
  field_title       = "The facts about pairs are provable",
  field_yty         = YDef,
  field_data        = DFm (derives_pair_facts_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_pair_facts, PPedestalDef_prf): DerivesPairFacts(D) says that six closed formulas are provable from D: the four about the inequality of pairs, and that the empty set and set1 are not equal, in both orders.",
  field_cmd         = Unit_id
};


fun derives_unequal_def_entry () : Entry =
{
  field_title       = "Provable inequality of two sets",
  field_yty         = YDef,
  field_data        = DFm (derives_unequal_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_derives_unequal, PPedestalDef_prf): DerivesUnequal(D, c, d) says that, for all code terms s of c and t of d, the formula \"s is not equal to t\" is provable from D.",
  field_cmd         = Unit_id
};


fun at_most_one_name_def_entry () : Entry =
{
  field_title       = "Code of the name of the binder AtMostOne",
  field_yty         = YDef,
  field_data        = DFm (at_most_one_name_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_at_most_one_name, PPedestalDef_prf): The list of the bits of the name, 8 for each character, highest first, as in EncAx.",
  field_cmd         = Unit_id
};


fun exists_unique_name_def_entry () : Entry =
{
  field_title       = "Code of the name of the binder ExistsUnique",
  field_yty         = YDef,
  field_data        = DFm (exists_unique_name_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_exists_unique_name, PPedestalDef_prf): The list of the bits of the name, 8 for each character, highest first, as in EncAx.",
  field_cmd         = Unit_id
};


fun description_name_def_entry () : Entry =
{
  field_title       = "Code of the name of the binder Description",
  field_yty         = YDef,
  field_data        = DFm (description_name_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_description_name, PPedestalDef_prf): The list of the bits of the name, 8 for each character, highest first, as in EncAx.",
  field_cmd         = Unit_id
};


fun at_most_one_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that says that at most one x has p",
  field_yty         = YDef,
  field_data        = DFm (at_most_one_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_at_most_one_code, PPedestalDef_prf): AtMostOneCode(x, p) is the code of the formula that says that at most one x has p, as in EncAx. The bound variable is given by its name x.",
  field_cmd         = Unit_id
};


fun exists_unique_code_def_entry () : Entry =
{
  field_title       = "Code of the formula that says that exactly one x has p",
  field_yty         = YDef,
  field_data        = DFm (exists_unique_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_exists_unique_code, PPedestalDef_prf): ExistsUniqueCode(x, p) is the code of the formula that says that exactly one x has p, as in EncAx. The bound variable is given by its name x.",
  field_cmd         = Unit_id
};


fun description_code_def_entry () : Entry =
{
  field_title       = "Code of the term for the only x with p",
  field_yty         = YDef,
  field_data        = DFm (description_code_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_description_code, PPedestalDef_prf): DescriptionCode(x, p) is the code of the term for the only x with p, as in EncAx. The bound variable is given by its name x.",
  field_cmd         = Unit_id
};


fun at_most_one_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the defining axioms of the binder AtMostOne",
  field_yty         = YDef,
  field_data        = DFm (at_most_one_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_at_most_one_axiom, PPedestalDef_prf): AtMostOneAxiom(z) holds iff z is the code of an instance of BinderDef for AtMostOne.",
  field_cmd         = Unit_id
};


fun exists_unique_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the defining axioms of the binder ExistsUnique",
  field_yty         = YDef,
  field_data        = DFm (exists_unique_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_exists_unique_axiom, PPedestalDef_prf): ExistsUniqueAxiom(z) holds iff z is the code of an instance of BinderDef for ExistsUnique.",
  field_cmd         = Unit_id
};


fun description_axiom_def_entry () : Entry =
{
  field_title       = "Codes of the defining axioms of the binder Description",
  field_yty         = YDef,
  field_data        = DFm (description_axiom_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_description_axiom, PPedestalDef_prf): DescriptionAxiom(z) holds iff z is the code of an instance of BinderDef for Description.",
  field_cmd         = Unit_id
};


fun recursion_law_def_entry () : Entry =
{
  field_title       = "Recursion law of a class function on a class of ordinals",
  field_yty         = YDef,
  field_data        = DFm (recursion_law_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_recursion_law, PPedestalDef_prf): RecursionLaw(F, G, A) holds iff F(B) = G(X) for every B in A and X = Restrict(F, B), that is, F is computed by G from its values below B. Used in thm_transfinite_recursion_uniqueness and thm_recursion_graph_unique instead of writing the law out.",
  field_cmd         = Unit_id
};


fun approximation_on_def_entry () : Entry =
{
  field_title       = "Recursion approximation with a given domain",
  field_yty         = YDef,
  field_data        = DFm (approximation_on_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_approximation_on, PPedestalDef_prf): ApproxOn(G, f, A) holds iff TransfiniteApprox(G, f) and Dom(f) = A, that is, f is a G-approximation with domain A. Used in thm_limit_recursion_approximation, thm_ordinal_recursion_approximation and the gluing lemma instead of writing the conjunction out.",
  field_cmd         = Unit_id
};


fun transfinite_rec_graph_def_entry () : Entry =
{
  field_title       = "Canonical transfinite recursion class-function graph on ON",
  field_yty         = YDef,
  field_data        = DFm (transfinite_rec_graph_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (def_transfinite_recursion_graph, PPedestalDef_prf): TransfiniteRec(G) = U { g : Class | TransfiniteApprox(G, g) } is the union of the class A(G) of all set-sized transfinite approximations for generator G.",
  field_cmd         = Unit_id
};


fun von_neumann_step_g_def_entry () : Entry =
{
  field_title       = "Von Neumann cumulative hierarchy transfinite step generator",
  field_yty         = YDef,
  field_data        = DFm (von_neumann_step_g_def_entry_fm),
  field_opt_comment = SOME ("The union of the power classes of the values of F. Applied to an approximation of the hierarchy it gives the next stage (thm_von_neumann_hierarchy_by_transfinite_recursion)."),
  field_cmd         = Unit_id
};


fun transfinite_approx_coherence_thm_entry () : Entry =
{
  field_title       = "Recursion approximations agree on their common ordinal domain",
  field_yty         = YThm,
  field_data        = DFm (transfinite_approx_coherence_thm_entry_fm),
  field_opt_comment = SOME (("Proved by " ^ g_element_of ^ "-induction (EpsIndAx) on the ordinals B " ^ g_element_of ^ " Dom(g) " ^ g_intersection ^ " Dom(h) at which g and h agree. Dom(g) " ^ g_intersection ^ " Dom(h) is transitive, so agreement below A gives Restrict(g, A) = Restrict(h, A), and hence g(A) = G(Restrict(g, A)) = h(A).")),
  field_cmd         = Unit_id
};


fun transfinite_recursion_equation_thm_entry () : Entry =
{
  field_title       = "Recursion approximations are sets and supply the global recursion equation",
  field_yty         = YThm,
  field_data        = DFm (transfinite_recursion_equation_thm_entry_fm),
  field_opt_comment = SOME (("Every G-approximation g is a set and a subclass of TransfiniteRec(G) = " ^ g_n_ary_union ^ "{g | TransfiniteApprox(G, g)}. If every ordinal B has an approximation h with B " ^ g_element_of ^ " Dom(h) that agrees with F at B and below B, then F(A) = G(Restrict(F, A)) for every A " ^ g_element_of ^ " ON.")),
  field_cmd         = Unit_id
};


fun transfinite_recursion_uniqueness_thm_entry () : Entry =
{
  field_title       = "Uniqueness of the transfinite recursion class-function",
  field_yty         = YThm,
  field_data        = DFm (transfinite_recursion_uniqueness_thm_entry_fm),
  field_opt_comment = SOME (("Proved by " ^ g_element_of ^ "-induction (EpsIndAx) on the ordinals at which F and H agree: ON is transitive, so agreement below A gives Restrict(F, A) = Restrict(H, A), and then F(A) = H(A).")),
  field_cmd         = Unit_id
};


fun von_neumann_hierarchy_by_recursion_thm_entry () : Entry =
{
  field_title       = "Base value and unfolding of the von Neumann step generator",
  field_yty         = YThm,
  field_data        = DFm (von_neumann_hierarchy_by_recursion_thm_entry_fm),
  field_opt_comment = SOME (("(1) VonNeumannStepG(f) = " ^ g_empty_set ^ " when Dom(f) is empty. (2) If Dom(f) = A, f agrees with V on A, and V(A) = VonNeumannStepG(f), then V(A) = " ^ g_n_ary_union ^ "{" ^ g_math_script_cap_p ^ "(V(b)) | b " ^ g_element_of ^ " A}. The proof unfolds def_von_neumann_step_generator and uses P = Q " ^ g_long_rightwards_arrow ^ " " ^ g_math_script_cap_p ^ "(P) = " ^ g_math_script_cap_p ^ "(Q).")),
  field_cmd         = Unit_id
};


fun kuratowski_pair_def_entry () : Entry =
{
  field_title       = (
      "Ordered pair (Kuratowski's)"
    ),
  field_yty         = YDef,
  field_data        = DFm (fn () => PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert "def_kuratowski_pair")),
  field_opt_comment = SOME ("The Kuratowski pair of sets, opairK. The library uses the Dunaev pair (A, B) of def_dunaev_ordered_pair, which also works for proper classes; opairK stays where a pair must exist by the axiom of the unordered pair alone: in thm_tightness_implies_union, which uses neither the power set nor the union, and in the closure of class-universes under indexed unions."),
  field_cmd         = Unit_id
};


fun card_def_entry () : Entry =
{
  field_title       = (
      "Class cardinality"
    ),
  field_yty         = YDef,
  field_data        = DFm (card_def_entry_fm),
  field_opt_comment = SOME (("|K| is the least ordinal a with K " ^ g_precedes_or_equal_to ^ " a when such an ordinal exists (K a well-orderable set). When there is none (K a proper class), the intersection is taken over the empty class and |K| = ON " ^ g_intersection ^ " V = ON. With global choice the two orders agree (thm_card_less_order): (|A| " ^ g_precedes ^ " |B|) " ^ g_long_left_right_arrow ^ " (A " ^ g_precedes ^ " B).")),
  field_cmd         = Unit_id
};


fun upair_def_entry () : Entry =
{
  field_title       = (
      "Unordered pair"
    ),
  field_yty         = YDef,
  field_data        = DFm (upair_def_entry_fm),
  field_opt_comment = SOME ("Defines the unordered pair class {a, b} = { x : Class | (x = a) " ^ g_logical_or ^ " (x = b) }. Paired in the pedestal with the unordered-pair sethood axiom rule PairSetAx (06_definitions.ML: " ^ g_for_all ^ "(A:Class)" ^ g_for_all ^ "(B:Class)(((A set) " ^ g_logical_and ^ " (B set)) " ^ g_long_rightwards_arrow ^ " ({A, B} set)))."),
  field_cmd         = Unit_id
};


fun binary_union_def_entry () : Entry =
{
  field_title       = (
      "Binary union"
    ),
  field_yty         = YDef,
  field_data        = DFm (binary_union_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = binary_union_def_entry_cmd
};


fun binary_inter_def_entry () : Entry =
{
  field_title       = (
      "Binary intersection"
    ),
  field_yty         = YDef,
  field_data        = DFm (binary_inter_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun ind_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is successor-inductive (Peano-inductive)")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (ind_def_entry_fm),
  field_opt_comment = SOME (("Closed under 0 = " ^ g_empty_set ^ " and the successor a " ^ g_rightwards_arrow_from_bar ^ " a " ^ g_union ^ " {a}. Not to be confused with " ^ g_element_of ^ "-induction (thm_transitive_class_induction) or " ^ g_math_script_cap_p ^ "-induction (axm_regularity).")),
  field_cmd         = Unit_id
};


fun omega_def_entry () : Entry =
{
  field_title       = ("The intersection class of all successor-inductive (Peano-inductive) classes is called omega (" ^ g_subset_of_or_equal_to ^ "-minimal successor-inductive class and smallest successor-inductive ordinal)"),
  field_yty         = YDef,
  field_data        = DFm (omega_def_entry_fm),
  field_opt_comment = SOME ((g_greek_small_omega ^ " is the " ^ g_subset_of_or_equal_to ^ "-least successor-inductive class: isIndClass(" ^ g_greek_small_omega ^ ") and " ^ g_greek_small_omega ^ " " ^ g_subset_of_or_equal_to ^ " Q for every inductive class Q, which is induction up to " ^ g_greek_small_omega ^ ". The right-hand side has no (x set) guard; it agrees with the guarded form ((x set) " ^ g_logical_and ^ " " ^ g_horizontal_ellipsis ^ ") as soon as some inductive class exists (for example ON, thm_ordinals_inductive), because an element of a class is a set (def_is_set). Restricting the intersection to inductive sets, " ^ g_greek_small_omega ^ " = " ^ g_n_ary_intersection ^ "{q | isIndClass(q)}, gives the same class once an inductive set exists (axm_omega_is_set).")),
  field_cmd         = omega_def_entry_cmd
};



fun omega_set_axm_entry () : Entry =
{
  field_title       = (
        (strquote
          "Infinity"
        )
      ^ "(" 
      ^ s_omega 
      ^ " is a set"
      ^ ")"
    ),
  field_yty         = YAxm,
  field_data        = DFm (omega_set_axm_entry_fm),
  field_opt_comment = SOME ("Asserts that the " ^ g_subset_of_or_equal_to ^ "-minimal successor-inductive (Peano-inductive) class " ^ g_greek_small_omega ^ " is a set."),
  field_cmd         = Unit_id
};

fun v_ind_thm_entry () : Entry =
{
  field_title       = (
      "Class of all sets is successor-inductive (Peano-inductive)"
    ),
  field_yty         = YThm,
  field_data        = DFm (v_ind_thm_entry_fm),
  field_opt_comment = SOME ("Pedestal proof thm_universal_class_inductive: " ^ g_empty_set ^ " " ^ g_element_of ^ " V (axm_omega_is_set, axm_heredity); for a " ^ g_element_of ^ " V, V is pairful (PairSetAx) and closed under " ^ g_n_ary_union ^ " (thm_union), so a " ^ g_union ^ " {a} = " ^ g_n_ary_union ^ "{a, {a}} " ^ g_element_of ^ " V; folded with def_inductive_class."),
  field_cmd         = Unit_id
};

fun omega_ind_thm_entry () : Entry =
{
  field_title       = (
      ("Intersection of all successor-inductive (Peano-inductive) classes is a successor-inductive class itself (" ^ g_greek_small_omega ^ " is the " ^ g_subset_of_or_equal_to ^ "-least successor-inductive class)")
    ),
  field_yty         = YThm,
  field_data        = DFm (omega_ind_thm_entry_fm),
  field_opt_comment = SOME (("isIndClass(" ^ g_greek_small_omega ^ ") follows from def_omega and def_inductive_class alone: def_omega has no (x set) guard, so " ^ g_empty_set ^ " " ^ g_element_of ^ " " ^ g_greek_small_omega ^ " and closure under successor hold directly. Together with def_omega, " ^ g_greek_small_omega ^ " is the " ^ g_subset_of_or_equal_to ^ "-least inductive class.")),
  field_cmd         = Unit_id
};


fun on_ind_thm_entry () : Entry =
{
  field_title       = (
      "Class of all ordinal numbers is successor-inductive (Peano-inductive)"
    ),
  field_yty         = YThm,
  field_data        = DFm (on_ind_thm_entry_fm),
  field_opt_comment = SOME (("No union axiom is needed: for a transitive set a, a " ^ g_union ^ " {a} " ^ g_subset_of_or_equal_to ^ " " ^ g_math_script_cap_p ^ "(a), so a " ^ g_union ^ " {a} is a set by axm_exponent and axm_heredity, and it is an ordinal.")),
  field_cmd         = Unit_id
};


fun tr_omega_thm_entry () : Entry =
{
  field_title       = (
      s_omega ^ " is transitive"
    ),
  field_yty         = YThm,
  field_data        = DFm (tr_omega_thm_entry_fm),
  field_opt_comment = SOME ("Pedestal proof term (thm_3_61_omega_transitive : Thm): proved by Peano induction on the inductive class { a : Class | (a in " ^ g_greek_small_omega ^ ") /\\ ((a c= " ^ g_greek_small_omega ^ ") /\\ (a ordinal)) } via def_omega."),
  field_cmd         = Unit_id
};


fun ord_omega_thm_entry () : Entry =
{
  field_title       = (
      s_omega ^ " is ordinal"
    ),
  field_yty         = YThm,
  field_data        = DFm (ord_omega_thm_entry_fm),
  field_opt_comment = SOME ("Pedestal proof term (thm_3_62_omega_ordinal : Thm): proved by Peano induction on { a : Class | (a in " ^ g_greek_small_omega ^ ") /\\ ((a c= " ^ g_greek_small_omega ^ ") /\\ (a ordinal)) } showing both isTransClass(" ^ g_greek_small_omega ^ ") and that every element of " ^ g_greek_small_omega ^ " is a transitive ordinal."),
  field_cmd         = Unit_id
};


fun omega_in_on_thm_entry () : Entry =
{
  field_title       = (
      s_omega ^ " is in the class of all ordinal numbers (sets)"
    ),
  field_yty         = YThm,
  field_data        = DFm (omega_in_on_thm_entry_fm),
  field_opt_comment = SOME ("Pedestal proof term (thm_3_63_omega_in_on : Thm): combines axm_omega_is_set with isOrdClass(" ^ g_greek_small_omega ^ ") (thm_3_62_omega_ordinal) via def_class_of_ordinals."),
  field_cmd         = Unit_id
};


fun isCard_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is cardinal")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (isCard_def_entry_fm),
  field_opt_comment = SOME "Conservative predicate definition (def_is_cardinal, def_is_cardinal_cert, PPedestalDef_prf): a class C is a cardinal class iff C = |K| for some class K.",
  field_cmd         = Unit_id
};


fun omega_card_thm_entry () : Entry =
{
  field_title       =  (
      ""^s_omega^" is cardinal"
    ),
  field_yty         = YThm,
  field_data        = DFm (omega_card_thm_entry_fm),
  field_opt_comment = SOME (("By def_is_cardinal with K := " ^ g_greek_small_omega ^ " it suffices that |" ^ g_greek_small_omega ^ "| = " ^ g_greek_small_omega ^ " (def_cardinality). |" ^ g_greek_small_omega ^ "| " ^ g_subset_of_or_equal_to ^ " " ^ g_greek_small_omega ^ " because the identity on " ^ g_greek_small_omega ^ " witnesses " ^ g_greek_small_omega ^ " " ^ g_precedes_or_equal_to ^ " " ^ g_greek_small_omega ^ ". " ^ g_greek_small_omega ^ " " ^ g_subset_of_or_equal_to ^ " |" ^ g_greek_small_omega ^ "| uses two inductions: every ordinal a satisfies n " ^ g_element_of ^ " a or a " ^ g_subset_of_or_equal_to ^ " n for each n " ^ g_element_of ^ " " ^ g_greek_small_omega ^ " (EpsIndAx), and the finite pigeonhole principle " ^ g_not_sign ^ "(" ^ g_greek_small_omega ^ " " ^ g_precedes_or_equal_to ^ " n) for n " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ".")),
  field_cmd         = Unit_id
};


fun on_card_thm_entry () : Entry =
{
  field_title       = (
      "ON is a cardinal class"
    ),
  field_yty         = YThm,
  field_data        = DFm (on_card_thm_entry_fm),
  field_opt_comment = SOME (("Witness K := V in def_is_cardinal. No ordinal a satisfies V " ^ g_precedes_or_equal_to ^ " a: such an a is a set, hence a " ^ g_element_of ^ " V, and thm_set_less_than_universal_class gives a " ^ g_precedes ^ " V, a contradiction. So the intersection in def_cardinality is taken over the empty class, and |V| = ON.")),
  field_cmd         = Unit_id
};


fun v_not_card_thm_entry () : Entry =
{
  field_title       = (
      "Class of all sets is not a cardinal class"
    ),
  field_yty         = YThm,
  field_data        = DFm (v_not_card_thm_entry_fm),
  field_opt_comment = SOME "Pedestal proof term (thm_universal_class_not_cardinal : Thm): proved from first principles by constructing {{emptyset}} in V, showing {{emptyset}} is not transitive and hence not in ON, whereas |K| c= ON for every class K.",
  field_cmd         = Unit_id
};


fun class_universe_def_entry () : Entry =
{
  field_title       = (
        (string_textquote NONE "Is a class-universe")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (class_universe_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun universe_def_entry () : Entry = {
  field_title = "Universe predicate",
  field_yty = YDef,
  field_data = DFm (fn () => PedestalDefinitions.def_formula def_universe_cert),
  field_opt_comment = SOME "A universe is a class-universe that is a set.",
  field_cmd = Unit_id
};

(* thm_union is proved from Tarski's axiom (mktd1/theories/union_from_tarski.mktd1); the formula is read
   off the proof. *)
fun union_thm_entry () : Entry =
{
  field_title       = "The union of a set is a set",
  field_yty         = YThm,
  field_data        = DFm (thm_to_entry_fm (Mktd1Reader.theorem "lem_union_set_from_tarski")),
  field_opt_comment = SOME "Proved from Tarski's axiom (axm_tarski_universes): a set x lies in a universe u; u is transitive, so the union of x is a subclass of u, and a subclass of a set is a set (axm_heredity). Without Tarski's axiom it follows if V is tight (thm_tightness_implies_union), but not from the other class axioms (docs/explain/papers/math/union_and_size.tex).",
  field_cmd         = Unit_id
};

fun unordered_set_pair_entry () : Entry =
{
  field_title = "Sethood and members of an unordered pair",
  field_yty = YThm,
  field_data = DFm (thm_to_entry_fm (Mktd1Reader.theorem "thm_unordered_set_pair")),
  field_opt_comment = SOME "PairSetAx gives sethood. The definition of the unordered pair gives its members.",
  field_cmd = Unit_id
};

fun checked_class_law title witness () : Entry =
{
  field_title = title,
  field_yty = YThm,
  field_data = DFm (thm_to_entry_fm witness),
  field_opt_comment = NONE,
  field_cmd = Unit_id
};
(* The same with a comment that the page shows. *)
fun commented_class_law title comment witness () : Entry =
{
  field_title = title,
  field_yty = YThm,
  field_data = DFm (thm_to_entry_fm witness),
  field_opt_comment = SOME comment,
  field_cmd = Unit_id
};
(* The same as checked_class_law for a theorem that is a component of a structure of the library, cited by its name. *)
fun named_class_law title name = checked_class_law title (ThmWithPrf.check (Prf_id (PThm_prf name)));

(* [WHY] #8219: every pedestal axiom has an index entry; the statement is read from the pedestal rule
   itself, so the entry and PairSetAx cannot disagree. *)
fun pair_set_axm_entry () : Entry =
{
  field_title       = (strquote "Pairing") ^ "(the unordered pair of two sets is a set)",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm Thm.PairSetAx_closed),
  field_opt_comment = SOME "The pedestal rule PairSetAx. The members of {A, B} are given by the definition of the unordered pair; this axiom gives its sethood.",
  field_cmd         = Unit_id
};

fun tarski_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Tarski's axiom"
      )
    ),
  field_yty         = YAxm,
  field_data        = DFm (tarski_axm_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun transitive_class_induction_thm_entry () : Entry =
{
  field_title       = (
      ("General form of the transfinite " ^ g_element_of ^ "-induction principle on a transitive class")
    ),
  field_yty         = YThm,
  field_data        = DFm (transitive_class_induction_thm_entry_fm),
  field_opt_comment = SOME (("Proved from axm_regularity applied to W = {x | (x " ^ g_element_of ^ " K) " ^ g_long_rightwards_arrow ^ " (x " ^ g_element_of ^ " A)}. This is " ^ g_element_of ^ "-induction, not the successor induction of def_inductive_class.")),
  field_cmd         = Unit_id
};


fun soundness_of_T_axm_entry () : Entry =
{
  field_title       = (
      "Soundness of the theory " ^ s_tau
    ),
  field_yty         = YAxm,
  field_data        = DFm (soundness_of_T_axm_entry_fm),
  field_opt_comment = SOME ("Local reflection / soundness schema for the recursively enumerable (r.e.) base theory of classes " ^ s_tau ^ ": if (" ^ s_tau ^ ", [] " ^ s_derives ^ (" " ^ g_greek_small_phi ^ "), then the explicit formula valuation ") ^ s_lw_square ^ g_greek_small_phi ^ s_rw_square ^ (" holds in the fixed background model. (Retained as metatheoretic reference; omitted from the active theory sequence to prevent inconsistency with Tarski undefinability and G" ^ g_latin_small_o_with_diaeresis ^ "del-L" ^ g_latin_small_o_with_diaeresis ^ "b restrictions).")),
  field_cmd         = Unit_id
};


fun soundness_of_F_axm_entry () : Entry =
{
  field_title       = (
      "Soundness of the theory " ^ s_fau
    ),
  field_yty         = YRul,
  field_data        = DRul (credo_rul),
  field_opt_comment = SOME (s_lw_square ^ g_greek_small_phi ^ s_rw_square ^ (" means that " ^ g_greek_small_phi ^ " is true in the fixed intended model M. rul_soundness_of_full_theory, stm_semantic_completeness_of_full_theory, stm_negation_completeness_of_full_theory and stm_meta_conecessitation are reflective formulas (they mention derivability), so they never occur inside a class comprehension or a definition, which take only object-level formulas (Fm" ^ g_subscript_zero ^ "). For this reason the diagonal lemma cannot produce a liar sentence or a L" ^ g_latin_small_o_with_diaeresis ^ "b fixed point " ^ g_greek_small_psi ^ " " ^ g_long_left_right_arrow ^ " ((") ^ s_fau ^ ", [] " ^ s_derives ^ (" " ^ g_greek_small_psi ^ ") " ^ g_long_rightwards_arrow ^ " " ^ g_greek_small_phi ^ ").")),
  field_cmd         = Unit_id
};


fun omnis_rul_entry () : Entry =
{
  field_title       = (
      "Omnis: " ^ s_fau ^ " records every derivation"
    ),
  field_yty         = YRul,
  field_data        = DRul (omnis_rul),
  field_opt_comment = SOME (("Pedestal rule Omnis (POmnis_prf): from a derivation of (" ^ s_wau ^ ", " ^ s_context_variable ^ " ") ^ s_derives ^ (" " ^ g_greek_small_phi ^ ") in that theory, derive (") ^ s_fau ^ ", [] " ^ s_derives ^ (" Holds(" ^ s_wau ^ ", " ^ s_context_variable ^ ", " ^ g_greek_small_phi ^ ")). Shown for " ^ s_wau ^ " = ") ^ s_fau ^ (" and " ^ s_context_variable ^ " = []. It is the converse of Credo (rul_soundness_of_full_theory); both are rules, not implications inside ") ^ s_fau ^ "."),
  field_cmd         = Unit_id
};

(* [WHY] axm_global_choice and rul_in_t (by docs/decided/decisions.txt, "global-choice" and "D7"). *)
fun global_choice_axm_entry () : Entry =
{
  field_title       = ("Global choice: " ^ s_eps_set ^ " chooses a set"),
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.EpsChoiceAx_closed GlobVar.vx)),
  field_opt_comment = SOME ("Pedestal rule EpsChoiceAx, for every object-level formula " ^ g_greek_small_phi ^ ": if some set satisfies " ^ g_greek_small_phi ^ ", then " ^ s_eps_set ^ "x." ^ g_greek_small_phi ^ " is such a set (a member of {x | " ^ g_greek_small_phi ^ "} is a set satisfying " ^ g_greek_small_phi ^ ", by thm_class_comprehension). Nothing is said when no set satisfies " ^ g_greek_small_phi ^ ". This is global choice for sets, as in Kelley's and Morse's systems; it gives a well-ordering of all sets. It is part of the core."),
  field_cmd         = Unit_id
};

(* [WHY] Choice among classes, with no sethood condition. *)
fun class_epsilon_axm_entry () : Entry =
{
  field_title       = ("Class choice: " ^ s_eps_class ^ " chooses a class"),
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.EpsClassAx_closed GlobVar.vx)),
  field_opt_comment = SOME ("Pedestal rule EpsClassAx, for every object-level formula " ^ g_greek_small_phi ^ ": if some class satisfies " ^ g_greek_small_phi ^ ", then " ^ s_eps_class ^ "x." ^ g_greek_small_phi ^ " satisfies it, written with the explicit substitution that axm_sigma unfolds. Unlike " ^ s_eps_set ^ " of axm_global_choice it asks for no set: " ^ s_eps_class ^ " is a symbol of the language whose range is the conglomerate of all classes, not an operation of class theory. In the model of mktd1_model.tex it is a choice function of the metatheory on the nonempty collections of classes. An extension, not part of the core (docs/reference/extensions.txt)."),
  field_cmd         = Unit_id
};

(* The axioms of the explicit substitution and the explicit let (LetSubst, let_subst.ML). axm_zeta is closed over the formula and the
   class. The other three are schemes whose right side the rule computes, so their entries show an instance. *)
fun let_subst_axm_entry (title : string, th : Thm, comment : string) () : Entry =
{
  field_title       = title,
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm th),
  field_opt_comment = SOME (comment ^ " Part of the core (docs/reference/extensions.txt)."),
  field_cmd         = Unit_id
};

(* [WHY] PLAN 10 step 1 (#8262): the code of each former of Fm_0 and Class_0 (axm_enc_<former>), at one
   variable x and one symbol where the rule has such an argument.
   Statements of F: Enc is reflective (06_definitions.ML, EncAx_Stmt_Expression). *)
fun enc_axm_entry (former : string, name : string, vars : Variable list, word : string) () : Entry =
{
  field_title       = ("Code of " ^ word),
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.EncAx former name vars)),
  field_opt_comment = SOME ("Pedestal rule EncAx (PEncAx_prf, former " ^ former ^ (if name = "" then "" else ", " ^ name) ^ "): Enc sends the quotation of " ^ word ^ " to an ordered pair of sets, its tag (a numeral) and the codes of its parts; a name is coded by the list of its bits, 8 for each character." ^ (if former = "and" orelse former = "or" then " There is one axiom for each number of members; the second part of the code is the code of the list without its first member." else "") ^ (if null vars then "" else " There is one axiom for each name of the variable.") ^ " A statement of F only, true in the structure of the model article, where Enc is the coding of object-level trees into V_omega. Step 1 of plan 10 (Loeb and Goedel II by arithmetisation)."),
  field_cmd         = Unit_id
};

fun description_binder_rul_entry () : Entry =
{
  field_title       = ("Definite description: " ^ g_greek_small_iota ^ "x." ^ g_greek_small_phi ^ " is the unique class satisfying " ^ g_greek_small_phi),
  field_yty         = YDef,
  field_data        = DRul (description_binder_rul),
  field_opt_comment = SOME ("The binder definition def_description_binder of the binder symbol Description, used through the pedestal rule BinderDef (PBinderDef_prf) for any object-level body " ^ g_greek_small_phi ^ " (Quine's definition). P stands for the body. If exactly one class satisfies " ^ g_greek_small_phi ^ ", then " ^ g_greek_small_iota ^ "x." ^ g_greek_small_phi ^ " is that class, also when it is a proper class; otherwise it is the empty class. It does not use choice."),
  field_cmd         = Unit_id
};

fun in_t_rul_entry () : Entry =
{
  field_title       = ("InT: transfer of a derivation from " ^ s_fau ^ " to " ^ s_tau),
  field_yty         = YRul,
  field_data        = DRul (in_t_rul),
  field_opt_comment = SOME "The pedestal checks every branch of the supplied proof, including earlier results it uses. The transfer preserves the context and conclusion.",
  field_cmd         = Unit_id
};

fun semantic_completeness_of_F_axm_entry () : Entry =
{
  field_title       = (
      "Semantic Completeness of the theory " ^ s_fau
    ),
  field_yty         = YEmp  (* metatheorem about F, not an axiom (FACTBOOK section 2) *),
  field_data        = DFm (semantic_completeness_of_F_axm_entry_fm),
  field_opt_comment = SOME ("It holds, because " ^ s_fau ^ " is defined as the theory of the intended model (FACTBOOK section 2). The condition on free variables is needed (models/mktd1_model.pdf, the paragraph on three statements about " ^ s_fau ^ "). It is a statement about " ^ s_fau ^ ", not a rule of the pedestal. Negation-completeness (stm_negation_completeness_of_full_theory) mentions only " ^ s_derives ^ (" and " ^ g_not_sign ^ "; together with soundness (rul_soundness_of_full_theory) and bivalence (") ^ s_lw_square ^ g_greek_small_phi ^ s_rw_square ^ (" " ^ g_logical_or ^ " ") ^ s_lw_square ^ (g_not_sign ^ g_greek_small_phi) ^ s_rw_square ^ ") the two are equivalent."),
  field_cmd         = Unit_id
};

val completeness_of_F_axm_entry = semantic_completeness_of_F_axm_entry;


fun negation_completeness_of_F_axm_entry () : Entry =
{
  field_title       = (
      "Negation-Completeness of the theory " ^ s_fau
    ),
  field_yty         = YEmp  (* metatheorem about F, not an axiom (FACTBOOK section 2) *),
  field_data        = DFm (negation_completeness_of_F_axm_entry_fm),
  field_opt_comment = SOME (s_fau ^ " decides every formula without free variables; the condition is needed (models/mktd1_model.pdf). Classically it is (" ^ s_fau ^ ", [] " ^ s_derives ^ (" " ^ g_greek_small_phi ^ ") " ^ g_logical_or ^ " (") ^ s_fau ^ ", [] " ^ s_derives ^ (" " ^ g_not_sign ^ g_greek_small_phi ^ "). It mentions only ") ^ s_derives ^ (" and " ^ g_not_sign ^ "; stm_semantic_completeness_of_full_theory explains how it relates to semantic completeness.")),
  field_cmd         = Unit_id
};


fun in_T_then_in_F_axm_entry () : Entry =
{
  field_title       = (
        "If a formula is derivable in "
      ^ s_tau
      ^ ", then it is derivable in "
      ^ s_fau
      ^ ""
    ),
  field_yty         = YEmp  (* metatheorem about F, not an axiom (FACTBOOK section 2) *),
  field_data        = DFm (in_T_then_in_F_axm_entry_fm),
  field_opt_comment = SOME ("Theory extension monotonicity (" ^ s_tau ^ (" " ^ g_subset_of_or_equal_to ^ " ") ^ s_fau ^ "): every theorem of the r.e. base theory " ^ s_tau ^ " is also a theorem of its non-r.e. theory of the intended model " ^ s_fau ^ "."),
  field_cmd         = Unit_id
};


fun v_universe_thm_entry () : Entry =
{
  field_title       = (
      "The class of all sets is a class-universe"
    ),
  field_yty         = YThm,
  field_data        = DFm (v_universe_thm_entry_fm),
  field_opt_comment = SOME (("The proof unfolds def_class_universe into " ^ g_greek_small_omega ^ " " ^ g_element_of ^ " V (axm_omega_is_set) and (V class-preuniverse) (def_class_preuniverse), proving each closure part: V is transitive; hereditary (axm_heredity); powerful (axm_exponent); tight (thm_universal_class_is_tight: global choice enumerates V by the ordinals, thm_universe_injects_into_ordinals); pairful (pair sets, def_unordered_pair).")),
  field_cmd         = Unit_id
};

fun trans_def_entry () : Entry =
{
  field_title       = (
        "Transitivity"
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (trans_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun ord_def_entry () : Entry =
{
  field_title       = "Ordinality predicate",
  field_yty         = YDef,
  field_data        = DFm (ord_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


(*** 4) Metalogical laws ***)

fun toend s = s;

fun uniq_def_entry () : Entry =
{
  field_title       = ("Quantifier " ^ string_textquote NONE "unique"),
  field_yty         = YDef,
  field_data        = DRul (at_most_one_binder_rul),
  field_opt_comment = SOME ("The binder definition def_at_most_one_binder of the binder symbol AtMostOne, used through the pedestal rule BinderDef (PBinderDef_prf) for any object-level body " ^ g_greek_small_phi ^ ". P stands for the body. The two bound variables may have any two different names."),
  field_cmd         = Unit_id
};


fun unary_union_def_entry () : Entry =
{
  field_title       = (
        "Union of the elements of a class"
    ),   
  field_yty         = YDef,
  field_data        = DFm (unary_union_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun unary_intersection_def_entry () : Entry =
{
  field_title       = (
        "Intersection of the elements of a class"
    ),   
  field_yty         = YDef,
  field_data        = DFm (unary_intersection_def_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun conecessitation_stm_entry () : Entry =
{
  field_title       = (
      "CoNecessitation"
    ),
  field_yty         = YEmp  (* it holds by the definition of F; no rule gives it (mktd1_model.tex, "Statements about F") *),
  field_data        = DFm (conecessitation_stm_fm),
  field_opt_comment = SOME (
      "As a rule (from " ^ s_derives ^ " Pr(" ^ s_l_angle ^ sphi ^ s_r_angle ^ ") infer " ^ s_derives ^ " " ^ sphi ^ ") it is admissible for every 1-consistent (" ^ s_sigma_1 ^ "-sound) theory " ^ s_wau ^ ". Only the internal axiom schema Pr_" ^ s_tau ^ "(" ^ s_l_angle ^ sphi ^ s_r_angle ^ ") " ^ s_impl ^ " " ^ sphi ^ " would make the r.e. base theory " ^ s_tau ^ " trivial, by L" ^ soe ^ "b's theorem (thm_loeb). For " ^ s_fau ^ " it holds in the intended model, as soundness (rul_soundness_of_full_theory) instantiated at " ^ spsi ^ " := " ^ s_l_math_angle ^ s_fau ^ ", " ^ s_context_variable ^ " " ^ s_derives ^ " " ^ sphi ^ s_r_math_angle ^ ". No rule of the pedestal gives this implication; the rule Credo gives its conclusion from a proof of its premise."
    ),
  field_cmd         = Unit_id
};


fun reduced_var_subst_def_entry () : Entry =
{
  field_title       = "Reduced variable-substitution operator on classes SubstVar(t, x, v)",
  field_yty         = YDef,
  field_data        = DFm (reduced_var_subst_def_entry_fm),
  field_opt_comment = SOME ("The class conditional CIF v = x THEN t ELSE v FI on arbitrary classes, with the arguments in the order of substitution (t for x in v). It is meant as the atomic case of substitution on codes of variables, but that link through Enc is not formalised: SubstVar is an operation on classes, not syntactic substitution (FACTBOOK section 4)."),
  field_cmd         = Unit_id
};


fun reduced_var_subst_laws_thm_entry () : Entry =
{
  field_title       = "Hit, miss, self and diagonal laws of SubstVar(t, x, v)",
  field_yty         = YThm,
  field_data        = DFm (reduced_var_subst_laws_thm_entry_fm),
  field_opt_comment = SOME "Pedestal theorem thm_reduced_var_subst_laws, for arbitrary classes: the hit law (v = x) -> (SubstVar(t, x, v) = t), the miss law (~(v = x)) -> (SubstVar(t, x, v) = v), SubstVar(x, x, v) = v and SubstVar(a, x, x) = a.",
  field_cmd         = Unit_id
};


(* [WHY] The premise is said on the page: without it a reader would take the theorem for one about every list of axioms. *)
fun loeb_comment what = "Proved in " ^ s_tau ^ " from the premise DerivesLoebSteps(l, k): the closed formulas that the derivability conditions and the diagonal lemma need are provable from the list l. " ^ what

fun exis_uniq_def_entry () : Entry =
{
  field_title       = ("Quantifier " ^ strquote "exists and unique"),
  field_yty         = YDef,
  field_data        = DRul (exists_unique_binder_rul),
  field_opt_comment = SOME ("The binder definition def_exists_unique_binder of the binder symbol ExistsUnique, used through the pedestal rule BinderDef (PBinderDef_prf) for any object-level body " ^ g_greek_small_phi ^ ". P stands for the body."),
  field_cmd         = Unit_id
};




(* The named theorems behind DunaevPair (library/ordered_pairs.ML): what proofs use of the pair instead of its construction. *)
val pairTheorems = ["thm_dunaev_first_projection", "thm_dunaev_second_projection", "thm_dunaev_opair_injective",
                    "lem_dunaev_pair_set", "lem_dunaev_pair_in_powers", "lem_dunaev_pair_not_empty", "lem_dunaev_pair_no_empty_member"];

(* The pair with its definitions unfolded, a lemma that def_generators_apply.ML makes: only the theorems to use cite it. *)
val () = DiscouragedUsage.label "lem_dunaev_ordered_pair_expanded"
  { reason = DiscouragedUsage.ModelSpecific, use = pairTheorems, allowed = [] };

val entry_registry : (string * (unit -> Entry)) list = [
  (* Section 1: Propositional Logic *)
  ("axm_prop_weakening",             A01_axm_entry),
  ("axm_prop_frege",                 A02_axm_entry),
  ("axm_prop_conj_left",              A03_axm_entry),
  ("axm_prop_conj_right",             A04_axm_entry),
  ("axm_prop_conj_intro",             A05_axm_entry),
  ("axm_prop_disj_left",              A06_axm_entry),
  ("axm_prop_disj_right",             A07_axm_entry),
  ("axm_prop_disj_elim",              A08_axm_entry),
  ("axm_prop_neg_elim",               A09_axm_entry),
  ("axm_prop_neg_intro",              A10_axm_entry),
  ("axm_prop_ex_falso",               A11_axm_entry),
  ("axm_prop_excluded_middle",        A12_axm_entry),
  ("axm_prop_verum",                 A13_axm_entry),
  ("rul_modus_ponens",               MP_rul_entry),
  ("axm_prop_iff_forward",          iff_fwd_axm_entry),
  ("axm_prop_iff_backward",         iff_bwd_axm_entry),
  ("axm_prop_iff_intro",            iff_intro_axm_entry),
  ("thm_iff_conjunction",           iff_def_entry),
  ("thm_empty_conjunction", checked_class_law "The conjunction of no formulas" (Mktd1Reader.theorem "thm_empty_conjunction")),
  ("thm_empty_disjunction", checked_class_law "The disjunction of no formulas" (Mktd1Reader.theorem "thm_empty_disjunction")),

  (* Section 2: Predicate Logic *)
  ("axm_discourse_non_empty",         D1_axm_entry),
  ("rul_forall_instantiation",       FI_rul_entry),
  ("rul_exists_instantiation",       EI_rul_entry),
  ("rul_forall_abstraction",         FA_rul_entry),
  ("rul_exists_abstraction",         EA_rul_entry),
  ("rul_generalisation",            Generalisation_rul_entry),

  (* Section 3: Set/Class-Theoretic Foundations *)
  ("axm_comprehension_elim", comprehension_elim_axm_entry),
  ("axm_comprehension_intro", comprehension_intro_axm_entry),
  ("thm_class_comprehension",        class_comprehension_thm_entry),
  ("def_is_set",                     isSet_def_entry),
  ("def_is_proper_class",             isProper_def_entry),
  ("def_empty_set",                  empty_set_def_entry),
  ("def_universal_class",            universal_class_def_entry),
  ("thm_set_in_universal_class", checked_class_law "Every set is a member of V" thm_set_in_universal_class),
  ("thm_not_in_self", checked_class_law "No class is a member of itself" (Mktd1Reader.theorem "thm_not_in_self")),
  ("thm_v_is_proper_class", checked_class_law "V is a proper class" (Mktd1Reader.theorem "thm_v_is_proper_class")),
  ("def_subclass",                  subclass_def_entry),
  ("thm_empty_set_is_subclass",        emptyset_is_subclass_thm_entry),
  ("thm_left_in_sound",               left_in_sound_thm_entry),
  ("axm_equal_elements", equal_elements_axm_entry),
  ("thm_right_in_sound",              right_in_sound_thm_entry),
  ("thm_extensionality",            extensionality_axm_entry),
  ("thm_intensionality",            intensionality_axm_entry),
  ("axm_heredity",                  heredity_axm_entry),
  ("axm_exponent",                  exponent_axm_entry),
  ("axm_regularity",                regularity_axm_entry),
  ("def_transitive_class",           trans_def_entry),
  ("def_ordinal_class",              ord_def_entry),
  ("def_class_of_ordinals",           on_def_entry),
  ("thm_ordinals_is_ordinal",         on_ord_thm_entry),
  ("thm_on_member_subclass", checked_class_law "A member of ON is a subclass of ON" (Mktd1Reader.theorem "thm_on_member_subclass")),
  ("thm_burali_forti_on_proper", checked_class_law "ON is a proper class (Burali-Forti)" (Mktd1Reader.theorem "thm_burali_forti_on_proper")),
  ("def_unary_union",                unary_union_def_entry),
  ("def_unary_intersection",         unary_intersection_def_entry),
  ("def_big_domain",                 big_domain_def_entry),
  ("def_class_conditional",          class_if_then_else_def_entry),
  ("thm_simple_conditional_true",    simple_if_then_else_def_entry),
  ("thm_dependent_conditional_true", dependent_if_then_else_def_entry),
  ("def_value_at_arg",                value_def_entry),
  ("def_relational_image",           image_def_entry),
  ("def_is_singleton",               is_singleton_def_entry),
  ("def_is_set_valued",               is_set_valued_def_entry),
  ("def_has_concentrated_values",     has_concentrated_def_entry),
  ("def_flat_values",                flat_def_entry),
  ("def_family",                    family_def_entry),
  ("def_class_function",             class_function_def_entry),
  ("def_injective",    injective_def_entry),
  ("def_set_function",               function_def_entry),
  ("def_semi_singleton",             semi_singleton_def_entry),
  ("def_semi_singleton_subclass",     sss_def_entry),
  ("thm_family_evaluation",          family_eval_thm_entry),
  ("thm_sigma_model",                sigma_model_def_entry),
  ("def_tagged_projection",            tagged_projection_def_entry),
  ("def_first_projection",             first_projection_def_entry),
  ("def_second_projection",            second_projection_def_entry),
  ("thm_projections_of_pair",           projections_of_pair_thm_entry),
  ("def_dependent_sum",                dependent_sum_def_entry),
  ("thm_dependent_sum_pairs",           dependent_sum_pairs_thm_entry),
  ("thm_dependent_sum_projections",     dependent_sum_projections_thm_entry),
  ("thm_evaluation_at_unique_pair",      evaluation_at_unique_pair_thm_entry),
  ("def_dependent_product",            dependent_product_def_entry),
  ("thm_dependent_product_application", dependent_product_application_thm_entry),
  ("thm_dependent_product_lambda",      dependent_product_lambda_thm_entry),
  ("thm_dependent_product_extensionality", checked_class_law "Extensionality of Pi(B): eta of the Pi-type" (Mktd1Reader.theorem "thm_dependent_product_extensionality")),
  ("def_function_space",               function_space_def_entry),
  ("def_w_closed",                     w_closed_def_entry),
  ("def_m_paths", def_m_paths_entry),
  ("def_m_tail", def_m_tail_entry),
  ("def_m_keys_enabled", def_m_keys_enabled_entry),
  ("def_m_invariant", def_m_invariant_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_m_root", "thm_m_branch"],
    allowed = ["lem_m_root", "lem_m_branch", "lem_m_type_tree", "thm_m_corecursion", "lem_m_type_membership", "lem_m_type_congruence"] }
  ("def_m_type", def_m_type_entry),
  ("thm_m_root", thm_m_root_entry),
  ("thm_m_branch", thm_m_branch_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_w_type_introduction", "thm_w_type_induction", "thm_w_type_inversion"],
    allowed = ["lem_w_intro", "lem_w_induction", "lem_w_type_congruence", "lem_w_type_membership"] }
  ("def_w_type",                       w_type_def_entry),
  ("thm_w_type_introduction",           w_type_introduction_thm_entry),
  ("thm_w_type_induction",              w_type_induction_thm_entry),
  ("thm_w_type_inversion",              w_type_inversion_thm_entry),
  ("def_card_less_eq",                lesseq_def_entry),
  ("def_cardinality",               card_def_entry),
  ("def_card_less",                  less_def_entry),
  ("axm_size_limitation_elim", size_limitation_elim_axm_entry),
  ("axm_size_limitation_intro", size_limitation_intro_axm_entry),
  ("thm_size_limitation",            size_limitation_thm_entry),
  ("def_hereditary_class",           hereditary_def_entry),
  ("def_powerful_class",             powerful_def_entry),
  ("def_pairful_class",              pairful_def_entry),
  ("def_tight_class",                tight_def_entry),
  ("def_singleton_set",              singleton_def_entry),
  ("def_unordered_pair",             upair_def_entry),
  ("def_natural_number_models",       nat_num_models_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = pairTheorems,
    allowed = ["lem_dunaev_ordered_pair_expanded", "lem_tagged_element_congruence", "lem_tagged_projection_set", "lem_tagged_projection_set_from_union",
               "lem_tagged_projection_of_mark", "lem_tagged_element_outside_mark"] }
  ("def_tagged_element", named_definition "Tagged element at a coordinate" def_tagged_element_cert),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = pairTheorems,
    allowed = ["lem_dunaev_ordered_pair_expanded", "lem_mark_congruence", "lem_tagged_projection_of_mark", "lem_tagged_element_outside_mark"] }
  ("def_mark", mark_entry),
  ("def_class_lists", named_definition "Finite lists of classes encoded by coordinate markers" def_class_lists_cert),
  ("def_class_injection", named_definition "Class injection: an injective class-function" def_class_injection_cert),
  ("def_set_valued_domain", named_definition "Set-valued domain" def_set_valued_domain_cert),
  ("def_set_valued_range", named_definition "Set-valued range" def_set_valued_range_cert),
  ("thm_set_valued_domain", checked_class_law "The domain and the set-valued domain of a set-valued class are equal" (Mktd1Reader.theorem "thm_set_valued_domain")),
  ("thm_class_map_by_image", checked_class_law "Class maps in terms of the domain and the image" (Mktd1Reader.theorem "thm_class_map_by_image")),
  ("def_class_map", named_definition "Class function from A to B" def_class_map_cert),
  ("thm_card_less_eq_iff_injection_on_superdomain", checked_class_law "Equivalence of exact-domain and extended injection witnesses" (Mktd1Reader.theorem "thm_card_less_eq_iff_injection_on_superdomain")),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_dunaev_opair_injective"],
    allowed = ["lem_kuratowski_pair_injective", "lem_kuratowski_pair_set", "lem_code_of_function", "lem_kuratowski_pair_congruence", "thm_class_product_set"] }
  ("def_kuratowski_pair",            kuratowski_pair_def_entry),
  ("def_binary_union",               binary_union_def_entry),
  ("def_binary_intersection",        binary_inter_def_entry),
  ("def_inductive_class",            ind_def_entry),
  ("def_omega",                     omega_def_entry),
  ("axm_omega_is_set",                omega_set_axm_entry),
  ("axm_pair_set",                    pair_set_axm_entry),
  ("thm_universal_class_inductive",   v_ind_thm_entry),
  ("thm_omega_inductive",            omega_ind_thm_entry),
  ("thm_ordinals_inductive",         on_ind_thm_entry),
  ("thm_omega_transitive",           tr_omega_thm_entry),
  ("thm_omega_ordinal",              ord_omega_thm_entry),
  ("thm_omega_in_ordinals",           omega_in_on_thm_entry),
  ("def_is_cardinal",                isCard_def_entry),
  ("thm_omega_cardinal",             omega_card_thm_entry),
  ("thm_subclass_implies_card_less_eq", checked_class_law "Class inclusion gives a cardinal comparison" (Mktd1Reader.theorem "thm_subclass_implies_card_less_eq")),
  ("thm_card_less_eq_transitive", checked_class_law "Transitivity of cardinal comparison" (Mktd1Reader.theorem "thm_card_less_eq_transitive")),
  ("thm_card_le_implies_cardinal_le", checked_class_law "Non-strict cardinal order: A <~ B implies |A| <~ |B|" (Mktd1Reader.theorem "lem_card_le_implies_cardinal_le")),
  ("thm_set_from_injection_into_set", checked_class_law "Sethood from an injection into a set" (Mktd1Reader.theorem "thm_set_from_injection_into_set")),
  ("thm_proper_class_iff_cardinality_ordinals", checked_class_law "Proper classes have exactly the default ordinal cardinal" (Mktd1Reader.theorem "thm_proper_class_iff_cardinality_ordinals")),
  ("thm_cardinality_of_universal_class", checked_class_law "The cardinality of the universal class" (Mktd1Reader.theorem "thm_cardinality_of_universal_class")),
  ("thm_set_less_than_universal_class", checked_class_law "Every set is strictly smaller than the universal class" (Mktd1Reader.theorem "thm_set_less_than_universal_class")),
  ("thm_universal_tightness_iff_proper_class_injections", checked_class_law "Tightness of V in terms of injections into proper classes" (Mktd1Reader.theorem "thm_universal_tightness_iff_proper_class_injections")),
  ("thm_universal_tightness_implies_ordinal_injection", checked_class_law "Tightness of V gives an injection of all sets into the ordinals" (Mktd1Reader.theorem "thm_universal_tightness_implies_ordinal_injection")),
  ("thm_tightness_implies_union", checked_class_law "Tightness of V gives the union axiom, without Tarski's axiom" (Mktd1Reader.theorem "thm_tightness_implies_union")),
  ("thm_union_iff_tightness", checked_class_law "The union axiom and the tightness of V are equivalent, without Tarski's axiom" thm_union_iff_tightness),
  ("thm_epsilon_induction_iff_regularity", checked_class_law ("Regularity is equivalent to " ^ g_element_of ^ "-induction") (Mktd1Reader.theorem "thm_epsilon_induction_iff_regularity")),
  ("thm_regularity", checked_class_law "Regularity: every nonempty class has a member disjoint from it" (Mktd1Reader.theorem "thm_regularity")),
  ("thm_ordinals_cardinal",          on_card_thm_entry),
  ("thm_universal_class_not_cardinal", v_not_card_thm_entry),
  ("def_class_preuniverse", named_definition "Class-preuniverse closure conditions" def_class_preuniverse_cert),
  ("thm_omega_not_class_preuniverse", checked_class_law "Omega fails pair closure" (Mktd1Reader.theorem "thm_omega_not_class_preuniverse")),
  ("def_identity_class_function", named_definition "The identity graph on all sets" (PedestalDefinitions.lookup_cert "def_identity_class_function")),
  ("thm_identity_class_function", checked_class_law "The identity is a class function with domain V fixing every set" (Mktd1Reader.theorem "thm_identity_class_function")),
  ("def_class_universe",             class_universe_def_entry),
  ("def_universe",                   universe_def_entry),
  ("thm_universal_class_is_class_universe",  v_universe_thm_entry),
  ("axm_tarski_universes",           tarski_axm_entry),
  ("thm_transitive_class_induction",  transitive_class_induction_thm_entry),
  ("rul_soundness_of_full_theory",     soundness_of_F_axm_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.Unchecked, use = [], allowed = [] }
  ("stm_semantic_completeness_of_full_theory", semantic_completeness_of_F_axm_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.Unchecked, use = [], allowed = [] }
  ("stm_negation_completeness_of_full_theory", negation_completeness_of_F_axm_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.Unchecked, use = [], allowed = [] }
  ("stm_base_subtheory_of_full",       in_T_then_in_F_axm_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = pairTheorems,
    allowed = ["lem_dunaev_ordered_pair_expanded", "lem_dunaev_ordered_pair_congruence", "lem_dunaev_pair_marks"] }
  ("def_dunaev_ordered_pair",         dunaev_opair_def_entry),
  ("thm_dunaev_first_projection",     dunaev_pr1_thm_entry),
  ("thm_dunaev_second_projection",    dunaev_pr2_thm_entry),
  ("thm_dunaev_opair_injective", checked_class_law "Dunaev pairs are injective" DunaevPair.injective),
  ("def_limit_ordinal", named_definition "Successor-closed ordinal class" def_limit_ord_cert),
  ("def_nonempty_limit_ordinal_class", named_definition "Nonempty successor-closed ordinal class" def_nonempty_limit_ord_cert),
  ("thm_empty_limit_ordinal", checked_class_law "The empty ordinal is a limit ordinal" (Mktd1Reader.theorem "thm_empty_limit_ordinal")),
  ("thm_ordinal_member_or_includes", named_class_law "One of two ordinals is a member of the other or includes it"
     "thm_ordinal_member_or_includes"),
  ("thm_ordinal_subclass_of_member", named_class_law "An ordinal included in a member of c is a member of c"
     "thm_ordinal_subclass_of_member"),
  ("thm_ordinal_subclass_cases", named_class_law "An ordinal included in b is a member of b or is b"
     "thm_ordinal_subclass_cases"),
  ("thm_ordinal_successor_subclass", named_class_law "The successor of a member of an ordinal is a subclass of it"
     "thm_ordinal_successor_subclass"),
  ("thm_ordinal_successor_injective", named_class_law "Ordinals with equal successors are equal"
     "thm_ordinal_successor_injective"),
  ("thm_limit_ordinal_successor", named_class_law "A limit ordinal contains the successor of each member"
     "thm_limit_ordinal_successor"),
  ("def_indexed_union_closed",        indexed_union_closed_def_entry),
  ("def_von_neumann_stage_laws",       v_stage_laws_def_entry),
  ("def_von_neumann_stage_graph",      v_stage_graph_def_entry),
  ("def_set_rank_laws",               set_rank_laws_def_entry),
  ("def_set_rank_graph",              set_rank_graph_def_entry),
  ("thm_universe_inter_on_is_ordinal",  universe_inter_on_ord_thm_entry),
  ("thm_universe_union_closed_from_indexed_union", universe_union_closed_from_indexed_union_thm_entry),
  ("thm_transitive_successor_sub_power", checked_class_law "The successor of a transitive class is contained in its power class" (Mktd1Reader.theorem "thm_transitive_successor_sub_power")),
  ("thm_von_neumann_stage_zero", checked_class_law "The von Neumann stage at zero is empty" (Mktd1Reader.theorem "thm_von_neumann_stage_zero")),
  ("thm_von_neumann_stage_successor", checked_class_law "The von Neumann stage at a successor is the power class of the previous stage" (Mktd1Reader.theorem "thm_von_neumann_stage_successor")),
  ("thm_von_neumann_stage_limit", checked_class_law "The von Neumann stage at a limit is the union of the earlier stages" (Mktd1Reader.theorem "thm_von_neumann_stage_limit")),
  ("thm_universe_inter_on_is_limit_ordinal", universe_inter_on_is_limit_ord_thm_entry),
  ("thm_von_neumann_stage_sub_universe", v_stage_sub_universe_thm_entry),
  ("thm_universe_sub_von_neumann_stage", universe_sub_v_stage_thm_entry),
  ("thm_universe_eq_von_neumann_stage_inter_on", universe_eq_v_stage_inter_on_thm_entry),
  ("def_domain_restriction",         domain_restriction_def_entry),
  ("def_transfinite_approximation",  transfinite_approx_def_entry),
  ("def_transfinite_recursion_graph", transfinite_rec_graph_def_entry),
  ("def_von_neumann_step_generator",   von_neumann_step_g_def_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.ProofStep, use = ["thm_transfinite_recursion"],
    allowed = ["lem_approx_coherence_on_overlap", "lem_approx_coherence_on_overlap_from_union"] }
  ("thm_transfinite_approx_coherence", transfinite_approx_coherence_thm_entry),
  ("thm_transfinite_recursion_equation", transfinite_recursion_equation_thm_entry),
  DiscouragedUsage.row { reason = DiscouragedUsage.ProofStep, use = ["thm_transfinite_recursion"],
    allowed = ["lem_recursion_values_unique", "lem_recursion_values_unique_from_union"] }
  ("thm_transfinite_recursion_uniqueness", transfinite_recursion_uniqueness_thm_entry),
  ("thm_von_neumann_hierarchy_by_transfinite_recursion", von_neumann_hierarchy_by_recursion_thm_entry),
  ("def_power_class",                power_class_def_entry),
  ("thm_power_member_subclass", checked_class_law "A member of the power class of a is a subclass of a" (Mktd1Reader.theorem "thm_power_member_subclass")),
  ("thm_unordered_set_pair", unordered_set_pair_entry),
  ("thm_singleton_is_set", checked_class_law "The singleton of a set is a set" (Mktd1Reader.theorem "thm_singleton_is_set")),
  ("thm_member_subclass_of_union", named_class_law "A member of a class is a subclass of its union"
     "thm_member_subclass_of_union"),
  ("thm_left_subclass_of_binary_union", named_class_law "A class is a subclass of its union with a second class"
     "thm_left_subclass_of_binary_union"),
  ("thm_right_subclass_of_binary_union", named_class_law "A class is a subclass of the union of a first class with it"
     "thm_right_subclass_of_binary_union"),
  ("thm_binary_union_member_cases", named_class_law "An element of a union is in one of the two classes"
     "thm_binary_union_member_cases"),
  ("thm_in_own_successor", named_class_law "A set is a member of its successor"
     "thm_in_own_successor"),
  ("thm_subclass_of_successor", named_class_law "A class is a subclass of its successor"
     "thm_subclass_of_successor"),
  ("thm_successor_member_cases", named_class_law "A member of the successor of a is a member of a or is a"
     "thm_successor_member_cases"),
  ("thm_inter_of_equals_left", checked_class_law "The intersection of two equal classes is the first" (Mktd1Reader.theorem "thm_inter_of_equals_left")),
  ("thm_inter_of_equals_right", checked_class_law "The intersection of two equal classes is the second" (Mktd1Reader.theorem "thm_inter_of_equals_right")),
  ("thm_class_function_agreement", checked_class_law "Membership agreement of class functions" (Mktd1Reader.theorem "thm_class_function_agreement")),
  ("thm_pure_graph_components", named_class_law "The components of a pair in a class of pairs are sets"
     "thm_pure_graph_components"),
  ("thm_class_function_value_is_set", named_class_law "The values of a class function are sets"
     "thm_class_function_value_is_set"),
  ("thm_class_function_pair_value", named_class_law "The second component of a pair in a class function is the value"
     "thm_class_function_pair_value"),
  ("thm_class_function_graph_pair", named_class_law "A class function contains the pair of an argument and its value"
     "thm_class_function_graph_pair"),
  ("thm_function_space_monotone", named_class_law "The function space is monotone in the codomain"
     "thm_function_space_monotone"),
  ("thm_function_space_value", named_class_law "The value of a function at an element of its domain"
     "thm_function_space_value"),
  ("thm_function_space_domain_is_set", named_class_law "The domain of a set function is a set"
     "thm_function_space_domain_is_set"),
  ("thm_approx_coherence_on_overlap", checked_class_law "Coherence of ordinal approximations on their common domain" (Mktd1Reader.theorem "thm_approx_coherence_on_overlap")),
  ("thm_approximation_unique", checked_class_law "At most one recursion approximation on a given domain" (Mktd1Reader.theorem "thm_approximation_unique")),
  ("thm_recursion_graph_unique", checked_class_law "At most one global recursion solution on the ordinals" (Mktd1Reader.theorem "thm_recursion_graph_unique")),
  ("thm_set_by_ordinal_injection_bounds", checked_class_law "Sethood from ordinal injection bounds" (Mktd1Reader.theorem "thm_set_by_ordinal_injection_bounds")),
  ("thm_set_image", checked_class_law "Set images under class evaluation" (Mktd1Reader.theorem "thm_set_image")),
  ("thm_set_restriction", checked_class_law "Restricting a class function to a set" (Mktd1Reader.theorem "thm_set_restriction")),
  ("thm_set_domain", checked_class_law "Domain of a set of graph entries" (Mktd1Reader.theorem "thm_set_domain")),
  ("thm_dependent_type_sizes", checked_class_law "Sethood of dependent sums and products" (Mktd1Reader.theorem "thm_dependent_type_sizes")),
  ("thm_dependent_product_characterization", checked_class_law "Characterization of dependent product members as fibrewise typed set functions" (Mktd1Reader.theorem "thm_dependent_product_characterization")),
  ("thm_dependent_product_abstraction", checked_class_law "Unique dependent product abstraction of a typed class function on a set domain" (Mktd1Reader.theorem "thm_dependent_product_abstraction")),
  ("thm_empty_recursion_approximation", checked_class_law "The empty recursion approximation" (Mktd1Reader.theorem "thm_empty_recursion_approximation")),
  ("thm_successor_recursion_approximation", checked_class_law "Unique successor extension of a recursion approximation" (Mktd1Reader.theorem "thm_successor_recursion_approximation")),
  ("thm_limit_recursion_approximation", checked_class_law "Unique recursion approximation on a set limit ordinal" (Mktd1Reader.theorem "thm_limit_recursion_approximation")),
  ("thm_ordinal_recursion_approximation", checked_class_law "Unique recursion approximation on every set ordinal" (Mktd1Reader.theorem "thm_ordinal_recursion_approximation")),
  ("thm_transfinite_recursion", checked_class_law "Existence and uniqueness of transfinite recursion on the ordinals" (Mktd1Reader.theorem "thm_transfinite_recursion")),
  ("thm_von_neumann_stage_graph_is_class_function", checked_class_law "The canonical stage graph is a class function on the ordinals" (Mktd1Reader.theorem "thm_von_neumann_stage_graph_is_class_function")),
  ("thm_von_neumann_stage_graph_laws", checked_class_law "The canonical stage graph satisfies the stage laws" (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws")),
  ("thm_every_set_in_von_neumann_stage", checked_class_law "Every set is included in a stage of the cumulative hierarchy" (Mktd1Reader.theorem "thm_every_set_in_von_neumann_stage")),
  ("thm_subclass_of_earlier_stage", named_class_law "A set included in an earlier stage is a member of the stage"
     "thm_subclass_of_earlier_stage"),
  ("thm_von_neumann_stage_monotone", named_class_law "The von Neumann stages are monotone"
     "thm_von_neumann_stage_monotone"),
  ("thm_set_rank_graph_is_class_function", checked_class_law "The canonical rank graph is a class function on all sets" (Mktd1Reader.theorem "thm_set_rank_graph_is_class_function")),
  ("thm_set_rank_is_least_stage", checked_class_law "The rank of a set is the least ordinal whose stage includes the set" (Mktd1Reader.theorem "thm_set_rank_is_least_stage")),
  ("thm_set_rank_graph_laws", checked_class_law "The canonical rank graph satisfies the rank laws" (Mktd1Reader.theorem "thm_set_rank_graph_laws")),
  ("thm_set_rank_emptyset", checked_class_law "The rank of the empty set is 0" (Mktd1Reader.theorem "thm_set_rank_emptyset")),
  ("thm_set_rank_singleton", checked_class_law "The rank of a singleton is the successor of the rank of its element" (Mktd1Reader.theorem "thm_set_rank_singleton")),
  DiscouragedUsage.row { reason = DiscouragedUsage.SpecialCase, use = ["thm_set_rank_singleton"],
    allowed = ["thm_set_rank_two"] }
  ("thm_set_rank_one", checked_class_law "The rank of the singleton of the empty set is 1" (Mktd1Reader.theorem "thm_set_rank_one")),
  DiscouragedUsage.row { reason = DiscouragedUsage.SpecialCase, use = ["thm_set_rank_singleton"],
    allowed = [] }
  ("thm_set_rank_two", checked_class_law "The rank of the singleton of the singleton of the empty set is 2" (Mktd1Reader.theorem "thm_set_rank_two")),
  ("thm_class_universe_indexed_union_closed", checked_class_law "Every class-universe is closed under indexed unions" (Mktd1Reader.theorem "thm_class_universe_indexed_union_closed")),
  ("thm_class_universe_eq_von_neumann_stage", checked_class_law "Every class-universe is the stage at its class of ordinals" (Mktd1Reader.theorem "thm_class_universe_eq_von_neumann_stage")),
  ("thm_hf_not_class_universe", checked_class_law "The stage at omega is not a class-universe" (Mktd1Reader.theorem "thm_hf_not_class_universe")),
  ("thm_cardinality_injects", checked_class_law "Every cardinality injects into its class (global choice)" (Mktd1Reader.theorem "thm_cardinality_injects")),
  ("thm_universe_injects_into_ordinals", checked_class_law "The universal class injects into the ordinals (global choice)" (Mktd1Reader.theorem "thm_universe_injects_into_ordinals")),
  ("thm_card_less_order", checked_class_law "Cardinal order: |A| < |B| exactly when A < B" (Mktd1Reader.theorem "thm_card_less_order")),
  ("thm_cardinality_sub_ordinals", checked_class_law "Every cardinality is a class of ordinals" (Mktd1Reader.theorem "thm_cardinality_sub_ordinals")),
  ("thm_class_le_iff_cardinality_sub", checked_class_law "X injects into Y exactly when |X| is a subclass of |Y|" (Mktd1Reader.theorem "thm_class_le_iff_cardinality_sub")),
  ("thm_cantor_bernstein", checked_class_law "Cantor-Bernstein for classes: mutual injections give equal cardinalities" (Mktd1Reader.theorem "thm_cantor_bernstein")),
  ("thm_cardinality_eq_iff", checked_class_law "|X| = |Y| exactly when X and Y inject into each other" (Mktd1Reader.theorem "thm_cardinality_eq_iff")),
  ("thm_cardinality_idempotent", checked_class_law "The cardinality of |X| is |X|" (Mktd1Reader.theorem "thm_cardinality_idempotent")),
  ("thm_cardinal_iff_own_cardinality", checked_class_law "C is a cardinal exactly when |C| = C" (Mktd1Reader.theorem "thm_cardinal_iff_own_cardinality")),
  ("thm_cardinality_is_cardinal", checked_class_law "Every cardinality is a cardinal" (Mktd1Reader.theorem "thm_cardinality_is_cardinal")),
  ("thm_set_cardinality_in_on", checked_class_law "The cardinality of a set is an ordinal in ON" (Mktd1Reader.theorem "thm_set_cardinality_in_on")),
  ("thm_class_size_comparable", checked_class_law "Any two classes are comparable in size (global choice)" (Mktd1Reader.theorem "thm_class_size_comparable")),
  ("thm_class_less_iff_cardinality_member", checked_class_law "X < Y exactly when |X| is a member of |Y|" (Mktd1Reader.theorem "thm_class_less_iff_cardinality_member")),
  ("thm_smaller_class_is_set", checked_class_law "A class smaller than some class is a set" (Mktd1Reader.theorem "thm_smaller_class_is_set")),
  ("thm_less_or_equal_then_less", named_class_law "A class that injects into a smaller class is smaller"
     "thm_less_or_equal_then_less"),
  ("thm_member_of_cardinal_is_smaller", named_class_law "A member of a cardinal has smaller cardinality than the cardinal"
     "thm_member_of_cardinal_is_smaller"),
  ("thm_cardinal_induction", checked_class_law "Induction on cardinals" (Mktd1Reader.theorem "thm_cardinal_induction")),
  ("thm_induction_on_set_size", checked_class_law "Induction on the size of sets" (Mktd1Reader.theorem "thm_induction_on_set_size")),
  ("thm_least_size_member", checked_class_law "Every nonempty class has a member of least size" (Mktd1Reader.theorem "thm_least_size_member")),
  ("thm_cantor_no_injection", checked_class_law "Cantor: the power class of a set X does not inject into X" (Mktd1Reader.theorem "thm_cantor_no_injection")),
  ("thm_cantor", checked_class_law "Cantor for classes: X < P(X) exactly when X is a set" (Mktd1Reader.theorem "thm_cantor")),
  ("thm_class_injects_into_power_class", checked_class_law "Every class injects into its power class" (Mktd1Reader.theorem "thm_class_injects_into_power_class")),
  ("thm_proper_classes_same_cardinality", checked_class_law "All proper classes have the same cardinality" (Mktd1Reader.theorem "thm_proper_classes_same_cardinality")),
  ("thm_proper_power_class_same_cardinality", checked_class_law "A proper class has the cardinality of its power class" (Mktd1Reader.theorem "thm_proper_power_class_same_cardinality")),
  ("thm_no_largest_set_size", checked_class_law "For every set there is a strictly larger set" (Mktd1Reader.theorem "thm_no_largest_set_size")),
  ("thm_set_cardinals_proper", checked_class_law "The class of the cardinals that are sets is proper" (Mktd1Reader.theorem "thm_set_cardinals_proper")),
  ("thm_power_class_monotone", checked_class_law "Power classes preserve the order of sizes" (Mktd1Reader.theorem "thm_power_class_monotone")),
  ("thm_power_class_cardinality_cong", checked_class_law "Power classes preserve equality of cardinalities" (Mktd1Reader.theorem "thm_power_class_cardinality_cong")),
  ("def_successor_cardinal", named_definition "The successor cardinal of a class: the ordinals that inject into it" (PedestalDefinitions.lookup_cert "def_successor_cardinal")),
  ("def_limit_cardinal", named_definition "A limit cardinal: a nonempty cardinal that is not a successor cardinal" (PedestalDefinitions.lookup_cert "def_limit_cardinal")),
  ("def_functions_class", named_definition "The class of functions from a class X to a class A" (PedestalDefinitions.lookup_cert "def_functions_class")),
  ("def_cofinality", named_definition "The cofinality of an ordinal: the least ordinal that maps cofinally into it" (PedestalDefinitions.lookup_cert "def_cofinality")),
  ("thm_successor_cardinal_ordinal", checked_class_law "The successor cardinal is an ordinal class" (Mktd1Reader.theorem "thm_successor_cardinal_ordinal")),
  ("thm_successor_cardinal_set", checked_class_law "Hartogs: the ordinals that inject into a set form a set" (Mktd1Reader.theorem "thm_successor_cardinal_set")),
  ("thm_successor_cardinal_in_on", checked_class_law "The successor cardinal of a set is an ordinal in ON" (Mktd1Reader.theorem "thm_successor_cardinal_in_on")),
  ("thm_successor_cardinal_is_cardinal", checked_class_law "The successor cardinal is a cardinal" (Mktd1Reader.theorem "thm_successor_cardinal_is_cardinal")),
  ("thm_successor_cardinal_of_proper_class", checked_class_law "The successor cardinal of a proper class is ON" (Mktd1Reader.theorem "thm_successor_cardinal_of_proper_class")),
  ("thm_set_less_than_successor_cardinal", checked_class_law "Every set is smaller than its successor cardinal" (Mktd1Reader.theorem "thm_set_less_than_successor_cardinal")),
  ("thm_successor_cardinal_least", checked_class_law "The successor cardinal of X injects into every class larger than X" (Mktd1Reader.theorem "thm_successor_cardinal_least")),
  ("thm_less_iff_successor_cardinal_le", checked_class_law "For a set X: X < Y exactly when SuccCard(X) injects into Y" (Mktd1Reader.theorem "thm_less_iff_successor_cardinal_le")),
  ("thm_less_successor_cardinal_iff", checked_class_law "For a set X: Y < SuccCard(X) exactly when Y injects into X" (Mktd1Reader.theorem "thm_less_successor_cardinal_iff")),
  ("def_one_branch", named_definition "The branches of a tree with one branch" (PedestalDefinitions.lookup_cert "def_one_branch")),
  ("def_two_branches", named_definition "The branches of a tree with two branches" (PedestalDefinitions.lookup_cert "def_two_branches")),
  ("def_state_relations", named_definition "Relations on states" (PedestalDefinitions.lookup_cert "def_state_relations")),
  ("def_program_labels", named_definition "Labels of programs" (PedestalDefinitions.lookup_cert "def_program_labels")),
  ("def_label_branches", named_definition "Branches of a label" (PedestalDefinitions.lookup_cert "def_label_branches")),
  ("def_program_signature", named_definition "Signature of programs" (PedestalDefinitions.lookup_cert "def_program_signature")),
  ("def_programs", named_definition "Programs" (PedestalDefinitions.lookup_cert "def_programs")),
  ("def_step_program", named_definition "Atomic step" (PedestalDefinitions.lookup_cert "def_step_program")),
  ("def_sequence_program", named_definition "Sequence of two programs" (PedestalDefinitions.lookup_cert "def_sequence_program")),
  ("def_if_program", named_definition "The program \"if\"" (PedestalDefinitions.lookup_cert "def_if_program")),
  ("def_while_program", named_definition "The program \"while\"" (PedestalDefinitions.lookup_cert "def_while_program")),
  ("def_relation_composition", named_definition "Composition of relations" (PedestalDefinitions.lookup_cert "def_relation_composition")),
  ("def_relation_choice", named_definition "Choice between two relations by a condition" (PedestalDefinitions.lookup_cert "def_relation_choice")),
  ("def_loop_closed", named_definition "Closure under the steps of a loop" (PedestalDefinitions.lookup_cert "def_loop_closed")),
  ("def_loop_relation", named_definition "The relation of a loop" (PedestalDefinitions.lookup_cert "def_loop_relation")),
  ("def_identity_relation", named_definition "The identity relation" (PedestalDefinitions.lookup_cert "def_identity_relation")),
  ("def_outcomes", named_definition "Outcomes from a state" (PedestalDefinitions.lookup_cert "def_outcomes")),
  ("def_program_step", named_definition "Meaning of a node from the meanings below it" (PedestalDefinitions.lookup_cert "def_program_step")),
  ("def_program_algebra", named_definition "The algebra of meanings" (PedestalDefinitions.lookup_cert "def_program_algebra")),
  ("def_program_semantics", named_definition "The meaning of programs" (PedestalDefinitions.lookup_cert "def_program_semantics")),
  ("def_skip_program", named_definition "The program that does nothing" (PedestalDefinitions.lookup_cert "def_skip_program")),
  ("thm_w_recursion_no_branches", checked_class_law "Recursion at a tree without branches" (Mktd1Reader.theorem "thm_w_recursion_no_branches")),
  ("thm_w_recursion_one_branch", checked_class_law "Recursion at a tree with one branch" (Mktd1Reader.theorem "thm_w_recursion_one_branch")),
  ("thm_w_recursion_two_branches", checked_class_law "Recursion at a tree with two branches" (Mktd1Reader.theorem "thm_w_recursion_two_branches")),
  ("thm_step_program", checked_class_law "An atomic step is a program" (Mktd1Reader.theorem "thm_step_program")),
  ("thm_sequence_program", checked_class_law "A sequence of programs is a program" (Mktd1Reader.theorem "thm_sequence_program")),
  ("thm_if_program", checked_class_law "An if of programs is a program" (Mktd1Reader.theorem "thm_if_program")),
  ("thm_while_program", checked_class_law "A while of a program is a program" (Mktd1Reader.theorem "thm_while_program")),
  ("thm_if_program_injective", checked_class_law "The parts of an if can be read off the program" (Mktd1Reader.theorem "thm_if_program_injective")),
  ("thm_if_program_distinct", checked_class_law "An if is no atomic step, no sequence and no while" (Mktd1Reader.theorem "thm_if_program_distinct")),
  ("thm_meaning_is_relation", checked_class_law "The meaning of a program is a relation on states" (Mktd1Reader.theorem "thm_meaning_is_relation")),
  ("thm_meaning_of_step", checked_class_law "Meaning of an atomic step" (Mktd1Reader.theorem "thm_meaning_of_step")),
  ("thm_meaning_of_sequence", checked_class_law "Meaning of a sequence" (Mktd1Reader.theorem "thm_meaning_of_sequence")),
  ("thm_meaning_of_if", checked_class_law "Meaning of an if" (Mktd1Reader.theorem "thm_meaning_of_if")),
  ("thm_meaning_of_while", checked_class_law "Meaning of a while" (Mktd1Reader.theorem "thm_meaning_of_while")),
  ("thm_outcomes_of_if", checked_class_law "The program if and the class conditional" (Mktd1Reader.theorem "thm_outcomes_of_if")),
  ("thm_while_unfolded", checked_class_law "A while is an if" (Mktd1Reader.theorem "thm_while_unfolded")),
  ("def_branch_signature", named_definition "Signature of a class of labels" (PedestalDefinitions.lookup_cert "def_branch_signature")),
  ("def_labelled_trees", named_definition "Trees with given labels" (PedestalDefinitions.lookup_cert "def_labelled_trees")),
  ("def_tree_recursion", named_definition "Recursion on trees with given labels" (PedestalDefinitions.lookup_cert "def_tree_recursion")),
  ("def_states", named_definition "States of variables" (PedestalDefinitions.lookup_cert "def_states")),
  ("def_expression_labels", named_definition "Labels of expressions" (PedestalDefinitions.lookup_cert "def_expression_labels")),
  ("def_expressions", named_definition "Expressions" (PedestalDefinitions.lookup_cert "def_expressions")),
  ("def_variable_expression", named_definition "A variable as an expression" (PedestalDefinitions.lookup_cert "def_variable_expression")),
  ("def_numeral_expression", named_definition "A number as an expression" (PedestalDefinitions.lookup_cert "def_numeral_expression")),
  ("def_sum_expression", named_definition "Sum of two expressions" (PedestalDefinitions.lookup_cert "def_sum_expression")),
  ("def_expression_step", named_definition "Value of a node of an expression" (PedestalDefinitions.lookup_cert "def_expression_step")),
  ("def_expression_algebra", named_definition "The algebra of values of expressions" (PedestalDefinitions.lookup_cert "def_expression_algebra")),
  ("def_expression_value", named_definition "The value of an expression" (PedestalDefinitions.lookup_cert "def_expression_value")),
  ("def_condition_labels", named_definition "Labels of conditions" (PedestalDefinitions.lookup_cert "def_condition_labels")),
  ("def_conditions", named_definition "Conditions" (PedestalDefinitions.lookup_cert "def_conditions")),
  ("def_equality_condition", named_definition "Equation of two expressions" (PedestalDefinitions.lookup_cert "def_equality_condition")),
  ("def_negated_condition", named_definition "Negation of a condition" (PedestalDefinitions.lookup_cert "def_negated_condition")),
  ("def_condition_step", named_definition "Truth value of a node of a condition" (PedestalDefinitions.lookup_cert "def_condition_step")),
  ("def_condition_algebra", named_definition "The algebra of truth values" (PedestalDefinitions.lookup_cert "def_condition_algebra")),
  ("def_condition_value", named_definition "The truth value of a condition" (PedestalDefinitions.lookup_cert "def_condition_value")),
  ("def_updated", named_definition "A state with one changed value" (PedestalDefinitions.lookup_cert "def_updated")),
  ("def_assignment_relation", named_definition "The relation of an assignment" (PedestalDefinitions.lookup_cert "def_assignment_relation")),
  ("def_assignment_program", named_definition "The program x := e" (PedestalDefinitions.lookup_cert "def_assignment_program")),
  ("def_true_states", named_definition "The states in which a condition is true" (PedestalDefinitions.lookup_cert "def_true_states")),
  ("def_if_zero_program", named_definition "The program: if x = 0 then y := 1 else y := 2" (PedestalDefinitions.lookup_cert "def_if_zero_program")),
  ("def_hoare_triple", named_definition "Hoare triple" (PedestalDefinitions.lookup_cert "def_hoare_triple")),
  ("thm_variable_expression", checked_class_law "A variable is an expression" (Mktd1Reader.theorem "thm_variable_expression")),
  ("thm_numeral_expression", checked_class_law "A natural number is an expression" (Mktd1Reader.theorem "thm_numeral_expression")),
  ("thm_sum_expression", checked_class_law "A sum of expressions is an expression" (Mktd1Reader.theorem "thm_sum_expression")),
  ("thm_expression_value_in_omega", checked_class_law "The value of an expression is a natural number" (Mktd1Reader.theorem "thm_expression_value_in_omega")),
  ("thm_value_of_variable", checked_class_law "Value of a variable" (Mktd1Reader.theorem "thm_value_of_variable")),
  ("thm_value_of_numeral", checked_class_law "Value of a number" (Mktd1Reader.theorem "thm_value_of_numeral")),
  ("thm_value_of_sum", checked_class_law "Value of a sum" (Mktd1Reader.theorem "thm_value_of_sum")),
  ("thm_equality_condition", checked_class_law "An equation of expressions is a condition" (Mktd1Reader.theorem "thm_equality_condition")),
  ("thm_negated_condition", checked_class_law "The negation of a condition is a condition" (Mktd1Reader.theorem "thm_negated_condition")),
  ("thm_condition_value_is_truth_value", checked_class_law "A condition is true or false" (Mktd1Reader.theorem "thm_condition_value_is_truth_value")),
  ("thm_value_of_equality", checked_class_law "Truth of an equation" (Mktd1Reader.theorem "thm_value_of_equality")),
  ("thm_value_of_negation", checked_class_law "Truth of a negation" (Mktd1Reader.theorem "thm_value_of_negation")),
  ("thm_states_set", checked_class_law "The states form a set" (Mktd1Reader.theorem "thm_states_set")),
  ("thm_updated_state", checked_class_law "A state with one changed value is a state" (Mktd1Reader.theorem "thm_updated_state")),
  ("thm_updated_variable", checked_class_law "The changed variable has the new value" (Mktd1Reader.theorem "thm_updated_variable")),
  ("thm_other_variables_kept", checked_class_law "The other variables keep their values" (Mktd1Reader.theorem "thm_other_variables_kept")),
  ("thm_assignment_program", checked_class_law "An assignment is a program" (Mktd1Reader.theorem "thm_assignment_program")),
  ("thm_meaning_of_assignment", checked_class_law "Meaning of an assignment" (Mktd1Reader.theorem "thm_meaning_of_assignment")),
  ("thm_assignment_result", checked_class_law "The result of an assignment" (Mktd1Reader.theorem "thm_assignment_result")),
  ("thm_true_states_power", checked_class_law "The states in which a condition is true form a set" (Mktd1Reader.theorem "thm_true_states_power")),
  ("thm_true_states_of_equality", checked_class_law "The states in which an equation is true" (Mktd1Reader.theorem "thm_true_states_of_equality")),
  ("thm_true_states_of_negation", checked_class_law "The states in which a negation is true" (Mktd1Reader.theorem "thm_true_states_of_negation")),
  ("thm_if_zero_example", checked_class_law "The program: if x = 0 then y := 1 else y := 2" (Mktd1Reader.theorem "thm_if_zero_example")),
  ("thm_if_zero_example_values", checked_class_law "The values after: if x = 0 then y := 1 else y := 2" (Mktd1Reader.theorem "thm_if_zero_example_values")),
  ("thm_hoare_step", checked_class_law "Hoare rule for an atomic step" (Mktd1Reader.theorem "thm_hoare_step")),
  ("thm_hoare_assignment", checked_class_law "Hoare rule for an assignment" (Mktd1Reader.theorem "thm_hoare_assignment")),
  ("thm_hoare_sequence", checked_class_law "Hoare rule for a sequence" (Mktd1Reader.theorem "thm_hoare_sequence")),
  ("thm_hoare_if", checked_class_law "Hoare rule for an if" (Mktd1Reader.theorem "thm_hoare_if")),
  ("thm_hoare_while", checked_class_law "Hoare rule for a while" (Mktd1Reader.theorem "thm_hoare_while")),
  ("thm_hoare_consequence", checked_class_law "Hoare rule of consequence" (Mktd1Reader.theorem "thm_hoare_consequence")),
  ("thm_composition_associative", checked_class_law "Composition of relations is associative" (Mktd1Reader.theorem "thm_composition_associative")),
  ("def_substitutions", named_definition "Substitutions of coordinates" (PedestalDefinitions.lookup_cert "def_substitutions")),
  ("thm_substitution_composition", checked_class_law "The composition of two substitutions is a substitution" (Mktd1Reader.theorem "thm_substitution_composition")),
  ("thm_substitution_identity", checked_class_law "The identity is neutral for substitutions" (Mktd1Reader.theorem "thm_substitution_identity")),
  ("def_cube_sizes", named_definition "Sizes of cubes" (PedestalDefinitions.lookup_cert "def_cube_sizes")),
  ("def_cut", named_definition "Cut at a size" (PedestalDefinitions.lookup_cert "def_cut")),
  ("thm_substitution_has_size", checked_class_law "A substitution of finitely many coordinates has values below some size" (Mktd1Reader.theorem "thm_substitution_has_size")),
  ("def_walls", named_definition "Walls of a cube" (PedestalDefinitions.lookup_cert "def_walls")),
  ("def_open_box", named_definition "Open box" (PedestalDefinitions.lookup_cert "def_open_box")),
  ("thm_open_box_stable", checked_class_law "An open box is closed under every further substitution" (Mktd1Reader.theorem "thm_open_box_stable")),
  ("def_has_size", named_definition "Size of a cube" (PedestalDefinitions.lookup_cert "def_has_size")),
  ("def_moves_compose", named_definition "Composition law of an action" (PedestalDefinitions.lookup_cert "def_moves_compose")),
  ("def_substitution_action", named_definition "Action of the substitutions" (PedestalDefinitions.lookup_cert "def_substitution_action")),
  ("def_cubical_set", named_definition "Cubical set" (PedestalDefinitions.lookup_cert "def_cubical_set")),
  ("def_box_contents", named_definition "Contents of a box" (PedestalDefinitions.lookup_cert "def_box_contents")),
  ("def_box_in", named_definition "Box in a cubical set" (PedestalDefinitions.lookup_cert "def_box_in")),
  ("def_has_walls", named_definition "A cube has given walls" (PedestalDefinitions.lookup_cert "def_has_walls")),
  ("def_filler", named_definition "Filler of a box" (PedestalDefinitions.lookup_cert "def_filler")),
  ("def_kan_complex", named_definition "Kan complex" (PedestalDefinitions.lookup_cert "def_kan_complex")),
  ("def_cube_on_box", named_definition "Walls of a cube on a box" (PedestalDefinitions.lookup_cert "def_cube_on_box")),
  ("thm_cube_fills_its_walls", checked_class_law "A cube fills the box of its own walls" (Mktd1Reader.theorem "thm_cube_fills_its_walls")),
  ("def_path_of_cubes", named_definition "Path between two cubes" (PedestalDefinitions.lookup_cert "def_path_of_cubes")),
  ("def_join_law", named_definition "Law of the box between two fillers" (PedestalDefinitions.lookup_cert "def_join_law")),
  ("def_two_fillers", named_definition "Two fillers of one box" (PedestalDefinitions.lookup_cert "def_two_fillers")),
  ("def_join", named_definition "Box between two fillers" (PedestalDefinitions.lookup_cert "def_join")),
  ("thm_join_contents", checked_class_law "Two fillers of a box are the ends of a box with one more direction" (Mktd1Reader.theorem "thm_join_contents")),
  ("thm_kan_coherence", checked_class_law "Coherence: two fillers of a box are joined by a path that is constant on the box" (Mktd1Reader.theorem "thm_kan_coherence")),
  ("def_given_cube", named_definition "Given cube" (PedestalDefinitions.lookup_cert "def_given_cube")),
  ("def_fill_cube", named_definition "Added filler" (PedestalDefinitions.lookup_cert "def_fill_cube")),
  ("def_moved_filler", named_definition "Filler moved by a substitution" (PedestalDefinitions.lookup_cert "def_moved_filler")),
  ("def_free_action", named_definition "Action on the free Kan complex" (PedestalDefinitions.lookup_cert "def_free_action")),
  ("def_new_cube", named_definition "Data of a moved filler" (PedestalDefinitions.lookup_cert "def_new_cube")),
  ("def_free_closed", named_definition "Closed under fillers" (PedestalDefinitions.lookup_cert "def_free_closed")),
  ("def_free_kan", named_definition "Free Kan complex" (PedestalDefinitions.lookup_cert "def_free_kan")),
  ("thm_given_cube_not_filler", checked_class_law "A new cube is no given cube" (Mktd1Reader.theorem "thm_given_cube_not_filler")),
  ("thm_moved_filler_action", checked_class_law "A moved filler is moved by composition" (Mktd1Reader.theorem "thm_moved_filler_action")),
  ("thm_free_closed", checked_class_law "The free Kan complex is closed under fillers" (Mktd1Reader.theorem "thm_free_closed")),
  ("thm_free_induction", checked_class_law "Induction over the free Kan complex" (Mktd1Reader.theorem "thm_free_induction")),
  ("thm_free_cases", checked_class_law "Every cube of the free Kan complex is given or a moved filler" (Mktd1Reader.theorem "thm_free_cases")),
  ("thm_free_given_action", checked_class_law "The action on given cubes is the old one" (Mktd1Reader.theorem "thm_free_given_action")),
  ("thm_free_cubical_set", checked_class_law "The free Kan complex is a cubical set" (Mktd1Reader.theorem "thm_free_cubical_set")),
  ("thm_free_filler", checked_class_law "Every box of the free Kan complex has its added filler" (Mktd1Reader.theorem "thm_free_filler")),
  ("thm_free_kan_complex", checked_class_law "The free Kan complex is a Kan complex" (Mktd1Reader.theorem "thm_free_kan_complex")),
  ("thm_free_coherence", checked_class_law "Every filler in the free Kan complex is joined to the added one" (Mktd1Reader.theorem "thm_free_coherence")),
  ("def_cubical_map", named_definition "Cubical map" (PedestalDefinitions.lookup_cert "def_cubical_map")),
  ("def_image_of_box", named_definition "Image of a box" (PedestalDefinitions.lookup_cert "def_image_of_box")),
  ("thm_image_of_box", checked_class_law "A cubical map sends contents of boxes to contents of boxes" (Mktd1Reader.theorem "thm_image_of_box")),
  ("def_filler_choice", named_definition "Choice of fillers" (PedestalDefinitions.lookup_cert "def_filler_choice")),
  ("def_preserves_fillers", named_definition "Preserves fillers" (PedestalDefinitions.lookup_cert "def_preserves_fillers")),
  ("def_free_extension", named_definition "Extension to the free Kan complex" (PedestalDefinitions.lookup_cert "def_free_extension")),
  ("def_related_box", named_definition "Related boxes" (PedestalDefinitions.lookup_cert "def_related_box")),
  ("def_lifted_box", named_definition "A box and its image" (PedestalDefinitions.lookup_cert "def_lifted_box")),
  ("def_given_value", named_definition "Value at a given cube" (PedestalDefinitions.lookup_cert "def_given_value")),
  ("def_filled_value", named_definition "Value at a moved filler" (PedestalDefinitions.lookup_cert "def_filled_value")),
  ("def_extension_closed", named_definition "Closed under the steps of the extension" (PedestalDefinitions.lookup_cert "def_extension_closed")),
  ("def_extension", named_definition "The extension of a map" (PedestalDefinitions.lookup_cert "def_extension")),
  ("def_extension_data", named_definition "Data of an extension" (PedestalDefinitions.lookup_cert "def_extension_data")),
  ("def_uniquely_related", named_definition "Members with exactly one value" (PedestalDefinitions.lookup_cert "def_uniquely_related")),
  ("def_stable_relation", named_definition "Relation that is stable under substitutions" (PedestalDefinitions.lookup_cert "def_stable_relation")),
  ("thm_free_universal", checked_class_law "Freeness: a map to a Kan complex with chosen fillers has exactly one extension" (Mktd1Reader.theorem "thm_free_universal")),
  ("def_chosen_filler", named_definition "Filler chosen by epsilon" (PedestalDefinitions.lookup_cert "def_chosen_filler")),
  ("def_chosen_fillers", named_definition "The fillers chosen by epsilon" (PedestalDefinitions.lookup_cert "def_chosen_fillers")),
  ("thm_kan_filler_choice", checked_class_law "A Kan complex has a choice of fillers" (Mktd1Reader.theorem "thm_kan_filler_choice")),
  ("thm_free_extends_to_kan", checked_class_law "Every map to a Kan complex extends to the free Kan complex" (Mktd1Reader.theorem "thm_free_extends_to_kan")),
  ("def_point_action", named_definition "Action on a point" (PedestalDefinitions.lookup_cert "def_point_action")),
  ("thm_point_cubical_set", checked_class_law "A point is a cubical set" (Mktd1Reader.theorem "thm_point_cubical_set")),
  ("thm_free_point_has_new_cube", checked_class_law "The free Kan complex on a point has a cube that is not given" (Mktd1Reader.theorem "thm_free_point_has_new_cube")),
  ("def_shift_map", named_definition "Room for one more direction" (PedestalDefinitions.lookup_cert "def_shift_map")),
  ("def_prepend", named_definition "A value and a shifted substitution" (PedestalDefinitions.lookup_cert "def_prepend")),
  ("def_lifted_map", named_definition "Substitution under a path" (PedestalDefinitions.lookup_cert "def_lifted_map")),
  ("def_at_end", named_definition "Point of a path" (PedestalDefinitions.lookup_cert "def_at_end")),
  ("thm_prepend_in_substitutions", checked_class_law "Prepend gives a substitution" (Mktd1Reader.theorem "thm_prepend_in_substitutions")),
  ("thm_prepend_eta", checked_class_law "A substitution is its value at the direction 2 and the rest" (Mktd1Reader.theorem "thm_prepend_eta")),
  ("thm_shift_prepend", checked_class_law "The rest of Prepend(v, s) is s" (Mktd1Reader.theorem "thm_shift_prepend")),
  ("thm_prepend_then", checked_class_law "Composition after Prepend" (Mktd1Reader.theorem "thm_prepend_then")),
  ("thm_lifted_map_in_substitutions", checked_class_law "A lifted substitution is a substitution" (Mktd1Reader.theorem "thm_lifted_map_in_substitutions")),
  ("thm_lifted_map_prepend", checked_class_law "A lifted substitution followed by Prepend" (Mktd1Reader.theorem "thm_lifted_map_prepend")),
  ("thm_lifted_map_then", checked_class_law "Lifting preserves composition" (Mktd1Reader.theorem "thm_lifted_map_then")),
  ("thm_lifted_map_identity", checked_class_law "Lifting preserves the identity" (Mktd1Reader.theorem "thm_lifted_map_identity")),
  ("thm_end_then", checked_class_law "A point of a path, moved" (Mktd1Reader.theorem "thm_end_then")),
  ("thm_lifted_map_end", checked_class_law "A lifted substitution, at a point of the path" (Mktd1Reader.theorem "thm_lifted_map_end")),
  ("thm_shift_cut", checked_class_law "The shift and the cut" (Mktd1Reader.theorem "thm_shift_cut")),
  ("thm_lifted_cut", checked_class_law "The lifted cut is the cut at the next size" (Mktd1Reader.theorem "thm_lifted_cut")),
  ("def_lifted_wall", named_definition "Wall under a path" (PedestalDefinitions.lookup_cert "def_lifted_wall")),
  ("def_no_wall", named_definition "No wall" (PedestalDefinitions.lookup_cert "def_no_wall")),
  ("def_wall_above", named_definition "Wall over a wall" (PedestalDefinitions.lookup_cert "def_wall_above")),
  ("def_tube_value", named_definition "Value of the tube" (PedestalDefinitions.lookup_cert "def_tube_value")),
  ("def_tube", named_definition "Tube around a family of paths" (PedestalDefinitions.lookup_cert "def_tube")),
  ("def_path_family", named_definition "Family of paths on a box" (PedestalDefinitions.lookup_cert "def_path_family")),
  ("def_fits_end", named_definition "Cube that fits the ends of paths" (PedestalDefinitions.lookup_cert "def_fits_end")),
  ("def_tube_data", named_definition "Data of a tube" (PedestalDefinitions.lookup_cert "def_tube_data")),
  ("def_fills_tube", named_definition "Filler of a tube" (PedestalDefinitions.lookup_cert "def_fills_tube")),
  ("def_still_point", named_definition "Point" (PedestalDefinitions.lookup_cert "def_still_point")),
  ("def_paths_to", named_definition "Paths to a point" (PedestalDefinitions.lookup_cert "def_paths_to")),
  ("def_path_action", named_definition "Action on paths" (PedestalDefinitions.lookup_cert "def_path_action")),
  ("thm_end_of_moved_path", checked_class_law "The end of a moved path is the moved end" (Mktd1Reader.theorem "thm_end_of_moved_path")),
  ("thm_paths_cubical_set", checked_class_law "The paths to a point are a cubical set" (Mktd1Reader.theorem "thm_paths_cubical_set")),
  ("def_start_map", named_definition "Start of a path" (PedestalDefinitions.lookup_cert "def_start_map")),
  ("thm_start_map_cubical", checked_class_law "The start of a path is a cubical map" (Mktd1Reader.theorem "thm_start_map_cubical")),
  ("def_contraction", named_definition "Contraction to a point" (PedestalDefinitions.lookup_cert "def_contraction")),
  ("def_free_path_box", named_definition "Box of paths in the free Kan complex" (PedestalDefinitions.lookup_cert "def_free_path_box")),
  ("def_filler_starts_at", named_definition "Filler of a box of paths with a given start" (PedestalDefinitions.lookup_cert "def_filler_starts_at")),
  ("def_path_filler_from", named_definition "Filler of a box of paths from a cube" (PedestalDefinitions.lookup_cert "def_path_filler_from")),
  ("thm_sphere_filling", checked_class_law "In a Kan complex that contracts every sphere has a filler" (Mktd1Reader.theorem "thm_sphere_filling")),
  ("def_path_filler", named_definition "Filler of a box of paths" (PedestalDefinitions.lookup_cert "def_path_filler")),
  ("def_path_fillers", named_definition "Fillers of the boxes of paths" (PedestalDefinitions.lookup_cert "def_path_fillers")),
  ("thm_path_fillers_choice", checked_class_law "The boxes of paths in the free Kan complex have chosen fillers" (Mktd1Reader.theorem "thm_path_fillers_choice")),
  ("def_contracts_in_free", named_definition "Contraction inside the free Kan complex" (PedestalDefinitions.lookup_cert "def_contracts_in_free")),
  ("def_free_contraction", named_definition "Contraction of the free Kan complex" (PedestalDefinitions.lookup_cert "def_free_contraction")),
  ("def_contracted_cubes", named_definition "Cubes whose path starts at them" (PedestalDefinitions.lookup_cert "def_contracted_cubes")),
  ("thm_free_contraction", checked_class_law "A contraction of the given cubes extends to the free Kan complex" (Mktd1Reader.theorem "thm_free_contraction")),
  ("thm_free_spheres", checked_class_law "Every sphere in the free Kan complex has a filler, if the given cubes contract" (Mktd1Reader.theorem "thm_free_spheres")),
  ("thm_parallel_cubes", checked_class_law "Coherence: two cubes with the same surface are joined by a path that is constant on it" (Mktd1Reader.theorem "thm_parallel_cubes")),
  ("def_chain", named_definition "Chain of paths" (PedestalDefinitions.lookup_cert "def_chain")),
  ("def_chain_point", named_definition "Point of the chain" (PedestalDefinitions.lookup_cert "def_chain_point")),
  ("def_chain_action", named_definition "Action on the chain" (PedestalDefinitions.lookup_cert "def_chain_action")),
  ("thm_chain_cubical_set", checked_class_law "The chain is a cubical set" (Mktd1Reader.theorem "thm_chain_cubical_set")),
  ("def_chain_square", named_definition "Square over a path of the chain" (PedestalDefinitions.lookup_cert "def_chain_square")),
  ("def_next_path", named_definition "Path from the next point" (PedestalDefinitions.lookup_cert "def_next_path")),
  ("def_path_to_base", named_definition "Path from a point of the chain to its start" (PedestalDefinitions.lookup_cert "def_path_to_base")),
  ("def_square_to_base", named_definition "Square over a path of the chain, to the start" (PedestalDefinitions.lookup_cert "def_square_to_base")),
  ("thm_point_of_path_moved", checked_class_law "A point of a path, moved by a substitution" (Mktd1Reader.theorem "thm_point_of_path_moved")),
  ("def_chain_paths", named_definition "Paths from all points of the chain" (PedestalDefinitions.lookup_cert "def_chain_paths")),
  ("thm_chain_paths", checked_class_law "The paths from the points of the chain to 0" (Mktd1Reader.theorem "thm_chain_paths")),
  ("def_chain_contraction", named_definition "Contraction of the chain" (PedestalDefinitions.lookup_cert "def_chain_contraction")),
  ("thm_chain_contracts", checked_class_law "The chain contracts in its free Kan complex" (Mktd1Reader.theorem "thm_chain_contracts")),
  ("thm_chain_spheres", checked_class_law "Every sphere of composites of paths has a filler" (Mktd1Reader.theorem "thm_chain_spheres")),
  ("thm_chain_coherence", checked_class_law "General coherence for composites of paths" (Mktd1Reader.theorem "thm_chain_coherence")),
  ("def_class_product", named_definition "The product of two classes: the pairs (a, b) with a in A and b in B" (PedestalDefinitions.lookup_cert "def_class_product")),
  ("thm_pair_in_class_product", checked_class_law "(a, b) is in A x B exactly when a is in A and b is in B" (Mktd1Reader.theorem "thm_pair_in_class_product")),
  ("thm_class_product_set", checked_class_law "The product of two sets is a set" (Mktd1Reader.theorem "thm_class_product_set")),
  ("thm_class_product_monotone", checked_class_law "Products preserve the order of sizes" (Mktd1Reader.theorem "thm_class_product_monotone")),
  ("thm_class_product_cardinality_cong", checked_class_law "Multiplication is well defined on cardinalities" (Mktd1Reader.theorem "thm_class_product_cardinality_cong")),
  ("thm_class_product_commutative", checked_class_law "Multiplication of cardinalities is commutative" (Mktd1Reader.theorem "thm_class_product_commutative")),
  ("thm_class_product_associative", checked_class_law "Multiplication of cardinalities is associative" (Mktd1Reader.theorem "thm_class_product_associative")),
  ("thm_class_injects_into_product", checked_class_law "A injects into its product with a nonempty class" (Mktd1Reader.theorem "thm_class_injects_into_product")),
  ("thm_class_product_singleton", checked_class_law "One is neutral for multiplication of cardinalities" (Mktd1Reader.theorem "thm_class_product_singleton")),
  ("thm_product_with_singleton_tag", named_class_law "The second projection of an element of A x {a} is a"
     "thm_product_with_singleton_tag"),
  ("thm_class_product_empty", checked_class_law "The product with the empty set is empty" (Mktd1Reader.theorem "thm_class_product_empty")),
  ("thm_class_product_proper", checked_class_law "The product of a proper class and a nonempty class is proper" (Mktd1Reader.theorem "thm_class_product_proper")),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_class_sum_left_member", "thm_class_sum_right_member", "lem_class_sum_members"],
    allowed = ["lem_class_sum_congruence", "lem_class_sum_into_disjoint_parts", "thm_class_sum_set"] }
  ("def_class_sum", named_definition "The disjoint sum of two classes" (PedestalDefinitions.lookup_cert "def_class_sum")),
  ("thm_class_sum_set", checked_class_law "The disjoint sum of two sets is a set" (Mktd1Reader.theorem "thm_class_sum_set")),
  ("thm_class_sum_monotone", checked_class_law "Disjoint sums preserve the order of sizes" (Mktd1Reader.theorem "thm_class_sum_monotone")),
  ("thm_class_sum_left_member", named_class_law "The left injection into a disjoint sum"
     "thm_class_sum_left_member"),
  ("thm_class_sum_right_member", named_class_law "The right injection into a disjoint sum"
     "thm_class_sum_right_member"),
  ("thm_class_sum_cardinality_cong", checked_class_law "Addition is well defined on cardinalities" (Mktd1Reader.theorem "thm_class_sum_cardinality_cong")),
  ("thm_class_sum_commutative", checked_class_law "Addition of cardinalities is commutative" (Mktd1Reader.theorem "thm_class_sum_commutative")),
  ("thm_class_sum_associative", checked_class_law "Addition of cardinalities is associative" (Mktd1Reader.theorem "thm_class_sum_associative")),
  ("thm_class_sum_empty", checked_class_law "Zero is neutral for addition of cardinalities" (Mktd1Reader.theorem "thm_class_sum_empty")),
  ("thm_exhaustion_by_rank", checked_class_law "Exhaustion by rank: a class ranked by ordinals injects into K if K injects into none of its initial segments" (Mktd1Reader.theorem "thm_exhaustion_by_rank")),
  ("thm_product_injects_into_ordinal_product", checked_class_law "The product of two ordinals injects into their ordinal product" (Mktd1Reader.theorem "thm_product_injects_into_ordinal_product")),
  ("thm_omega_closed_under_sum", checked_class_law "The ordinal sum of two natural numbers is a natural number" (Mktd1Reader.theorem "thm_omega_closed_under_sum")),
  ("thm_omega_closed_under_product", checked_class_law "The ordinal product of two natural numbers is a natural number" (Mktd1Reader.theorem "thm_omega_closed_under_product")),
  ("thm_infinite_ordinal_square", checked_class_law "An infinite ordinal has as many pairs as elements" (Mktd1Reader.theorem "thm_infinite_ordinal_square")),
  ("thm_infinite_class_square", checked_class_law "An infinite class has the size of its square" (Mktd1Reader.theorem "thm_infinite_class_square")),
  ("thm_infinite_class_product", checked_class_law "An infinite class absorbs a smaller nonempty factor" (Mktd1Reader.theorem "thm_infinite_class_product")),
  ("thm_infinite_class_sum", checked_class_law "An infinite class absorbs a smaller summand" (Mktd1Reader.theorem "thm_infinite_class_sum")),
  ("thm_infinite_class_union", checked_class_law "An infinite class absorbs the union with a smaller class" (Mktd1Reader.theorem "thm_infinite_class_union")),
  ("thm_infinite_union_bound", checked_class_law "A union of at most X classes, each of size at most X, has size at most X, for X infinite" (Mktd1Reader.theorem "thm_infinite_union_bound")),
  DiscouragedUsage.row { reason = DiscouragedUsage.SpecialCase, use = ["thm_infinite_union_bound"],
    allowed = [] }
  ("thm_countable_union", checked_class_law "A countable union of countable sets is countable" (Mktd1Reader.theorem "thm_countable_union")),
  ("thm_successor_cardinal_regular", checked_class_law "The successor of an infinite cardinal is regular" (Mktd1Reader.theorem "thm_successor_cardinal_regular")),
  DiscouragedUsage.row { reason = DiscouragedUsage.ProofStep, use = ["thm_functions_extensional"],
    allowed = [] }
  ("thm_functions_agreeing_sub", checked_class_law "Class functions that agree on their domain: one inclusion" (Mktd1Reader.theorem "thm_functions_agreeing_sub")),
  ("thm_functions_extensional", checked_class_law "Functions from X to A with the same values are equal" (Mktd1Reader.theorem "thm_functions_extensional")),
  ("thm_power_class_injects_into_functions", checked_class_law "There are at least as many functions from X to A as subsets of X" (Mktd1Reader.theorem "thm_power_class_injects_into_functions")),
  ("thm_functions_inject_into_power_of_square", checked_class_law "A function into A as a subset of the square" (Mktd1Reader.theorem "thm_functions_inject_into_power_of_square")),
  ("thm_infinite_functions_cardinality", checked_class_law "The functions from an infinite set X to A are as many as the subsets of X" (Mktd1Reader.theorem "thm_infinite_functions_cardinality")),
  ("thm_koenig", checked_class_law "The inequality of Koenig: a sum is smaller than the product of larger factors" (Mktd1Reader.theorem "thm_koenig")),
  ("thm_koenig_cofinality", checked_class_law "The inequality of Koenig for a class covered by smaller classes" (Mktd1Reader.theorem "thm_koenig_cofinality")),
  ("thm_cofinality", checked_class_law "The cofinality of an ordinal is attained" (Mktd1Reader.theorem "thm_cofinality")),
  ("thm_cofinality_least", checked_class_law "The cofinality of an ordinal is contained in the cardinality of each cofinal subclass" (Mktd1Reader.theorem "thm_cofinality_least")),
  ("thm_cofinal_subclass_exists", checked_class_law "An ordinal has a cofinal subclass whose cardinality is the cofinality" (Mktd1Reader.theorem "thm_cofinal_subclass_exists")),
  ("thm_cofinality_is_cardinal", checked_class_law "The cofinality of an ordinal is a cardinal" (Mktd1Reader.theorem "thm_cofinality_is_cardinal")),
  ("thm_infinite_cardinal_successor_closed", checked_class_law "An infinite cardinal is closed under the successor of ordinals" (Mktd1Reader.theorem "thm_infinite_cardinal_successor_closed")),
  ("thm_cardinal_less_cofinal_power", checked_class_law "An infinite cardinal is smaller than its power with its cofinality as exponent" (Mktd1Reader.theorem "thm_cardinal_less_cofinal_power")),
  ("thm_cofinality_of_power_class", checked_class_law "An infinite set is smaller than the cofinality of the cardinality of its power class" (Mktd1Reader.theorem "thm_cofinality_of_power_class")),
  ("thm_cofinality_of_successor_cardinal", checked_class_law "The successor cardinal of an infinite set is its own cofinality" (Mktd1Reader.theorem "thm_cofinality_of_successor_cardinal")),
  ("thm_functions_monotone_values", checked_class_law "The cardinal power is monotone in the base" (Mktd1Reader.theorem "thm_functions_monotone_values")),
  ("thm_functions_monotone_domain", checked_class_law "The cardinal power is monotone in the exponent" (Mktd1Reader.theorem "thm_functions_monotone_domain")),
  ("thm_functions_size_cong", checked_class_law "The size of the class of functions depends only on the sizes of the two classes" (Mktd1Reader.theorem "thm_functions_size_cong")),
  ("thm_functions_into_product", checked_class_law "The power of a product is the product of the powers" (Mktd1Reader.theorem "thm_functions_into_product")),
  ("thm_functions_on_product", checked_class_law "The power of a power: a function of two arguments is a function to functions" (Mktd1Reader.theorem "thm_functions_on_product")),
  ("thm_functions_on_sum", checked_class_law "The power with a sum as exponent is the product of the powers" (Mktd1Reader.theorem "thm_functions_on_sum")),
  ("thm_two_valued_functions", checked_class_law "The functions from X to a class of two sets are as many as the subsets of X" (Mktd1Reader.theorem "thm_two_valued_functions")),
  ("thm_cardinal_induction_by_cases", checked_class_law "Induction on cardinals: zero, successor, limit" (Mktd1Reader.theorem "thm_cardinal_induction_by_cases")),
  ("thm_in_own_successor_cardinal", checked_class_law "An ordinal is a member of its successor cardinal" (Mktd1Reader.theorem "thm_in_own_successor_cardinal")),
  ("thm_limit_cardinal_closed", checked_class_law "A limit cardinal is closed under the successor cardinal" (Mktd1Reader.theorem "thm_limit_cardinal_closed")),
  ("thm_functions_into_successor_bounded", checked_class_law "Functions into a successor cardinal are bounded" (Mktd1Reader.theorem "thm_functions_into_successor_bounded")),
  ("thm_hausdorff_formula", checked_class_law "Hausdorff's formula for the power of a successor cardinal" (Mktd1Reader.theorem "thm_hausdorff_formula")),
  ("thm_aleph_power", checked_class_law "The infinite powers of the first successor cardinals above omega" (Mktd1Reader.theorem "thm_aleph_power")),
  ("thm_aleph_sequence_exists", checked_class_law "The sequence of the alephs exists" (Mktd1Reader.theorem "thm_aleph_sequence_exists")),
  ("thm_aleph_is_cardinal", checked_class_law "Every aleph is a cardinal that includes omega" (Mktd1Reader.theorem "thm_aleph_is_cardinal")),
  ("thm_aleph_strictly_increasing", checked_class_law "The sequence of the alephs is strictly increasing" (Mktd1Reader.theorem "thm_aleph_strictly_increasing")),
  ("thm_infinite_cardinal_is_aleph", checked_class_law "Every cardinal that includes omega is an aleph" (Mktd1Reader.theorem "thm_infinite_cardinal_is_aleph")),
  ("thm_power_of_omega_is_not_aleph_omega", checked_class_law "The cardinality of the power class of omega is not the aleph with index omega" (Mktd1Reader.theorem "thm_power_of_omega_is_not_aleph_omega")),
  ("thm_closed_class_is_tight", checked_class_law "A transitive class closed under pairs, powers and indexed unions is tight" (Mktd1Reader.theorem "thm_closed_class_is_tight")),
  ("thm_class_universe_iff_grothendieck", checked_class_law "The class-universes are the Grothendieck universes that contain omega" (Mktd1Reader.theorem "thm_class_universe_iff_grothendieck")),
  ("thm_class_universe_cardinality", checked_class_law "The cardinality of a universe is its class of ordinals" (Mktd1Reader.theorem "thm_class_universe_cardinality")),
  ("thm_class_universe_strong_limit", checked_class_law "The cardinality of a universe is a strong limit" (Mktd1Reader.theorem "thm_class_universe_strong_limit")),
  ("thm_class_universe_regular", checked_class_law "The cardinality of a universe is regular" (Mktd1Reader.theorem "thm_class_universe_regular")),
  ("thm_inaccessible_above_ordinal", checked_class_law "Every ordinal lies below the cardinality of a universe" (Mktd1Reader.theorem "thm_inaccessible_above_ordinal")),
  ("thm_inaccessible_stage_is_class_universe", checked_class_law "The stage at a strongly inaccessible cardinal is a universe" (Mktd1Reader.theorem "thm_inaccessible_stage_is_class_universe")),
  ("thm_omega_sub_hf", checked_class_law "Every numeral is hereditarily finite" (Mktd1Reader.theorem "thm_omega_sub_hf")),
  ("thm_hf_empty_member", checked_class_law "The empty set is hereditarily finite" (Mktd1Reader.theorem "thm_hf_empty_member")),
  ("thm_hf_succ_closed", checked_class_law "The hereditarily finite sets are closed under successor" (Mktd1Reader.theorem "thm_hf_succ_closed")),
  ("thm_hf_pair_closed", checked_class_law "The hereditarily finite sets are closed under ordered pairs" (Mktd1Reader.theorem "thm_hf_pair_closed")),
  ("thm_name_codes_closed", checked_class_law "The codes of names are closed under adding a character" thm_name_codes_closed),
  ("thm_name_codes_induction", checked_class_law "Induction on codes of names" thm_name_codes_induction),
  ("thm_syntax_codes_closed", checked_class_law "Formation steps on codes of terms and formulas" thm_syntax_codes_closed),
  ("thm_syntax_code_induction", checked_class_law "Induction on codes of terms and formulas" thm_syntax_code_induction),
  ("thm_syntax_codes_in_hf", checked_class_law "The codes of terms and formulas are hereditarily finite" thm_syntax_codes_in_hf),
  ("thm_not_free_codes_closed", checked_class_law "Rules for a name that is not free in a code" thm_not_free_codes_closed),
  ("thm_not_free_codes_induction", checked_class_law "Induction on codes in which a name is not free" thm_not_free_codes_induction),
  ("thm_not_free_codes_are_codes", checked_class_law "A code in which a name is not free is a code" thm_not_free_codes_are_codes),
  ("thm_substitution_pairs_closed", checked_class_law "Rules for substitution in codes" thm_substitution_pairs_closed),
  ("thm_substitution_pairs_induction", checked_class_law "Induction on substitutions in codes" thm_substitution_pairs_induction),
  ("thm_substitution_pairs_same_sort", checked_class_law "Substitution in codes keeps the sort" thm_substitution_pairs_same_sort),
  ("thm_substitution_not_free", checked_class_law "Substitution for a name that is not free changes nothing" thm_substitution_not_free),
  ("thm_context_codes_closed", checked_class_law "The codes of contexts are closed under adding a formula" thm_context_codes_closed),
  ("thm_context_codes_induction", checked_class_law "Induction on codes of contexts" thm_context_codes_induction),
  ("thm_sequent_codes_in_hf", checked_class_law "The codes of sequents are hereditarily finite" thm_sequent_codes_in_hf),
  ("thm_context_member_pairs_closed", checked_class_law "Rules for a formula in a context" thm_context_member_pairs_closed),
  ("thm_context_member_pairs_induction", checked_class_law "Induction on the place of a formula in a context" thm_context_member_pairs_induction),
  ("thm_context_inclusion_reflexive", checked_class_law "A context is included in itself" thm_context_inclusion_reflexive),
  ("thm_context_inclusion_transitive", checked_class_law "Inclusion of contexts is transitive" thm_context_inclusion_transitive),
  ("thm_context_inclusion_cons", checked_class_law "A context is included in the context with one more formula" thm_context_inclusion_cons),
  ("thm_implication_code_is_formula", checked_class_law "The code of an implication is the code of a formula" thm_implication_code_is_formula),
  ("thm_derivable_identity", checked_class_law "Identity rule on codes" thm_derivable_identity),
  ("thm_derivable_cut", checked_class_law "Cut rule on codes" thm_derivable_cut),
  ("thm_derivable_undischarge", checked_class_law "An implication gives its conclusion from one more assumption, on codes" thm_derivable_undischarge),
  ("thm_universal_code_is_formula", checked_class_law "The code of a universally quantified formula is the code of a formula" thm_universal_code_is_formula),
  ("thm_existential_code_is_formula", checked_class_law "The code of an existentially quantified formula is the code of a formula" thm_existential_code_is_formula),
  ("thm_not_free_in_empty_context", checked_class_law "No name is free in the empty context" thm_not_free_in_empty_context),
  ("thm_not_free_in_longer_context", checked_class_law "A name that is not free in a formula and in a context is not free in the context with the formula in front" thm_not_free_in_longer_context),
  ("thm_derivable_instance_left", checked_class_law "Rule for a universal assumption on codes" thm_derivable_instance_left),
  ("thm_negation_code_is_formula", checked_class_law "The code of the negation of a formula is the code of a formula" thm_negation_code_is_formula),
  ("thm_conjunction_code_is_formula", checked_class_law "The code of a conjunction of formulas is the code of a formula" thm_conjunction_code_is_formula),
  ("thm_empty_conjunction_code_is_formula", checked_class_law "EmptyConjunctionCode is the code of a formula" thm_empty_conjunction_code_is_formula),
  ("thm_disjunction_code_is_formula", checked_class_law "The code of a disjunction of formulas is the code of a formula" thm_disjunction_code_is_formula),
  ("thm_empty_disjunction_code_is_formula", checked_class_law "EmptyDisjunctionCode is the code of a formula" thm_empty_disjunction_code_is_formula),
  ("thm_biconditional_code_is_formula", checked_class_law "The code of a biconditional between two formulas is the code of a formula" thm_biconditional_code_is_formula),
  ("thm_falsity_code_is_formula", checked_class_law "FalsityCode is the code of a formula" thm_falsity_code_is_formula),
  ("thm_truth_code_is_formula", checked_class_law "TruthCode is the code of a formula" thm_truth_code_is_formula),
  ("thm_propositional_axiom_is_formula", checked_class_law "The axioms for the connectives are codes of formulas" thm_propositional_axiom_is_formula),
  ("thm_variable_code_is_term", checked_class_law "The code of a variable is the code of a term" thm_variable_code_is_term),
  ("thm_membership_code_is_formula", checked_class_law "The code of a membership between two terms is the code of a formula" thm_membership_code_is_formula),
  ("thm_sethood_code_is_formula", checked_class_law "The code of the statement that a term is a set is the code of a formula" thm_sethood_code_is_formula),
  ("thm_equality_code_is_formula", checked_class_law "The code of an equality between two terms is the code of a formula" thm_equality_code_is_formula),
  ("thm_comprehension_code_is_term", checked_class_law "The code of a comprehension is the code of a term" thm_comprehension_code_is_term),
  ("thm_epsilon_code_is_term", checked_class_law "The code of a chosen set is the code of a term" thm_epsilon_code_is_term),
  ("thm_class_epsilon_code_is_term", checked_class_law "The code of a chosen class is the code of a term" thm_class_epsilon_code_is_term),
  ("thm_formula_substitution_code_is_formula", checked_class_law "The code of an explicit substitution in a formula is the code of a formula" thm_formula_substitution_code_is_formula),
  ("thm_term_substitution_code_is_term", checked_class_law "The code of an explicit substitution in a term is the code of a term" thm_term_substitution_code_is_term),
  ("thm_formula_let_code_is_formula", checked_class_law "The code of a let in a formula is the code of a formula" thm_formula_let_code_is_formula),
  ("thm_term_let_code_is_term", checked_class_law "The code of a let in a term is the code of a term" thm_term_let_code_is_term),
  ("thm_conditional_code_is_term", checked_class_law "The code of a conditional term is the code of a term" thm_conditional_code_is_term),
  ("thm_at_most_one_code_is_formula", checked_class_law "The code of a statement 'at most one' is the code of a formula" thm_at_most_one_code_is_formula),
  ("thm_exists_unique_code_is_formula", checked_class_law "The code of a statement 'exactly one' is the code of a formula" thm_exists_unique_code_is_formula),
  ("thm_description_code_is_term", checked_class_law "The code of a description is the code of a term" thm_description_code_is_term),
  ("thm_logical_axiom_is_formula", checked_class_law "The axioms with a letter for a formula or a term are codes of formulas" thm_logical_axiom_is_formula),
  ("thm_derivable_sequents_closed", checked_class_law "The derivable sequents are closed under all rules" thm_derivable_sequents_closed),
  ("thm_derivable_sequents_induction", checked_class_law "Induction on derivable sequents" thm_derivable_sequents_induction),
  ("thm_derivable_sequents_monotone", checked_class_law "More axioms derive more sequents" thm_derivable_sequents_monotone),
  ("thm_provable_axiom", checked_class_law "An axiom is provable, on codes" thm_provable_axiom),
  ("thm_provable_detachment", checked_class_law "Provability is closed under modus ponens, on codes" thm_provable_detachment),
  ("thm_code_term_pairs_closed", checked_class_law "Rules for code terms" thm_code_term_pairs_closed),
  ("thm_code_term_pairs_induction", checked_class_law "Induction on code terms" thm_code_term_pairs_induction),
  ("thm_code_term_is_term", checked_class_law "A code term is the code of a term" thm_code_term_is_term),
  ("thm_code_term_not_free", checked_class_law "No name is free in a code term" thm_code_term_not_free),
  ("thm_code_term_of_pair", checked_class_law "A code term of a pair is made from code terms of its parts" thm_code_term_of_pair),
  ("thm_code_term_unique", checked_class_law "A set has at most one code term" thm_code_term_unique),
  ("thm_name_codes_have_code_terms", checked_class_law "The code of a name has a code term" thm_name_codes_have_code_terms),
  ("thm_variable_codes_have_code_terms", checked_class_law "The code of a variable has a code term" thm_variable_codes_have_code_terms),
  ("thm_syntax_codes_have_code_terms", checked_class_law "The codes of terms, formulas and argument lists have code terms" thm_syntax_codes_have_code_terms),
  ("thm_context_codes_have_code_terms", checked_class_law "The code of a context has a code term" thm_context_codes_have_code_terms),
  ("thm_sequent_codes_have_code_terms", checked_class_law "The code of a sequent has a code term" thm_sequent_codes_have_code_terms),
  ("thm_code_term_closed", checked_class_law "No name is free in a code term, which is the code of a term" thm_code_term_closed),
  ("thm_derives_member_by_term", checked_class_law "A provable membership at one code term" SyntaxMemberKit.thm_derives_member_by_term),
  ("thm_derives_included", checked_class_law "Provable membership in a larger class" SyntaxMemberKit.thm_derives_included),
  ("thm_derives_pair", checked_class_law "Provable membership of a pair" SyntaxMemberKit.thm_derives_pair),
  ("thm_derives_unary", checked_class_law "Provable membership of a code with one part" SyntaxMemberKit.thm_derives_unary),
  ("thm_derives_binary", checked_class_law "Provable membership of a code with two parts" SyntaxMemberKit.thm_derives_binary),
  ("thm_derives_ternary", checked_class_law "Provable membership of a code with three parts" SyntaxMemberKit.thm_derives_ternary),
  ("thm_derives_one_bit_longer", checked_class_law "Provable membership of a list with one bit more" SyntaxMemberKit.thm_derives_one_bit_longer),
  ("thm_derives_name_codes", checked_class_law "It is provable that the code of a name is the code of a name" SyntaxMemberKit.thm_derives_name_codes),
  ("thm_derives_variable_codes", checked_class_law "It is provable that the code of a variable is the code of a variable" SyntaxMemberKit.thm_derives_variable_codes),
  ("thm_derives_term_codes", checked_class_law "It is provable that the code of a term is the code of a term" thm_derives_term_codes),
  ("thm_derives_formula_codes", checked_class_law "It is provable that the code of a formula is the code of a formula" thm_derives_formula_codes),
  ("thm_derives_argument_codes", checked_class_law "It is provable that the code of a list of terms is the code of a list of terms" thm_derives_argument_codes),
  ("thm_bit_lists_closed", checked_class_law "The class of the lists of bits is closed under one bit more" thm_bit_lists_closed),
  ("thm_bit_lists_induction", checked_class_law "Induction on lists of bits" thm_bit_lists_induction),
  ("thm_name_codes_are_bit_lists", checked_class_law "The code of a name is a list of bits" thm_name_codes_are_bit_lists),
  ("thm_derives_first_parts_unequal", checked_class_law "Provable inequality of pairs from their first parts" thm_derives_first_parts_unequal),
  ("thm_derives_second_parts_unequal", checked_class_law "Provable inequality of pairs from their second parts" thm_derives_second_parts_unequal),
  ("thm_derives_pair_not_empty", checked_class_law "It is provable that a pair is not empty" thm_derives_pair_not_empty),
  ("thm_derives_empty_not_pair", checked_class_law "It is provable that the empty set is no pair" thm_derives_empty_not_pair),
  ("thm_derives_bits_unequal", checked_class_law "It is provable that two different bits are not equal" thm_derives_bits_unequal),
  ("thm_derives_bit_lists_unequal", checked_class_law "It is provable that two different lists of bits are not equal" thm_derives_bit_lists_unequal),
  ("thm_derives_names_unequal", checked_class_law "It is provable that two different names are not equal" thm_derives_names_unequal),
  ("def_not_free_codes_code", named_definition "Code of the class term NotFreeCodes(x)" (PedestalDefinitions.lookup_cert "def_not_free_codes_code")),
  ("def_substitution_pairs_code", named_definition "Code of the class term SubstitutionPairs(x, s)" (PedestalDefinitions.lookup_cert "def_substitution_pairs_code")),
  ("def_letter_x_code", named_definition "Code of the variable x" (PedestalDefinitions.lookup_cert "def_letter_x_code")),
  ("def_letter_y_code", named_definition "Code of the variable y" (PedestalDefinitions.lookup_cert "def_letter_y_code")),
  ("def_letter_s_code", named_definition "Code of the variable s" (PedestalDefinitions.lookup_cert "def_letter_s_code")),
  ("def_letter_p_code", named_definition "Code of the variable p" (PedestalDefinitions.lookup_cert "def_letter_p_code")),
  ("def_letter_q_code", named_definition "Code of the variable q" (PedestalDefinitions.lookup_cert "def_letter_q_code")),
  ("def_letter_u_code", named_definition "Code of the variable u" (PedestalDefinitions.lookup_cert "def_letter_u_code")),
  ("def_letter_v_code", named_definition "Code of the variable v" (PedestalDefinitions.lookup_cert "def_letter_v_code")),
  ("def_letter_a_code", named_definition "Code of the variable a" (PedestalDefinitions.lookup_cert "def_letter_a_code")),
  ("def_letter_b_code", named_definition "Code of the variable b" (PedestalDefinitions.lookup_cert "def_letter_b_code")),
  ("def_for_all_variable_code", named_definition "Code of a formula with a universal quantifier, from the code of its variable" (PedestalDefinitions.lookup_cert "def_for_all_variable_code")),
  ("def_bound_variable_code", named_definition "Code term of a bound variable, from the code term of its name" (PedestalDefinitions.lookup_cert "def_bound_variable_code")),
  ("def_scope_name", named_definition "Name of the symbol ScopeSubstitution" (PedestalDefinitions.lookup_cert "def_scope_name")),
  ("def_scope_code", named_definition "Code of a formula with the symbol ScopeSubstitution" (PedestalDefinitions.lookup_cert "def_scope_code")),
  ("def_if_related_code", named_definition "Code of a formula with a premise about a substitution pair" (PedestalDefinitions.lookup_cert "def_if_related_code")),
  ("def_if_not_free_code", named_definition "Code of a formula with a premise that x is not free" (PedestalDefinitions.lookup_cert "def_if_not_free_code")),
  ("def_not_free_nullary_step_code", named_definition "Code of the formula that x is not free in codes without parts" (PedestalDefinitions.lookup_cert "def_not_free_nullary_step_code")),
  ("def_not_free_unary_step_code", named_definition "Code of the formula that x is not free in codes with one part" (PedestalDefinitions.lookup_cert "def_not_free_unary_step_code")),
  ("def_not_free_binary_step_code", named_definition "Code of the formula that x is not free in codes with two parts" (PedestalDefinitions.lookup_cert "def_not_free_binary_step_code")),
  ("def_not_free_ternary_step_code", named_definition "Code of the formula that x is not free in codes with three parts" (PedestalDefinitions.lookup_cert "def_not_free_ternary_step_code")),
  ("def_not_free_symbol_step_code", named_definition "Code of the formula that x is not free in codes of a symbol with a list of arguments" (PedestalDefinitions.lookup_cert "def_not_free_symbol_step_code")),
  ("def_not_free_variable_step_code", named_definition "Code of the formula that x is not free in the codes of variables other than x" (PedestalDefinitions.lookup_cert "def_not_free_variable_step_code")),
  ("def_not_free_list_step_code", named_definition "Code of the formula that x is not free in lists of terms" (PedestalDefinitions.lookup_cert "def_not_free_list_step_code")),
  ("def_not_free_binder_step_code", named_definition "Code of the formula that x is not free in codes with a bound variable" (PedestalDefinitions.lookup_cert "def_not_free_binder_step_code")),
  ("def_not_free_named_binder_step_code", named_definition "Code of the formula that x is not free in codes of defined binders" (PedestalDefinitions.lookup_cert "def_not_free_named_binder_step_code")),
  ("def_not_free_binding_step_code", named_definition "Code of the formula that x is not free in codes of let and explicit substitution" (PedestalDefinitions.lookup_cert "def_not_free_binding_step_code")),
  ("def_own_binder_step_code", named_definition "Code of the formula that x is not free in codes with a bound variable that bind x" (PedestalDefinitions.lookup_cert "def_own_binder_step_code")),
  ("def_own_named_binder_step_code", named_definition "Code of the formula that x is not free in codes of defined binders that bind x" (PedestalDefinitions.lookup_cert "def_own_named_binder_step_code")),
  ("def_own_binding_step_code", named_definition "Code of the formula that x is not free in codes of let and explicit substitution that bind x" (PedestalDefinitions.lookup_cert "def_own_binding_step_code")),
  ("def_substitution_nullary_step_code", named_definition "Code of the formula for a substitution in codes without parts" (PedestalDefinitions.lookup_cert "def_substitution_nullary_step_code")),
  ("def_substitution_unary_step_code", named_definition "Code of the formula for a substitution in codes with one part" (PedestalDefinitions.lookup_cert "def_substitution_unary_step_code")),
  ("def_substitution_binary_step_code", named_definition "Code of the formula for a substitution in codes with two parts" (PedestalDefinitions.lookup_cert "def_substitution_binary_step_code")),
  ("def_substitution_ternary_step_code", named_definition "Code of the formula for a substitution in codes with three parts" (PedestalDefinitions.lookup_cert "def_substitution_ternary_step_code")),
  ("def_substitution_symbol_step_code", named_definition "Code of the formula for a substitution in codes of a symbol with a list of arguments" (PedestalDefinitions.lookup_cert "def_substitution_symbol_step_code")),
  ("def_substitution_variable_step_code", named_definition "Code of the formula for a substitution in the codes of variables other than x" (PedestalDefinitions.lookup_cert "def_substitution_variable_step_code")),
  ("def_substitution_list_step_code", named_definition "Code of the formula for a substitution in lists of terms" (PedestalDefinitions.lookup_cert "def_substitution_list_step_code")),
  ("def_substitution_binder_step_code", named_definition "Code of the formula for a substitution in codes with a bound variable" (PedestalDefinitions.lookup_cert "def_substitution_binder_step_code")),
  ("def_substitution_named_binder_step_code", named_definition "Code of the formula for a substitution in codes of defined binders" (PedestalDefinitions.lookup_cert "def_substitution_named_binder_step_code")),
  ("def_substitution_binding_step_code", named_definition "Code of the formula for a substitution in codes of let and explicit substitution" (PedestalDefinitions.lookup_cert "def_substitution_binding_step_code")),
  ("def_own_variable_step_code", named_definition "Code of the formula that x becomes s" (PedestalDefinitions.lookup_cert "def_own_variable_step_code")),
  ("def_bound_scope_code", named_definition "Code of the formula for a substitution below the binder of x" (PedestalDefinitions.lookup_cert "def_bound_scope_code")),
  ("def_part_scope_code", named_definition "Code of the formula for a substitution where x is not free" (PedestalDefinitions.lookup_cert "def_part_scope_code")),
  ("def_value_scope_code", named_definition "Code of the formula for a substitution without capture" (PedestalDefinitions.lookup_cert "def_value_scope_code")),
  ("def_derives_not_free_negation_steps", named_definition "The formulas that x is not free are provable: falsity, truth, the empty conjunction, the empty disjunction and negations" (PedestalDefinitions.lookup_cert "def_derives_not_free_negation_steps")),
  ("def_derives_not_free_connective_steps", named_definition "The formulas that x is not free are provable: implications, conjunctions, disjunctions and biconditionals" (PedestalDefinitions.lookup_cert "def_derives_not_free_connective_steps")),
  ("def_derives_not_free_quantifier_steps", named_definition "The formulas that x is not free are provable: membership, formula variables and the two quantifiers" (PedestalDefinitions.lookup_cert "def_derives_not_free_quantifier_steps")),
  ("def_derives_not_free_predicate_steps", named_definition "The formulas that x is not free are provable: predicate symbols, defined binders of formulas and conditional formulas" (PedestalDefinitions.lookup_cert "def_derives_not_free_predicate_steps")),
  ("def_derives_not_free_formula_binding_steps", named_definition "The formulas that x is not free are provable: explicit substitution and let in formulas" (PedestalDefinitions.lookup_cert "def_derives_not_free_formula_binding_steps")),
  ("def_derives_not_free_comprehension_steps", named_definition "The formulas that x is not free are provable: variables, comprehensions and the two epsilon terms" (PedestalDefinitions.lookup_cert "def_derives_not_free_comprehension_steps")),
  ("def_derives_not_free_operator_steps", named_definition "The formulas that x is not free are provable: operator symbols, defined binders of terms and conditional terms" (PedestalDefinitions.lookup_cert "def_derives_not_free_operator_steps")),
  ("def_derives_not_free_term_binding_steps", named_definition "The formulas that x is not free are provable: explicit substitution and let in terms" (PedestalDefinitions.lookup_cert "def_derives_not_free_term_binding_steps")),
  ("def_derives_not_free_argument_steps", named_definition "The formulas that x is not free are provable: lists of terms" (PedestalDefinitions.lookup_cert "def_derives_not_free_argument_steps")),
  ("def_derives_own_quantifier_steps", named_definition "The formulas for the case that x is bound are provable: the two quantifiers" (PedestalDefinitions.lookup_cert "def_derives_own_quantifier_steps")),
  ("def_derives_own_predicate_steps", named_definition "The formulas for the case that x is bound are provable: defined binders of formulas" (PedestalDefinitions.lookup_cert "def_derives_own_predicate_steps")),
  ("def_derives_own_formula_binding_steps", named_definition "The formulas for the case that x is bound are provable: explicit substitution and let in formulas" (PedestalDefinitions.lookup_cert "def_derives_own_formula_binding_steps")),
  ("def_derives_own_comprehension_steps", named_definition "The formulas for the case that x is bound are provable: comprehensions and the two epsilon terms" (PedestalDefinitions.lookup_cert "def_derives_own_comprehension_steps")),
  ("def_derives_own_operator_steps", named_definition "The formulas for the case that x is bound are provable: defined binders of terms" (PedestalDefinitions.lookup_cert "def_derives_own_operator_steps")),
  ("def_derives_own_term_binding_steps", named_definition "The formulas for the case that x is bound are provable: explicit substitution and let in terms" (PedestalDefinitions.lookup_cert "def_derives_own_term_binding_steps")),
  ("def_derives_not_free_steps", named_definition "All formulas that x is not free are provable" (PedestalDefinitions.lookup_cert "def_derives_not_free_steps")),
  ("thm_derives_not_free_codes", checked_class_law "It is provable that a name that is not free is not free" thm_derives_not_free_codes),
  ("def_derives_substitution_negation_steps", named_definition "The formulas for substitution are provable: falsity, truth, the empty conjunction, the empty disjunction and negations" (PedestalDefinitions.lookup_cert "def_derives_substitution_negation_steps")),
  ("def_derives_substitution_connective_steps", named_definition "The formulas for substitution are provable: implications, conjunctions, disjunctions and biconditionals" (PedestalDefinitions.lookup_cert "def_derives_substitution_connective_steps")),
  ("def_derives_substitution_quantifier_steps", named_definition "The formulas for substitution are provable: membership, formula variables and the two quantifiers" (PedestalDefinitions.lookup_cert "def_derives_substitution_quantifier_steps")),
  ("def_derives_substitution_predicate_steps", named_definition "The formulas for substitution are provable: predicate symbols, defined binders of formulas and conditional formulas" (PedestalDefinitions.lookup_cert "def_derives_substitution_predicate_steps")),
  ("def_derives_substitution_formula_binding_steps", named_definition "The formulas for substitution are provable: explicit substitution and let in formulas" (PedestalDefinitions.lookup_cert "def_derives_substitution_formula_binding_steps")),
  ("def_derives_substitution_comprehension_steps", named_definition "The formulas for substitution are provable: variables, comprehensions and the two epsilon terms" (PedestalDefinitions.lookup_cert "def_derives_substitution_comprehension_steps")),
  ("def_derives_substitution_operator_steps", named_definition "The formulas for substitution are provable: operator symbols, defined binders of terms and conditional terms" (PedestalDefinitions.lookup_cert "def_derives_substitution_operator_steps")),
  ("def_derives_substitution_term_binding_steps", named_definition "The formulas for substitution are provable: explicit substitution and let in terms" (PedestalDefinitions.lookup_cert "def_derives_substitution_term_binding_steps")),
  ("def_derives_substitution_argument_steps", named_definition "The formulas for substitution are provable: lists of terms" (PedestalDefinitions.lookup_cert "def_derives_substitution_argument_steps")),
  ("def_derives_scope_steps", named_definition "The formulas for substitution below a binder are provable" (PedestalDefinitions.lookup_cert "def_derives_scope_steps")),
  ("def_derives_substitution_steps", named_definition "All formulas for substitution are provable" (PedestalDefinitions.lookup_cert "def_derives_substitution_steps")),
  ("def_substitution_setting", named_definition "Provable formulas and code terms for a substitution" (PedestalDefinitions.lookup_cert "def_substitution_setting")),
  ("def_scope_code_terms", named_definition "Code terms of a bound variable, a part and its image" (PedestalDefinitions.lookup_cert "def_scope_code_terms")),
  ("thm_derives_substitution_pairs", checked_class_law "It is provable what a substitution gives" thm_derives_substitution_pairs),
  ("def_context_members", named_definition "The formulas of a context" (PedestalDefinitions.lookup_cert "def_context_members")),
  ("def_context_codes_code", named_definition "Code of the class term ContextCodes" (PedestalDefinitions.lookup_cert "def_context_codes_code")),
  ("def_context_member_pairs_code", named_definition "Code of the class term ContextMemberPairs" (PedestalDefinitions.lookup_cert "def_context_member_pairs_code")),
  ("def_context_members_code", named_definition "Code of the class term ContextMembers(l)" (PedestalDefinitions.lookup_cert "def_context_members_code")),
  ("def_context_inclusion_code", named_definition "Code of a formula with the symbol ContextInclusion" (PedestalDefinitions.lookup_cert "def_context_inclusion_code")),
  ("def_not_free_in_context_code", named_definition "Code of a formula with the symbol NotFreeInContext" (PedestalDefinitions.lookup_cert "def_not_free_in_context_code")),
  ("def_first_member_step_code", named_definition "The first formula is in the context" (PedestalDefinitions.lookup_cert "def_first_member_step_code")),
  ("def_later_member_step_code", named_definition "A formula of the rest is in the context" (PedestalDefinitions.lookup_cert "def_later_member_step_code")),
  ("def_empty_inclusion_step_code", named_definition "The empty context is included in every context" (PedestalDefinitions.lookup_cert "def_empty_inclusion_step_code")),
  ("def_longer_inclusion_step_code", named_definition "Inclusion of a context with one formula more" (PedestalDefinitions.lookup_cert "def_longer_inclusion_step_code")),
  ("def_empty_not_free_step_code", named_definition "No name is free in the empty context" (PedestalDefinitions.lookup_cert "def_empty_not_free_step_code")),
  ("def_longer_not_free_step_code", named_definition "A name that is not free in a context with one formula more" (PedestalDefinitions.lookup_cert "def_longer_not_free_step_code")),
  ("def_member_of_step_code", named_definition "From the pairs to the class of the formulas of a context" (PedestalDefinitions.lookup_cert "def_member_of_step_code")),
  ("def_derives_context_steps", named_definition "The formulas about contexts are provable" (PedestalDefinitions.lookup_cert "def_derives_context_steps")),
  ("def_derives_inclusion", named_definition "The inclusion of two contexts is provable" (PedestalDefinitions.lookup_cert "def_derives_inclusion")),
  ("def_derives_not_free_in_context", named_definition "It is provable that a name is not free in a context" (PedestalDefinitions.lookup_cert "def_derives_not_free_in_context")),
  ("thm_empty_context_inclusion", checked_class_law "The empty context is included in every context" (Mktd1Reader.theorem "thm_empty_context_inclusion")),
  ("thm_longer_context_inclusion", checked_class_law "Inclusion of a context with one formula more" (Mktd1Reader.theorem "thm_longer_context_inclusion")),
  ("thm_derives_context_codes", checked_class_law "It is provable what a context is" thm_derives_context_codes),
  ("thm_derives_context_member_pairs", checked_class_law "It is provable which formulas are in a context" thm_derives_context_member_pairs),
  ("thm_derives_context_members", checked_class_law "It is provable what the formulas of a context are" thm_derives_context_members),
  ("thm_derives_context_inclusion", checked_class_law "A true inclusion of contexts is provable" thm_derives_context_inclusion),
  ("thm_derives_not_free_in_context", checked_class_law "It is provable that a name is not free in a context" thm_derives_not_free_in_context),
  ("def_list_conjunction_closed", named_definition "A class closed under the conjunction of a list" (PedestalDefinitions.lookup_cert "def_list_conjunction_closed")),
  ("def_list_conjunction_pairs", named_definition "The pairs of a list and its conjunction" (PedestalDefinitions.lookup_cert "def_list_conjunction_pairs")),
  ("def_list_conjunction_code", named_definition "The code of the conjunction of a list" (PedestalDefinitions.lookup_cert "def_list_conjunction_code")),
  ("thm_list_conjunction_pairs_closed", checked_class_law "Rules for the conjunction of a list" thm_list_conjunction_pairs_closed),
  ("thm_list_conjunction_pairs_induction", checked_class_law "Induction on a list and its conjunction" thm_list_conjunction_pairs_induction),
  ("thm_list_conjunction_pairs_unique", checked_class_law "A list has one conjunction" thm_list_conjunction_pairs_unique),
  ("thm_list_conjunction_code_pair", checked_class_law "Every list has a conjunction" thm_list_conjunction_code_pair),
  ("thm_list_conjunction_code_empty", checked_class_law "The conjunction of the empty list" thm_list_conjunction_code_empty),
  ("thm_list_conjunction_code_longer", checked_class_law "The conjunction of a list with one formula more" thm_list_conjunction_code_longer),
  ("thm_list_conjunction_code_is_formula", checked_class_law "The conjunction of a list of formulas is a formula" thm_list_conjunction_code_is_formula),
  ("def_list_disjunction_closed", named_definition "A class closed under the disjunction of a list" (PedestalDefinitions.lookup_cert "def_list_disjunction_closed")),
  ("def_list_disjunction_pairs", named_definition "The pairs of a list and its disjunction" (PedestalDefinitions.lookup_cert "def_list_disjunction_pairs")),
  ("def_list_disjunction_code", named_definition "The code of the disjunction of a list" (PedestalDefinitions.lookup_cert "def_list_disjunction_code")),
  ("thm_list_disjunction_pairs_closed", checked_class_law "Rules for the disjunction of a list" thm_list_disjunction_pairs_closed),
  ("thm_list_disjunction_pairs_induction", checked_class_law "Induction on a list and its disjunction" thm_list_disjunction_pairs_induction),
  ("thm_list_disjunction_pairs_unique", checked_class_law "A list has one disjunction" thm_list_disjunction_pairs_unique),
  ("thm_list_disjunction_code_pair", checked_class_law "Every list has a disjunction" thm_list_disjunction_code_pair),
  ("thm_list_disjunction_code_empty", checked_class_law "The disjunction of the empty list" thm_list_disjunction_code_empty),
  ("thm_list_disjunction_code_longer", checked_class_law "The disjunction of a list with one formula more" thm_list_disjunction_code_longer),
  ("thm_list_disjunction_code_is_formula", checked_class_law "The disjunction of a list of formulas is a formula" thm_list_disjunction_code_is_formula),
  ("thm_derivable_list_cut", checked_class_law "A derivation from the members of a list" (Mktd1Reader.theorem "thm_derivable_list_cut")),
  ("thm_derivable_list_conjunction", checked_class_law "The conjunction of a list is derivable if each member is" (Mktd1Reader.theorem "thm_derivable_list_conjunction")),
  ("thm_derivable_from_list_conjunction", checked_class_law "What follows from a list follows from its conjunction" (Mktd1Reader.theorem "thm_derivable_from_list_conjunction")),
  ("thm_derivable_empty_list_conjunction", checked_class_law "Every context derives the conjunction of the empty list" (Mktd1Reader.theorem "thm_derivable_empty_list_conjunction")),
  ("thm_derivable_longer_list_conjunction", checked_class_law "Derivability of the conjunction of a list with one formula more" (Mktd1Reader.theorem "thm_derivable_longer_list_conjunction")),
  ("thm_derivable_one_member_conjunction", checked_class_law "Derivability of the conjunction of a list with one member" (Mktd1Reader.theorem "thm_derivable_one_member_conjunction")),
  ("thm_derivable_smaller_list_conjunction", checked_class_law "The conjunction of a list whose members are all in another list" (Mktd1Reader.theorem "thm_derivable_smaller_list_conjunction")),
  ("thm_derivable_list_disjunction", checked_class_law "A member of a list gives its disjunction" (Mktd1Reader.theorem "thm_derivable_list_disjunction")),
  ("thm_derivable_from_list_disjunction", checked_class_law "The use of the disjunction of a list, by cases" (Mktd1Reader.theorem "thm_derivable_from_list_disjunction")),
  ("thm_derivable_from_empty_list_disjunction", checked_class_law "Everything follows from the disjunction of the empty list" (Mktd1Reader.theorem "thm_derivable_from_empty_list_disjunction")),
  ("thm_derivable_from_longer_list_disjunction", checked_class_law "The use of the disjunction of a list with one formula more" (Mktd1Reader.theorem "thm_derivable_from_longer_list_disjunction")),
  ("thm_derivable_one_member_disjunction", checked_class_law "Derivability of the disjunction of a list with one member" (Mktd1Reader.theorem "thm_derivable_one_member_disjunction")),
  ("thm_derivable_larger_list_disjunction", checked_class_law "The disjunction of a list that has all members of another list" (Mktd1Reader.theorem "thm_derivable_larger_list_disjunction")),
  ("thm_code_of_written_conjunction", checked_class_law "The code of a written conjunction is the code of the conjunction of the list" thm_code_of_written_conjunction),
  ("thm_code_of_written_disjunction", checked_class_law "The code of a written disjunction is the code of the disjunction of the list" thm_code_of_written_disjunction),
  ("def_universal_code_term", named_definition "Code of the term for the code of the formula with the universal quantifier" (PedestalDefinitions.lookup_cert "def_universal_code_term")),
  ("def_implication_code_term", named_definition "Code of the term for the code of the implication" (PedestalDefinitions.lookup_cert "def_implication_code_term")),
  ("def_conjunction_code_term", named_definition "Code of the term for the code of the conjunction" (PedestalDefinitions.lookup_cert "def_conjunction_code_term")),
  ("def_empty_conjunction_code_term", named_definition "Code of the term for the code of the empty conjunction" (PedestalDefinitions.lookup_cert "def_empty_conjunction_code_term")),
  ("def_disjunction_code_term", named_definition "Code of the term for the code of the disjunction" (PedestalDefinitions.lookup_cert "def_disjunction_code_term")),
  ("def_empty_disjunction_code_term", named_definition "Code of the term for the code of the empty disjunction" (PedestalDefinitions.lookup_cert "def_empty_disjunction_code_term")),
  ("def_negation_code_term", named_definition "Code of the term for the code of the negation" (PedestalDefinitions.lookup_cert "def_negation_code_term")),
  ("def_falsity_code_term", named_definition "Code of the term for the code of falsity" (PedestalDefinitions.lookup_cert "def_falsity_code_term")),
  ("def_truth_code_term", named_definition "Code of the term for the code of truth" (PedestalDefinitions.lookup_cert "def_truth_code_term")),
  ("def_biconditional_code_term", named_definition "Code of the term for the code of the biconditional" (PedestalDefinitions.lookup_cert "def_biconditional_code_term")),
  ("def_membership_code_term", named_definition "Code of the term for the code of the membership" (PedestalDefinitions.lookup_cert "def_membership_code_term")),
  ("def_variable_code_term", named_definition "Code of the term for the code of the variable" (PedestalDefinitions.lookup_cert "def_variable_code_term")),
  ("def_comprehension_code_term", named_definition "Code of the term for the code of the comprehension" (PedestalDefinitions.lookup_cert "def_comprehension_code_term")),
  ("def_sethood_code_term", named_definition "Code of the term for the code of the formula that says that a class term is a set" (PedestalDefinitions.lookup_cert "def_sethood_code_term")),
  ("def_existential_code_term", named_definition "Code of the term for the code of the formula with the existential quantifier" (PedestalDefinitions.lookup_cert "def_existential_code_term")),
  ("def_epsilon_code_term", named_definition "Code of the term for the code of the epsilon term for sets" (PedestalDefinitions.lookup_cert "def_epsilon_code_term")),
  ("def_formula_substitution_code_term", named_definition "Code of the term for the code of the explicit substitution in a formula" (PedestalDefinitions.lookup_cert "def_formula_substitution_code_term")),
  ("def_class_epsilon_code_term", named_definition "Code of the term for the code of the epsilon term for classes" (PedestalDefinitions.lookup_cert "def_class_epsilon_code_term")),
  ("def_equality_code_term", named_definition "Code of the term for the code of the equality" (PedestalDefinitions.lookup_cert "def_equality_code_term")),
  ("def_term_substitution_code_term", named_definition "Code of the term for the code of the explicit substitution in a class term" (PedestalDefinitions.lookup_cert "def_term_substitution_code_term")),
  ("def_formula_let_code_term", named_definition "Code of the term for the code of the let expression that is a formula" (PedestalDefinitions.lookup_cert "def_formula_let_code_term")),
  ("def_term_let_code_term", named_definition "Code of the term for the code of the let expression that is a class term" (PedestalDefinitions.lookup_cert "def_term_let_code_term")),
  ("def_conditional_code_term", named_definition "Code of the term for the code of the conditional class term" (PedestalDefinitions.lookup_cert "def_conditional_code_term")),
  ("def_at_most_one_code_term", named_definition "Code of the term for the code of the formula that says that there is at most one" (PedestalDefinitions.lookup_cert "def_at_most_one_code_term")),
  ("def_exists_unique_code_term", named_definition "Code of the term for the code of the formula that says that there is exactly one" (PedestalDefinitions.lookup_cert "def_exists_unique_code_term")),
  ("def_description_code_term", named_definition "Code of the term for the code of the class term for the only class with a property" (PedestalDefinitions.lookup_cert "def_description_code_term")),
  ("def_logical_axiom_code", named_definition "Code of a formula with the symbol LogicalAxiom" (PedestalDefinitions.lookup_cert "def_logical_axiom_code")),
  ("def_implication_axiom_step1_code", named_definition "The axiom form: if p, then if q, then p" (PedestalDefinitions.lookup_cert "def_implication_axiom_step1_code")),
  ("def_implication_axiom_step2_code", named_definition "The axiom form: if p gives that q gives u, and p gives q, then p gives u" (PedestalDefinitions.lookup_cert "def_implication_axiom_step2_code")),
  ("def_conjunction_axiom_step1_code", named_definition "The axiom form: if p and q, then p" (PedestalDefinitions.lookup_cert "def_conjunction_axiom_step1_code")),
  ("def_conjunction_axiom_step2_code", named_definition "The axiom form: if p and q, then q" (PedestalDefinitions.lookup_cert "def_conjunction_axiom_step2_code")),
  ("def_conjunction_axiom_step3_code", named_definition "The axiom form: if p, then if q, then p and q" (PedestalDefinitions.lookup_cert "def_conjunction_axiom_step3_code")),
  ("def_conjunction_axiom_step4_code", named_definition "The axiom form: the empty conjunction" (PedestalDefinitions.lookup_cert "def_conjunction_axiom_step4_code")),
  ("def_disjunction_axiom_step1_code", named_definition "The axiom form: if p, then p or q" (PedestalDefinitions.lookup_cert "def_disjunction_axiom_step1_code")),
  ("def_disjunction_axiom_step2_code", named_definition "The axiom form: if q, then p or q" (PedestalDefinitions.lookup_cert "def_disjunction_axiom_step2_code")),
  ("def_disjunction_axiom_step3_code", named_definition "The axiom form: if p gives u and q gives u, then p or q gives u" (PedestalDefinitions.lookup_cert "def_disjunction_axiom_step3_code")),
  ("def_disjunction_axiom_step4_code", named_definition "The axiom form: the empty disjunction gives p" (PedestalDefinitions.lookup_cert "def_disjunction_axiom_step4_code")),
  ("def_negation_axiom_step1_code", named_definition "The axiom form: if not p, then p gives falsity" (PedestalDefinitions.lookup_cert "def_negation_axiom_step1_code")),
  ("def_negation_axiom_step2_code", named_definition "The axiom form: if p gives q and p gives not q, then not p" (PedestalDefinitions.lookup_cert "def_negation_axiom_step2_code")),
  ("def_negation_axiom_step3_code", named_definition "The axiom form: falsity gives p" (PedestalDefinitions.lookup_cert "def_negation_axiom_step3_code")),
  ("def_negation_axiom_step4_code", named_definition "The axiom form: p or not p" (PedestalDefinitions.lookup_cert "def_negation_axiom_step4_code")),
  ("def_negation_axiom_step5_code", named_definition "The axiom form: truth" (PedestalDefinitions.lookup_cert "def_negation_axiom_step5_code")),
  ("def_biconditional_axiom_step1_code", named_definition "The axiom form: if p is equivalent to q, then p gives q" (PedestalDefinitions.lookup_cert "def_biconditional_axiom_step1_code")),
  ("def_biconditional_axiom_step2_code", named_definition "The axiom form: if p is equivalent to q, then q gives p" (PedestalDefinitions.lookup_cert "def_biconditional_axiom_step2_code")),
  ("def_biconditional_axiom_step3_code", named_definition "The axiom form: if p gives q and q gives p, then p is equivalent to q" (PedestalDefinitions.lookup_cert "def_biconditional_axiom_step3_code")),
  ("def_comprehension_axiom_step1_code", named_definition "The axiom form: a member of a comprehension has the property" (PedestalDefinitions.lookup_cert "def_comprehension_axiom_step1_code")),
  ("def_comprehension_axiom_step2_code", named_definition "The axiom form: a set with the property is a member of the comprehension" (PedestalDefinitions.lookup_cert "def_comprehension_axiom_step2_code")),
  ("def_choice_axiom_step1_code", named_definition "The axiom form: if some set has the property, then the epsilon term is one" (PedestalDefinitions.lookup_cert "def_choice_axiom_step1_code")),
  ("def_choice_axiom_step2_code", named_definition "The axiom form: if some class has the property, then the epsilon term for classes has it" (PedestalDefinitions.lookup_cert "def_choice_axiom_step2_code")),
  ("def_formula_substitution_axiom_step_code", named_definition "The axiom form: explicit substitution in a formula is substitution" (PedestalDefinitions.lookup_cert "def_formula_substitution_axiom_step_code")),
  ("def_term_substitution_axiom_step_code", named_definition "The axiom form: explicit substitution in a class term is substitution" (PedestalDefinitions.lookup_cert "def_term_substitution_axiom_step_code")),
  ("def_formula_let_axiom_step_code", named_definition "The axiom form: the meaning of let in formulas" (PedestalDefinitions.lookup_cert "def_formula_let_axiom_step_code")),
  ("def_term_let_axiom_form_code", named_definition "The form of the axiom for let in class terms" (PedestalDefinitions.lookup_cert "def_term_let_axiom_form_code")),
  ("def_term_let_axiom_step_code", named_definition "The axiom form: the meaning of let in class terms" (PedestalDefinitions.lookup_cert "def_term_let_axiom_step_code")),
  ("def_conditional_axiom_form_code", named_definition "The form of the axiom for the conditional class term" (PedestalDefinitions.lookup_cert "def_conditional_axiom_form_code")),
  ("def_conditional_axiom_step_code", named_definition "The axiom form: the meaning of the conditional class term" (PedestalDefinitions.lookup_cert "def_conditional_axiom_step_code")),
  ("def_at_most_one_axiom_form_code", named_definition "The form of the axiom for there is at most one" (PedestalDefinitions.lookup_cert "def_at_most_one_axiom_form_code")),
  ("def_at_most_one_axiom_step_code", named_definition "The axiom form: the meaning of there is at most one" (PedestalDefinitions.lookup_cert "def_at_most_one_axiom_step_code")),
  ("def_exists_unique_axiom_step_code", named_definition "The axiom form: the meaning of there is exactly one" (PedestalDefinitions.lookup_cert "def_exists_unique_axiom_step_code")),
  ("def_description_axiom_form_code", named_definition "The form of the axiom for the class term for the only class with a property" (PedestalDefinitions.lookup_cert "def_description_axiom_form_code")),
  ("def_description_axiom_step_code", named_definition "The axiom form: the meaning of the class term for the only class with a property" (PedestalDefinitions.lookup_cert "def_description_axiom_step_code")),
  ("def_derives_connective_axiom_steps", named_definition "The formulas about the axioms for implication, conjunction and disjunction are provable" (PedestalDefinitions.lookup_cert "def_derives_connective_axiom_steps")),
  ("def_derives_negation_axiom_steps", named_definition "The formulas about the axioms for negation and equivalence are provable" (PedestalDefinitions.lookup_cert "def_derives_negation_axiom_steps")),
  ("def_derives_schema_steps", named_definition "The formulas about comprehension, choice, substitution and let are provable" (PedestalDefinitions.lookup_cert "def_derives_schema_steps")),
  ("def_derives_uniqueness_steps", named_definition "The formulas about the axioms for uniqueness are provable" (PedestalDefinitions.lookup_cert "def_derives_uniqueness_steps")),
  ("def_derives_axiom_steps", named_definition "All formulas about the logical axioms are provable" (PedestalDefinitions.lookup_cert "def_derives_axiom_steps")),
  ("def_derives_axiom", named_definition "It is provable that z is a logical axiom" (PedestalDefinitions.lookup_cert "def_derives_axiom")),
  ("thm_derives_logical_axioms", checked_class_law "It is provable which formulas are logical axioms" thm_derives_logical_axioms),
  ("def_derivable_sequents_code", named_definition "Code of the class term DerivableSequents(D)" (PedestalDefinitions.lookup_cert "def_derivable_sequents_code")),
  ("def_provable_code", named_definition "Code of a formula with the symbol Provable" (PedestalDefinitions.lookup_cert "def_provable_code")),
  ("def_term_instance_code", named_definition "Code of a formula with the symbol TermInstance" (PedestalDefinitions.lookup_cert "def_term_instance_code")),
  ("def_fresh_instance_code", named_definition "Code of a formula with the symbol FreshInstance" (PedestalDefinitions.lookup_cert "def_fresh_instance_code")),
  ("def_logical_axiom_step_code", named_definition "The rule for a logical axiom" (PedestalDefinitions.lookup_cert "def_logical_axiom_step_code")),
  ("def_member_axiom_step_code", named_definition "The rule for a member of the class of axioms" (PedestalDefinitions.lookup_cert "def_member_axiom_step_code")),
  ("def_assumption_step_code", named_definition "The rule for an assumption" (PedestalDefinitions.lookup_cert "def_assumption_step_code")),
  ("def_inclusion_step_code", named_definition "The rule for a larger context" (PedestalDefinitions.lookup_cert "def_inclusion_step_code")),
  ("def_detachment_step_code", named_definition "The rule of detachment" (PedestalDefinitions.lookup_cert "def_detachment_step_code")),
  ("def_discharge_step_code", named_definition "The rule for the discharge of an assumption" (PedestalDefinitions.lookup_cert "def_discharge_step_code")),
  ("def_instance_step_code", named_definition "The rule for an instance" (PedestalDefinitions.lookup_cert "def_instance_step_code")),
  ("def_generalization_step_code", named_definition "The rule of generalization" (PedestalDefinitions.lookup_cert "def_generalization_step_code")),
  ("def_witness_step_code", named_definition "The rule for a witness" (PedestalDefinitions.lookup_cert "def_witness_step_code")),
  ("def_choice_of_name_step_code", named_definition "The rule for the choice of a name" (PedestalDefinitions.lookup_cert "def_choice_of_name_step_code")),
  ("def_term_instance_step_code", named_definition "The parts of an instance" (PedestalDefinitions.lookup_cert "def_term_instance_step_code")),
  ("def_fresh_instance_step_code", named_definition "The parts of an instance at a name that is not free" (PedestalDefinitions.lookup_cert "def_fresh_instance_step_code")),
  ("def_provable_step_code", named_definition "From derivable sequents to provable formulas" (PedestalDefinitions.lookup_cert "def_provable_step_code")),
  ("def_derives_closure", named_definition "The formulas about derivations are provable" (PedestalDefinitions.lookup_cert "def_derives_closure")),
  ("thm_derives_derivable_sequents", checked_class_law "It is provable which sequents are derivable" thm_derives_derivable_sequents),
  ("thm_derives_provable", checked_class_law "It is provable which formulas are provable" thm_derives_provable),
  ("thm_provable_is_provable", checked_class_law "What is provable is provably provable" thm_provable_is_provable),
  ("def_diagonal_pairs", named_definition "A code and its self-application" (PedestalDefinitions.lookup_cert "def_diagonal_pairs")),
  ("def_code_term_pairs_code", named_definition "Code of the class term CodeTermPairs" (PedestalDefinitions.lookup_cert "def_code_term_pairs_code")),
  ("def_diagonal_pairs_code", named_definition "Code of the class term DiagonalPairs(y)" (PedestalDefinitions.lookup_cert "def_diagonal_pairs_code")),
  ("def_pair_term_step_code", named_definition "The code term of a pair" (PedestalDefinitions.lookup_cert "def_pair_term_step_code")),
  ("def_diagonal_step_code", named_definition "How the pairs in DiagonalPairs(y) are formed" (PedestalDefinitions.lookup_cert "def_diagonal_step_code")),
  ("def_second_part_step_code", named_definition "The second part of a pair in DiagonalPairs(y) is a set" (PedestalDefinitions.lookup_cert "def_second_part_step_code")),
  ("def_same_second_part_step_code", named_definition "DiagonalPairs(y) has one second part for each first part" (PedestalDefinitions.lookup_cert "def_same_second_part_step_code")),
  ("def_derived_code_term_pairs", named_definition "The pairs that are provably in CodeTermPairs" (PedestalDefinitions.lookup_cert "def_derived_code_term_pairs")),
  ("def_derives_code_term_steps", named_definition "The facts about code terms are provable" (PedestalDefinitions.lookup_cert "def_derives_code_term_steps")),
  ("def_derives_diagonal_steps", named_definition "The formulas for the diagonal lemma are provable" (PedestalDefinitions.lookup_cert "def_derives_diagonal_steps")),
  ("thm_substitution_pairs_unique", checked_class_law "A substitution has at most one result" thm_substitution_pairs_unique),
  ("thm_diagonal_pair", checked_class_law "A pair in DiagonalPairs(y)" thm_diagonal_pair),
  ("thm_diagonal_unique", checked_class_law "The second part is unique" thm_diagonal_unique),
  ("thm_derives_code_term_pairs", checked_class_law "It is provable which pairs are in CodeTermPairs" thm_derives_code_term_pairs),
  ("thm_diagonal_lemma", checked_class_law "Diagonal lemma" thm_diagonal_lemma),
  ("def_derives_closure_code", named_definition "Code of the formula DerivesClosure(D)" (PedestalDefinitions.lookup_cert "def_derives_closure_code")),
  ("def_detachment_inside_step_code", named_definition "Detachment is provable about Provable" (PedestalDefinitions.lookup_cert "def_detachment_inside_step_code")),
  ("def_provable_code_term", named_definition "The code term of a formula that says that a formula is provable" (PedestalDefinitions.lookup_cert "def_provable_code_term")),
  ("def_provable_name", named_definition "The code of the name Provable" (PedestalDefinitions.lookup_cert "def_provable_name")),
  ("def_context_members_name", named_definition "The code of the name ContextMembers" (PedestalDefinitions.lookup_cert "def_context_members_name")),
  ("def_reflection_step_code", named_definition "What is provable is provably provable, as one closed formula" (PedestalDefinitions.lookup_cert "def_reflection_step_code")),
  ("def_derives_loeb_steps", named_definition ("The formulas for L" ^ g_latin_small_o_with_diaeresis ^ "b's theorem are provable") (PedestalDefinitions.lookup_cert "def_derives_loeb_steps")),
  ("thm_class_universe_cardinality_inaccessible", checked_class_law "The cardinality of a universe that is a set is strongly inaccessible" (Mktd1Reader.theorem "thm_class_universe_cardinality_inaccessible")),
  ("def_ordinal_iteration_step", named_definition "One step of an iteration along the ordinals" def_ordinal_iteration_step_cert),
  ("def_ordinal_iteration_solution", named_definition "F solves the iteration of S from a on all ordinals" def_ordinal_iteration_solution_cert),
  ("def_ordinal_iteration", named_definition "The iteration of S from a along the ordinals" def_ordinal_iteration_cert),
  ("def_ordinal_successor_map", named_definition "The successor map on the ordinals" def_ordinal_successor_map_cert),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_ordinal_sum_in_on", "thm_ordinal_sum_members"],
    allowed = ["lem_ordinal_sum_one_step", "lem_ordinal_sum_congruence"] }
  ("def_ordinal_sum", named_definition "The sum of two ordinals" def_ordinal_sum_cert),
  ("def_ordinal_product_map", named_definition "The map that adds a to an ordinal" def_ordinal_product_map_cert),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_ordinal_product_in_on", "thm_ordinal_product_members"],
    allowed = ["thm_ordinal_product_one_step", "lem_ordinal_product_congruence"] }
  ("def_ordinal_product", named_definition "The product of two ordinals" def_ordinal_product_cert),
  ("def_ordinal_power_map", named_definition "The map that multiplies an ordinal by a" def_ordinal_power_map_cert),
  DiscouragedUsage.row { reason = DiscouragedUsage.ModelSpecific, use = ["thm_ordinal_power_in_on", "thm_ordinal_power_zero", "thm_ordinal_power_successor",
                                                                 "thm_ordinal_power_limit"],
    allowed = ["lem_ordinal_power_expanded", "lem_ordinal_power_congruence"] }
  ("def_ordinal_power", named_definition "The power of two ordinals" def_ordinal_power_cert),
  ("thm_ordinal_iteration_solution", checked_class_law "The iteration of S from a set solves its recursion" (Mktd1Reader.theorem "thm_ordinal_iteration_solution")),
  ("thm_ordinal_iteration_in_on", checked_class_law "An iteration of a map on the ordinals has ordinal values" (Mktd1Reader.theorem "thm_ordinal_iteration_in_on")),
  ("thm_ordinal_iteration_members", checked_class_law "The members of a value of an iteration" (Mktd1Reader.theorem "thm_ordinal_iteration_members")),
  ("thm_ordinal_sum_in_on", checked_class_law "The sum of two ordinals is an ordinal" (Mktd1Reader.theorem "thm_ordinal_sum_in_on")),
  ("thm_ordinal_sum_members", checked_class_law "The members of a + b: the members of a and a + c for c < b" (Mktd1Reader.theorem "thm_ordinal_sum_members")),
  ("thm_ordinal_sum_zero", checked_class_law "a + 0 = a" (Mktd1Reader.theorem "thm_ordinal_sum_zero")),
  ("thm_ordinal_zero_sum", checked_class_law "0 + b = b" (Mktd1Reader.theorem "thm_ordinal_zero_sum")),
  ("thm_ordinal_sum_successor", checked_class_law "a + (b + 1) = (a + b) + 1" (Mktd1Reader.theorem "thm_ordinal_sum_successor")),
  ("thm_ordinal_sum_one", checked_class_law "a + 1 is the successor of a" (Mktd1Reader.theorem "thm_ordinal_sum_one")),
  ("thm_ordinal_sum_limit", checked_class_law "a + b is the union of a + c over c < b, for a limit b > 0" (Mktd1Reader.theorem "thm_ordinal_sum_limit")),
  ("thm_ordinal_sum_right_monotone", checked_class_law "If b < c, then a + b < a + c" (Mktd1Reader.theorem "thm_ordinal_sum_right_monotone")),
  ("thm_ordinal_sum_reflects_order", checked_class_law "If a + b < a + c, then b < c" (Mktd1Reader.theorem "thm_ordinal_sum_reflects_order")),
  ("thm_ordinal_sum_left_cancellation", checked_class_law "If a + b = a + c, then b = c" (Mktd1Reader.theorem "thm_ordinal_sum_left_cancellation")),
  ("thm_ordinal_sum_left_monotone", checked_class_law "If a <= b, then a + c <= b + c" (Mktd1Reader.theorem "thm_ordinal_sum_left_monotone")),
  ("thm_ordinal_sum_contains_left", checked_class_law "a <= a + b" (Mktd1Reader.theorem "thm_ordinal_sum_contains_left")),
  ("thm_ordinal_sum_contains_right", checked_class_law "b <= a + b" (Mktd1Reader.theorem "thm_ordinal_sum_contains_right")),
  ("thm_ordinal_sum_associative", checked_class_law "(a + b) + c = a + (b + c)" (Mktd1Reader.theorem "thm_ordinal_sum_associative")),
  ("thm_ordinal_sum_is_limit", checked_class_law "a + b is a limit if b > 0 is a limit" (Mktd1Reader.theorem "thm_ordinal_sum_is_limit")),
  ("thm_ordinal_subtraction", checked_class_law "If a <= b, then a + c = b for some ordinal c" (Mktd1Reader.theorem "thm_ordinal_subtraction")),
  ("thm_ordinal_product_in_on", checked_class_law "The product of two ordinals is an ordinal" (Mktd1Reader.theorem "thm_ordinal_product_in_on")),
  ("thm_ordinal_product_one_step", checked_class_law "The members of a b: the members of a c + a for c < b" (Mktd1Reader.theorem "thm_ordinal_product_one_step")),
  ("thm_ordinal_product_members", checked_class_law "The members of a b: a c + r for c < b and r < a" (Mktd1Reader.theorem "thm_ordinal_product_members")),
  ("thm_ordinal_product_member", named_class_law "For c < b and d < a the ordinal a * c + d is below a * b"
     "thm_ordinal_product_member"),
  ("thm_ordinal_product_zero", checked_class_law "a 0 = 0" (Mktd1Reader.theorem "thm_ordinal_product_zero")),
  ("thm_ordinal_zero_product", checked_class_law "0 a = 0" (Mktd1Reader.theorem "thm_ordinal_zero_product")),
  ("thm_ordinal_product_successor", checked_class_law "a (b + 1) = a b + a" (Mktd1Reader.theorem "thm_ordinal_product_successor")),
  ("thm_ordinal_product_one", checked_class_law "a 1 = a" (Mktd1Reader.theorem "thm_ordinal_product_one")),
  ("thm_ordinal_one_product", checked_class_law "1 b = b" (Mktd1Reader.theorem "thm_ordinal_one_product")),
  ("thm_ordinal_product_limit", checked_class_law "a b is the union of a c over c < b, for a limit b" (Mktd1Reader.theorem "thm_ordinal_product_limit")),
  ("thm_ordinal_product_right_monotone", checked_class_law "If a > 0 and b < c, then a b < a c" (Mktd1Reader.theorem "thm_ordinal_product_right_monotone")),
  ("thm_ordinal_product_right_weakly_monotone", checked_class_law "If b <= c, then a b <= a c" (Mktd1Reader.theorem "thm_ordinal_product_right_weakly_monotone")),
  ("thm_ordinal_product_left_monotone", checked_class_law "If a <= b, then a c <= b c" (Mktd1Reader.theorem "thm_ordinal_product_left_monotone")),
  ("thm_ordinal_product_left_cancellation", checked_class_law "If a > 0 and a b = a c, then b = c" (Mktd1Reader.theorem "thm_ordinal_product_left_cancellation")),
  ("thm_ordinal_product_contains_right", checked_class_law "If a > 0, then b <= a b" (Mktd1Reader.theorem "thm_ordinal_product_contains_right")),
  ("thm_ordinal_product_contains_left", named_class_law "A product with a nonzero right factor is at least its left factor"
     "thm_ordinal_product_contains_left"),
  ("thm_ordinal_product_positive", named_class_law "A product of nonzero ordinals is not zero"
     "thm_ordinal_product_positive"),
  ("thm_ordinal_product_distributive", checked_class_law "a (b + c) = a b + a c" (Mktd1Reader.theorem "thm_ordinal_product_distributive")),
  ("thm_ordinal_product_associative", checked_class_law "(a b) c = a (b c)" (Mktd1Reader.theorem "thm_ordinal_product_associative")),
  ("thm_ordinal_product_is_limit", checked_class_law "a b is a limit if b is a limit" (Mktd1Reader.theorem "thm_ordinal_product_is_limit")),
  ("thm_ordinal_division", checked_class_law "Division with remainder: b = a q + r with r < a" (Mktd1Reader.theorem "thm_ordinal_division")),
  ("thm_ordinal_division_unique", checked_class_law "Quotient and remainder are unique" (Mktd1Reader.theorem "thm_ordinal_division_unique")),
  ("thm_ordinal_power_in_on", checked_class_law "The power of two ordinals is an ordinal" (Mktd1Reader.theorem "thm_ordinal_power_in_on")),
  ("thm_ordinal_power_one_step", checked_class_law "The members of a^b: 0 and the members of a^c a for c < b" (Mktd1Reader.theorem "thm_ordinal_power_one_step")),
  ("thm_ordinal_power_positive", named_class_law "A power of ordinals is not zero"
     "thm_ordinal_power_positive"),
  ("thm_ordinal_power_zero", checked_class_law "a^0 = 1" (Mktd1Reader.theorem "thm_ordinal_power_zero")),
  ("thm_ordinal_power_successor", checked_class_law "If a > 0, then a^(b + 1) = a^b a" (Mktd1Reader.theorem "thm_ordinal_power_successor")),
  ("thm_ordinal_power_one", checked_class_law "If a > 0, then a^1 = a" (Mktd1Reader.theorem "thm_ordinal_power_one")),
  ("thm_ordinal_one_power", checked_class_law "1^b = 1" (Mktd1Reader.theorem "thm_ordinal_one_power")),
  ("thm_ordinal_power_limit", checked_class_law "a^b is the union of a^c over c < b, for a limit b > 0" (Mktd1Reader.theorem "thm_ordinal_power_limit")),
  ("thm_ordinal_power_right_weakly_monotone", checked_class_law "If b <= c, then a^b <= a^c" (Mktd1Reader.theorem "thm_ordinal_power_right_weakly_monotone")),
  ("thm_ordinal_power_right_monotone", checked_class_law "If a > 1 and b < c, then a^b < a^c" (Mktd1Reader.theorem "thm_ordinal_power_right_monotone")),
  ("thm_ordinal_power_left_monotone", checked_class_law "If a <= b, then a^c <= b^c" (Mktd1Reader.theorem "thm_ordinal_power_left_monotone")),
  ("thm_ordinal_power_left_cancellation", checked_class_law "If a > 1 and a^b = a^c, then b = c" (Mktd1Reader.theorem "thm_ordinal_power_left_cancellation")),
  ("thm_ordinal_power_contains_exponent", checked_class_law "If a > 1, then b <= a^b" (Mktd1Reader.theorem "thm_ordinal_power_contains_exponent")),
  ("thm_ordinal_power_of_sum", checked_class_law "a^(b + c) = a^b a^c" (Mktd1Reader.theorem "thm_ordinal_power_of_sum")),
  ("thm_ordinal_power_of_product", checked_class_law "a^(b c) = (a^b)^c" (Mktd1Reader.theorem "thm_ordinal_power_of_product")),
  ("thm_ordinal_power_is_limit", checked_class_law "a^b is a limit if a > 1 and b > 0 is a limit" (Mktd1Reader.theorem "thm_ordinal_power_is_limit")),
  ("thm_class_injects_into_sum", checked_class_law "A injects into A + B" (Mktd1Reader.theorem "thm_class_injects_into_sum")),
  ("thm_union_injects_into_sum", checked_class_law "The union of two classes injects into their disjoint sum" (Mktd1Reader.theorem "thm_union_injects_into_sum")),
  ("thm_class_product_distributive", checked_class_law "Multiplication of cardinalities distributes over addition" (Mktd1Reader.theorem "thm_class_product_distributive")),
  ("thm_universal_class_is_tight", checked_class_law "The universal class is tight" (Mktd1Reader.theorem "thm_universal_class_is_tight")),
  ("thm_m_bisimulation", checked_class_law "Coinduction: a bisimulation on an M-type relates only equal trees" (Mktd1Reader.theorem "thm_m_bisimulation")),
  ("thm_w_type_recursion", checked_class_law "Recursion on a W-type: every algebra has a homomorphism from the W-type" (Mktd1Reader.theorem "thm_w_type_recursion")),
  ("thm_w_type_recursion_unique", checked_class_law "Uniqueness of recursion on a W-type" (Mktd1Reader.theorem "thm_w_type_recursion_unique")),
  ("thm_m_corecursion", checked_class_law "Existence of corecursion into an M-type whose fibres are sets" (Mktd1Reader.theorem "thm_m_corecursion")),
  ("thm_m_corecursion_unique", checked_class_law "Uniqueness of corecursion into an M-type" (Mktd1Reader.theorem "thm_m_corecursion_unique")),
  ("thm_set1_singleton", checked_class_law "The ordinal one is the singleton of the empty set" thm_set1_singleton),
  ("thm_set2_pair", checked_class_law "The ordinal two is the pair of zero and one" thm_set2_pair),
  ("thm_numeral_tags_distinct", checked_class_law "The three Dunaev pair tags are pairwise distinct" (Mktd1Reader.theorem "thm_numeral_tags_distinct")),
  ("thm_union",                     union_thm_entry),
  ("rul_omnis",                     omnis_rul_entry),
  ("axm_global_choice",              global_choice_axm_entry),
  ("axm_class_epsilon",              class_epsilon_axm_entry),
  ("axm_sigma", let_subst_axm_entry ("Explicit substitution in a formula", LetSubst.thm_sigma_example,
     "Pedestal rule SigmaAx (PSigmaAx_prf). There is one axiom for each object-level formula " ^ g_greek_small_phi ^ ", object-level class t and variable x: " ^ g_greek_small_phi ^ " with the explicit substitution of t for x is equivalent to the formula that the substitution gives. The rule computes this formula and refuses a substitution that would capture a variable. The entry shows the instance with x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ " and the empty class.")),
  ("axm_sigma_class", let_subst_axm_entry ("Explicit substitution in a class term", LetSubst.thm_sigma_class_example,
     "Pedestal rule SigmaClassAx (PSigmaClassAx_prf). There is one axiom for all object-level classes A and t and each variable x: A with the explicit substitution of t for x is equal to the class that the substitution gives. The rule computes this class and refuses a substitution that would capture a variable. The entry shows the instance with {x} and the empty class.")),
  ("axm_zeta", let_subst_axm_entry ("Let-binding in a formula", Thm.ZetaAx_closed GlobVar.vx GlobVar.vt,
     "Pedestal rule ZetaAx, for all distinct names of the bound variables x and t: a let-binding in a formula says that some class x is equal to t and satisfies the formula.")),
  ("axm_zeta_class", let_subst_axm_entry ("Let-binding in a class term", LetSubst.thm_zeta_class_example,
     "Pedestal rule ZetaClassAx (PZetaClassAx_prf). There is one axiom for all object-level classes A and t and each variable x that is not free in t: the class A with x bound to t has as members the sets z that are in A for some x equal to t. The entry shows the instance with {x} and the empty class.")),
  ("axm_enc_bot", enc_axm_entry ("bot", "", [], "falsity")),
  ("axm_enc_top", enc_axm_entry ("top", "", [], "truth")),
  ("axm_enc_neg", enc_axm_entry ("neg", "", [], "a negation")),
  ("axm_enc_impl", enc_axm_entry ("impl", "", [], "an implication")),
  ("axm_enc_and", enc_axm_entry ("and", "2", [], "a conjunction of two formulas")),
  ("axm_enc_and_empty", enc_axm_entry ("and_empty", "", [], "the conjunction of no formulas")),
  ("axm_enc_or", enc_axm_entry ("or", "2", [], "a disjunction of two formulas")),
  ("axm_enc_or_empty", enc_axm_entry ("or_empty", "", [], "the disjunction of no formulas")),
  ("axm_enc_iff", enc_axm_entry ("iff", "", [], "an equivalence")),
  ("axm_enc_in", enc_axm_entry ("in", "", [], "a membership formula")),
  ("axm_enc_variable", enc_axm_entry ("variable", "", [GlobVar.vx], "a class variable")),
  ("axm_enc_formula_variable", enc_axm_entry ("formula_variable", "", [GlobVar.vx], "a formula variable")),
  ("axm_enc_forall", enc_axm_entry ("forall", "", [GlobVar.vx], "a universal quantification")),
  ("axm_enc_exists", enc_axm_entry ("exists", "", [GlobVar.vx], "an existential quantification")),
  ("axm_enc_comprehension", enc_axm_entry ("comprehension", "", [GlobVar.vx], "a class comprehension")),
  ("axm_enc_set_epsilon", enc_axm_entry ("set_epsilon", "", [GlobVar.vx], "a choice term among sets")),
  ("axm_enc_class_epsilon", enc_axm_entry ("class_epsilon", "", [GlobVar.vx], "a choice term among classes")),
  ("axm_enc_operator", enc_axm_entry ("operator", "def_power_class", [], "a defined class operator")),
  ("axm_enc_predicate", enc_axm_entry ("predicate", "def_subclass", [], "a defined predicate")),
  ("axm_enc_class_binder", enc_axm_entry ("class_binder", "def_description_binder", [GlobVar.vx], "a defined class binder")),
  ("axm_enc_formula_binder", enc_axm_entry ("formula_binder", "def_exists_unique_binder", [GlobVar.vx], "a defined formula binder")),
  ("axm_enc_class_conditional", enc_axm_entry ("class_conditional", "", [], "a conditional between classes")),
  ("axm_enc_formula_conditional", enc_axm_entry ("formula_conditional", "", [], "a conditional between formulas")),
  ("axm_enc_class_substitution", enc_axm_entry ("class_substitution", "class", [GlobVar.vx], "an explicit substitution in a class term")),
  ("axm_enc_formula_substitution", enc_axm_entry ("formula_substitution", "class", [GlobVar.vx], "an explicit substitution in a formula")),
  ("axm_enc_class_let", enc_axm_entry ("class_let", "class", [GlobVar.vx], "a let-binding in a class term")),
  ("axm_enc_formula_let", enc_axm_entry ("formula_let", "class", [GlobVar.vx], "a let-binding in a formula")),
  ("thm_code_of_variable_x", checked_class_law "The code of a variable, written out" thm_code_of_variable_x),
  ("thm_code_of_no_self_member", checked_class_law "The code of a formula with a binder, by the code of its variable" thm_code_of_no_self_member),
  ("thm_code_of_no_self_member_is_formula_code", checked_class_law "The code of a formula with a binder is a member of FormulaCodes" thm_code_of_no_self_member_is_formula_code),
  ("thm_forall_at_class", checked_class_law "What holds for all classes holds at a given class" thm_forall_at_class),
  ("thm_class_comprehension_at_class", checked_class_law "Class comprehension at an arbitrary class" thm_class_comprehension_at_class),
  ("thm_exists_via_epsilon", checked_class_law "Existential quantifier over sets through epsilon" thm_exists_via_epsilon),
  ("thm_forall_via_epsilon", checked_class_law "Universal quantifier over sets through epsilon" thm_forall_via_epsilon),
  ("thm_exists_via_class_epsilon", checked_class_law "Existential quantifier over classes through the class epsilon" thm_exists_via_class_epsilon),
  ("thm_forall_via_class_epsilon", checked_class_law "Universal quantifier over classes through the class epsilon" thm_forall_via_class_epsilon),
  ("rul_in_t",                       in_t_rul_entry),
  ("def_description_binder",         description_binder_rul_entry),
  ("def_recursion_law",              recursion_law_def_entry),
  ("def_successor",                  successor_def_entry),
  ("def_set0",                       set0_def_entry),
  ("def_set1",                       set1_def_entry),
  ("def_set2",                       set2_def_entry),
  ("def_family_equality_over", family_equality_over_def_entry),
  ("def_family_equality",            family_equality_def_entry),
  ("def_family_membership_over", family_membership_over_def_entry),
  ("def_family_membership",          family_membership_def_entry),
  ("def_graph_agreement",            graph_agreement_def_entry),
  ("def_recursion_solution",         recursion_solution_def_entry),
  ("def_m_coalgebra_hom",            m_coalgebra_hom_def_entry),
  ("def_w_recursion_law",            w_recursion_law_def_entry),
  ("def_w_algebra_hom",              w_algebra_hom_def_entry),
  ("def_aleph_sequence",             aleph_sequence_def_entry),
  ("def_inaccessible",               inaccessible_def_entry),
  ("def_one_bit_longer", one_bit_longer_def_entry),
  ("def_name_closed", name_closed_def_entry),
  ("def_name_codes", name_codes_def_entry),
  ("def_variable_codes", variable_codes_def_entry),
  ("def_unary_closed", unary_closed_def_entry),
  ("def_binary_closed", binary_closed_def_entry),
  ("def_ternary_closed", ternary_closed_def_entry),
  ("def_connective_closed", connective_closed_def_entry),
  ("def_atom_closed", atom_closed_def_entry),
  ("def_list_closed", list_closed_def_entry),
  ("def_formula_binder_closed", formula_binder_closed_def_entry),
  ("def_term_binder_closed", term_binder_closed_def_entry),
  ("def_syntax_closed", syntax_closed_def_entry),
  ("def_term_codes", term_codes_def_entry),
  ("def_formula_codes", formula_codes_def_entry),
  ("def_argument_codes", argument_codes_def_entry),
  ("def_other_name_closed", other_name_closed_def_entry),
  ("def_not_free_binder_closed", not_free_binder_closed_def_entry),
  ("def_not_free_named_binder_closed", not_free_named_binder_closed_def_entry),
  ("def_not_free_binding_closed", not_free_binding_closed_def_entry),
  ("def_not_free_formula_binder_closed", not_free_formula_binder_closed_def_entry),
  ("def_not_free_term_binder_closed", not_free_term_binder_closed_def_entry),
  ("def_not_free_closed", not_free_closed_def_entry),
  ("def_not_free_codes", not_free_codes_def_entry),
  ("def_related_in", related_in_def_entry),
  ("def_tagged_related", tagged_related_def_entry),
  ("def_nullary_compatible", nullary_compatible_def_entry),
  ("def_unary_compatible", unary_compatible_def_entry),
  ("def_binary_compatible", binary_compatible_def_entry),
  ("def_ternary_compatible", ternary_compatible_def_entry),
  ("def_connective_compatible", connective_compatible_def_entry),
  ("def_variable_substitution", variable_substitution_def_entry),
  ("def_symbol_compatible", symbol_compatible_def_entry),
  ("def_list_compatible", list_compatible_def_entry),
  ("def_scope_substitution", scope_substitution_def_entry),
  ("def_binder_compatible", binder_compatible_def_entry),
  ("def_named_binder_compatible", named_binder_compatible_def_entry),
  ("def_binding_compatible", binding_compatible_def_entry),
  ("def_formula_binder_compatible", formula_binder_compatible_def_entry),
  ("def_term_binder_compatible", term_binder_compatible_def_entry),
  ("def_substitution_closed", substitution_closed_def_entry),
  ("def_substitution_pairs", substitution_pairs_def_entry),
  ("def_context_closed", context_closed_def_entry),
  ("def_context_codes", context_codes_def_entry),
  ("def_sequent_codes", sequent_codes_def_entry),
  ("def_context_member_closed", context_member_closed_def_entry),
  ("def_context_member_pairs", context_member_pairs_def_entry),
  ("def_context_inclusion", context_inclusion_def_entry),
  ("def_implication_code", implication_code_def_entry),
  ("def_assumption_rule", assumption_rule_def_entry),
  ("def_inclusion_rule", inclusion_rule_def_entry),
  ("def_detachment_rule", detachment_rule_def_entry),
  ("def_discharge_rule", discharge_rule_def_entry),
  ("def_propositional_rules", propositional_rules_def_entry),
  ("def_universal_code", universal_code_def_entry),
  ("def_existential_code", existential_code_def_entry),
  ("def_not_free_in_context", not_free_in_context_def_entry),
  ("def_term_instance", term_instance_def_entry),
  ("def_fresh_instance", fresh_instance_def_entry),
  ("def_instance_rule", instance_rule_def_entry),
  ("def_generalization_rule", generalization_rule_def_entry),
  ("def_witness_rule", witness_rule_def_entry),
  ("def_choice_of_name_rule", choice_of_name_rule_def_entry),
  ("def_quantifier_rules", quantifier_rules_def_entry),
  ("def_negation_code", negation_code_def_entry),
  ("def_conjunction_code", conjunction_code_def_entry),
  ("def_empty_conjunction_code", empty_conjunction_code_def_entry),
  ("def_disjunction_code", disjunction_code_def_entry),
  ("def_empty_disjunction_code", empty_disjunction_code_def_entry),
  ("def_biconditional_code", biconditional_code_def_entry),
  ("def_falsity_code", falsity_code_def_entry),
  ("def_truth_code", truth_code_def_entry),
  ("def_implication_axiom", implication_axiom_def_entry),
  ("def_conjunction_axiom", conjunction_axiom_def_entry),
  ("def_disjunction_axiom", disjunction_axiom_def_entry),
  ("def_negation_axiom", negation_axiom_def_entry),
  ("def_biconditional_axiom", biconditional_axiom_def_entry),
  ("def_propositional_axiom", propositional_axiom_def_entry),
  ("def_sethood_name", sethood_name_def_entry),
  ("def_equality_name", equality_name_def_entry),
  ("def_at_most_one_name", at_most_one_name_def_entry),
  ("def_exists_unique_name", exists_unique_name_def_entry),
  ("def_description_name", description_name_def_entry),
  ("def_variable_code", variable_code_def_entry),
  ("def_membership_code", membership_code_def_entry),
  ("def_sethood_code", sethood_code_def_entry),
  ("def_equality_code", equality_code_def_entry),
  ("def_comprehension_code", comprehension_code_def_entry),
  ("def_epsilon_code", epsilon_code_def_entry),
  ("def_class_epsilon_code", class_epsilon_code_def_entry),
  ("def_formula_substitution_code", formula_substitution_code_def_entry),
  ("def_term_substitution_code", term_substitution_code_def_entry),
  ("def_formula_let_code", formula_let_code_def_entry),
  ("def_term_let_code", term_let_code_def_entry),
  ("def_conditional_code", conditional_code_def_entry),
  ("def_at_most_one_code", at_most_one_code_def_entry),
  ("def_exists_unique_code", exists_unique_code_def_entry),
  ("def_description_code", description_code_def_entry),
  ("def_fresh_for_terms", fresh_for_terms_def_entry),
  ("def_comprehension_axiom", comprehension_axiom_def_entry),
  ("def_choice_axiom", choice_axiom_def_entry),
  ("def_formula_substitution_axiom", formula_substitution_axiom_def_entry),
  ("def_term_substitution_axiom", term_substitution_axiom_def_entry),
  ("def_formula_let_axiom", formula_let_axiom_def_entry),
  ("def_term_let_axiom", term_let_axiom_def_entry),
  ("def_conditional_axiom", conditional_axiom_def_entry),
  ("def_at_most_one_axiom", at_most_one_axiom_def_entry),
  ("def_exists_unique_axiom", exists_unique_axiom_def_entry),
  ("def_description_axiom", description_axiom_def_entry),
  ("def_logical_axiom", logical_axiom_def_entry),
  ("def_axiom_rule", axiom_rule_def_entry),
  ("def_derivation_rules", derivation_rules_def_entry),
  ("def_derivable_sequents", derivable_sequents_def_entry),
  ("def_provable", provable_def_entry),
  ("def_empty_set_code", empty_set_code_def_entry),
  ("def_numeral_code", numeral_code_def_entry),
  ("def_pair_code", pair_code_def_entry),
  ("def_numeral_codes_1_to_6", numeral_codes_1_to_6_def_entry),
  ("def_numeral_codes_7_to_11", numeral_codes_7_to_11_def_entry),
  ("def_numeral_codes_12_to_16", numeral_codes_12_to_16_def_entry),
  ("def_numeral_codes_17_to_21", numeral_codes_17_to_21_def_entry),
  ("def_numeral_codes_22_to_26", numeral_codes_22_to_26_def_entry),
  ("def_code_term_closed", code_term_closed_def_entry),
  ("def_code_term_pairs", code_term_pairs_def_entry),
  ("def_code_image", named_definition "Image of a code under a substitution" (PedestalDefinitions.lookup_cert "def_code_image")),
  ("def_name_codes_code", name_codes_code_def_entry),
  ("def_variable_codes_code", variable_codes_code_def_entry),
  ("def_term_codes_code", term_codes_code_def_entry),
  ("def_formula_codes_code", formula_codes_code_def_entry),
  ("def_argument_codes_code", argument_codes_code_def_entry),
  ("def_one_bit_longer_code", one_bit_longer_code_def_entry),
  ("def_closed_term_code", closed_term_code_def_entry),
  ("def_inclusion_code", inclusion_code_def_entry),
  ("def_pair_step_code", pair_step_code_def_entry),
  ("def_unary_step_code", unary_step_code_def_entry),
  ("def_binary_step_code", binary_step_code_def_entry),
  ("def_ternary_step_at_code", ternary_step_at_code_def_entry),
  ("def_derives_ternary_step", derives_ternary_step_def_entry),
  ("def_ternary_step_code", ternary_step_code_def_entry),
  ("def_bit_step_code", bit_step_code_def_entry),
  ("def_derives_member", derives_member_def_entry),
  ("def_derives_name_steps", derives_name_steps_def_entry),
  ("def_derives_variable_steps", derives_variable_steps_def_entry),
  ("def_derives_negation_steps", derives_negation_steps_def_entry),
  ("def_derives_connective_steps", derives_connective_steps_def_entry),
  ("def_derives_quantifier_steps", derives_quantifier_steps_def_entry),
  ("def_derives_predicate_steps", derives_predicate_steps_def_entry),
  ("def_derives_formula_binding_steps", derives_formula_binding_steps_def_entry),
  ("def_derives_comprehension_steps", derives_comprehension_steps_def_entry),
  ("def_derives_operator_steps", derives_operator_steps_def_entry),
  ("def_derives_term_binding_steps", derives_term_binding_steps_def_entry),
  ("def_derives_argument_steps", derives_argument_steps_def_entry),
  ("def_derives_syntax_steps", derives_syntax_steps_def_entry),
  ("def_bit_list_closed", bit_list_closed_def_entry),
  ("def_bit_lists", bit_lists_def_entry),
  ("def_pair_not_empty_code", pair_not_empty_code_def_entry),
  ("def_empty_not_pair_code", empty_not_pair_code_def_entry),
  ("def_first_parts_differ_code", first_parts_differ_code_def_entry),
  ("def_second_parts_differ_code", second_parts_differ_code_def_entry),
  ("def_derives_pair_facts", derives_pair_facts_def_entry),
  ("def_derives_unequal", derives_unequal_def_entry),
  ("def_maps_into",                  maps_into_def_entry),
  ("def_total_on",                   total_on_def_entry),
  ("def_single_valued",              single_valued_def_entry),
  ("def_approximation_on",           approximation_on_def_entry),
  ("thm_simple_conditional_false",   simple_if_false_entry),
  ("thm_dependent_conditional_false", if_dep_false_entry),

  (* Section 4: Metalogical Laws *)
  ("stm_meta_conecessitation",       conecessitation_stm_entry),
  ("def_at_most_one_binder",           uniq_def_entry),
  ("def_exists_unique_binder",        exis_uniq_def_entry),
  ("def_reduced_var_subst",           reduced_var_subst_def_entry),
  ("thm_reduced_var_subst_laws",       reduced_var_subst_laws_thm_entry),

  (* Section 5: Incompleteness-Related Statements *)
  ("thm_loeb", commented_class_law (s_loeb ^ "'s theorem") (loeb_comment "It is a theorem about codes of formulas, not about Holds.") thm_loeb),
  ("thm_second_incompleteness", commented_class_law (s_goedel ^ "'s second incompleteness theorem") (loeb_comment "It is the case of falsity in thm_loeb.") thm_second_incompleteness)
]
(* def_set3, def_set4, ...: the numerals that only the codes of syntax use *)
@ List.map numeral_def_entry (List.tabulate (List.length numeral_certs - 3, fn i => i + 3))
(* def_bit_0, def_bit_1, def_bits_00, ..., def_bits_11, def_bits_0000, ..., def_bits_1111 *)
@ List.concat (List.map (fn (count, certs) => List.tabulate (length certs, fn k => bits_def_entry (count, k, List.nth (certs, k))))
                 [(1, bit_certs), (2, two_bits_certs), (4, bits_certs)]);

(* [WHY] An entry name is lowercase snake_case starting with the prefix of its kind: axm_ axiom,
   def_ definition, thm_ theorem, rul_ inference rule, stm_ statement without a pedestal rule
   (EntryProofs.check_all enforces it). *)

fun lookup_entry_by_name (target: string) : (unit -> Entry) =
  let
    fun find [] = raise Fail ("Unknown pedestal entry name in order txt file: " ^ target)
      | find ((nm, ef) :: rest) =
          if nm = target then ef else find rest
  in
    find entry_registry
  end;

fun trim_order_line (s: string) : string =
  let
    fun is_ws c = (c = #" " orelse c = #"\t" orelse c = #"\r" orelse c = #"\n")
    fun drop_ws [] = []
      | drop_ws (c :: cs) = if is_ws c then drop_ws cs else c :: cs
    val cs1 = drop_ws (String.explode s)
    val cs2 = List.rev (drop_ws (List.rev cs1))
  in
    String.implode cs2
  end;

fun read_entry_order_file (fname: string) : string list =
  let
    val candidates = [
      "mktd1/library/" ^ fname,
      "program/mktd1/library/" ^ fname,
      "../program/mktd1/library/" ^ fname
    ]
    fun try_open [] = raise Fail ("Cannot open entry order file: " ^ fname)
      | try_open (p :: ps) =
          (let
             val ins = TextIO.openIn p
             val content = TextIO.inputAll ins
             val _ = TextIO.closeIn ins
           in
             content
           end) handle _ => try_open ps
    val raw = try_open candidates
    val lines = String.tokens (fn c => c = #"\n") raw
    val cleaned = List.map trim_order_line lines
  in
    List.filter (fn l => l <> "" andalso not (String.isPrefix "#" l)) cleaned
  end;

fun load_named_section_entries (fname: string) : (string * (unit -> Entry)) list =
  let
    val names = read_entry_order_file fname
  in
    List.map (fn nm => (nm, lookup_entry_by_name nm)) names
  end;

fun allPropNamedEntriesU () : (string * (unit -> Entry)) list =
  load_named_section_entries "order_sec1.txt";

fun allPredNamedEntriesU () : (string * (unit -> Entry)) list =
  load_named_section_entries "order_sec2.txt";

fun allClassNamedEntriesU () : (string * (unit -> Entry)) list =
  load_named_section_entries "order_sec3.txt";

fun allMetaNamedEntriesU () : (string * (unit -> Entry)) list =
  load_named_section_entries "order_sec4.txt";

fun allIncompletenessNamedEntriesU () : (string * (unit -> Entry)) list =
  load_named_section_entries "order_sec5.txt";

fun allPropEntriesU () : (unit -> Entry) list =
  List.map #2 (allPropNamedEntriesU ());

fun allPredEntriesU () : (unit -> Entry) list =
  List.map #2 (allPredNamedEntriesU ());

fun allClassEntriesU () : (unit -> Entry) list =
  List.map #2 (allClassNamedEntriesU ());

fun allMetaEntriesU () : (unit -> Entry) list =
  List.map #2 (allMetaNamedEntriesU ());

fun allIncompletenessEntriesU () : (unit -> Entry) list =
  List.map #2 (allIncompletenessNamedEntriesU ());
    

