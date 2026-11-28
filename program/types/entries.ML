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
  field_opt_comment = SOME "Conjunction Introduction (\226\159\166\240\157\155\130\226\159\167 \226\128\148\226\134\146 (\226\159\166\240\157\155\131\226\159\167 \226\128\148\226\134\146 (\226\159\166\240\157\155\130\226\159\167 \226\136\167 \226\159\166\240\157\155\131\226\159\167))). Paired in the kernel with the biconditional equivalence definition DefIff (PIffDef_prf in 05_rules.ML: (((\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130)) \226\128\148\226\134\146 (\240\157\155\130 \226\159\183 \240\157\155\131)) \226\136\167 ((\240\157\155\130 \226\159\183 \240\157\155\131) \226\128\148\226\134\146 ((\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130)))).",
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
  field_opt_comment = SOME "Negation Elimination (Contradiction to Bottom): (\194\172\226\159\166\240\157\155\130\226\159\167) \226\128\148\226\134\146 (\226\159\166\240\157\155\130\226\159\167 \226\128\148\226\134\146 \226\138\165).",
  field_cmd         = Unit_id
});



fun A10_axm_entry () : Entry = (
{
  field_title       = "A10",
  field_yty         = YAxm,
  field_data        = DFm (A10_axm_fm),
  field_opt_comment = SOME "Negation Introduction (Reductio Ad Absurdum): (\226\159\166\240\157\155\130\226\159\167 \226\128\148\226\134\146 \226\159\166\240\157\155\131\226\159\167) \226\128\148\226\134\146 ((\226\159\166\240\157\155\130\226\159\167 \226\128\148\226\134\146 \194\172\226\159\166\240\157\155\131\226\159\167) \226\128\148\226\134\146 \194\172\226\159\166\240\157\155\130\226\159\167).",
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
  field_opt_comment = SOME ("Verum / Truth Introduction Axiom (" ^ sDerives ^ " " ^ sTop ^ ")."),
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

fun iff_def_entry () : Entry =
{
  field_title       = "Logical bi-implication (equivalence) connective",
  field_yty         = YDef,
  field_data        = DFm (iff_def_fm),
  field_opt_comment = SOME "Conservative propositional definition (DefIff, PIffDef_prf in 05_rules.ML): defines logical bi-implication (\226\159\166\240\157\155\130\226\159\167 \226\159\183 \226\159\166\240\157\155\131\226\159\167) as the conjunction of mutual implications ((\226\159\166\240\157\155\130\226\159\167 \226\128\148\226\134\146 \226\159\166\240\157\155\131\226\159\167) \226\136\167 (\226\159\166\240\157\155\131\226\159\167 \226\128\148\226\134\146 \226\159\166\240\157\155\130\226\159\167)).",
  field_cmd         = Unit_id
};

(*** 2) Predicate logic ***)

fun D1_axm_entry () : Entry =
{
  field_title       = "Discourse domain is non-empty (admissible)",
  field_yty         = YAxm,
  field_data        = DFm (D1_axm_fm),
  field_opt_comment = SOME "Admissible axiom: retained as an axiom for structural clarity, though derivable in the kernel from 1.13 AxmPropVerum (\226\138\164) and 2.03 RulExistsInstantiation (Exists Introduction) using a free class variable K : Class (or constant \226\136\133 : Class) as witness.",
  field_cmd         = Unit_id
};



fun FI_rul_entry () : Entry =
{
  field_title       = "Forall Instantiation",
  field_yty         = YRul,
  field_data        = DRul (FI_rul),
  field_opt_comment = SOME "Inference rule schema (0-premise Hilbert-style axiom schema) of Universal Instantiation ((\226\136\128(x:X)\240\157\155\151) \226\128\148\226\134\146 \240\157\155\151[t/x], i.e., ((forall (x:X) phi) -> phi[t/x])) with substitution side condition Fm.FFI((t:X.Expression), x, \240\157\155\151).",
  field_cmd         = Unit_id
};



fun EI_rul_entry () : Entry =
{
  field_title       = "Exists Introduction",
  field_yty         = YRul,
  field_data        = DRul (EI_rul),
  field_opt_comment = SOME "Inference rule schema (0-premise Hilbert-style axiom schema) of Existential Introduction (\240\157\155\151[t/x] \226\128\148\226\134\146 (\226\136\131(x:X)\240\157\155\151), i.e., (phi[t/x] -> (exists (x:X) phi))) with substitution side condition Fm.FFI((t:X.Expression), x, \240\157\155\151). Dual to Universal Instantiation.",
  field_cmd         = Unit_id
};



fun FA_rul_entry () : Entry =
{
  field_title       = "Forall Abstraction",
  field_yty         = YRul,
  field_data        = DRul (FA_rul),
  field_opt_comment = SOME "Inference rule schema of Universal Abstraction (Bernays' first quantifier rule, specialized to theorem derivations with empty undischarged context \206\147 = []): from \226\138\162 \240\157\155\131 \226\128\148\226\134\146 \240\157\155\130 infer \226\138\162 \240\157\155\131 \226\128\148\226\134\146 \226\136\128(x:X)\240\157\155\130, with formula freshness side condition NFV(X, x, \240\157\155\131) (x not free in \240\157\155\131). Under non-empty contexts \206\147, the kernel rule PForaR_prf additionally enforces \194\172Ctx.IFV(x, \206\147).",
  field_cmd         = Unit_id
};



fun EA_rul_entry () : Entry =
{
  field_title       = "Exists Abstraction",
  field_yty         = YRul,
  field_data        = DRul (EA_rul),
  field_opt_comment = SOME "Inference rule schema of Existential Elimination (Bernays' second quantifier rule, specialized to theorem derivations with empty undischarged context \206\147 = []): from \226\138\162 \240\157\155\130 \226\128\148\226\134\146 \240\157\155\131 infer \226\138\162 (\226\136\131(x:X)\240\157\155\130) \226\128\148\226\134\146 \240\157\155\131, with formula freshness side condition NFV(X, x, \240\157\155\131) (x not free in \240\157\155\131). Under non-empty contexts \206\147, the kernel rule PExisL_prf additionally enforces \194\172Ctx.IFV(x, \206\147).",
  field_cmd         = Unit_id
};

fun Generalisation_rul_entry () : Entry =
{
  field_title       = (
      "Generalisation (admissible rule)"
    ),
  field_yty         = YRul,
  field_data        = DRul (Generalisation_rul),
  field_opt_comment = SOME "Admissible theorem-level inference rule schema of Generalisation (specialized to empty undischarged hypothesis context \206\147 = [], where \194\172Ctx.IFV(x, []) holds vacuously): from theorem \226\138\162 \240\157\155\130 infer \226\138\162 \226\136\128(x:X)\240\157\155\130 (derivable from 1.13 AxmPropVerum and 2.04 RulForallAbstraction with \240\157\155\131 := \226\138\164). For derivations under arbitrary contexts \206\147, see 4.02 AxmMetaGeneralisation, which explicitly requires the context freshness side condition \194\172Ctx.IFV(v, \206\147).",
  field_cmd         = Unit_id
};



(*** 3) Set/class-theoretic foundations of mathematics ***)

(**
fun class_comprehension_rul_entry1 () : Entry =
{
  field_title       = "Class comprehension",
  field_yty         = YRul,
  field_data        = DShow ( ? class_comprehension_rul_show),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};
**)

fun class_comprehension_rul_entry2 () : Entry =
{
  field_title       = "Class comprehension",
  field_yty         = YRul,
  field_data        = DRul (class_comprehension_rul),
  field_opt_comment = SOME ("Impredicative (Morse-Kelley): \240\157\155\151 may quantify over classes. Inside {x | \240\157\155\151} the binder x binds the x of \240\157\155\151; the x on the left of \226\136\136 and in (x set) is free. For a class term k that is free for x in \240\157\155\151, 4.06 gives the instance (k \226\136\136 {x | \240\157\155\151}) \226\159\183 ((k set) \226\136\167 (let x = k in \240\157\155\151))."),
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
  field_opt_comment = SOME "Standard conservative definition defining predicate (X set) \226\159\183 \226\136\131(Y:Class)(X \226\136\136 Y) (certified via KernelDefinitions :> KERNEL_DEFINITIONS). By the Conservativity Theorem for first-order logic, introducing a new predicate symbol via an explicit biconditional with no extra free variables on the right-hand side yields a conservative extension.",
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
  field_opt_comment = SOME "Derived theorem in MKTD1 from DefSubclass, DefEmptySet, and AxmPropExFalso; checked in MKTD2 as thm_26_emptyset_is_subclass and thm_95_emptyset_subset_all.",
  field_cmd         = Unit_id
};



fun left_in_sound_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Membership respects equality in right argument (container class)"
      )
      ^ " (admissible)"
    ),
  field_yty         = YAxm,
  field_data        = DFm (left_in_sound_axm_fm),
  field_opt_comment = SOME "Admissible axiom: retained as a primitive kernel axiom (PLeftInSoundAx_prf, converse of 3.10 ThmExtensionality), though derivable from the kernel's class equality definition DefClassEq (EqDef: X = Y \226\159\183 (X \226\138\134 Y \226\136\167 Y \226\138\134 X)) and 3.06 DefSubclass. (Note: the historical identifier AxmLeftInSound refers to X = Y appearing on the left of the implication arrow \226\128\148\226\134\146, whereas in the membership literals z \226\136\136 X and z \226\136\136 Y the equal classes X and Y stand in the right/container argument position.)",
  field_cmd         = Unit_id
};



fun right_in_sound_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Membership respects equality in left argument (element)"
      )
    ),
  field_yty         = YAxm,
  field_data        = DFm (right_in_sound_axm_fm),
  field_opt_comment = SOME "Element-position Leibniz congruence axiom for membership (PRightInSoundAx_prf): if X = Y, then X and Y belong to the same container classes W (X \226\136\136 W \226\159\183 Y \226\136\136 W). (Note: the historical identifier AxmRightInSound and its dual 3.08 AxmLeftInSound use the opposite left/right naming convention from the argument position of \226\136\136 in the title.)",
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
  field_opt_comment = SOME "Class Extensionality: \226\136\128(X:Class)\226\136\128(Y:Class)((\226\136\128(z:Class)((z \226\136\136 X) \226\159\183 (z \226\136\136 Y))) \226\128\148\226\134\146 (X = Y)). Paired in the kernel with the conservative class-equality definition DefClassEq (EqDef / def_classeq_cert in 06_definitions.ML: \226\136\128(A:Class)\226\136\128(B:Class)((A = B) \226\159\183 ((A \226\138\134 B) \226\136\167 (B \226\138\134 A)))), which combines 3.10 ThmExtensionality with its converse 3.08 AxmLeftInSound via 3.06 DefSubclass.",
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
  field_yty         = YThm(**YAxm**),
  field_data        = DFm (intensionality_axm_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_11_intensionality : Thm; historical anchor identifier ThmIntensionality retained for link stability): if X and Y are sets and belong to the same classes W, instantiating W with the singleton comprehension class { u : Class | u = X } yields Y = X and hence X = Y.",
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
  field_opt_comment = SOME "Power-set sethood axiom (PPowSetAx_prf: \226\136\128(A:Class)((A set) \226\128\148\226\134\146 (\240\157\146\171(A) set))). Paired in the kernel with the conservative powerclass definition 3.99 DefPowerClass (PowClassDef / def_power_class_cert in 06_definitions.ML: \226\136\128(K:Class)(\240\157\146\171(K) = { x : Class | x \226\138\134 K })).",
  field_cmd         = Unit_id
};

fun power_class_def_entry () : Entry =
{
  field_title       = "Powerclass operator",
  field_yty         = YDef,
  field_data        = DFm (power_class_def_fm),
  field_opt_comment = SOME "Conservative class-operator definition (DefPowerClass, def_power_class_cert in 06_definitions.ML, PKernelDef_prf): defines the powerclass \240\157\146\171(K) = { x : Class | x \226\138\134 K } of any class K as the comprehension class of all set subclasses of K. Paired with the power-set sethood axiom 3.13 AxmExponent (\226\136\128(X:Class)((X set) \226\128\148\226\134\146 (\240\157\146\171(X) set))).",
  field_cmd         = Unit_id
};




fun regularity_axm_entry () : Entry =
{
  field_title       = (
        (strquote
          "\226\136\136-induction"
        )
      ^ " (Obelisk's form of regularity: any class containing its powerclass contains all sets)"
    ),
  field_yty         = YAxm,
  field_data        = DFm (regularity_axm_fm),
  field_opt_comment = SOME "Kernel Form (Cumulative \240\157\146\171-Induction): \226\136\128(X:Class)((\240\157\146\171(X) \226\138\134 X) \226\128\148\226\134\146 (V \226\138\134 X)) (with the immediate corollary that V is the only subclass of V equal to its powerclass). Classically equivalent (via X = V \\ A) to the textbook \226\136\136-minimal-element Regularity / Foundation formulation \226\136\128(A:Class)((A \226\137\160 \226\136\133) \226\128\148\226\134\146 \226\136\131(x:Class)((x \226\136\136 A) \226\136\167 ((x \226\136\169 A) = \226\136\133))).",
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
  field_opt_comment = SOME "Kernel proof term (thm_on_is_ordinal and thm_on_is_transitive : Thm); combined with thm_not_in_self, this directly yields the Burali-Forti properness theorem (thm_burali_forti_on_proper : Proper(On)).",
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
      "IF-THEN-ELSE-FI (Class conditional with NFV side condition and context turnstile)"
    ),
  field_yty         = YDef,
  field_data        = DFm (class_if_then_else_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


fun simple_if_then_else_def_entry () : Entry =
{
  field_title       = (
      "simple_if (polymorphic non-dependent conditional over Type)"
    ),
  field_yty         = YDef,
  field_data        = DShow (simple_if_then_else_def_entry_show),
  field_opt_comment = SOME "Ambient metalogical / type-theoretic non-dependent conditional schema over Type (bridging MKTD1's metalevel sort hierarchy with MKTD2-theory's typed function space; in the object-level class language of MKTD1-theory, see 3.22 DefClassConditional IF \240\157\155\151 THEN A ELSE B FI and the kernel AST evaluation certificate def_simple_conditional_cert).",
  field_cmd         = Unit_id
};



fun if_dep_def_entry () : Entry =
{
  field_title       = (
      sIfDep ^ " (dependent conditional over (Bool \226\134\146 Type))"
    ),
  field_yty         = YDef,
  field_data        = DShow (if_dep_def_entry_show),
  field_opt_comment = SOME "Ambient metalogical / type-theoretic dependent conditional schema over (Bool \226\134\146 Type) (bridging MKTD1's metalevel sort hierarchy with MKTD2-theory's dependent product \206\160(b:Bool); in the object-level class language of MKTD1-theory, see 3.22 DefClassConditional and the kernel AST evaluation certificate def_dependent_conditional_cert).",
  field_cmd         = Unit_id
};

val dependent_if_then_else_def_entry = if_dep_def_entry;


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
  (**("Is singleton"
      (strquote "Is set-valued")^" predicate"
    )*)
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

(**injective**)

fun injective_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is an injective class-function")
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
  field_title       = (
      "Evaluation of "
      ^ (strquote "Family Value")
      ^ " via semi-singleton subsets"
    ),
  field_yty         = YThm,
  field_data        = DFm (family_eval_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof thm_3_37_family_eval_when_defined: x \226\136\136 Dom(F) gives \226\136\131s((x, s) \226\136\136 F) by 3.21 DefBigDomain, so the conditional of 3.25 DefValueAtArg takes its THEN branch (IfTrueAx): F(x) = \226\139\131{ s : Class | (x, s) \226\136\136 F }. The family hypothesis is not used.",
  field_cmd         = Unit_id
};



fun sigma_model_def_entry () : Entry =
{
  field_title       = (
      (strquote "Dependent Sum (Sigma-Type)")
      ^ " model over a family"
    ),
  field_yty         = YThm,
  field_data        = DFm (sigma_model_def_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_38_sigma_model : Thm, types/family_models.ML; historical identifier ThmSigmaModel retained for link stability alongside #ThmSigmaModel): (->) x and y are sets, so (x, y) is a set (thm_dunaev_pair_set) and lies in the comprehension class with a := x, b := y; (<-) comprehension gives (x, y) = (a, b), and Dunaev pair injectivity (thm_dunaev_opair_injective, 3.77-3.78) gives x = a and y = b.",
  field_cmd         = Unit_id
};



fun pi_predicate_model_def_entry () : Entry =
{
  field_title       = (
      (strquote "Dependent Product (Pi-Type)")
      ^ " predicate and section model"
    ),
  field_yty         = YThm,
  field_data        = DFm (pi_predicate_model_def_entry_fm),
  field_opt_comment = SOME ("In MKTD1 the predicate (f : \206\160(B)) is an abbreviation: f is a family with the same domain as B, and f(u) \226\136\136 B(u) for every u \226\136\136 Dom(B). Unfolding the abbreviation gives the displayed law. In MKTD2, \206\160 is a primitive type former; the bridge theorem thm_232_pi_family_model_dependent_product_bridge relates the two."),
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
  field_opt_comment = SOME "Strict cardinality order A \226\137\186 B \226\159\183 \194\172(B \226\137\188 A). Paired in the kernel with the cardinal-order reflection rule CardLessOrderAx (PCardLessOrderAx_prf in 06_definitions.ML: \226\136\128(A:Class)\226\136\128(B:Class)((|A| \226\137\186 |B|) \226\159\183 (A \226\137\186 B))), which embodies the Global Choice / von Neumann cardinal-equipollence principle |K| \226\137\136 K connecting 3.41 DefCardinality with 3.43 AxmSizeLimitation.",
  field_cmd         = Unit_id
};


fun size_limitation_axm_entry () : Entry =
{
  field_title       = (
      (*"A statement related to the axiom of limitation of size"*)
      "Size limitation axiom related statement"
    ),
  field_yty         = YAxm,
  field_data        = DFm (size_limitation_axm_entry_fm),
  field_opt_comment = SOME "Von Neumann Limitation of Size in initial-ordinal form (PSizeLimAx_prf): a class X is a set (X \226\136\136 V) iff its initial-ordinal cardinality |X| (3.41 DefCardinality) is strictly smaller than |V| = On. Combined with the kernel's cardinal-order reflection rule CardLessOrderAx (PCardLessOrderAx_prf: (|A| \226\137\186 |B|) \226\159\183 (A \226\137\186 B), reflecting Global Choice V \226\137\136 On), this yields (X \226\136\136 V) \226\159\183 (X \226\137\186 V) and hence Tight(V) in 3.69.",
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
  field_opt_comment = SOME ("NatModel(M): M contains \226\136\133 and is closed under the successor n \226\134\166 n \226\136\170 {n}. It says the same as (M Ind) of 3.55, up to renaming of bound variables; NatModel is kept as a separate prefix symbol for statements about models."),
  field_cmd         = Unit_id
};


fun classlist_entry () : Entry =
{
  field_title       = "Lists of classes (also of proper classes)",
  field_yty         = YDef,
  field_data        = DShow (classlist_entry_show),
  field_opt_comment = SOME ("Dunaev pair: mark(A, n) tags each element a \226\136\136 A with the index n as {{{{a}}}, n} and also contains {0, n}; (A, B) = mark(A, 1) \226\136\170 mark(B, 2). Unlike the Kuratowski pair of sets (3.52, a different symbol), it works for proper classes. 3.76 expands the same definition into primitive constructors."),
  field_cmd         = Unit_id
};


fun dunaev_opair_def_entry () : Entry =
{
  field_title       = "Ordered pair(Dunaev's tagged class pair)",
  field_yty         = YDef,
  field_data        = DFm (dunaev_opair_def_entry_fm),
  field_opt_comment = SOME "Primitive-expanded form of Dunaev's tagged class ordered pair (A,B) = mark(A,1) \226\136\170 mark(B,2) from 3.51 DefClassLists (with 0 = \226\136\133, 1 = {\226\136\133}, 2 = {\226\136\133, {\226\136\133}} and tagged elements {{{{a}}}, n} = { {{{a}}}, n }), sound for arbitrary proper classes A, B (unlike the set-restricted Kuratowski pair in 3.52). Used as the canonical ordered pair (A, B) across class-level definitions (3.38, 3.77, 3.78, 3.91).",
  field_cmd         = Unit_id
};


fun dunaev_pr1_thm_entry () : Entry =
{
  field_title       = "First projection of Dunaev's tagged ordered pair",
  field_yty         = YThm,
  field_data        = DFm (dunaev_pr1_def_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_77_dunaev_pr1_sub : Thm with exact statement equality): recovers A from Dunaev's tagged ordered pair (A, B) via tag 1 = {\226\136\133} ({ a | {{{{a}}}, {\226\136\133}} \226\136\136 (A, B) } = A, matching pr1 in 3.51 DefClassLists and 3.91 DefDomainRestriction) without requiring A or B to be sets, and together with 3.78 yields Dunaev pair injectivity (thm_dunaev_opair_injective : (A, B) = (C, D) \226\128\148\226\134\146 (A = C \226\136\167 B = D)).",
  field_cmd         = Unit_id
};


fun dunaev_pr2_thm_entry () : Entry =
{
  field_title       = "Second projection of Dunaev's tagged ordered pair",
  field_yty         = YThm,
  field_data        = DFm (dunaev_pr2_def_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_78_dunaev_pr2_sub : Thm with exact statement equality): recovers B from Dunaev's tagged ordered pair (A, B) via tag 2 = {\226\136\133, {\226\136\133}} ({ b | {{{{b}}}, {\226\136\133, {\226\136\133}}} \226\136\136 (A, B) } = B, matching pr2 in 3.51 DefClassLists) without requiring A or B to be sets, and together with 3.77 yields Dunaev pair injectivity (thm_dunaev_opair_injective : (A, B) = (C, D) \226\128\148\226\134\146 (A = C \226\136\167 B = D)).",
  field_cmd         = Unit_id
};


fun limit_ord_def_entry () : Entry =
{
  field_title       = "Nonzero limit ordinal predicate",
  field_yty         = YDef,
  field_data        = DFm (limit_ord_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefLimitOrd, PKernelDef_prf): a class A is a nonzero limit ordinal (LimitOrd(A)) iff A is an ordinal, A is non-empty, and for every B in A, the von Neumann successor B u {B} also belongs to A.",
  field_cmd         = Unit_id
};


fun indexed_union_closed_def_entry () : Entry =
{
  field_title       = "Indexed-union closure predicate",
  field_yty         = YDef,
  field_data        = DFm (indexed_union_closed_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefIndexedUnionClosed, PKernelDef_prf): a class U is closed under indexed unions (IndexedUnionClosed(U)) iff for every index set I in U and every class-function f with I c Dom(f) and relational image f[I] c U, the union U(f[I]) belongs to U.",
  field_cmd         = Unit_id
};


fun v_stage_laws_def_entry () : Entry =
{
  field_title       = "Von Neumann cumulative hierarchy recursion laws",
  field_yty         = YDef,
  field_data        = DFm (v_stage_laws_def_entry_fm),
  field_opt_comment = SOME ("VStageLaws(V) states the recursion equations of the cumulative hierarchy (the stage at 0, at a successor A \226\136\170 {A}, and at a limit ordinal) together with the classification of ordinals into zero, successor and limit. Here and in 3.82, 3.83, 3.88, 3.89, 3.98 the bound class variable V is a candidate stage operator, applied as V(A); it is not the universal class V of 3.05."),
  field_cmd         = Unit_id
};


fun v_stage_graph_def_entry () : Entry =
{
  field_title       = "Canonical von Neumann cumulative hierarchy graph",
  field_yty         = YDef,
  field_data        = DFm (v_stage_graph_def_entry_fm),
  field_opt_comment = SOME ("VStageGraph is the intersection of all class functions V with VStageLaws(V). Requiring a class function (3.32) makes V(A) the unique y with (A, y) \226\136\136 V (3.29, 3.25). 3.88-3.90 assume VStageLaws(VStageGraph) as a hypothesis; 3.91-3.98 construct the hierarchy by transfinite recursion."),
  field_cmd         = Unit_id
};


fun set_rank_laws_def_entry () : Entry =
{
  field_title       = "Mirimanoff-von Neumann set rank recursion laws",
  field_yty         = YDef,
  field_data        = DFm (set_rank_laws_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefSetRankLaws, PKernelDef_prf): SetRankLaws(R, V) characterizes the set rank operator valOf(R, x) and its cumulative-stage bounding law x in valOf(V, valOf(R, x) u {valOf(R, x)}) for every set x.",
  field_cmd         = Unit_id
};


fun set_rank_graph_def_entry () : Entry =
{
  field_title       = "Canonical Mirimanoff-von Neumann set rank graph",
  field_yty         = YDef,
  field_data        = DFm (set_rank_graph_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefSetRankGraph, PKernelDef_prf): SetRankGraph is the intersection of all class-functions R satisfying SetRankLaws(R, VStageGraph). Restricting R to class-functions (3.32 DefClassFunction) ensures via 3.29 DefHasConcentratedValues and 3.25 DefValueAtArg (U{y} = y) that each set x in Dom(R) is paired with the unique value y = R(x). In 3.89-3.90, SetRankLaws(R, V) is carried as an explicit antecedent hypothesis on the rank operator R.",
  field_cmd         = Unit_id
};


fun universe_inter_on_ord_thm_entry () : Entry =
{
  field_title       = "Step 0 of U = V_(U n On): the ordinal trace U n On of a universe is an ordinal",
  field_yty         = YThm,
  field_data        = DFm (step0_universe_inter_on_ord_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_step0_universe_inter_on_is_ordinal : Thm, accompanied in universe_definitions.ML by thm_step0_universe_emptyset_in_u : \226\136\128(U:Class)((U universe) \226\128\148\226\134\146 ((\226\136\133 \226\136\136 U) \226\136\167 ((\226\136\133 \226\136\136 (U \226\136\169 On)) \226\136\167 \194\172((U \226\136\169 On) = \226\136\133))))): if U is a universe, then U is transitive and On is an ordinal, so their binary intersection kappa = U n On is a transitive class of ordinals and hence an ordinal.",
  field_cmd         = Unit_id
};


fun universe_union_closed_from_indexed_union_thm_entry () : Entry =
{
  field_title       = "Step 1a of U = V_(U n On): a transitive class closed under indexed unions is closed under unary union",
  field_yty         = YThm,
  field_data        = DFm (step1a_union_closed_from_indexed_union_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_step1a_union_closed_from_indexed_union : Thm): instantiating IndexedUnionClosed(U) with I = x in U and an identity class-function witness f on V yields f[x] = x c U and hence U(x) in U.",
  field_cmd         = Unit_id
};


fun universe_inter_on_is_limit_ord_thm_entry () : Entry =
{
  field_title       = "Step 1c of U = V_(U n On): the ordinal trace U n On of an union-closed universe is a nonzero limit ordinal",
  field_yty         = YThm,
  field_data        = DFm (step1c_kappa_is_limit_ord_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_step1c_kappa_is_limit_ord : Thm): for any universe U closed under unary union, kappa = U n On is an ordinal, contains 0 (via thm_step0_universe_emptyset_in_u from \207\137 \226\136\136 U and Hereditary(U)), and is closed under ordinal successor B |-> B u {B} = U({B, {B}}) by pairing and union closure; therefore LimitOrd(U n On) holds.",
  field_cmd         = Unit_id
};


fun v_stage_sub_universe_thm_entry () : Entry =
{
  field_title       = "Step 2 of U = V_(U n On): limit-stage inclusion V_(U n On) c= U from stage closure below U n On",
  field_yty         = YThm,
  field_data        = DFm (step2_v_kappa_sub_u_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_step2_v_kappa_sub_u : Thm, accompanied in universe_definitions.ML by the base and successor step lemmas thm_step2_v_0_in_u, thm_step2_v_succ_in_u, and thm_step2_v_limit_fam_sub_u): under VStageLaws(V), Trans(U), LimitOrd(U n On), and the stage-closure premise \226\136\128B \226\136\136 (U n On), V(B) \226\136\136 U, unfolding the limit clause V(U n On) = U_{B \226\136\136 U n On} V(B) and applying transitivity of U yields V(U n On) c= U.",
  field_cmd         = Unit_id
};


fun universe_sub_v_stage_thm_entry () : Entry =
{
  field_title       = "Step 3 of U = V_(U n On): rank-bounded inclusion U c= V_(U n On) from stage and rank closure",
  field_yty         = YThm,
  field_data        = DFm (step3_u_sub_v_kappa_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_step3_u_sub_v_kappa : Thm, accompanied in universe_definitions.ML by the inductive rank-successor step lemma thm_step3_rank_succ_in_u): under VStageLaws(V), SetRankLaws(R, V), LimitOrd(U n On), stage closure \226\136\128B \226\136\136 (U n On), V(B) \226\136\136 U, and rank closure \226\136\128x \226\136\136 U, R(x) \226\136\136 U, every a \226\136\136 U has R(a) \226\136\136 (U n On), R(a) u {R(a)} \226\136\136 (U n On) by limit closure, and a \226\136\136 V(R(a) u {R(a)}) c= V(U n On), concluding U c= V(U n On).",
  field_cmd         = Unit_id
};


fun universe_eq_v_stage_inter_on_thm_entry () : Entry =
{
  field_title       = "Conclusion of U = V_(U n On): combining Step 1c, Step 2, and Step 3 under stage, rank, and union closure",
  field_yty         = YThm,
  field_data        = DFm (universe_eq_canonical_v_inter_on_thm_entry_fm),
  field_opt_comment = SOME ("Combines Step 1c (U \226\136\169 On is a limit ordinal), Step 2 (V(U \226\136\169 On) \226\138\134 U) and Step 3 (U \226\138\134 V(U \226\136\169 On)) by antisymmetry of \226\138\134. Hypotheses: the stage and rank laws, U a universe closed under unary union, V(B) \226\136\136 U for B \226\136\136 U \226\136\169 On, and R(x) \226\136\136 U for x \226\136\136 U."),
  field_cmd         = Unit_id
};


fun domain_restriction_def_entry () : Entry =
{
  field_title       = "Restriction of a class relation or function to a domain class",
  field_yty         = YDef,
  field_data        = DFm (domain_restriction_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefDomainRestriction, PKernelDef_prf): Restrict(F, A) = { z : Class | (z in F) /\\ (pr1(z) in A) } restricts a class relation or function F to arguments whose first Dunaev projection belongs to A.",
  field_cmd         = Unit_id
};


fun transfinite_approx_def_entry () : Entry =
{
  field_title       = "Transfinite recursion approximation predicate on ordinal domains",
  field_yty         = YDef,
  field_data        = DFm (transfinite_approx_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefTransfiniteApproximation, PKernelDef_prf): TransfiniteApprox(G, g) holds iff g is a set-sized function whose domain Dom(g) belongs to On and for all B in Dom(g) and X = Restrict(g, B), valOf(g, B) = valOf(G, X).",
  field_cmd         = Unit_id
};


fun transfinite_rec_graph_def_entry () : Entry =
{
  field_title       = "Canonical transfinite recursion class-function graph on On",
  field_yty         = YDef,
  field_data        = DFm (transfinite_rec_graph_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefTransfiniteRecursionGraph, PKernelDef_prf): TransfiniteRec(G) = U { g : Class | TransfiniteApprox(G, g) } is the union of the class A(G) of all set-sized transfinite approximations for generator G.",
  field_cmd         = Unit_id
};


fun von_neumann_step_g_def_entry () : Entry =
{
  field_title       = "Von Neumann cumulative hierarchy transfinite step generator",
  field_yty         = YDef,
  field_data        = DFm (von_neumann_step_g_def_entry_fm),
  field_opt_comment = SOME "Conservative definition (DefVonNeumannStepGenerator, PKernelDef_prf): VonNeumannStepG(f) = U { Y : Class | exists (B:Class), (B in Dom(f)) /\\ (Y = Pow(valOf(f, B))) } maps any set-sized ordinal approximation f to the union of the powersets of its values.",
  field_cmd         = Unit_id
};


fun transfinite_approx_coherence_thm_entry () : Entry =
{
  field_title       = "Step 1 of Transfinite Recursion on On: coherence of approximations on common ordinal domains",
  field_yty         = YThm,
  field_data        = DFm (transfinite_approx_coherence_thm_entry_fm),
  field_opt_comment = SOME ("Proved by \226\136\136-induction (EpsIndAx) on the ordinals B \226\136\136 Dom(g) \226\136\169 Dom(h) at which g and h agree. Dom(g) \226\136\169 Dom(h) is transitive, so agreement below A gives Restrict(g, A) = Restrict(h, A), and hence g(A) = G(Restrict(g, A)) = h(A)."),
  field_cmd         = Unit_id
};


fun transfinite_recursion_equation_thm_entry () : Entry =
{
  field_title       = "Steps 2 and 3 of Transfinite Recursion on On: approximation sethood, union inclusion, and global recursion equation F(A) = G(Restrict(F, A)) from witnessing approximations",
  field_yty         = YThm,
  field_data        = DFm (transfinite_recursion_equation_thm_entry_fm),
  field_opt_comment = SOME ("(1) Every G-approximation g is a set and a subclass of TransfiniteRec(G) = \226\139\131{g | TransfiniteApprox(G, g)}. (2) If every ordinal B has an approximation h with B \226\136\136 Dom(h) that agrees with F at B and below B, then F(A) = G(Restrict(F, A)) for every A \226\136\136 On."),
  field_cmd         = Unit_id
};


fun transfinite_recursion_uniqueness_thm_entry () : Entry =
{
  field_title       = "Step 4 of Transfinite Recursion on On: uniqueness of the transfinite recursion class-function",
  field_yty         = YThm,
  field_data        = DFm (transfinite_recursion_uniqueness_thm_entry_fm),
  field_opt_comment = SOME ("Proved by \226\136\136-induction (EpsIndAx) on the ordinals at which F and H agree: On is transitive, so agreement below A gives Restrict(F, A) = Restrict(H, A), and then F(A) = H(A)."),
  field_cmd         = Unit_id
};


fun von_neumann_hierarchy_by_recursion_thm_entry () : Entry =
{
  field_title       = "Application of Transfinite Recursion on On: base-stage law and unfolding of VonNeumannStepG(f) = U_(B in A) P(V_B)",
  field_yty         = YThm,
  field_data        = DFm (von_neumann_hierarchy_by_recursion_thm_entry_fm),
  field_opt_comment = SOME ("(1) VonNeumannStepG(f) = \226\136\133 when Dom(f) is empty. (2) If Dom(f) = A, f agrees with V on A, and V(A) = VonNeumannStepG(f), then V(A) = \226\139\131{\240\157\146\171(V(B)) | B \226\136\136 A}. The proof unfolds DefVonNeumannStepGenerator and uses P = Q \226\128\148\226\134\146 \240\157\146\171(P) = \240\157\146\171(Q)."),
  field_cmd         = Unit_id
};


fun kuratowsky_opair_def_entry () : Entry =
{
  field_title       = (
      "Ordered pair (Kuratowski's)"
    ),
  field_yty         = YDef,
  field_data        = DFm (kuratowsky_opair_def_entry_fm),
  field_opt_comment = SOME "Historical set-restricted Kuratowski ordered pair opairK(a, b) = {{a, a}, {a, b}}, defined with the distinct kernel symbol opairK (CpSymbol(\"opairK\", ...)) so it never collides with the canonical Dunaev ordered pair (A, B) (CpOPair in 3.51 DefClassLists and 3.76 DefDunaevOrderedPair, which remains sound when A or B is a proper class).",
  field_cmd         = Unit_id
};


fun card_def_entry () : Entry =
{
  field_title       = (
      "Class cardinality"
    ),
  field_yty         = YDef,
  field_data        = DFm (card_def_entry_fm),
  field_opt_comment = SOME ("|K| is the least ordinal a with K \226\137\188 a when such an ordinal exists (K a well-orderable set). When there is none (K a proper class), the intersection is taken over the empty class and |K| = On \226\136\169 V = On. The kernel rule CardLessOrderAx relates the two orders: (|A| \226\137\186 |B|) \226\159\183 (A \226\137\186 B)."),
  field_cmd         = Unit_id
};



fun upair_def_entry () : Entry =
{
  field_title       = (
      "Unordered pair"
    ),
  field_yty         = YDef,
  field_data        = DFm (upair_def_entry_fm),
  field_opt_comment = SOME "Defines the unordered pair class {a, b} = { x : Class | (x = a) \226\136\168 (x = b) }. Paired in the kernel with the unordered-pair sethood axiom rule PairSetAx (PPairSetAx_prf in 06_definitions.ML: \226\136\128(A:Class)\226\136\128(B:Class)(((A set) \226\136\167 (B set)) \226\128\148\226\134\146 ({A, B} set))).",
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
  field_opt_comment = SOME "Successor-inductive (Peano 0-successor-inductive) in the narrowest sense: closed under 0 = \226\136\133 and ordinal successor a |-> a \226\136\170 {a}, as distinguished from transfinite \226\136\136-induction (3.71 ThmTransitiveClassInduction) or cumulative \240\157\146\171-induction (3.14 AxmRegularity).",
  field_cmd         = Unit_id
};



fun omega_def_entry () : Entry =
{
  field_title       = "The intersection class of all successor-inductive (Peano-inductive) classes is called omega (\226\138\134-minimal successor-inductive class and smallest successor-inductive ordinal)",
  field_yty         = YDef,
  field_data        = DFm (omega_def_entry_fm),
  field_opt_comment = SOME ("\207\137 is the \226\138\134-least successor-inductive class: Ind(\207\137) and \207\137 \226\138\134 Q for every inductive class Q, which is induction up to \207\137. The right-hand side has no (x set) guard; it agrees with the guarded form ((x set) \226\136\167 \226\128\166) as soon as some inductive class exists (for example On, 3.60), because an element of a class is a set (3.02). Restricting the intersection to inductive sets, \207\137 = \226\139\130{q | Ind(q)}, gives the same class once an inductive set exists (3.57)."),
  field_cmd         = omega_def_entry_cmd
};



(**
fun special_omega_def_entry () : Entry =
{
  field_title       = "(DRY RUN) The intersection class of all successor-inductive sets is called omega",
  field_yty         = YDef,
  field_data        = DFm (special_omega_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};
**)

fun omega_set_axm_entry () : Entry =
{
  field_title       = (
        (strquote
          "Infinity"
        )
      ^ "(" 
      ^ sOmega 
      ^ " is a set"
      ^ ")"
    ),
  field_yty         = YAxm,
  field_data        = DFm (omega_set_axm_entry_fm),
  field_opt_comment = SOME "Asserts that the \226\138\134-minimal successor-inductive (Peano-inductive) class \207\137 is a set.",
  field_cmd         = Unit_id
};

fun v_ind_thm_entry () : Entry =
{
  field_title       = (
      "Class of all sets is successor-inductive (Peano-inductive)"
    ),
  field_yty         = YThm,
  field_data        = DFm (v_ind_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof thm_3_58_v_inductive: \226\136\133 \226\136\136 V (3.57 AxmOmegaIsSet, 3.12 AxmHeredity); for a \226\136\136 V, V is pairful (PairSetAx) and closed under \226\139\131 (3.100 AxmUnion), so a \226\136\170 {a} = \226\139\131{a, {a}} \226\136\136 V; folded with 3.55 DefInductiveClass.",
  field_cmd         = Unit_id
};

fun omega_ind_thm_entry () : Entry =
{
  field_title       = (
      "Intersection of all successor-inductive (Peano-inductive) classes is a successor-inductive class itself (\207\137 is the \226\138\134-least successor-inductive class)"
    ),
  field_yty         = YThm,
  field_data        = DFm (omega_ind_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_59_omega_inductive : Thm): establishes that \207\137 itself satisfies Ind(\207\137), making \207\137 the \226\138\134-least (minimal) element among all successor-inductive classes in the \226\138\134 order. (Because 3.56 DefOmega quantifies directly over all inductive classes Q without a separate (x set) guard on the RHS, Ind(\207\137) follows from DefOmega and DefInductiveClass alone; sethood of \226\136\133 and \207\137 in downstream theorems is grounded in 3.57 AxmOmegaIsSet and 3.12 AxmHeredity.)",
  field_cmd         = Unit_id
};


fun on_ind_thm_entry () : Entry =
{
  field_title       = (
      "Class of all ordinal numbers is successor-inductive (Peano-inductive)"
    ),
  field_yty         = YThm,
  field_data        = DFm (on_ind_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_60_on_inductive : Thm): proved without a separate union-set axiom by showing that for any transitive set a in On, (a u {a}) c= Pow(a), so AxmExponent (PowSetAx) and AxmHeredity (HeredityAx) yield Set(a u {a}), which combines with thm_ord_succ_is_ordinal to give (a u {a}) in On.",
  field_cmd         = Unit_id
};


fun tr_omega_thm_entry () : Entry =
{
  field_title       = (
      sOmega ^ " is transitive"
    ),
  field_yty         = YThm,
  field_data        = DFm (tr_omega_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_61_omega_transitive : Thm): proved by Peano induction on the inductive class { a : Class | (a in \207\137) /\\ ((a c= \207\137) /\\ (a ordinal)) } via DefOmega.",
  field_cmd         = Unit_id
};


fun ord_omega_thm_entry () : Entry =
{
  field_title       = (
      sOmega ^ " is ordinal"
    ),
  field_yty         = YThm,
  field_data        = DFm (ord_omega_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_62_omega_ordinal : Thm): proved by Peano induction on { a : Class | (a in \207\137) /\\ ((a c= \207\137) /\\ (a ordinal)) } showing both Tr(\207\137) and that every element of \207\137 is a transitive ordinal.",
  field_cmd         = Unit_id
};


fun omega_in_on_thm_entry () : Entry =
{
  field_title       = (
      sOmega ^ " is in the class of all ordinal numbers (sets)"
    ),
  field_yty         = YThm,
  field_data        = DFm (omega_in_on_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_63_omega_in_on : Thm): combines AxmOmegaIsSet (POmegaSetAx_prf) with Ord(\207\137) (thm_3_62_omega_ordinal) via DefClassOfOrdinals.",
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
  field_opt_comment = SOME "Conservative predicate definition (DefIsCardinal, def_is_cardinal_cert, PKernelDef_prf): a class C is a cardinal class iff C = |K| for some class K.",
  field_cmd         = Unit_id
};


fun omega_card_thm_entry () : Entry =
{
  field_title       =  (
      ""^sOmega^" is cardinal"
    ),
  field_yty         = YThm,
  field_data        = DFm (omega_card_thm_entry_fm),
  field_opt_comment = SOME ("By 3.64 with K := \207\137 it suffices that |\207\137| = \207\137 (3.41). |\207\137| \226\138\134 \207\137 because the identity on \207\137 witnesses \207\137 \226\137\188 \207\137. \207\137 \226\138\134 |\207\137| uses two inductions: every ordinal a satisfies n \226\136\136 a or a \226\138\134 n for each n \226\136\136 \207\137 (EpsIndAx), and the finite pigeonhole principle \194\172(\207\137 \226\137\188 n) for n \226\136\136 \207\137."),
  field_cmd         = Unit_id
};


fun on_card_thm_entry () : Entry =
{
  field_title       = (
      "On is a cardinal class"
    ),
  field_yty         = YThm,
  field_data        = DFm (on_card_thm_entry_fm),
  field_opt_comment = SOME ("Witness K := V in 3.64. No ordinal a satisfies V \226\137\188 a: such an a is a set, hence a \226\136\136 V, and size limitation (3.43) with CardLessOrderAx gives a \226\137\186 V, a contradiction. So the intersection in 3.41 is taken over the empty class, and |V| = On."),
  field_cmd         = Unit_id
};


fun v_not_card_thm_entry () : Entry =
{
  field_title       = (
      "Class of all sets is not a cardinal class"
    ),
  field_yty         = YThm,
  field_data        = DFm (v_not_card_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_67_v_not_cardinal : Thm): proved from first principles by constructing {{emptyset}} in V, showing {{emptyset}} is not transitive and hence not in On, whereas |K| c= On for every class K.",
  field_cmd         = Unit_id
};


fun universe_def_entry () : Entry =
{
  field_title       = (
        (string_textquote NONE "Is a universe")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_data        = DFm (universe_def_entry_fm),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};


(* [WHY] 3.100 is the kernel rule UnionSetAx; the entry formula is read off the kernel statement
   (define once, generate the display). *)
fun union_axm_entry () : Entry =
{
  field_title       = "Union axiom: the union of a set is a set",
  field_yty         = YAxm,
  field_data        = DFm (thm_to_entry_fm (Thm.UnionSetAx ())),
  field_opt_comment = SOME "Primitive kernel rule UnionSetAx for now, although it is derivable: Azriel Levy (On Von Neumann's Axiom System for Set Theory, Amer. Math. Monthly 75, 1968) derives it from limitation of size, powerset, heredity and pairing; see the theorem 'union of a set is a set' (thm:unionisset) in foundations/080_azriel_levi_union_thm.tex. When that derivation is formalised in the kernel, this entry becomes a theorem.",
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
      "General form of the transfinite \226\136\136-induction principle on a transitive class"
    ),
  field_yty         = YThm,
  field_data        = DFm (transitive_class_induction_thm_entry_fm),
  field_opt_comment = SOME "Kernel proof term (thm_3_71_transitive_class_induction : Thm): proved from AxmRegularity (PEpsIndAx_prf) applied to W = { x : Class | (x in K) -> (x in A) }. Transfinite membership (\226\136\136) induction on a well-founded transitive class, contrasted with successor-induction (Peano 0-successor-induction Ind(X) in 3.55).",
  field_cmd         = Unit_id
};


fun soundness_of_T_axm_entry () : Entry =
{
  field_title       = (
      "Soundness of the theory " ^ sTau
    ),
  field_yty         = YAxm,
  field_data        = DFm (soundness_of_T_axm_entry_fm),
  field_opt_comment = SOME ("Local reflection / soundness schema for the recursively enumerable (r.e.) base theory of classes " ^ sTau ^ ": if (" ^ sTau ^ ", [] " ^ sDerives ^ " \207\134), then the explicit formula valuation " ^ sLWSquare ^ "\207\134" ^ sRWSquare ^ " holds in the fixed background model. (Retained as metatheoretic reference; omitted from the active theory sequence to prevent inconsistency with Tarski undefinability and G\195\182del-L\195\182b restrictions)."),
  field_cmd         = Unit_id
};


fun soundness_of_F_axm_entry () : Entry =
{
  field_title       = (
      "Soundness of the theory " ^ sFau
    ),
  field_yty         = YRul,
  field_data        = DFm (soundness_of_F_axm_entry_fm),
  field_opt_comment = SOME (sLWSquare ^ "\207\134" ^ sRWSquare ^ " means that \207\134 is true in the fixed intended model M. 3.72-3.74 and 4.03 are reflective formulas (they mention derivability), so they never occur inside a class comprehension or a definition, which take only object-level formulas (Fm\226\130\128). For this reason the diagonal lemma cannot produce a liar sentence or a L\195\182b fixed point \207\136 \226\159\183 ((" ^ sFau ^ ", [] " ^ sDerives ^ " \207\136) \226\128\148\226\134\146 \207\134)."),
  field_cmd         = Unit_id
};


fun omnis_rul_entry () : Entry =
{
  field_title       = (
      "Omnis: " ^ sFau ^ " records every derivation"
    ),
  field_yty         = YRul,
  field_data        = DRul (omnis_rul),
  field_opt_comment = SOME ("Kernel rule Omnis (POmnis_prf): from a derivation of (T, \206\147 " ^ sDerives ^ " \207\134) in any theory T, derive (" ^ sFau ^ ", [] " ^ sDerives ^ " Holds(T, \206\147 " ^ sDerives ^ " \207\134)). Shown for T = " ^ sFau ^ " and \206\147 = []. It is the converse of Credo (3.72); both are rules, not implications inside " ^ sFau ^ "."),
  field_cmd         = Unit_id
};


fun semantic_completeness_of_F_axm_entry () : Entry =
{
  field_title       = (
      "Semantic Completeness of the theory " ^ sFau
    ),
  field_yty         = YEmp  (* metatheorem about F, not an axiom (FACTBOOK section 2) *),
  field_data        = DFm (semantic_completeness_of_F_axm_entry_fm),
  field_opt_comment = SOME ("It holds because " ^ sFau ^ " is defined as the theory of the intended model (FACTBOOK section 2); it is a statement about " ^ sFau ^ ", not a rule of the kernel. Negation-completeness (3.74) mentions only " ^ sDerives ^ " and \194\172; together with soundness (3.72) and bivalence (" ^ sLWSquare ^ "\207\134" ^ sRWSquare ^ " \226\136\168 " ^ sLWSquare ^ "\194\172\207\134" ^ sRWSquare ^ ") the two are equivalent."),
  field_cmd         = Unit_id
};

val completeness_of_F_axm_entry = semantic_completeness_of_F_axm_entry;


fun negation_completeness_of_F_axm_entry () : Entry =
{
  field_title       = (
      "Negation-Completeness of the theory " ^ sFau
    ),
  field_yty         = YEmp  (* metatheorem about F, not an axiom (FACTBOOK section 2) *),
  field_data        = DFm (negation_completeness_of_F_axm_entry_fm),
  field_opt_comment = SOME (sFau ^ " decides every sentence: classically this is (" ^ sFau ^ ", [] " ^ sDerives ^ " \207\134) \226\136\168 (" ^ sFau ^ ", [] " ^ sDerives ^ " \194\172\207\134). It mentions only " ^ sDerives ^ " and \194\172; 3.73 explains how it relates to semantic completeness."),
  field_cmd         = Unit_id
};


fun in_T_then_in_F_axm_entry () : Entry =
{
  field_title       = (
        "If a formula is derivable in "
      ^ sTau
      ^ ", then it is derivable in "
      ^ sFau
      ^ ""
    ),
  field_yty         = YEmp  (* metatheorem about F, not an axiom (FACTBOOK section 2) *),
  field_data        = DFm (in_T_then_in_F_axm_entry_fm),
  field_opt_comment = SOME ("Theory extension monotonicity (" ^ sTau ^ " \226\138\134 " ^ sFau ^ "): every theorem of the r.e. base theory " ^ sTau ^ " is also a theorem of its non-r.e. theory of the intended model " ^ sFau ^ "."),
  field_cmd         = Unit_id
};


fun v_universe_thm_entry () : Entry =
{
  field_title       = (
      "The class of all sets is a universe"
    ),
  field_yty         = YThm,
  field_data        = DFm (v_universe_thm_entry_fm),
  field_opt_comment = SOME ("The proof unfolds 3.68 into six parts and proves each: \207\137 \226\136\136 V (3.57); V is transitive; hereditary (3.12); powerful (3.13); tight (3.43 with CardLessOrderAx, which reflects global choice V \226\137\136 On); pairful (pair sets, 3.49)."),
  field_cmd         = Unit_id
};

(** Backup axiom entry for 3.69 (retained as an axiom too, just in case) **)
fun v_universe_axm_backup_entry () : Entry =
{
  field_title       = (
      "The class of all sets is a universe (backup axiom)"
    ),
  field_yty         = YAxm,
  field_data        = DFm (v_universe_thm_entry_fm),
  field_opt_comment = SOME "Backup axiom form (PVUniverseAx_prf / VUniverseAx) retained alongside the formal kernel theorem v_universe_thm_entry.",
  field_cmd         = Unit_id
};
(*
fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_data        = DShow (_show),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

*)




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

fun class_comprehension_meta_axm_entry () : Entry = (
{
  field_title       = "Class comprehension axiom schema",
  field_yty         = YAxm,
  field_data        = DFm (class_comprehension_meta_axm_fm),
  field_opt_comment = SOME "Postulated reflective class comprehension schema guarded by Fm.FFI(k, x, \207\134), accompanied by a kernel-checked object-level instance (thm_4_06_meta_class_comprehension / sequent_4_06_comprehension : Thm, checked by Thm.checkPipeline and Thm.slow_check).",
  field_cmd         = class_comprehension_meta_axm_entry_cmd
});


fun toend s = s;

fun uniq_def_entry () : Entry =
{
  field_title       = (
        "Quantifier "
      ^ (string_textquote NONE "unique")
    ),
  field_yty         = YDef,
  field_data        = DFm (uniq_def_fm),
  field_opt_comment = SOME "Reflective schema (an unchecked postulate) for the at-most-one binder (!(z:Class)\207\134). The names v, w are metavariables with the side conditions that they are different names (\194\172Fm.IFV(v, \226\128\185w = w\226\128\186)) and that neither occurs free in \207\134 (\194\172Fm.IFV(v, \207\134), \194\172Fm.IFV(w, \207\134)); the explicit substitution \207\134\226\166\135v/z\226\166\136 avoids capture, so no FFI condition is needed. Until 2026-11-28 the formula used the fixed names x, y without these conditions, although this comment listed them (#8112).",
  field_cmd         = uniq_def_entry_cmd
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





fun instantiation_def_entry () : Entry =
{
  field_title       = (
      "Instantiation"
    ),
  field_yty         = YAxm,
  field_data        = DFm (instantiation_def_entry_fm),
  field_opt_comment = SOME "Postulated reflective universal instantiation schema (requiring Fm.FFI(t, v, \207\134) as enforced in IncompletenessMechanization.law_4_01_meta_instantiation), accompanied by a kernel-checked object-level instance (thm_4_01_meta_instantiation / sequent_4_01_instantiation : Thm, checked by Thm.checkPipeline and Thm.slow_check).",
  field_cmd         = instantiation_def_entry_cmd
};


fun generalisation_def_entry () : Entry =
{
  field_title       = (
      "Generalisation"
    ),
  field_yty         = YAxm,
  (** field_data    = DShow (generalisation_def_entry_show), **)
  field_data        = DFm (generalisation_def_entry_fm),
  field_opt_comment = SOME (
      "Postulated reflective context-indexed generalisation schema with explicit context freshness guard \194\172Ctx.IFV(v, \206\147), accompanied by a kernel-checked object-level instance (thm_4_02_meta_generalisation / sequent_4_02_generalisation : Thm). (A theory " ^ sWau ^ " is assumed here to contain only closed axioms without free variables, so v has no free occurrences in " ^ sWau ^ " whenever \194\172Ctx.IFV(v, \206\147) holds.)"
    ),
  field_cmd         = generalisation_def_entry_cmd
};

fun conecessitation_def_entry () : Entry =
{
  field_title       = (
      "CoNecessitation"
    ),
  field_yty         = YAxm,
  (** field_data    = DShow (conecessitation_def_entry_show), **)
  field_data        = DFm (conecessitation_def_entry_fm),
  field_opt_comment = SOME (
      "For an arbitrary theory " ^ sWau ^ " this step needs " ^ sWau ^ " to be 1-consistent; for the r.e. base theory " ^ sTau ^ ", an internal version would make " ^ sTau ^ " trivial by L\195\182b's theorem (5.01). For " ^ sFau ^ " it is soundness (3.72) instantiated at \207\136 := \226\159\168" ^ sFau ^ ", \206\147 " ^ sDerives ^ " \240\157\155\151\226\159\169."
    ),
  field_cmd         = conecessitation_def_entry_cmd
};


fun reduced_var_subst_def_entry () : Entry =
{
  field_title       = "Reduced variable-substitution operator on classes SubstVar(t, x, v)",
  field_yty         = YDef,
  field_data        = DFm (reduced_var_subst_def_entry_fm),
  field_opt_comment = SOME ("The class conditional IF v = x THEN t ELSE v FI on arbitrary classes, with the arguments in the order of substitution (t for x in v). It is meant as the atomic case of substitution on codes of variables, but that link through Enc is not formalised: SubstVar is an operation on classes, not syntactic substitution (FACTBOOK section 4)."),
  field_cmd         = Unit_id
};


fun reduced_var_subst_laws_thm_entry () : Entry =
{
  field_title       = "Hit, miss, self and diagonal laws of SubstVar(t, x, v)",
  field_yty         = YThm,
  field_data        = DFm (reduced_var_subst_laws_thm_entry_fm),
  field_opt_comment = SOME "Kernel theorem thm_reduced_var_subst_laws, for arbitrary classes: the hit law (v = x) -> (SubstVar(t, x, v) = t), the miss law (~(v = x)) -> (SubstVar(t, x, v) = v), SubstVar(x, x, v) = v and SubstVar(a, x, x) = a.",
  field_cmd         = Unit_id
};


fun loeb_thm_entry () : Entry =
{
  field_title       = (
      sLoeb ^ "'s theorem"
    ),
  field_yty         = YThm,
  field_data        = DFm (loeb_thm_entry_fm),
  field_opt_comment = SOME (
      "Not derived: the kernel accepts this statement as an unchecked postulate of the same name, and every entry that uses it shows Depends on Unchecked. " ^ sEau ^ " \226\136\136 {I\206\163\226\130\129, PA, " ^ sTau ^ ", NBG, MK} is an unspecified elementary metatheory that proves the derivability conditions D1-D3 for the r.e. base theory " ^ sTau ^ ". D3 (formalised \206\163\226\130\129-completeness, \207\136 \226\128\148\226\134\146 Pr_" ^ sTau ^ "(\226\140\156\207\136\226\140\157)) needs \206\163\226\130\129-induction and is not provable in Robinson's Q (H\195\161jek & Pudl\195\161k 1993; Bezboruah & Shepherdson 1976; Boolos 1993). An informal outline, not connected to the kernel, is in incompleteness.ML."
    ),
  field_cmd         = loeb_thm_entry_cmd
};


fun second_incompleteness_thm_entry () : Entry =
{
  field_title       = (
      sGoedel ^ "'s second incompleteness theorem"
    ),
  field_yty         = YThm,
  field_data        = DFm (second_incompleteness_thm_entry_fm),
  field_opt_comment = SOME (
      "Not derived: the kernel accepts this statement as an unchecked postulate of the same name, and it depends on 5.01. It is about the r.e. base theory " ^ sTau ^ " and is stated in the elementary metatheory " ^ sEau ^ " of 5.01; it does not apply to " ^ sFau ^ ", which is not r.e. An informal outline, not connected to the kernel, is in incompleteness.ML."
    ),
  field_cmd         = second_incompleteness_thm_entry_cmd
};


fun exis_uniq_def_entry () : Entry =
{
  field_title       = (
        "Quantifier "
      ^ (strquote "exists and unique")
(*previously WIP: add .Expression to phi in 'E!' and 'E', remove .Expression from phi in '!'*)
    ),
  field_yty         = YDef,
  field_data        = DFm (exis_uniq_def_entry_fm),
  field_opt_comment = SOME "Kernel-verified exists-unique binder definition (thm_4_05_exists_unique_binder : Thm, checked by Thm.checkPipeline and Thm.slow_check).",
  field_cmd         = exis_uniq_def_entry_cmd
};



(*
fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_data        = DShow (_show),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};
*)
















val entry_registry : (string * (unit -> Entry)) list = [
  (* Section 1: Propositional Logic *)
  ("AxmPropWeakening",             A01_axm_entry),
  ("AxmPropFrege",                 A02_axm_entry),
  ("AxmPropConjLeft",              A03_axm_entry),
  ("AxmPropConjRight",             A04_axm_entry),
  ("AxmPropConjIntro",             A05_axm_entry),
  ("AxmPropDisjLeft",              A06_axm_entry),
  ("AxmPropDisjRight",             A07_axm_entry),
  ("AxmPropDisjElim",              A08_axm_entry),
  ("AxmPropNegElim",               A09_axm_entry),
  ("AxmPropNegIntro",              A10_axm_entry),
  ("AxmPropExFalso",               A11_axm_entry),
  ("AxmPropExcludedMiddle",        A12_axm_entry),
  ("AxmPropVerum",                 A13_axm_entry),
  ("RulModusPonens",               MP_rul_entry),
  ("DefIff",                       iff_def_entry),

  (* Section 2: Predicate Logic *)
  ("AxmDiscourseNonEmpty",         D1_axm_entry),
  ("RulForallInstantiation",       FI_rul_entry),
  ("RulExistsInstantiation",       EI_rul_entry),
  ("RulForallAbstraction",         FA_rul_entry),
  ("RulExistsAbstraction",         EA_rul_entry),
  ("RulGeneralisation",            Generalisation_rul_entry),

  (* Section 3: Set/Class-Theoretic Foundations *)
  ("RulClassComprehension",        class_comprehension_rul_entry2),
  ("DefIsSet",                     isSet_def_entry),
  ("DefIsProperClass",             isProper_def_entry),
  ("DefEmptySet",                  empty_set_def_entry),
  ("DefUniversalClass",            universal_class_def_entry),
  ("DefSubclass",                  subclass_def_entry),
  ("ThmEmptySetIsSubclass",        emptyset_is_subclass_thm_entry),
  ("AxmLeftInSound",               left_in_sound_axm_entry),
  ("AxmRightInSound",              right_in_sound_axm_entry),
  ("ThmExtensionality",            extensionality_axm_entry),
  ("ThmIntensionality",            intensionality_axm_entry),
  ("AxmHeredity",                  heredity_axm_entry),
  ("AxmExponent",                  exponent_axm_entry),
  ("AxmRegularity",                regularity_axm_entry),
  ("DefTransitiveClass",           trans_def_entry),
  ("DefOrdinalClass",              ord_def_entry),
  ("DefClassOfOrdinals",           on_def_entry),
  ("ThmOrdinalsIsOrdinal",         on_ord_thm_entry),
  ("DefUnaryUnion",                unary_union_def_entry),
  ("DefUnaryIntersection",         unary_intersection_def_entry),
  ("DefBigDomain",                 big_domain_def_entry),
  ("DefClassConditional",          class_if_then_else_def_entry),
  ("DefSimpleConditional",         simple_if_then_else_def_entry),
  ("DefDependentConditional",      dependent_if_then_else_def_entry),
  ("DefValueAtArg",                value_def_entry),
  ("DefRelationalImage",           image_def_entry),
  ("DefIsSingleton",               is_singleton_def_entry),
  ("DefIsSetValued",               is_set_valued_def_entry),
  ("DefHasConcentratedValues",     has_concentrated_def_entry),
  ("DefFlatValues",                flat_def_entry),
  ("DefFamily",                    family_def_entry),
  ("DefClassFunction",             class_function_def_entry),
  ("DefInjectiveClassFunction",    injective_def_entry),
  ("DefSetFunction",               function_def_entry),
  ("DefSemiSingleton",             semi_singleton_def_entry),
  ("DefSemiSingletonSubclass",     sss_def_entry),
  ("ThmFamilyEvaluation",          family_eval_thm_entry),
  ("ThmSigmaModel",                sigma_model_def_entry),
  ("ThmPiPredicateModel",          pi_predicate_model_def_entry),
  ("DefCardLessEq",                lesseq_def_entry),
  ("DefCardinality",               card_def_entry),
  ("DefCardLess",                  less_def_entry),
  ("AxmSizeLimitation",            size_limitation_axm_entry),
  ("DefHereditaryClass",           hereditary_def_entry),
  ("DefPowerfulClass",             powerful_def_entry),
  ("DefPairfulClass",              pairful_def_entry),
  ("DefTightClass",                tight_def_entry),
  ("DefSingletonSet",              singleton_def_entry),
  ("DefUnorderedPair",             upair_def_entry),
  ("DefNaturalNumberModels",       nat_num_models_entry),
  ("DefClassLists",                classlist_entry),
  ("DefKuratowskiPair",            kuratowsky_opair_def_entry),
  ("DefBinaryUnion",               binary_union_def_entry),
  ("DefBinaryIntersection",        binary_inter_def_entry),
  ("DefInductiveClass",            ind_def_entry),
  ("DefOmega",                     omega_def_entry),
  ("AxmOmegaIsSet",                omega_set_axm_entry),
  ("ThmUniversalClassInductive",   v_ind_thm_entry),
  ("ThmOmegaInductive",            omega_ind_thm_entry),
  ("ThmOrdinalsInductive",         on_ind_thm_entry),
  ("ThmOmegaTransitive",           tr_omega_thm_entry),
  ("ThmOmegaOrdinal",              ord_omega_thm_entry),
  ("ThmOmegaInOrdinals",           omega_in_on_thm_entry),
  ("DefIsCardinal",                isCard_def_entry),
  ("ThmOmegaCardinal",             omega_card_thm_entry),
  ("ThmOrdinalsCardinal",          on_card_thm_entry),
  ("ThmUniversalClassNotCardinal", v_not_card_thm_entry),
  ("DefGrothendieckUniverse",      universe_def_entry),
  ("ThmUniversalClassIsUniverse",  v_universe_thm_entry),
  ("AxmTarskiUniverses",           tarski_axm_entry),
  ("ThmTransitiveClassInduction",  transitive_class_induction_thm_entry),
  ("RulSoundnessOfFullTheory",     soundness_of_F_axm_entry),
  ("StmSemanticCompletenessOfFullTheory", semantic_completeness_of_F_axm_entry),
  ("StmNegationCompletenessOfFullTheory", negation_completeness_of_F_axm_entry),
  ("StmBaseSubtheoryOfFull",       in_T_then_in_F_axm_entry),
  ("DefDunaevOrderedPair",         dunaev_opair_def_entry),
  ("ThmDunaevFirstProjection",     dunaev_pr1_thm_entry),
  ("ThmDunaevSecondProjection",    dunaev_pr2_thm_entry),
  ("DefLimitOrdinal",              limit_ord_def_entry),
  ("DefIndexedUnionClosed",        indexed_union_closed_def_entry),
  ("DefVonNeumannStageLaws",       v_stage_laws_def_entry),
  ("DefVonNeumannStageGraph",      v_stage_graph_def_entry),
  ("DefSetRankLaws",               set_rank_laws_def_entry),
  ("DefSetRankGraph",              set_rank_graph_def_entry),
  ("ThmUniverseInterOnIsOrdinal",  universe_inter_on_ord_thm_entry),
  ("ThmUniverseUnionClosedFromIndexedUnion", universe_union_closed_from_indexed_union_thm_entry),
  ("ThmUniverseInterOnIsLimitOrdinal", universe_inter_on_is_limit_ord_thm_entry),
  ("ThmVonNeumannStageSubUniverse", v_stage_sub_universe_thm_entry),
  ("ThmUniverseSubVonNeumannStage", universe_sub_v_stage_thm_entry),
  ("ThmUniverseEqVonNeumannStageInterOn", universe_eq_v_stage_inter_on_thm_entry),
  ("DefDomainRestriction",         domain_restriction_def_entry),
  ("DefTransfiniteApproximation",  transfinite_approx_def_entry),
  ("DefTransfiniteRecursionGraph", transfinite_rec_graph_def_entry),
  ("DefVonNeumannStepGenerator",   von_neumann_step_g_def_entry),
  ("ThmTransfiniteApproxCoherence", transfinite_approx_coherence_thm_entry),
  ("ThmTransfiniteRecursionEquation", transfinite_recursion_equation_thm_entry),
  ("ThmTransfiniteRecursionUniqueness", transfinite_recursion_uniqueness_thm_entry),
  ("ThmVonNeumannHierarchyByTransfiniteRecursion", von_neumann_hierarchy_by_recursion_thm_entry),
  ("DefPowerClass",                power_class_def_entry),
  ("AxmUnion",                     union_axm_entry),
  ("RulOmnis",                     omnis_rul_entry),

  (* Section 4: Metalogical Laws *)
  ("AxmMetaInstantiation",         instantiation_def_entry),
  ("AxmMetaGeneralisation",        generalisation_def_entry),
  ("AxmMetaConecessitation",       conecessitation_def_entry),
  ("DefAtMostOneBinder",           uniq_def_entry),
  ("DefExistsUniqueBinder",        exis_uniq_def_entry),
  ("AxmMetaClassComprehension",    class_comprehension_meta_axm_entry),
  ("DefReducedVarSubst",           reduced_var_subst_def_entry),
  ("ThmReducedVarSubstLaws",       reduced_var_subst_laws_thm_entry),

  (* Section 5: Incompleteness-Related Statements *)
  ("ThmLoeb",                      loeb_thm_entry),
  ("ThmSecondIncompleteness",      second_incompleteness_thm_entry)
];

(* [WHY] An entry name starts with the prefix of its kind: Axm axiom, Def definition, Thm theorem,
   Rul inference rule, Stm statement without a kernel rule (EntryProofs.check_all enforces it).
   Names changed on 2026-11-28 to follow this rule, and two former duplicate registry names, stay
   valid links: the generators write every former name as an extra anchor and page of its entry. *)
val former_entry_names : (string * string) list = [
  ("AxmExtensionality", "ThmExtensionality"),
  ("AxmIntensionality", "ThmIntensionality"),
  ("DefSigmaModel", "ThmSigmaModel"),
  ("DefPiPredicateModel", "ThmPiPredicateModel"),
  ("DefMetaInstantiation", "AxmMetaInstantiation"),
  ("DefMetaGeneralisation", "AxmMetaGeneralisation"),
  ("DefMetaConecessitation", "AxmMetaConecessitation"),
  ("AxmSoundnessOfFullTheory", "RulSoundnessOfFullTheory"),
  ("AxmSemanticCompletenessOfFullTheory", "StmSemanticCompletenessOfFullTheory"),
  ("AxmNegationCompletenessOfFullTheory", "StmNegationCompletenessOfFullTheory"),
  ("AxmBaseSubtheoryOfFull", "StmBaseSubtheoryOfFull"),
  ("AxmCompletenessOfFullTheory", "StmSemanticCompletenessOfFullTheory"),
  ("DefInjectiveFunction", "DefInjectiveClassFunction")
];

fun lookup_entry_by_name (target: string) : (unit -> Entry) =
  let
    fun find [] = raise Fail ("Unknown kernel entry name in order txt file: " ^ target)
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
      "types/" ^ fname,
      "program/types/" ^ fname,
      "../program/types/" ^ fname,
      "/botworkspace/set_theory_prover/program/types/" ^ fname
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
    

