(** Example: "
fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));
" **)


(*** 1) Propositional logic ***)

fun A01_axm_entry () : Entry = (
{
  field_title       = "A01",
  field_yty         = YAxm,
  field_opt_f       = SOME (A01_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A01_axm () = (
  Entry.show ( A01_axm_entry ())
);



fun A02_axm_entry () : Entry = (
{
  field_title       = "A02",
  field_yty         = YAxm,
  field_opt_f       = SOME (A02_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A02_axm () = (
  Entry.show ( A02_axm_entry ())
);



fun A03_axm_entry () : Entry = (
{
  field_title       = "A03",
  field_yty         = YAxm,
  field_opt_f       = SOME (A03_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A03_axm () = (
  Entry.show ( A03_axm_entry ())
);



fun A04_axm_entry () : Entry = (
{
  field_title       = "A04",
  field_yty         = YAxm,
  field_opt_f       = SOME (A04_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A04_axm () = (
  Entry.show ( A04_axm_entry ())
);



fun A05_axm_entry () : Entry = (
{
  field_title       = "A05",
  field_yty         = YAxm,
  field_opt_f       = SOME (A05_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A05_axm () = (
  Entry.show ( A05_axm_entry ())
);



fun A06_axm_entry () : Entry = (
{
  field_title       = "A06",
  field_yty         = YAxm,
  field_opt_f       = SOME (A06_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A06_axm () = (
  Entry.show ( A06_axm_entry ())
);



fun A07_axm_entry () : Entry = (
{
  field_title       = "A07",
  field_yty         = YAxm,
  field_opt_f       = SOME (A07_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A07_axm () = (
  Entry.show ( A07_axm_entry ())
);



fun A08_axm_entry () : Entry = (
{
  field_title       = "A08",
  field_yty         = YAxm,
  field_opt_f       = SOME (A08_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A08_axm () = (
  Entry.show ( A08_axm_entry ())
);



fun A09_axm_entry () : Entry = (
{
  field_title       = "A09",
  field_yty         = YAxm,
  field_opt_f       = SOME (A09_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A09_axm () = (
  Entry.show ( A09_axm_entry ())
);



fun A10_axm_entry () : Entry = (
{
  field_title       = "A10",
  field_yty         = YAxm,
  field_opt_f       = SOME (A10_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A10_axm () = (
  Entry.show ( A10_axm_entry ())
);



fun A11_axm_entry () : Entry = (
{
  field_title       = "A11",
  field_yty         = YAxm,
  field_opt_f       = SOME (A11_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A11_axm () = (
  Entry.show ( A11_axm_entry ())
);



fun A12_axm_entry () : Entry = (
{
  field_title       = "A12",
  field_yty         = YAxm,
  field_opt_f       = SOME (A12_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A12_axm () = (
  Entry.show ( A12_axm_entry ())
);

(*** 2) Predicate logic ***)

fun D1_axm_entry () : Entry =
{
  field_title       = "Discourse domain is non-empty",
  field_yty         = YAxm,
  field_opt_f       = SOME (D1_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun D1_axm () = (Entry.show ( D1_axm_entry ()));

(**

fun FI_rul_entry () : Entry =
{
  field_title       = "Forall Instantiation",
  field_yty         = YRul,
  field_opt_f       = SOME (FI_rul_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun FI_rul () = (Entry.show (FI_rul_entry ()));



fun EI_rul_entry () : Entry =
{
  field_title       = "Exists Instantiation",
  field_yty         = YRul,
  field_opt_f       = SOME (EI_rul_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun EI_rul () = (Entry.show (EI_rul_entry ()));



fun FA_rul_entry () : Entry =
{
  field_title       = "Forall Abstraction",
  field_yty         = YRul,
  field_opt_f       = SOME (FA_rul_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun FA_rul () = (Entry.show (FA_rul_entry ()));



fun EA_rul_entry () : Entry =
{
  field_title       = "Exists Abstraction",
  field_yty         = YRul,
  field_opt_f       = SOME (EA_rul_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun EA_rul () = (Entry.show (EA_rul_entry ()));

**)

(*** 3) Set/class-theoretic foundations of mathematics ***)

(**
fun CCR_rul_entry () : Entry =
{
  field_title       = "Class comprehension",
  field_yty         = YRul,
  field_opt_f       = SOME (EA_rul_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun EA_rul () = (Entry.show (EA_rul_entry ()));

**)

fun isSet_def_entry () : Entry = (
{
  field_title       = (
        (strquote "Is a set")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (isSet_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun isSet_def () = (
  Entry.show ( isSet_def_entry ())
);


fun isProper_def_entry () : Entry = (
{
  field_title       = (
        (strquote "Is a proper class")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (isProper_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun isProper_def () = (Entry.show (isProper_def_entry ()));


fun empty_set_def_entry () : Entry = (
{
  field_title       = "Empty set",
  field_yty         = YDef,
  field_opt_f       = SOME (empty_set_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun empty_set_def () = (Entry.show ( empty_set_def_entry ()));


fun universal_class_def_entry () : Entry =
{
  field_title       = "Universal class",
  field_yty         = YDef,
  field_opt_f       = SOME (universal_class_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun universal_class_def () = (Entry.show ( universal_class_def_entry ()));







fun subclass_def_entry () : Entry =
{
  field_title       = (
      "Subclass relation"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (subclass_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun subclass_def () = (Entry.show (subclass_def_entry ()));



fun emptyset_is_subclass_thm_entry () : Entry =
{
  field_title       = (
      "Example: " ^
      (strquote "The empty class is a subclass of any class")
    ^ " statement"
    ),
  field_yty         = YThm,
  field_opt_f       = SOME (emptyset_is_subclass_thm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun emptyset_is_subclass_thm () = (Entry.show ( emptyset_is_subclass_thm_entry ()));



fun in_sound_left_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Membership respects equality from the left"
      )
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (in_sound_left_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun in_sound_left_axm () = (Entry.show ( in_sound_left_axm_entry ()));



fun in_sound_right_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Membership respects equality from the right"
      )
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (in_sound_right_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun in_sound_right_axm () = (Entry.show ( in_sound_right_axm_entry ()));






fun extensionality_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Extensionality"
      )
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (extensionality_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun extensionality_axm () = (Entry.show ( extensionality_axm_entry ()));



fun intensionality_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Intensionality(admissible)"(**)
      )
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (intensionality_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun intensionality_axm () = (Entry.show ( intensionality_axm_entry ()));



fun heredity_axm_entry () : Entry =
{
  field_title       = (
        (strquote
        "Heredity"
        )
      ^ "(a subclass of a set is also a set)"
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (heredity_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun heredity_axm () = (Entry.show ( heredity_axm_entry ()));



fun exponent_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Exponent"
      )
      ^ "(powerclass of a set is also a set)"
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (exponent_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun exponent_axm () = (Entry.show ( exponent_axm_entry ()));



fun regularity_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Regularity"
      )
      ^ "(only universal class is equal to its powerclass)"
    ),
  field_yty         = YAxm,
  field_opt_f       = SOME (regularity_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun regularity_axm () = (Entry.show ( regularity_axm_entry ()));





fun hereditary_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is hereditary")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (hereditary_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun hereditary_def () = (Entry.show ( hereditary_def_entry ()));


fun powerful_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is powerful")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (powerful_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun powerful_def () = (Entry.show ( powerful_def_entry ()));


fun pairful_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is pairful")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (pairful_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun pairful_def () = (Entry.show ( pairful_def_entry ()));


fun tight_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is tight")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (tight_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun tight_def () = (Entry.show ( tight_def_entry ()));

(*

fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_f       = SOME (_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));

*)




fun trans_def_entry () : Entry =
{
  field_title       = (
        "Transitivity"
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_f       = SOME (trans_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun trans_def () = (Entry.show ( trans_def_entry ()));



fun ord_def_entry () : Entry =
{
  field_title       = "Ordinality predicate",
  field_yty         = YDef,
  field_opt_f       = SOME (ord_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  ord_def () = (
  Entry.show ( ord_def_entry ())
);




(*** 4) Metalogical laws(WIP) ***)

fun class_comprehension_axm_entry () : Entry = (
{
  field_title       = "Class comprehension axiom schema(meta,WIP)",
  field_yty         = YAxm,
  field_opt_f       = SOME (class_comprehension_axm_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun class_comprehension_axm () = (
  Entry.show ( class_comprehension_axm_entry ())
);


fun uniq_def_entry () : Entry =
{
  field_title       = (
        "Quantifier "
      ^ (string_textquote NONE "unique")
      ^ "(meta,WIP)"
    ),     (*" add side conditions for variables in phi"*)    
  field_yty         = YDef,
  field_opt_f       = SOME (uniq_def_f ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun uniq_def () = (
  Entry.show (uniq_def_entry ())
);




(***
    val _ = class_comprehension_axm ();
    val _ = isSet_def ();
    val _ = isProper_def ();
    (*
    val _ = unordered_pair_def ();
    val _ = ordered_pair_def ();
    *)
    val _ = empty_set_def ();
    val _ = universal_class_def ();
    val _ = emptyset_is_subclass_thm ();
    val _ = extensionality_axm ();
    val _ = intensionality_axm ();
    val _ = heredity_axm ();

    val _ = power_axm ();
    val _ = regularity_axm ();
    val _ = trans_def ();
    val _ = ord_def ();
    val _ = on_def ();
    val _ = on_ord_thm ();
    val _ = unary_union_def ()
    val _ = unary_intersection_def ()
    val _ = big_domain_def ();
    val _ =     class_if_then_else_def ();
    val _ =    simple_if_then_else_def ();
    val _ = dependent_if_then_else_def ();
    val _ = value_def ();
    val _ = image_def ();
    val _ = uniq_def ();
    val _ = exis_uniq_def ();
    val _ = is_singleton_def ();
    val _ = is_set_valued_def ();
    val _ = has_concentrated_def ();
    val _ = flat_def ();
    val _ = family_def ();
    val _ = class_function_def ();
    val _ = function_def ();
    val _ = lesseq_def ();
    val _ = card_def ();
    val _ = less_def ();
    val _ = size_limitation_axm ();
    val _ = hereditary_def ();
    val _ = powerful_def ();
    val _ = pairful_def ();
    val _ = tight_def ();
(*!!!!*)
    (**
    val _ = print_endl ("Def.:   {a}  = {(x:Class) | (x=a)}");
    **)
    val _ = singleton_def ();
    (**
    val _ = print_endl ("Def.:  {a,b} = {(x:Class) | (x=a) "^sOr^" (x=b)}");
    **)
    val _ =     upair_def ();
    val sc0 = sEmptySet;
    val sc1 = "{"^sc0^"}";
    val sc2 = "{"^sc0^","^sc1^"}";
    val sc3 = "{"^sc0^","^sc1^","^sc2^"}";
    val _ = print_endl ("Def.:  (0:Class) =  " ^ sc0);
    val _ = print_endl ("Def.:  (1:Class) = "  ^ sc1);
    val _ = print_endl ("Def.:  (2:Class) = "  ^ sc2);
    val _ = print_endl ("Def.:  (3:Class) = "  ^ sc3);
    val _ = print_endl ("Def.:  ...");    
    val _ = print_endl ("General definition which works for proper classes: (TBI) ")
    val _ = print_endl ("Def.:  mark(A,n) = { {0,n} } "^sBinUnion^" { ( { {{a}} , n } : Class ) | (a "^sIn^" A)}");
    val _ = print_endl ("Def.:      [] = "^sEmptySet);
    val _ = print_endl ("Def.:     [A] = mark(A,1)");
    val _ = print_endl ("Def.:   [A,B] = mark(A,1) "^sBinUnion^" mark(B,2)");
    val _ = print_endl ("Def.:  ...");
    val _ = print_endl ("Def.:  pr1(L) = {(a:Class) | ({{{a}},1} "^sIn^" L)}");
    val _ = print_endl ("Def.:  pr2(L) = {(b:Class) | ({{{b}},2} "^sIn^" L)}");
    val _ = print_endl ("Def.:  ...");
    (*
    val _ = print_endl ("Def.:     nil = []");    
    val _ = print_endl ("Def.:     nil = []");
    *)   
    val _ = print_endl ("Def.:  X :: L = write(push(L),X)");
    (** maybe todo change
    val _ = print_endl ("Def.:  (a,b) = {{a,a},{a,b}}");
    **)    
    val _ = kuratowsky_opair_def ();

    val _ = print_endl ("Special Def.:  (x "^sBinUnion^" y) = "^sUnion^"{a,b}                                       ( bad def)");
    val _ = print_endl ("General Def.:  (A "^sBinUnion^" B) = {(z:Class) | (z "^sIn^" A) "^sOr^" (z "^sIn^" B)}              (good def)");
    val _ =  binary_union_def ();
    val _ =  binary_inter_def ();        


    (**
    val _ = print_endl ("Def.:  Ind(X) <-> (("^sEmptySet^sIn^"X) "^sAnd^" ("^sFora^" a, (a "^sIn^" X) -> ((a "^sBinUnion^" {a}) "^sIn^" X))");
    **)
    val _ = ind_def ();
    
    val _ = print_endl ("Special Def.:  "^sOmega^" = "^sInter^"{(q:Class) | Ind(q)}                              ( bad def)");
    val _ = print_endl ("General Def.:  "^sFora^" x, (x "^sIn^" "^sOmega^") "^sIff^" ("^sFora^" Q, Ind(Q) "^sImpl^" (x "^sIn^" Q))                 (good def)");
    val _ = omega_def ();

(**
    val _ = print_endl ("Thm.:  ("^sOmega^" set)");
**)
    val _ = omega_set_axm ();
    (**
    val _ = print_endl ("Thm.:  Ind(V)");
    **)
    val _ = v_ind_thm ();
    (**
    val _ = print_endl ("Thm.:  Ind("^sOmega^")");
    **)
    val _ = omega_ind_thm ();
(** 
    val _ = print_endl ("Thm.:  Ind(On)");
    val _ = print_endl ("Thm.:  Tr("^sOmega^")");
    val _ = print_endl ("Thm.:  Ord("^sOmega^")");
    val _ = print_endl ("Thm.:  ("^sOmega^sIn^"On)");
**)
    val _ = on_ind_thm ();
    val _ = tr_omega_thm ();
    val _ = ord_omega_thm ();
    val _ = omega_in_on_thm ();

    (**
    val _ = print_endl ("Def.:  Card(K) <-> ("^sExis^" C, |C| = K)");
    **)
    val _ = isCard_def ();

    (**
    val _ = print_endl ("Thm.:  Card("^sOmega^")");
    **)
    val _ = omega_card_thm ();
    (**
    val _ = print_endl ("Thm.:  Card(On)");
    **)
    val _ = on_card_thm ();
    (**
    val _ = print_endl ("Thm.:  "^sNeg^"Card(V)");
    **)
    val _ = v_not_card_thm ();
    
    val _ = universe_def ();
    val _ = v_universe_thm ();
    val _ = tarski_axm ();
    val _ = transitive_class_induction_thm ();
    val _ = soundness_of_T_axm ();
    val _ = soundness_of_F_axm ();
    val _ = completeness_of_F_axm ();
    val _ = in_T_then_in_F_axm ();
***)

