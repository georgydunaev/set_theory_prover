(** Example: "
fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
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
  field_opt_fm      = SOME (A01_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A01_axm_show () = (
  Entry.show ( A01_axm_entry ())
);



fun A02_axm_entry () : Entry = (
{
  field_title       = "A02",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A02_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A02_axm_show () = (
  Entry.show ( A02_axm_entry ())
);



fun A03_axm_entry () : Entry = (
{
  field_title       = "A03",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A03_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A03_axm_show () = (
  Entry.show ( A03_axm_entry ())
);



fun A04_axm_entry () : Entry = (
{
  field_title       = "A04",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A04_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A04_axm_show () = (
  Entry.show ( A04_axm_entry ())
);



fun A05_axm_entry () : Entry = (
{
  field_title       = "A05",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A05_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A05_axm_show () = (
  Entry.show ( A05_axm_entry ())
);



fun A06_axm_entry () : Entry = (
{
  field_title       = "A06",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A06_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A06_axm_show () = (
  Entry.show ( A06_axm_entry ())
);



fun A07_axm_entry () : Entry = (
{
  field_title       = "A07",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A07_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A07_axm_show () = (
  Entry.show ( A07_axm_entry ())
);



fun A08_axm_entry () : Entry = (
{
  field_title       = "A08",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A08_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A08_axm_show () = (
  Entry.show ( A08_axm_entry ())
);



fun A09_axm_entry () : Entry = (
{
  field_title       = "A09",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A09_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A09_axm_show () = (
  Entry.show ( A09_axm_entry ())
);



fun A10_axm_entry () : Entry = (
{
  field_title       = "A10",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A10_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A10_axm_show () = (
  Entry.show ( A10_axm_entry ())
);



fun A11_axm_entry () : Entry = (
{
  field_title       = "A11",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A11_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A11_axm_show () = (
  Entry.show ( A11_axm_entry ())
);



fun A12_axm_entry () : Entry = (
{
  field_title       = "A12",
  field_yty         = YAxm,
  field_opt_fm      = SOME (A12_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun A12_axm_show () = (
  Entry.show ( A12_axm_entry ())
);

(*** 2) Predicate logic ***)

fun D1_axm_entry () : Entry =
{
  field_title       = "Discourse domain is non-empty",
  field_yty         = YAxm,
  field_opt_fm      = SOME (D1_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun D1_axm_show () = (Entry.show ( D1_axm_entry ()));

(**

fun FI_rul_entry () : Entry =
{
  field_title       = "Forall Instantiation",
  field_yty         = YRul,
  field_opt_fm      = SOME (FI_rul_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun FI_rul () = (Entry.show (FI_rul_entry ()));



fun EI_rul_entry () : Entry =
{
  field_title       = "Exists Instantiation",
  field_yty         = YRul,
  field_opt_fm      = SOME (EI_rul_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun EI_rul () = (Entry.show (EI_rul_entry ()));



fun FA_rul_entry () : Entry =
{
  field_title       = "Forall Abstraction",
  field_yty         = YRul,
  field_opt_fm      = SOME (FA_rul_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun FA_rul () = (Entry.show (FA_rul_entry ()));



fun EA_rul_entry () : Entry =
{
  field_title       = "Exists Abstraction",
  field_yty         = YRul,
  field_opt_fm      = SOME (EA_rul_fm ()),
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
  field_opt_fm      = SOME (EA_rul_fm ()),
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
  field_opt_fm      = SOME (isSet_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun isSet_def_show () = (
  Entry.show ( isSet_def_entry ())
);


fun isProper_def_entry () : Entry = (
{
  field_title       = (
        (strquote "Is a proper class")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_fm      = SOME (isProper_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun isProper_def_show () = (Entry.show (isProper_def_entry ()));


fun empty_set_def_entry () : Entry = (
{
  field_title       = "Empty set",
  field_yty         = YDef,
  field_opt_fm      = SOME (empty_set_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun empty_set_def_show () = (Entry.show ( empty_set_def_entry ()));


fun universal_class_def_entry () : Entry =
{
  field_title       = "Universal class",
  field_yty         = YDef,
  field_opt_fm      = SOME (universal_class_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun universal_class_def_show () = (Entry.show ( universal_class_def_entry ()));







fun subclass_def_entry () : Entry =
{
  field_title       = (
      "Subclass relation"
    ),
  field_yty         = YDef,
  field_opt_fm      = SOME (subclass_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun subclass_def_show () = (Entry.show (subclass_def_entry ()));



fun emptyset_is_subclass_thm_entry () : Entry =
{
  field_title       = (
      "Example: " ^
      (strquote "The empty class is a subclass of any class")
    ^ " statement"
    ),
  field_yty         = YThm,
  field_opt_fm      = SOME (emptyset_is_subclass_thm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun emptyset_is_subclass_thm_show () = (Entry.show ( emptyset_is_subclass_thm_entry ()));



fun left_in_sound_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Membership respects equality from the left"
      )
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (left_in_sound_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun left_in_sound_axm_show () = (Entry.show (left_in_sound_axm_entry ()));



fun right_in_sound_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Membership respects equality from the right"
      )
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (right_in_sound_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun right_in_sound_axm_show () = (Entry.show (right_in_sound_axm_entry ()));






fun extensionality_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Extensionality"
      )
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (extensionality_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun extensionality_axm_show () = (Entry.show ( extensionality_axm_entry ()));



fun intensionality_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Intensionality(admissible)"(**)
      )
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (intensionality_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun intensionality_axm_show () = (Entry.show ( intensionality_axm_entry ()));



fun heredity_axm_entry () : Entry =
{
  field_title       = (
        (strquote
        "Heredity"
        )
      ^ "(a subclass of a set is also a set)"
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (heredity_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun heredity_axm_show () = (Entry.show ( heredity_axm_entry ()));



fun exponent_axm_entry () : Entry =
{
  field_title       = (
      (strquote
        "Exponent"
      )
      ^ "(powerclass of a set is also a set)"
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (exponent_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun exponent_axm_show () = (Entry.show ( exponent_axm_entry ()));



fun regularity_axm_entry () : Entry =
{
  field_title       = (
      (strquote
      "Regularity"
      )
      ^ "(only universal class is equal to its powerclass)"
    ),
  field_yty         = YAxm,
  field_opt_fm      = SOME (regularity_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun regularity_axm_show () = (Entry.show ( regularity_axm_entry ()));





fun hereditary_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is hereditary")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_fm      = SOME (hereditary_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun hereditary_def_show () = (Entry.show ( hereditary_def_entry ()));


fun powerful_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is powerful")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_fm      = SOME (powerful_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun powerful_def_show () = (Entry.show ( powerful_def_entry ()));


fun pairful_def_entry () : Entry =
{
  field_title       = (
      (*"Predicate "*)""
      ^ (strquote "Is pairful")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_fm      = SOME (pairful_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun pairful_def_show () = (Entry.show ( pairful_def_entry ()));


fun tight_def_entry () : Entry =
{
  field_title       = (
        (strquote "Is tight")
      ^ " predicate"
    ),
  field_yty         = YDef,
  field_opt_fm      = SOME (tight_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun tight_def_show () = (Entry.show ( tight_def_entry ()));

(*

fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  () = (Entry.show ( _entry ()));


fun _entry () : Entry =
{
  field_title       = "",
  field_yty         = YDef,
  field_opt_fm      = SOME (_fm ()),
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
  field_opt_fm      = SOME (trans_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun trans_def_show () = (Entry.show ( trans_def_entry ()));



fun ord_def_entry () : Entry =
{
  field_title       = "Ordinality predicate",
  field_yty         = YDef,
  field_opt_fm      = SOME (ord_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun  ord_def_show () = (
  Entry.show ( ord_def_entry ())
);




(*** 4) Metalogical laws(WIP) ***)

fun class_comprehension_axm_entry () : Entry = (
{
  field_title       = "Class comprehension axiom schema(meta,WIP)",
  field_yty         = YAxm,
  field_opt_fm      = SOME (class_comprehension_axm_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
});

fun class_comprehension_axm_show () = (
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
  field_opt_fm      = SOME (uniq_def_fm ()),
  field_opt_comment = NONE,
  field_cmd         = Unit_id
};

fun uniq_def_show () = (
  Entry.show (uniq_def_entry ())
);




(***
    val _ = class_comprehension_axm_show ();
    val _ = isSet_def_show ();
    val _ = isProper_def_show ();
    (*
    val _ = unordered_pair_def_show ();
    val _ = ordered_pair_def_show ();
    *)
    val _ = empty_set_def_show ();
    val _ = universal_class_def_show ();
    val _ = emptyset_is_subclass_thm_show ();
    val _ = extensionality_axm_show ();
    val _ = intensionality_axm_show ();
    val _ = heredity_axm_show ();

    val _ = power_axm_show ();
    val _ = regularity_axm_show ();
    val _ = trans_def_show ();
    val _ = ord_def_show ();
    val _ = on_def_show ();
    val _ = on_ord_thm_show ();
    val _ = unary_union_def_show ()
    val _ = unary_intersection_def_show ()
    val _ = big_domain_def_show ();
    val _ =     class_if_then_else_def_show ();
    val _ =    simple_if_then_else_def_show ();
    val _ = dependent_if_then_else_def_show ();
    val _ = value_def_show ();
    val _ = image_def_show ();
    val _ = uniq_def_show ();
    val _ = exis_uniq_def_show ();
    val _ = is_singleton_def_show ();
    val _ = is_set_valued_def_show ();
    val _ = has_concentrated_def_show ();
    val _ = flat_def_show ();
    val _ = family_def_show ();
    val _ = class_function_def_show ();
    val _ = function_def_show ();
    val _ = lesseq_def_show ();
    val _ = card_def_show ();
    val _ = less_def_show ();
    val _ = size_limitation_axm_show ();
    val _ = hereditary_def_show ();
    val _ = powerful_def_show ();
    val _ = pairful_def_show ();
    val _ = tight_def_show ();
(*!!!!*)
    (**
    val _ = print_endl ("Def.:   {a}  = {(x:Class) | (x=a)}");
    **)
    val _ = singleton_def_show ();
    (**
    val _ = print_endl ("Def.:  {a,b} = {(x:Class) | (x=a) "^sOr^" (x=b)}");
    **)
    val _ =     upair_def_show ();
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
    val _ = kuratowsky_opair_def_show ();

    val _ = print_endl ("Special Def.:  (x "^sBinUnion^" y) = "^sUnion^"{a,b}                                       ( bad def)");
    val _ = print_endl ("General Def.:  (A "^sBinUnion^" B) = {(z:Class) | (z "^sIn^" A) "^sOr^" (z "^sIn^" B)}              (good def)");
    val _ =  binary_union_def_show ();
    val _ =  binary_inter_def_show ();        


    (**
    val _ = print_endl ("Def.:  Ind(X) <-> (("^sEmptySet^sIn^"X) "^sAnd^" ("^sFora^" a, (a "^sIn^" X) -> ((a "^sBinUnion^" {a}) "^sIn^" X))");
    **)
    val _ = ind_def_show ();
    
    val _ = print_endl ("Special Def.:  "^sOmega^" = "^sInter^"{(q:Class) | Ind(q)}                              ( bad def)");
    val _ = print_endl ("General Def.:  "^sFora^" x, (x "^sIn^" "^sOmega^") "^sIff^" ("^sFora^" Q, Ind(Q) "^sImpl^" (x "^sIn^" Q))                 (good def)");
    val _ = omega_def_show ();

(**
    val _ = print_endl ("Thm.:  ("^sOmega^" set)");
**)
    val _ = omega_set_axm_show ();
    (**
    val _ = print_endl ("Thm.:  Ind(V)");
    **)
    val _ = v_ind_thm_show ();
    (**
    val _ = print_endl ("Thm.:  Ind("^sOmega^")");
    **)
    val _ = omega_ind_thm_show ();
(** 
    val _ = print_endl ("Thm.:  Ind(On)");
    val _ = print_endl ("Thm.:  Tr("^sOmega^")");
    val _ = print_endl ("Thm.:  Ord("^sOmega^")");
    val _ = print_endl ("Thm.:  ("^sOmega^sIn^"On)");
**)
    val _ = on_ind_thm_show ();
    val _ = tr_omega_thm_show ();
    val _ = ord_omega_thm_show ();
    val _ = omega_in_on_thm_show ();

    (**
    val _ = print_endl ("Def.:  Card(K) <-> ("^sExis^" C, |C| = K)");
    **)
    val _ = isCard_def_show ();

    (**
    val _ = print_endl ("Thm.:  Card("^sOmega^")");
    **)
    val _ = omega_card_thm_show ();
    (**
    val _ = print_endl ("Thm.:  Card(On)");
    **)
    val _ = on_card_thm_show ();
    (**
    val _ = print_endl ("Thm.:  "^sNeg^"Card(V)");
    **)
    val _ = v_not_card_thm_show ();
    
    val _ = universe_def_show ();
    val _ = v_universe_thm_show ();
    val _ = tarski_axm_show ();
    val _ = transitive_class_induction_thm_show ();
    val _ = soundness_of_T_axm_show ();
    val _ = soundness_of_F_axm_show ();
    val _ = completeness_of_F_axm_show ();
    val _ = in_T_then_in_F_axm_show ();
***)

