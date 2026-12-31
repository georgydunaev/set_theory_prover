(* The definitions of the pedestal as closed theorems, checked twice. *)
use "mktd1/library/numerals.ML";
use "mktd1/library/checked_twice.ML";
use "mktd1/library/class_definitions.ML";

val (
  proper_class_def_thm,
  empty_set_def_thm,
  ord_def_thm,
  class_of_ordinals_def_thm,
  unary_union_def_thm,
  unary_inter_def_thm,
  big_domain_def_thm,
  singleton_set_def_thm,
  upair_def_thm,
  bin_union_def_thm,
  bin_inter_def_thm,
  ind_def_thm,
  omega_def_thm,
  card_lesseq_def_thm,
  cardinality_def_thm,
  card_less_def_thm,
  is_cardinal_def_thm,
  dunaev_opair_def_thm
) =
  let
    open GlobVar
    val _ = mute ()

    (* 7a. Instantiate each of the 18 named conservative definition rules *)
    val th_proper_def = Thm.ProperClassDef (vK)
    val th_empty_def = Thm.EmptySetDef (vx)
    val th_ord_def = Thm.OrdDef (vA) (vB)
    val th_on_def = Thm.ClassOfOrdinalsDef (vw)
    val th_uunion_def = Thm.UnaryUnionDef (vK) (vx) (vy)
    val th_uinter_def = Thm.UnaryInterDef (vK) (vx) (vy)
    val th_bigdom_def = Thm.BigDomainDef (vF) (vx) (vb)
    val th_sng_def = Thm.SingletonSetDef (va) (vx)
    val th_upair_def = Thm.UPairDef (va) (vb) (vx)
    val th_bunion_def = Thm.BinUnionDef (vA) (vB) (vx)
    val th_binter_def = Thm.BinInterDef (vA) (vB) (vx)
    val th_ind_def = Thm.IndDef (vX) (va)
    val th_omega_def = Thm.OmegaDef (vx) (vQ)
    val th_cle_def = Thm.CardLessEqDef (vA) (vB) (vf)
    val th_card_def = Thm.CardinalityDef (vK) (va)
    val th_clt_def = Thm.CardLessDef (vA) (vB)
    val th_iscard_def = Thm.IsCardinalDef (vC) (vK)
    val th_dopair_def = EqSubst.expanded_cached def_dunaev_opair_cert [vA, vB]

    (* 7b. Verify the 18 conservative definition witnesses
           at load time via both Thm.checkPipeline and Thm.slow_check *)
    val verify_thm = verified_twice "Conservative definition witness verification failed"

    val _ = List.app verify_thm [
      th_proper_def,
      th_empty_def,
      th_ord_def,
      th_on_def,
      th_uunion_def,
      th_uinter_def,
      th_bigdom_def,
      th_sng_def,
      th_upair_def,
      th_bunion_def,
      th_binter_def,
      th_ind_def,
      th_omega_def,
      th_cle_def,
      th_card_def,
      th_clt_def,
      th_iscard_def,
      th_dopair_def
    ]
    val _ = unmute ()
  in
    (fn () => th_proper_def,
     fn () => th_empty_def,
     fn () => th_ord_def,
     fn () => th_on_def,
     fn () => th_uunion_def,
     fn () => th_uinter_def,
     fn () => th_bigdom_def,
     fn () => th_sng_def,
     fn () => th_upair_def,
     fn () => th_bunion_def,
     fn () => th_binter_def,
     fn () => th_ind_def,
     fn () => th_omega_def,
     fn () => th_cle_def,
     fn () => th_card_def,
     fn () => th_clt_def,
     fn () => th_iscard_def,
     fn () => th_dopair_def)
  end;
