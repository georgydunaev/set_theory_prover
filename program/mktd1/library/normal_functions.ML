(* Normal functions, fixed points and the Veblen property.
   As stated, no class is normal or has the Veblen property: the conditions speak about every ordinal class, also ON,
   where a class has the value V. *)
use "mktd1/library/checked_twice.ML";
use "mktd1/library/limit_ordinals.ML";

val def_normal_ord_func_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_normal_ord_func",
      params = [vF],
      extra_bound = [vA, vB, vX],
      lhs = fn [F] => EInject (HP (TpSymbol ("NormalOrdFunc", false, [EInject (HLO (VClass F))])))
             | _ => raise (excErr "def_normal_ord_func: arity mismatch"),
      rhs = fn [F] => (fn [A, B, X] =>
        let
          fun val_F t = EInject (CHValOf (F, t))
          val fm_closure =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                EInject (HPOrd (EVar A)),
                EInject (HPOrd (val_F (EVar A)))
              ))))
          val fm_mono =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [
                    EInject (HPOrd (EVar A)),
                    EInject (HP (TpConj [
                      EInject (HPOrd (EVar B)),
                      EInject (HP (TpIn (EVar A, EVar B)))
                    ]))
                  ])),
                  EInject (HP (TpIn (val_F (EVar A), val_F (EVar B))))
                )))))
          val fm_limit_X =
            EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [EInject (HLO (VClass (EVar X)))])))
          val sup_F_X =
            EInject (CHUnion (EInject (CHImage (F, EVar X))))
          val fm_cont =
            Fora (TyVariable_id (X, TClass))
              (EInject (HP (TpImpl (
                fm_limit_X,
                EInject (HPEq (val_F (EVar X), sup_F_X))
              ))))
        in
          EInject (HP (TpConj [fm_closure, EInject (HP (TpConj [fm_mono, fm_cont]))]))
        end
       | _ => raise (excErr "def_normal_ord_func: extra_bound mismatch"))
       | _ => raise (excErr "def_normal_ord_func: params mismatch")
    }
  end;

(* 8.4 def_ord_fixed_point:
   forall (F:Class) (A:Class), OrdFixedPoint(F, A) <-> ((A ordinal) /\ (F(A) = A)) *)
val def_ord_fixed_point_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_ord_fixed_point",
      params = [vF, vA],
      extra_bound = [],
      lhs = fn [F, A] =>
              EInject (HP (TpSymbol (
                "OrdFixedPoint",
                false,
                [EInject (HLO (VClass F)), EInject (HLO (VClass A))]
              )))
             | _ => raise (excErr "def_ord_fixed_point: arity mismatch"),
      rhs = fn [F, A] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HPOrd A),
          EInject (HPEq (EInject (CHValOf (F, A)), A))
        ])))
       | _ => raise (excErr "def_ord_fixed_point: params mismatch")
    }
  end;

(* 8.5 def_veblen_fixed_point_property:
   forall (F:Class), VeblenFixedPointProperty(F) <->
     forall (B:Class), ((B ordinal) ->
       exists (A:Class), (OrdFixedPoint(F, A) /\ ((B in A) \/ (B = A)))) *)
val def_veblen_fixed_point_prop_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_veblen_fixed_point_property",
      params = [vF],
      extra_bound = [vB, vA],
      lhs = fn [F] =>
              EInject (HP (TpSymbol (
                "VeblenFixedPointProperty",
                false,
                [EInject (HLO (VClass F))]
              )))
             | _ => raise (excErr "def_veblen_fixed_point_property: arity mismatch"),
      rhs = fn [F] => (fn [B, A] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HPOrd (EVar B)),
            Exis (TyVariable_id (A, TClass))
              (EInject (HP (TpConj [
                EInject (HP (TpSymbol (
                  "OrdFixedPoint",
                  false,
                  [EInject (HLO (VClass F)), EInject (HLO (VClass (EVar A)))]
                ))),
                EInject (HP (TpDisj [
                  EInject (HP (TpIn (EVar B, EVar A))),
                  EInject (HPEq (EVar B, EVar A))
                ]))
              ])))
          ))))
       | _ => raise (excErr "def_veblen_fixed_point_property: extra_bound mismatch"))
       | _ => raise (excErr "def_veblen_fixed_point_property: params mismatch")
    }
  end;

(* 8.6 Pedestal-Checked Theorem Witnesses and Specializations *)
val (
  ord_succ_def_thm,
  limit_ord_def_thm,
  normal_ord_func_def_thm,
  ord_fixed_point_def_thm,
  veblen_fixed_point_prop_def_thm,
  ord_succ_emptyset_thm,
  ord_succ_omega_thm,
  limit_ord_omega_iff_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val th_succ = Thm.PedestalDef def_successor_cert [va]
    val th_lim = Thm.PedestalDef def_nonempty_limit_ord_cert [vA]
    val th_norm = Thm.PedestalDef def_normal_ord_func_cert [vF, vA, vB, vX]
    val th_fp = Thm.PedestalDef def_ord_fixed_point_cert [vF, vA]
    val th_veblen = Thm.PedestalDef def_veblen_fixed_point_prop_cert [vF, vB, vA]

    val th_succ_0 = inst (EInject (HLO (VClass eEmptySet))) th_succ
    val th_succ_omega = inst (EInject (HLO (VClass eOmega))) th_succ
    val th_lim_omega = inst (EInject (HLO (VClass eOmega))) th_lim

    val verify_thm = verified_twice "Ordinal definition or specialization theorem check failed"

    val _ = List.app verify_thm [
      th_succ,
      th_lim,
      th_norm,
      th_fp,
      th_veblen,
      th_succ_0,
      th_succ_omega,
      th_lim_omega
    ]
    val _ = unmute ()
  in
    (fn () => th_succ,
     fn () => th_lim,
     fn () => th_norm,
     fn () => th_fp,
     fn () => th_veblen,
     fn () => th_succ_0,
     fn () => th_succ_omega,
     fn () => th_lim_omega)
  end;
