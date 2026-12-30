(* At most one member, exactly one member. *)
use "mktd1/library/checked_twice.ML";

(* 9.1 def_at_most_one_member (alias "def_unique_pair_member"):
   forall (A:Class), AtMostOneMember(A) <->
     forall (x:Class) (y:Class), (((x in A) /\ (y in A)) -> (x = y)) *)
val def_at_most_one_member_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_at_most_one_member",
      params = [vA],
      extra_bound = [vx, vy],
      lhs = fn [A] =>
              EInject (HP (TpSymbol ("AtMostOneMember", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "def_at_most_one_member: arity mismatch"),
      rhs = fn [A] => (fn [x, y] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpConj [
                EInject (HP (TpIn (EVar x, A))),
                EInject (HP (TpIn (EVar y, A)))
              ])),
              EInject (HPEq (EVar x, EVar y))
            )))))
       | _ => raise (excErr "def_at_most_one_member: extra_bound mismatch"))
       | _ => raise (excErr "def_at_most_one_member: params mismatch")
    }
  end;

val _ = PedestalDefinitions.register_alias "def_unique_pair_member" def_at_most_one_member_cert;

(* 9.2 def_exists_unique_member (alias "def_singleton_member"):
   forall (A:Class), ExistsUniqueMember(A) <->
     ((exists (x:Class), (x in A)) /\
      (forall (x:Class) (y:Class), (((x in A) /\ (y in A)) -> (x = y)))) *)
val def_exists_unique_member_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_exists_unique_member",
      params = [vA],
      extra_bound = [vx, vy],
      lhs = fn [A] =>
              EInject (HP (TpSymbol ("ExistsUniqueMember", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "def_exists_unique_member: arity mismatch"),
      rhs = fn [A] => (fn [x, y] =>
        let
          val fm_ex =
            Exis (TyVariable_id (x, TClass))
              (EInject (HP (TpIn (EVar x, A))))
          val fm_uniq =
            Fora (TyVariable_id (x, TClass))
              (Fora (TyVariable_id (y, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [
                    EInject (HP (TpIn (EVar x, A))),
                    EInject (HP (TpIn (EVar y, A)))
                  ])),
                  EInject (HPEq (EVar x, EVar y))
                )))))
        in
          EInject (HP (TpConj [fm_ex, fm_uniq]))
        end
       | _ => raise (excErr "def_exists_unique_member: extra_bound mismatch"))
       | _ => raise (excErr "def_exists_unique_member: params mismatch")
    }
  end;

val _ = PedestalDefinitions.register_alias "def_singleton_member" def_exists_unique_member_cert;

(* 9.3 Pedestal-Checked Theorem Witnesses and Derived Sequent Theorems *)
val (
  at_most_one_member_def_thm,
  exists_unique_member_def_thm,
  exists_unique_member_ctx_exists_thm,
  exists_unique_member_ctx_uniqueness_unfolded_thm,
  exists_unique_member_ctx_at_most_one_thm,
  forall_exists_unique_to_exists_thm,
  forall_exists_unique_to_uniqueness_unfolded_thm,
  forall_exists_unique_to_at_most_one_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val eA = EVar vA
    val loA = EInject (HLO (VClass eA))

    val th_amo_def = Thm.PedestalDef def_at_most_one_member_cert [vA, vx, vy]
    val th_eu_def = Thm.PedestalDef def_exists_unique_member_cert [vA, vx, vy]

    val fm_eu_A = EInject (HP (TpSymbol ("ExistsUniqueMember", false, [loA])))
    val th_hyp_eu = Ident Fau fm_eu_A
    val th_eu_inst = inst loA th_eu_def
    val th_amo_inst = inst loA th_amo_def

    (* Unfold [ExistsUniqueMember(A)] into conjunction of existence and uniqueness *)
    val th_eu_both = def_to_elim (Weak (ctx_of th_hyp_eu) th_eu_inst) th_hyp_eu
    val th_ctx_ex = and_elim1_I th_eu_both
    val th_ctx_uniq_unf = and_elim2_I th_eu_both

    (* Fold uniqueness into AtMostOneMember(A) via def_at_most_one_member *)
    val th_ctx_amo = def_to_intro (Weak (ctx_of th_ctx_uniq_unf) th_amo_inst) th_ctx_uniq_unf

    fun close_forall_A (th_in_ctx : Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_A: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) vA vA TClass th_impl
      end

    val th_fa_eu_to_ex = close_forall_A th_ctx_ex
    val th_fa_eu_to_uniq_unf = close_forall_A th_ctx_uniq_unf
    val th_fa_eu_to_amo = close_forall_A th_ctx_amo

    val verify_thm = verified_twice "AtMostOneMember / ExistsUniqueMember theorem verification failed"

    val _ = List.app verify_thm [
      th_amo_def,
      th_eu_def,
      th_ctx_ex,
      th_ctx_uniq_unf,
      th_ctx_amo,
      th_fa_eu_to_ex,
      th_fa_eu_to_uniq_unf,
      th_fa_eu_to_amo
    ]
    val _ = unmute ()
  in
    (fn () => th_amo_def,
     fn () => th_eu_def,
     fn () => th_ctx_ex,
     fn () => th_ctx_uniq_unf,
     fn () => th_ctx_amo,
     fn () => th_fa_eu_to_ex,
     fn () => th_fa_eu_to_uniq_unf,
     fn () => th_fa_eu_to_amo)
  end;
