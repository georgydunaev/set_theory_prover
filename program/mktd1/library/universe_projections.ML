(* What a class universe is closed under: introduction and projections. *)
use "mktd1/library/checked_twice.ML";

fun preuniverse_def_at (U : Class.Expression) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
  in
    inst loU (Thm.ClassPreuniverseDef vU)
  end;

fun universe_def_at (U : Class.Expression) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
  in
    inst loU (Thm.ClassUniverseDef vU)
  end;

fun universe_elim_all6 (U : Class.Expression) (th_univ : Thm) : Thm =
  def_to_elim (Weak (ctx_of th_univ) (universe_def_at U)) th_univ;

fun universe_elim_omega_in (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (universe_elim_all6 U th_univ);

fun universe_elim_preuniverse (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (universe_elim_all6 U th_univ);

fun preuniverse_elim_all5 (U : Class.Expression) (th_pre : Thm) : Thm =
  def_to_elim (Weak (ctx_of th_pre) (preuniverse_def_at U)) th_pre;

fun universe_elim_all5 (U : Class.Expression) (th_univ : Thm) : Thm =
  preuniverse_elim_all5 U (universe_elim_preuniverse U th_univ);

fun universe_elim_transitive (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim1_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_hereditary (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim1_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_powerful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim2_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_tight (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim2_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_pairful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (universe_elim_all5 U th_univ);

fun universe_elim_transitive_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_tr = universe_elim_transitive U th_univ
    val th_def = inst loU (Thm.TransDef (vA) (vB))
  in
    def_to_elim (Weak (ctx_of th_tr) th_def) th_tr
  end;

fun universe_elim_hereditary_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_he = universe_elim_hereditary U th_univ
    val th_def = inst loU (Thm.HereditaryDef (vA) (vB) (vX))
  in
    def_to_elim (Weak (ctx_of th_he) th_def) th_he
  end;

fun universe_elim_powerful_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_pw = universe_elim_powerful U th_univ
    val th_def = inst loU (Thm.PowerfulDef (vU) (vB))
  in
    def_to_elim (Weak (ctx_of th_pw) th_def) th_pw
  end;

fun universe_elim_tight_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_tg = universe_elim_tight U th_univ
    val th_def = inst loU (Thm.TightDef (vU) (vB))
  in
    def_to_elim (Weak (ctx_of th_tg) th_def) th_tg
  end;

fun universe_elim_pairful_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_pf = universe_elim_pairful U th_univ
    val th_def = inst loU (Thm.PairfulDef (vU) (vA) (vB))
  in
    def_to_elim (Weak (ctx_of th_pf) th_def) th_pf
  end;

fun universe_intro
  (U : Class.Expression)
  (th_omega_in : Thm)
  (th_transitive : Thm)
  (th_hereditary : Thm)
  (th_powerful : Thm)
  (th_tight : Thm)
  (th_pairful : Thm) : Thm =
  let
    val th_23 = AndR th_transitive th_hereditary
    val th_45 = AndR th_powerful th_tight
    val th_2345 = AndR th_23 th_45
    val th_pre5 = AndR th_2345 th_pairful
    val th_pre = def_to_intro (Weak (ctx_of th_pre5) (preuniverse_def_at U)) th_pre5
    val th_all6 = AndR th_omega_in th_pre
  in
    def_to_intro (Weak (ctx_of th_all6) (universe_def_at U)) th_all6
  end;

val (
  u_universe_ctx_omega_in_thm,
  u_universe_ctx_transitive_thm,
  u_universe_ctx_hereditary_thm,
  u_universe_ctx_powerful_thm,
  u_universe_ctx_tight_thm,
  u_universe_ctx_pairful_thm,
  u_universe_ctx_transitive_unfolded_thm,
  u_universe_ctx_hereditary_unfolded_thm,
  u_universe_ctx_powerful_unfolded_thm,
  u_universe_ctx_tight_unfolded_thm,
  u_universe_ctx_pairful_unfolded_thm,
  u_universe_ctx_roundtrip_thm,
  forall_u_universe_omega_in_thm,
  forall_u_universe_transitive_thm,
  forall_u_universe_hereditary_thm,
  forall_u_universe_powerful_thm,
  forall_u_universe_tight_thm,
  forall_u_universe_pairful_thm,
  forall_u_universe_transitive_unfolded_thm,
  forall_u_universe_hereditary_unfolded_thm,
  forall_u_universe_powerful_unfolded_thm,
  forall_u_universe_tight_unfolded_thm,
  forall_u_universe_pairful_unfolded_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val ctU : Class.Expression = EVar vU
    val fm_u_univ : Truth.Expression = EInject (HPClassUniverse ctU)
    val th_hyp_u : Thm = Ident Fau fm_u_univ

    (* 6a. Context-sequents [(U class-universe)] |- P(U) *)
    val th_ctx_omega = universe_elim_omega_in ctU th_hyp_u
    val th_ctx_trans = universe_elim_transitive ctU th_hyp_u
    val th_ctx_hered = universe_elim_hereditary ctU th_hyp_u
    val th_ctx_power = universe_elim_powerful ctU th_hyp_u
    val th_ctx_tight = universe_elim_tight ctU th_hyp_u
    val th_ctx_pairf = universe_elim_pairful ctU th_hyp_u

    (* 6b. Context-sequents with unfolded conservative definitions of each property *)
    val th_ctx_trans_unf = universe_elim_transitive_unfolded ctU th_hyp_u
    val th_ctx_hered_unf = universe_elim_hereditary_unfolded ctU th_hyp_u
    val th_ctx_power_unf = universe_elim_powerful_unfolded ctU th_hyp_u
    val th_ctx_tight_unf = universe_elim_tight_unfolded ctU th_hyp_u
    val th_ctx_pairf_unf = universe_elim_pairful_unfolded ctU th_hyp_u

    (* 6c. Round-trip reconstruction [(U class-universe)] |- (U class-universe) via universe_intro *)
    val th_ctx_roundtrip =
      universe_intro ctU
        th_ctx_omega th_ctx_trans th_ctx_hered th_ctx_power th_ctx_tight th_ctx_pairf

    (* Helper to close [(U class-universe)] |- C(U) into |- forall (U:Class), ((U class-universe) -> C(U)) *)
    fun close_forall_u (th_in_ctx : Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_u: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) vU vU TClass th_impl
      end

    (* 6d. Closed universal theorems |- forall (U:Class), ((U class-universe) -> P(U)) *)
    val th_fa_omega = close_forall_u th_ctx_omega
    val th_fa_trans = close_forall_u th_ctx_trans
    val th_fa_hered = close_forall_u th_ctx_hered
    val th_fa_power = close_forall_u th_ctx_power
    val th_fa_tight = close_forall_u th_ctx_tight
    val th_fa_pairf = close_forall_u th_ctx_pairf
    val th_fa_trans_unf = close_forall_u th_ctx_trans_unf
    val th_fa_hered_unf = close_forall_u th_ctx_hered_unf
    val th_fa_power_unf = close_forall_u th_ctx_power_unf
    val th_fa_tight_unf = close_forall_u th_ctx_tight_unf
    val th_fa_pairf_unf = close_forall_u th_ctx_pairf_unf

    (* 6e. Verify all 23 derivations through both Thm.checkPipeline and Thm.slow_check *)
    val verify_thm = verified_twice "Grothendieck Universe general theorem verification failed"

    val _ = List.app verify_thm [
      th_ctx_omega,
      th_ctx_trans,
      th_ctx_hered,
      th_ctx_power,
      th_ctx_tight,
      th_ctx_pairf,
      th_ctx_trans_unf,
      th_ctx_hered_unf,
      th_ctx_power_unf,
      th_ctx_tight_unf,
      th_ctx_pairf_unf,
      th_ctx_roundtrip,
      th_fa_omega,
      th_fa_trans,
      th_fa_hered,
      th_fa_power,
      th_fa_tight,
      th_fa_pairf,
      th_fa_trans_unf,
      th_fa_hered_unf,
      th_fa_power_unf,
      th_fa_tight_unf,
      th_fa_pairf_unf
    ]
    val _ = unmute ()
  in
    (fn () => th_ctx_omega,
     fn () => th_ctx_trans,
     fn () => th_ctx_hered,
     fn () => th_ctx_power,
     fn () => th_ctx_tight,
     fn () => th_ctx_pairf,
     fn () => th_ctx_trans_unf,
     fn () => th_ctx_hered_unf,
     fn () => th_ctx_power_unf,
     fn () => th_ctx_tight_unf,
     fn () => th_ctx_pairf_unf,
     fn () => th_ctx_roundtrip,
     fn () => th_fa_omega,
     fn () => th_fa_trans,
     fn () => th_fa_hered,
     fn () => th_fa_power,
     fn () => th_fa_tight,
     fn () => th_fa_pairf,
     fn () => th_fa_trans_unf,
     fn () => th_fa_hered_unf,
     fn () => th_fa_power_unf,
     fn () => th_fa_tight_unf,
     fn () => th_fa_pairf_unf)
  end;
