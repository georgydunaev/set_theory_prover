(* What a class universe is closed under: a proof of (U class-universe) gives each of its conditions. *)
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

fun universe_elim_powerful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim2_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_tight (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim2_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_pairful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (universe_elim_all5 U th_univ);
