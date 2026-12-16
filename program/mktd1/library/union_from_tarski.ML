(**
  program/mktd1/library/union_from_tarski.ML

  thm_union:  forall x. (x set) --> (U(x) set).
  lem_power_set_from_tarski:  forall x. (x set) --> (P(x) set)  (same universe u; P(x) in u since
  u is Powerful, so P(x) c= u by transitivity and P(x) is a set by HeredityAx).

  [WHY] Operator, 2026-12-03 (plan 6, now in the git history).  The cardinal
  form of limitation of size (thm_size_limitation) does not give unions without Tarski's axiom
  (docs/explain/papers/math/union_and_size.tex; mktd1/library/union_from_tightness.ML for the form that does).  Tarski's
  axiom (axm_tarski_universes) gives the short proof used here:
    x set  ==>  some set u is a universe with x in u            (TarskiAx)
           ==>  u is transitive, so x c= u and every y in x has y c= u
           ==>  U(x) c= u                                       (def_transitive_class, def_class_universe, def_unary_union)
           ==>  U(x) set                                        (HeredityAx)
  Loaded before
  mktd1/library/universe_definitions.ML (which uses it for thm_union and the closure of V under union), so it
  uses only SeqKitBase.
**)

structure UnionFromTarski =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKitBase

  exception UnionFromTarskiError of string
  fun err s = raise UnionFromTarskiError s

  fun setP t = EInject (HPSet t)
  fun union t = EInject (CHUnion t)
  fun power t = EInject (CHPower t)

  val x = EVar vx
  val U = EVar vu
  val z = EVar vz
  val Y = EVar vY

  val gl0 = [setP x]
  val th_ex_u = use (allE (Thm.TarskiAx ()) [x]) (hyp gl0 (setP x))

  (* h :: gl0 |- U(x) set (union) and P(x) set (power), for h = (u universe) /\ (x in u) *)
  fun in_universe power_case h =
    let
      val gl1 = h :: gl0
      val th_h = hyp gl1 h
      val th_parts = fwd (unf def_universe_cert [U]) (andE1 th_h)
      val th_univ = andE1 th_parts
      val th_x_u = andE2 th_h
      val th_u_set = andE2 th_parts
      val th_univ_unf = fwd (unf def_class_universe_cert [U]) th_univ
      val th_pre_unf = fwd (unf def_class_preuniverse_cert [U]) (andE2 th_univ_unf)
      (* (((Tr(u) /\ Hereditary(u)) /\ (Powerful(u) /\ Tight(u))) /\ Pairful(u)) *)
      val th_tr = andE1 (andE1 (andE1 th_pre_unf))
      val th_tr_unf = fwd (unf def_transitive_class_cert [U]) th_tr
      (* forall B. (B in u --> B c= u) *)
      fun sub_u th_in = let val (t, _) = dest_in (concl th_in) in use (allE th_tr_unf [t]) th_in end
      fun hered t th_sub = use (allE (HeredityAx (vA) (vB)) [t, U])
                               (andI th_sub th_u_set)
      val th_powerful = fwd (unf def_powerful_class_cert [U]) (andE1 (andE2 (andE1 th_pre_unf)))
      val th_px_u = use (allE th_powerful [x]) th_x_u
    in
      if power_case then hered (power x) (sub_u th_px_u) else
      let
        val h_z = In z (union x)
        val gl2 = h_z :: gl1
        val th_z_ux = fwd (elem def_unary_union_cert [x] z) (hyp gl2 h_z)
        val th_ex_y = andE2 th_z_ux
        fun in_y h2 =
          let
            val gl3 = h2 :: gl2
            val th_h2 = hyp gl3 h2
            val th_y_x = andE1 th_h2
            val th_z_y = andE2 th_h2
            val th_y_u = subE (lift gl3 (sub_u th_x_u)) th_y_x
          in
            subE (sub_u th_y_u) th_z_y
          end
        val th_z_u = exE_as vY th_ex_y in_y
      in
        hered (union x) (subI (union x) U vz th_z_u)
      end
    end
in
  val thm_union_set_from_tarski : Thm = allI vx (impI (exE_as vu th_ex_u (in_universe false)))
  val thm_power_set_from_tarski : Thm = allI vx (impI (exE_as vu th_ex_u (in_universe true)))

end
end;

val thm_union_set_from_tarski =
  DefGen.verify "lem_union_set_from_tarski" UnionFromTarski.thm_union_set_from_tarski;
val lem_power_set_from_tarski =
  DefGen.verify "lem_power_set_from_tarski" UnionFromTarski.thm_power_set_from_tarski;
