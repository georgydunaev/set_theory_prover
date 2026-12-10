(**
  program/types/union_from_tarski.ML

  3.106 thm_union axm_union derived:  forall x. (x set) --> (U(x) set),  without Thm.UnionSetAx.

  [WHY] Plan 6 (docs/PLAN_6_UNION_AND_CARD_ORDER.md), operator 2026-12-03.  Levy's argument
  derives union from limitation of size, but the core also has Tarski's axiom (3.73 axm_tarski_universes), which
  gives the short proof used here:
    x set  ==>  some set u is a universe with x in u            (TarskiAx)
           ==>  u is transitive, so x c= u and every y in x has y c= u
           ==>  U(x) c= u                                       (3.15 def_transitive_class, 3.71 def_class_universe, def_unary_union)
           ==>  U(x) set                                        (HeredityAx)
  The statement is the one of Thm.UnionSetAx, compared syntactically below.  Loaded before
  types/universe_definitions.ML (which uses it for 3.106 thm_union and the closure of V under union), so it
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

  val x = EVar vx
  val U = EVar vu
  val z = EVar vz
  val Y = EVar vY

  val gl0 = [setP x]
  val th_ex_u = use (allE (Thm.TarskiAx ()) [x]) (hyp gl0 (setP x))

  (* h :: gl0 |- U(x) set, for h = (u universe) /\ (x in u) *)
  fun in_universe h =
    let
      val gl1 = h :: gl0
      val th_h = hyp gl1 h
      val th_parts = fwd (unf def_universe_cert [U]) (andE1 th_h)
      val th_univ = andE1 th_parts
      val th_x_u = andE2 th_h
      val th_u_set = andE2 th_parts
      val th_univ_unf = fwd (unf def_class_universe_cert [U]) th_univ
      (* ((omega in u) /\ ((Tr(u) /\ Hereditary(u)) /\ ...)) /\ Pairful(u) *)
      val th_tr = andE1 (andE1 (andE2 (andE1 th_univ_unf)))
      val th_tr_unf = fwd (unf def_transitive_class_cert [U]) th_tr
      (* forall B. (B in u --> B c= u) *)
      fun sub_u th_in = let val (t, _) = dest_in (concl th_in) in use (allE th_tr_unf [t]) th_in end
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
      val th_ux_sub_u = subI (union x) U vz th_z_u
      val th_hered = allE (Thm.HeredityAx (LVariable_id vA) (LVariable_id vB)) [union x, U]
    in
      use th_hered (andI th_ux_sub_u th_u_set)
    end

  val th_body = exE_as vu th_ex_u in_universe
in
  val thm_union_set_from_tarski : Thm = allI vx (impI th_body)

  (* the same statement as the primitive, so that entries can switch to this theorem *)
  val _ =
    if Thm.Stmt_Expression thm_union_set_from_tarski = Thm.Stmt_Expression (Thm.UnionSetAx ())
    then ()
    else err "the derived statement differs from UnionSetAx"
  val _ =
    if List.exists (fn a => a = "axm_union") (Thm.axioms_used (Thm.prf thm_union_set_from_tarski))
    then err "the derivation uses UnionSetAx"
    else ()
end
end;

val thm_union_set_from_tarski =
  DefGen.verify "lem_union_set_from_tarski" UnionFromTarski.thm_union_set_from_tarski;
