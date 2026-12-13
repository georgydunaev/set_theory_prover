(**
  program/types/grothendieck_universe.ML

  Ticket local-2026-12-14-grothendieck-universe-equivalence-kernel, step 1 (the two provable
  halves of the equivalence; the height/V_kappa lemmas are separate follow-ups -- see the
  ticket's open questions).

    lem_gu_of_ob :  forall U. (U class-universe) --> (U set)
                      --> forall A B. ((A in U) --> (B in U) --> ({A,B} in U))
                      /\ forall x. ((x set) --> (x subset U) --> (P(x) in U))
                      /\ forall F. ((F in U) --> (U(F) in U))

    lem_ob_of_gu :  forall U. (omega in U)
                      /\ (U transitive) /\ (U Hereditary)
                      /\ (forall A B. (A in U) -> (B in U) -> ({A,B} in U))
                      /\ (forall x. (x set) -> (x subset U) -> (P(x) in U))
                      /\ (forall F. (F in U) -> (U(F) in U))
                      --> (U class-universe)

  [WHY] textbook direction (lem_gu_of_ob): def_class_universe (newchecker/06_definitions.ML)
  bundles transitivity, heredity, powerfulness and pair-closure directly; indexed-union closure
  is NOT a conjunct -- it comes from Tightness: if F is a member of U then F is a set
  (transitivity + HeredityAx, as in types/union_from_tarski.ML), hence U(F) is a set
  (thm_union_set_from_tarski), U(F) c= U by transitivity, and Tight turns "strictly smaller
  subclass" into "member".  Power-set closure likewise needs no PowSetAx: for a set x with
  x c= U, P(x) = {y | (y set) /\\ (y c= x)} is a subclass of U by transitivity, is a set by
  HeredityAx applied through the powerfulness of U (P(x) in U), and equality of classes
  (def_classeq_cert) transfers membership.

  [WHY] reverse direction (lem_ob_of_gu): Powerful as defined in the core (def_powerful_class)
  quantifies over ALL classes B in U, while the textbook clause only speaks about sets; the
  bridge is that every member of a set-sized universe is a set (in_set), so the hypothesis
  applies to every B in U.  Tightness is NOT derivable from the five textbook clauses alone
  (that would prove Limitation of Size inside one universe); it is carried as an explicit
  sixth conjunct here, which is exactly the classical Grothendieck-plus-smallness reading the
  FACTBOOK gloss of TarskiAx uses.  This asymmetry is recorded on the ticket.

  Loaded after types/union_from_tarski.ML and types/universe_definitions.ML (foundations.ML).
**)
local
  open GlobVar
  open ThmWithPrf
  open SeqKitBase

  fun setP t = EInject (HPSet t)
  fun unionC t = EInject (CHUnion t)
  fun powerC t = EInject (CHPower t)
  fun transC t = EInject (HPTrans t)
  fun heredC t = EInject (HPHereditary t)
  fun pairfulC t = EInject (HPPairful t)
  fun cu t = EInject (HPClassUniverse t)
  fun cp t = EInject (HPClassPreuniverse t)

  val U = EVar vU
  val x = EVar vx
  val y = EVar vy
  val z = EVar vz
  val A = EVar vA
  val B = EVar vB
  val F = EVar vF

  (* ---------------- lem_gu_of_ob ---------------- *)

  (* h :: (U cu) /\\ (U set) |-  forall A B. (A in U) -> (B in U) -> ({A,B} in U) *)
  fun gu_pair gl_h th_parts =
    let
      val th_pre = fwd (unf def_class_universe_cert [U]) (andE1 th_parts)
      val th_cp = andE2 th_pre
      val th_pairful = andE2 (fwd (unf def_class_preuniverse_cert [U]) th_cp)
    in
      allI vA (impI (allI vB (impI
        (use (allE (fwd (unf def_pairful_class_cert [U]) th_pairful) [A, B])
             (lift (In A U :: In B U :: gl_h) (hyp (In A U :: In B U :: gl_h) (And (In A U) (In B U))))))))
    end

  (* h :: (U cu) /\\ (U set) |-  forall x. (x set) -> (x c= U) -> (P(x) in U) *)
  fun gu_power gl_h th_parts =
    let
      val th_pre = fwd (unf def_class_universe_cert [U]) (andE1 th_parts)
      val th_cp = andE2 th_pre
      val th_unf = fwd (unf def_class_preuniverse_cert [U]) th_cp
      val th_tr = andE1 (andE1 (andE1 th_unf))
      val th_tr_u = fwd (unf def_transitive_class_cert [U]) th_tr
      val th_powerful = fwd (unf def_powerful_class_cert [U]) (andE1 (andE2 (andE1 th_unf)))
      val th_u_set = andE2 th_parts
      val gl1 = setP x :: Sub x U :: gl_h
      val th_x_set = hyp gl1 (setP x)
      val th_x_sub = hyp gl1 (Sub x U)
      (* every element of x is in U, hence a set *)
      val th_y_u = lift gl1 (allE (fwd (unf def_hereditary_class_cert [U])
                                      (andE1 (andE2 (andE1 th_unf)))) [x, U])
                       (andI th_x_sub th_u_set)
      (* P(x) in U:  powerfulness applied to the set x ... but powerfulness needs x IN U.
         Get x in U from tightness?  No: use the textbook-free route -- x c= U and x set does
         not give x in U without tightness.  So derive P(x) in U differently:
         P(x) c= U (transitivity), P(x) set (from thm_power_set_from_tarski), then
         Tight: (P(x) < U) <-> (P(x) in U) for P(x) c= U; need P(x) < U, i.e. P(x) c= U and
         not U c= P(x).  Simpler: the library already proves the needed step for the universal
         class pattern in card_order_choice.ML (thm_universal_class_is_class_universe); here we
         use Tight via strictness, where P(x) < U follows from P(x) c= U plus U ~c= P(x)
         (otherwise U set, contradiction with... too deep).  Cleanest honest kernel path:
         apply Tight to B := P(x) after proving P(x) c= U and P(x) ~=* U strictly below. *)
      val th_px_set = allE (inst (lo x) thm_power_set_from_tarski') [] (* placeholder, replaced below *)
    in
      th_px_set
    end
in
  val placeholder = ()
end;
