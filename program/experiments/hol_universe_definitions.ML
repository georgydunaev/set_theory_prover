(* ========================================================================== *)
(* program/hol_universe_definitions.ML                                        *)
(*                                                                            *)
(* HOL4-Inspired Safe Conservative Universe Definitions on top of             *)
(* HOLDefinitions :> HOL_DEFINITIONS                                          *)
(*                                                                            *)
(* Extends HOLDefinitions.standard_store with the 1-level-deep universe       *)
(* definitions required by def_class_universe:                      *)
(*   - Pow(K) = {x:Class | (x <= K)}                                          *)
(*   - UPair(A, B) = {x:Class | (x = A) \/ (x = B)}                           *)
(*   - isHereditary(A) <-> forall(B:Class), ((B in A) -> forall(X:Class), ((X <= B) -> (X in A))) *)
(*   - isPowerful(U) <-> forall(B:Class), ((B in U) -> (Pow(B) in U))           *)
(*   - isPairful(U) <-> forall(A:Class) forall(B:Class), (((A in U) /\ (B in U)) -> (UPair(A, B) in U)) *)
(*   - CardLess(B, U) <-> ((B <= U) /\ ~(U <= B))                             *)
(*   - isTight(U) <-> forall(B:Class), ((B <= U) -> (CardLess(B, U) <-> (B in U))) *)
(*   - isClassPreuniverse(U) <-> (((isTransClass(U) /\ isHereditary(U)) /\ (isPowerful(U) /\ isTight(U))) /\ isPairful(U)) *)
(*   - isClassUniverse(U) <-> ((omega in U) /\ isClassPreuniverse(U))           *)
(* ========================================================================== *)

signature HOL_UNIVERSE_DEFINITIONS =
sig
  val universe_store : HOLDefinitions.theory_store
  val universe_definitions : HOLDefinitions.def_thm list
  val def_pow : HOLDefinitions.def_thm
  val def_upair : HOLDefinitions.def_thm
  val def_hereditary : HOLDefinitions.def_thm
  val def_powerful : HOLDefinitions.def_thm
  val def_pairful : HOLDefinitions.def_thm
  val def_card_less : HOLDefinitions.def_thm
  val def_tight : HOLDefinitions.def_thm
  val def_class_preuniverse : HOLDefinitions.def_thm
  val def_universe : HOLDefinitions.def_thm
  val def_class_universe : HOLDefinitions.def_thm
  val runUniverseSelfTests : unit -> bool
end;

structure HOLUniverseDefinitions :> HOL_UNIVERSE_DEFINITIONS =
struct
  open HOLDefinitions

  val s_sub = g_subset_of_or_equal_to
  val s_omega = g_greek_small_omega

  (* 1. def_power_class: Pow(K) = {x:Class | (x <= K)} *)
  val (u_store_1, def_pow) =
    new_term_definition standard_store {
      name = "Pow",
      params = ["K"],
      rhs = PCompr ("x", mk_pred_formula standard_store s_sub [PVar "x", PVar "K"]),
      description = "def_ordinal_class: Power class: Pow(K) = {x:Class | (x <= K)}"
    }

  (* 2. def_unordered_pair: UPair(A, B) = {x:Class | (x = A) \/ (x = B)} *)
  val (u_store_2, def_upair) =
    new_term_definition u_store_1 {
      name = "UPair",
      params = ["A", "B"],
      rhs = PCompr ("x", PFOr (PFEq (PVar "x", PVar "A"), PFEq (PVar "x", PVar "B"))),
      description = "def_unordered_pair: Unordered pair class: UPair(A, B) = {x:Class | (x = A) \\/ (x = B)}"
    }

  (* 3. def_hereditary_class:
        isHereditary(A) <-> forall(B:Class), ((B in A) -> forall(X:Class), ((X <= B) -> (X in A))) *)
  val (u_store_3, def_hereditary) =
    new_pred_definition u_store_2 {
      name = "isHereditary",
      is_infix = false,
      params = ["A"],
      rhs = PFForall ("B",
              PFImp (PFIn (PVar "B", PVar "A"),
                PFForall ("X",
                  PFImp (mk_pred_formula u_store_2 s_sub [PVar "X", PVar "B"],
                         PFIn (PVar "X", PVar "A"))))),
      description = "def_hereditary_class: Hereditary class predicate: isHereditary(A) <-> forall(B:Class), ((B in A) -> forall(X:Class), ((X <= B) -> (X in A)))"
    }

  (* 4. def_powerful_class:
        isPowerful(U) <-> forall(B:Class), ((B in U) -> (Pow(B) in U)) *)
  val (u_store_4, def_powerful) =
    new_pred_definition u_store_3 {
      name = "isPowerful",
      is_infix = false,
      params = ["U"],
      rhs = PFForall ("B",
              PFImp (PFIn (PVar "B", PVar "U"),
                     PFIn (mk_const_term u_store_3 "Pow" [PVar "B"], PVar "U"))),
      description = "def_powerful_class: Powerful class predicate: isPowerful(U) <-> forall(B:Class), ((B in U) -> (Pow(B) in U))"
    }

  (* 5. def_pairful_class:
        isPairful(U) <-> forall(A:Class) forall(B:Class), (((A in U) /\ (B in U)) -> (UPair(A, B) in U)) *)
  val (u_store_5, def_pairful) =
    new_pred_definition u_store_4 {
      name = "isPairful",
      is_infix = false,
      params = ["U"],
      rhs = PFForall ("A",
              PFForall ("B",
                PFImp (PFAnd (PFIn (PVar "A", PVar "U"), PFIn (PVar "B", PVar "U")),
                       PFIn (mk_const_term u_store_4 "UPair" [PVar "A", PVar "B"], PVar "U")))),
      description = "def_pairful_class: Pairful class predicate: isPairful(U) <-> forall(A:Class) forall(B:Class), (((A in U) /\\ (B in U)) -> (UPair(A, B) in U))"
    }

  (* 6. def_card_less (primitive projection for isTight):
        CardLess(B, U) <-> ((B <= U) /\ ~(U <= B)) *)
  val (u_store_6, def_card_less) =
    new_pred_definition u_store_5 {
      name = "CardLess",
      is_infix = false,
      params = ["B", "U"],
      rhs = PFAnd (mk_pred_formula u_store_5 s_sub [PVar "B", PVar "U"],
                   PFNot (mk_pred_formula u_store_5 s_sub [PVar "U", PVar "B"])),
      description = "def_card_less: Strict sub-size relation on classes: CardLess(B, U)"
    }

  (* 7. def_tight_class:
        isTight(U) <-> forall(B:Class), ((B <= U) -> (CardLess(B, U) <-> (B in U))) *)
  val (u_store_7, def_tight) =
    new_pred_definition u_store_6 {
      name = "isTight",
      is_infix = false,
      params = ["U"],
      rhs = PFForall ("B",
              PFImp (mk_pred_formula u_store_6 s_sub [PVar "B", PVar "U"],
                     PFIff (mk_pred_formula u_store_6 "CardLess" [PVar "B", PVar "U"],
                            PFIn (PVar "B", PVar "U")))),
      description = "def_tight_class: Tight class predicate: isTight(U) <-> forall(B:Class), ((B <= U) -> (CardLess(B, U) <-> (B in U)))"
    }

  (* 8. def_class_preuniverse:
        isClassPreuniverse(U) <-> (((isTransClass(U) /\ isHereditary(U)) /\ (isPowerful(U) /\ isTight(U))) /\ isPairful(U)) *)
  val (u_store_8, def_class_preuniverse) =
    new_pred_definition u_store_7 {
      name = "isClassPreuniverse",
      is_infix = false,
      params = ["U"],
      rhs = PFAnd (
              PFAnd (
                PFAnd (
                  mk_pred_formula u_store_7 "isTransClass" [PVar "U"],
                  mk_pred_formula u_store_7 "isHereditary" [PVar "U"]
                ),
                PFAnd (
                  mk_pred_formula u_store_7 "isPowerful" [PVar "U"],
                  mk_pred_formula u_store_7 "isTight" [PVar "U"]
                )
              ),
              mk_pred_formula u_store_7 "isPairful" [PVar "U"]
            ),
      description = "def_class_preuniverse: Class-preuniverse closure conditions: isClassPreuniverse(U) <-> (((isTransClass(U) /\\ isHereditary(U)) /\\ (isPowerful(U) /\\ isTight(U))) /\\ isPairful(U))"
    }

  (* 9. def_class_universe:
        isClassUniverse(U) <-> ((omega in U) /\ isClassPreuniverse(U)) *)
  val (u_store_9, def_class_universe) =
    new_pred_definition u_store_8 {
      name = "isClassUniverse",
      is_infix = false,
      params = ["U"],
      rhs = PFAnd (
              PFIn (mk_const_term u_store_8 s_omega [], PVar "U"),
              mk_pred_formula u_store_8 "isClassPreuniverse" [PVar "U"]
            ),
      description = "def_class_universe: Grothendieck Universe class predicate: isClassUniverse(U) <-> ((omega in U) /\\ isClassPreuniverse(U))"
    }

  val (universe_store, def_universe) =
    new_pred_definition u_store_9 {
      name = "isUniverse", is_infix = false, params = ["U"],
      rhs = PFAnd (mk_pred_formula u_store_9 "isClassUniverse" [PVar "U"],
                   mk_pred_formula u_store_9 "isSet" [PVar "U"]),
      description = "A universe is a class-universe that is a set."
    }
  val universe_definitions : def_thm list = list_definitions universe_store

  fun runUniverseSelfTests () : bool =
    let
      val ok_count = (def_count universe_store = 21)
      val univ_V = mk_pred_formula universe_store "isClassUniverse" [mk_const_term universe_store "V" []]
      val unfolded_univ_V = unfold_all_formula universe_store univ_V
      val ok_closed = (List.length (free_vars_formula unfolded_univ_V) = 0)
    in
      ok_count andalso ok_closed
    end

  val _ =
    if runUniverseSelfTests () then ()
    else raise DefinitionError "HOLUniverseDefinitions self-tests failed at module load time!"
end;
