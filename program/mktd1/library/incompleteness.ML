(* ========================================================================== *)
(* File: program/mktd1/library/incompleteness.ML                                            *)
(* Module: functor IncompletenessMKTD1PedestalFn                                *)
(* Purpose: assembles the MKTD1 Thm values for axm_meta_instantiation-axm_meta_conecessitation and thm_loeb-thm_second_incompleteness        *)
(*     (universe_definitions.ML section 10).  thm_loeb and thm_second_incompleteness rest on the       *)
(*     unchecked postulates thm_loeb and thm_second_incompleteness (allowlist,   *)
(*     mktd1/pedestal/06_definitions.ML).                                         *)
(* ========================================================================== *)

(* ========================================================================== *)
(* Functor IncompletenessMKTD1PedestalFn:                                       *)
(* Builds genuine MKTD1-system                                              *)
(* Truth.Expression formulas and ThmWithPrf.Thm certificates verified by      *)
(* Thm.checkPipeline and Thm.slow_check in program/mktd1/pedestal/07_theorems.ML. *)
(* ========================================================================== *)

signature INCOMPLETENESS_MKTD1_PEDESTAL_INPUT =
sig
  type truth_expression
  type pedestal_thm
  val verify_pedestal_thm : pedestal_thm -> bool
  val fm_4_01 : unit -> truth_expression
  val fm_4_02 : unit -> truth_expression
  val fm_4_03 : unit -> truth_expression
  val fm_4_04 : unit -> truth_expression
  val fm_4_05 : unit -> truth_expression
  val fm_5_01 : unit -> truth_expression
  val fm_5_02 : unit -> truth_expression
  val build_thm_4_01 : unit -> pedestal_thm
  val build_thm_4_02 : unit -> pedestal_thm
  val build_thm_4_03 : unit -> pedestal_thm
  val build_thm_4_04 : unit -> pedestal_thm
  val build_thm_4_05 : unit -> pedestal_thm
  val build_thm_5_01 : unit -> pedestal_thm
  val build_thm_5_02 : unit -> pedestal_thm
  val build_sequent_4_01 : unit -> pedestal_thm
  val build_sequent_4_02 : unit -> pedestal_thm
  val build_sequent_4_03 : unit -> pedestal_thm
  val build_sequent_4_04 : unit -> pedestal_thm
  val build_sequent_4_05 : unit -> pedestal_thm
end;

functor IncompletenessMKTD1PedestalFn (K : INCOMPLETENESS_MKTD1_PEDESTAL_INPUT) =
struct
  type truth_expression = K.truth_expression
  type pedestal_thm = K.pedestal_thm

  (* [WHY] No call into IncompletenessMechanization here: its fm derivations are an informal
     outline, not pedestal proofs, so they cannot "verify" anything the pedestal relies on. *)

  val thm_4_01_meta_instantiation : pedestal_thm = K.build_thm_4_01 ()
  val thm_4_01_finiteness : pedestal_thm = thm_4_01_meta_instantiation
  val thm_4_02_meta_generalisation : pedestal_thm = K.build_thm_4_02 ()
  val thm_4_03_meta_conecessitation : pedestal_thm = K.build_thm_4_03 ()
  val thm_4_04_at_most_one_binder : pedestal_thm = K.build_thm_4_04 ()
  val thm_4_05_exists_unique_binder : pedestal_thm = K.build_thm_4_05 ()
  val thm_5_01_loeb : pedestal_thm = K.build_thm_5_01 ()
  val thm_5_02_second_incompleteness : pedestal_thm = K.build_thm_5_02 ()

  val sequent_4_01_instantiation : pedestal_thm = K.build_sequent_4_01 ()
  val sequent_4_02_generalisation : pedestal_thm = K.build_sequent_4_02 ()
  val sequent_4_03_conecessitation : pedestal_thm = K.build_sequent_4_03 ()
  val sequent_4_04_at_most_one : pedestal_thm = K.build_sequent_4_04 ()
  val sequent_4_05_exists_unique : pedestal_thm = K.build_sequent_4_05 ()

  val all_pedestal_theorems : pedestal_thm list = [
    thm_4_01_finiteness,
    thm_4_01_meta_instantiation,
    thm_4_02_meta_generalisation,
    thm_4_03_meta_conecessitation,
    thm_4_04_at_most_one_binder,
    thm_4_05_exists_unique_binder,
    thm_5_01_loeb,
    thm_5_02_second_incompleteness,
    sequent_4_01_instantiation,
    sequent_4_02_generalisation,
    sequent_4_03_conecessitation,
    sequent_4_04_at_most_one,
    sequent_4_05_exists_unique
  ]

  val _ =
    if List.all K.verify_pedestal_thm all_pedestal_theorems then ()
    else raise Fail ("Incompleteness" ^ nameMKTD1 ^ "PedestalFn: Thm.checkPipeline / Thm.slow_check failed")
end;
