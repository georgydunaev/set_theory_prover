(* ========================================================================== *)
(* File: program/incompleteness.ML                                            *)
(* Module: functor IncompletenessMKTD1KernelFn                                *)
(* Purpose: assembles the MKTD1 Thm values for 4.01-4.06 and 5.01-5.02        *)
(*     (universe_definitions.ML section 10).  5.01 and 5.02 rest on the       *)
(*     unchecked postulates thm_loeb and thm_second_incompleteness (allowlist,   *)
(*     newchecker/06_definitions.ML).                                         *)
(*     The former informal illustration IncompletenessMechanization (its own  *)
(*     toy formula type, never kernel-checked) is in                          *)
(*     archive/incompleteness_toy_illustration_2026-12-04.ML (#8119).         *)
(* Compatibility: Strict SML'97 (CakeML v2000+ and Poly/ML v5.7.1+),          *)
(*                0 non-ASCII bytes.                                          *)
(* ========================================================================== *)

(* ========================================================================== *)
(* Functor IncompletenessMKTD1KernelFn:                                       *)
(* Builds genuine MKTD1-system                                              *)
(* Truth.Expression formulas and ThmWithPrf.Thm certificates verified by      *)
(* Thm.checkPipeline and Thm.slow_check in program/newchecker/07_theorems.ML. *)
(* ========================================================================== *)

signature INCOMPLETENESS_MKTD1_KERNEL_INPUT =
sig
  type truth_expression
  type kernel_thm
  val verify_kernel_thm : kernel_thm -> bool
  val fm_4_01 : unit -> truth_expression
  val fm_4_02 : unit -> truth_expression
  val fm_4_03 : unit -> truth_expression
  val fm_4_04 : unit -> truth_expression
  val fm_4_05 : unit -> truth_expression
  val fm_4_06 : unit -> truth_expression
  val fm_5_01 : unit -> truth_expression
  val fm_5_02 : unit -> truth_expression
  val build_thm_4_01 : unit -> kernel_thm
  val build_thm_4_02 : unit -> kernel_thm
  val build_thm_4_03 : unit -> kernel_thm
  val build_thm_4_04 : unit -> kernel_thm
  val build_thm_4_05 : unit -> kernel_thm
  val build_thm_4_06 : unit -> kernel_thm
  val build_thm_5_01 : unit -> kernel_thm
  val build_thm_5_02 : unit -> kernel_thm
  val build_sequent_4_01 : unit -> kernel_thm
  val build_sequent_4_02 : unit -> kernel_thm
  val build_sequent_4_03 : unit -> kernel_thm
  val build_sequent_4_04 : unit -> kernel_thm
  val build_sequent_4_05 : unit -> kernel_thm
  val build_sequent_4_06 : unit -> kernel_thm
  val build_sequent_5_01 : unit -> kernel_thm
  val build_sequent_5_02 : unit -> kernel_thm
end;

functor IncompletenessMKTD1KernelFn (K : INCOMPLETENESS_MKTD1_KERNEL_INPUT) =
struct
  type truth_expression = K.truth_expression
  type kernel_thm = K.kernel_thm

  (* [WHY] No call into IncompletenessMechanization here: its fm derivations are an informal
     outline, not kernel proofs, so they cannot "verify" anything the kernel relies on. *)

  val thm_4_01_meta_instantiation : kernel_thm = K.build_thm_4_01 ()
  val thm_4_01_finiteness : kernel_thm = thm_4_01_meta_instantiation
  val thm_4_02_meta_generalisation : kernel_thm = K.build_thm_4_02 ()
  val thm_4_03_meta_conecessitation : kernel_thm = K.build_thm_4_03 ()
  val thm_4_04_at_most_one_binder : kernel_thm = K.build_thm_4_04 ()
  val thm_4_05_exists_unique_binder : kernel_thm = K.build_thm_4_05 ()
  val thm_4_06_meta_class_comprehension : kernel_thm = K.build_thm_4_06 ()
  val thm_5_01_loeb : kernel_thm = K.build_thm_5_01 ()
  val thm_5_02_second_incompleteness : kernel_thm = K.build_thm_5_02 ()

  val sequent_4_01_instantiation : kernel_thm = K.build_sequent_4_01 ()
  val sequent_4_02_generalisation : kernel_thm = K.build_sequent_4_02 ()
  val sequent_4_03_conecessitation : kernel_thm = K.build_sequent_4_03 ()
  val sequent_4_04_at_most_one : kernel_thm = K.build_sequent_4_04 ()
  val sequent_4_05_exists_unique : kernel_thm = K.build_sequent_4_05 ()
  val sequent_4_06_comprehension : kernel_thm = K.build_sequent_4_06 ()
  val sequent_5_01_loeb : kernel_thm = K.build_sequent_5_01 ()
  val sequent_5_02_second_incompleteness : kernel_thm = K.build_sequent_5_02 ()

  val all_kernel_theorems : kernel_thm list = [
    thm_4_01_finiteness,
    thm_4_01_meta_instantiation,
    thm_4_02_meta_generalisation,
    thm_4_03_meta_conecessitation,
    thm_4_04_at_most_one_binder,
    thm_4_05_exists_unique_binder,
    thm_4_06_meta_class_comprehension,
    thm_5_01_loeb,
    thm_5_02_second_incompleteness,
    sequent_4_01_instantiation,
    sequent_4_02_generalisation,
    sequent_4_03_conecessitation,
    sequent_4_04_at_most_one,
    sequent_4_05_exists_unique,
    sequent_4_06_comprehension,
    sequent_5_01_loeb,
    sequent_5_02_second_incompleteness
  ]

  val _ =
    if List.all K.verify_kernel_thm all_kernel_theorems then ()
    else raise Fail "IncompletenessMKTD1KernelFn: Thm.checkPipeline / Thm.slow_check failed"
end;
