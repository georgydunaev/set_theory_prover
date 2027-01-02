(**
  program/mktd1/pedestal/axiom_table.ML
  The axioms of the MKTD1A pedestal, one row for each (plan 5). Loaded by 07_theorems.ML, whose rule Axiom, constructor PAxiom_prf,
  proves the statement of a row and nothing else. A new axiom is one new row, and one row in tests/sml_slices/slice_at_axiom_table.ML.
  [HOW I KNOW] The axioms hold in the model, on paper: docs/reference/models/mktd1_model.tex, "[Satisfaction of MKTD1A axioms".
**)

signature AXIOM_TABLE =
sig
  (* name       the entry of the outline and the first argument of PAxiom_prf;
     rule       the short name that the papers and pages use;
     extension  NONE for the core, else the extension of docs/reference/extensions.txt to which the axiom belongs;
     bound      how many names of bound variables the axiom takes;
     statement  the closed statement for these names. It refuses another number of names, and names that would capture a variable. *)
  type row = {name : string, rule : string, extension : string option, bound : int, statement : Variable list -> Stmt.Expression}
  val rows : row list
  (* the fields of the row with this name; a name without a row is refused *)
  val rule : string -> string
  val extension : string -> string option
  val statement : string -> Variable list -> Stmt.Expression
end;

(* [WHY] The rows are a value of a sealed structure, fixed when the pedestal is compiled: a library can read them and add none. A definition can be
   checked to be conservative, an axiom cannot, so there is no function that enters an axiom.
   [WHY] The arguments are names of bound variables only. The axioms are closed statements (plan 9), so no row takes a formula or a class term, and
   the type of PAxiom_prf excludes them. The rules with such an argument, IfDef, BinderDef, SigmaAx, SigmaClassAx and ZetaClassAx, are schemata of
   definitions and stay constructors. So does EncAx, a family of axioms with a row for each former in 06_definitions.ML (enc_formers); its
   axioms belong to F only. Every row of this table belongs to T too. *)
structure AxiomTable :> AXIOM_TABLE =
struct
  type row = {name : string, rule : string, extension : string option, bound : int, statement : Variable list -> Stmt.Expression}

  fun wrong name n = ERROR (name ^ ": this axiom takes " ^ Int.toString n ^ " names of bound variables")
  (* a row without bound names as arguments, with one and with two *)
  fun row0 extension (name, rule, st) : row =
    {name = name, rule = rule, extension = extension, bound = 0, statement = fn [] => st | _ => wrong name 0}
  fun row1 extension (name, rule, f) : row =
    {name = name, rule = rule, extension = extension, bound = 1, statement = fn [x] => f x | _ => wrong name 1}
  fun row2 extension (name, rule, f) : row =
    {name = name, rule = rule, extension = extension, bound = 2, statement = fn [x, y] => f x y | _ => wrong name 2}
  val core = NONE
  val beyond = SOME

  val rows : row list = [
    row0 core ("axm_discourse_non_empty", "A0", A0_Stmt_Expression),
    row0 core ("axm_prop_weakening", "A1", A1_Stmt_Expression),
    row0 core ("axm_prop_frege", "A2", A2_Stmt_Expression),
    row0 core ("axm_prop_conj_left", "A3", A3_Stmt_Expression),
    row0 core ("axm_prop_conj_right", "A4", A4_Stmt_Expression),
    row0 core ("axm_prop_conj_intro", "A5", A5_Stmt_Expression),
    row0 core ("axm_prop_disj_left", "A6", A6_Stmt_Expression),
    row0 core ("axm_prop_disj_right", "A7", A7_Stmt_Expression),
    row0 core ("axm_prop_disj_elim", "A8", A8_Stmt_Expression),
    row0 core ("axm_prop_neg_elim", "A9", A9_Stmt_Expression),
    row0 core ("axm_prop_neg_intro", "A10", A10_Stmt_Expression),
    row0 core ("axm_prop_ex_falso", "A11", A11_Stmt_Expression),
    row0 core ("axm_prop_excluded_middle", "A12", A12_Stmt_Expression),
    row0 core ("axm_prop_verum", "A13", A13_Stmt_Expression),
    (* [WHY] The biconditional is introduced and eliminated by three axioms that use implication only;
       (A<->B) <-> ((A->B) /\ (B->A)) is the theorem thm_iff_conjunction. *)
    row0 core ("axm_prop_iff_forward", "IffFwd", IffFwd_Stmt_Expression),
    row0 core ("axm_prop_iff_backward", "IffBwd", IffBwd_Stmt_Expression),
    row0 core ("axm_prop_iff_intro", "IffIntro", IffIntro_Stmt_Expression),
    row1 core ("axm_comprehension_elim", "ComprElimAx", ComprElimAx_Stmt_Expression),
    row1 core ("axm_comprehension_intro", "ComprIntroAx", ComprIntroAx_Stmt_Expression),
    row0 core ("axm_regularity", "EpsIndAx", EpsIndAx_Stmt_Expression),
    row0 core ("axm_exponent", "PowSetAx", PowSetAx_Stmt_Expression),
    row0 core ("axm_equal_elements", "EqElemAx", EqElemAx_Stmt_Expression),
    row0 core ("axm_heredity", "HeredityAx", HeredityAx_Stmt_Expression),
    row0 core ("axm_size_limitation_elim", "SizeLimElimAx", SizeLimElimAx_Stmt_Expression),
    row0 core ("axm_size_limitation_intro", "SizeLimIntroAx", SizeLimIntroAx_Stmt_Expression),
    row0 core ("axm_pair_set", "PairSetAx", PairSetAx_Stmt_Expression),
    row0 core ("axm_omega_is_set", "OmegaSetAx", OmegaSetAx_Stmt_Expression),
    row0 core ("axm_tarski_universes", "TarskiAx", TarskiAx_Stmt_Expression),
    row1 core ("axm_global_choice", "EpsChoiceAx", EpsChoiceAx_Stmt_Expression),
    row1 (beyond "Class epsilon") ("axm_class_epsilon", "EpsClassAx", EpsClassAx_Stmt_Expression),
    row2 core ("axm_zeta", "ZetaAx", ZetaAx_Stmt_Expression)
  ]

  (* [WHY] A second row with a name already taken would never be used, so it is refused when the pedestal loads. *)
  val _ = ignore (List.foldl (fn ({name, ...} : row, seen) =>
    if List.exists (fn n => n = name) seen then ERROR ("AxiomTable: two rows are named " ^ name) else name :: seen) [] rows)

  fun find name : row =
    case List.find (fn {name = n, ...} : row => n = name) rows of
        SOME r => r
      | NONE => ERROR ("PAxiom_prf: no axiom is named " ^ name)
  fun rule name = #rule (find name)
  fun extension name = #extension (find name)
  fun statement name = #statement (find name)
end;
