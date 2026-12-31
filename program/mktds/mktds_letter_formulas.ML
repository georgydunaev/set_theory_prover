(* program/mktds/mktds_letter_formulas.ML: formulas that can be put for the letter: each tree with no free name but n_, and with x also the next
   truth formula made from x. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_side_conditions.ML";
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_reflection.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_symbols.ML";
use "mktds/mktds_letter_absence.ML";
use "mktds/mktds_letter_proofs.ML";
use "mktds/mktds_letter_statements.ML";
structure MKTDSLetterFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure M = MKTDSArithmeticNumbers
    open MKTDSExtensionArithmetic MKTDSExtensionTrees MKTDSTruthDefinitions MKTDSInvariantStatements MKTDSLetterImages MKTDSLetterSymbols MKTDSLetterAbsence
         MKTDSLetterProofs MKTDSLetterStatements
    val [p, q, x] = List.map element [hp, hq, hm]
    val (trees, names) = (M.trees, A.names)
    val shown = Fr.given_consistency
    val m' = V "m'"
  in
    (* |- all y in names. if y is not n_, y is not free in c; c is a formula without variables.
       [WHY] A name is one of the names of the formulas, or it differs from all of them; then it is not free in any of their variables. *)
    fun only_free_name c =
      let
        val hy = assume (mem vy names)
        val others = List.filter (fn u => u <> F.n_) F.all_names
        fun in_variable no = let val u = case concl no of Node (_, _, [Node (_, _, [_, u])]) => u | _ => raise MKTDS "only_free_name"
          in #not_free (MKTDSSideConditions.prover [no, A.member_set hy]) vy (A.variable u) end
        val no = assume (neg (eq vy F.n_))
        fun go [] nos = MKTDSExtensionReflection.absent_in (List.map in_variable nos) vy c
          | go (u :: us) nos = two_cases (eq vy u) (fn e => move (fn w => not_free w c) (sym e) (MKTDSExtensionReflection.absent_in [] u c)) (fn n => go us (n :: nos))
      in allInI y names (impI (concl no) (MKTDSArithmeticEquations.given [A.member_set hy] (go others [no]))) end
    val truth_of_letter_is_open = only_free_name (truth_from letter)
    val first_truth_is_open = only_free_name (truth_from code_bot)

    val trees_are_letter_formulas =        (* all c in trees. if no name but n_ is free in c, the point of c can be put for the letter in each h *)
      let
        val hc = assume (mem vc trees)
        val h = assume (all_in y names (imp (neg (eq vy F.n_)) (not_free vy vc)))
        val hy = assume (mem vy names)
        val no = assume (neg (eq vy F.n_))
        val th = truth [M.name_tree hy, hc] ("says_absent", [vy, vc]) [impE (allInE h hy) no]
        val whole = close_def_with [y] (letter_formula (tree_point vc)) (andIs [tree_point_in hc, tree_true hc, allInI y names (impI (concl no) th)])
      in allI (V "h") (impI (concl h_complete) (allInI c trees (impI (concl h) (shown whole)))) end
    val first_truth_is_letter_formula = allI (V "h") (impI (concl h_complete)
          (impE (allInE (impE (allE (Var (V "h")) trees_are_letter_formulas) h_complete) (tree_is [] (truth_from code_bot))) first_truth_is_open))

    (* x can be put for the letter: so can truth_from(wrapped(w, x)), for the two names w that take turns *)
    val same = assume (eq p q)
    val next_truth_image = image_is [] (truth_from letter)
    val next_is_letter_formula =
      let
        val c = truth_from letter
        val hc = tree_is [] c
        val hy = assume (mem vy names)
        val no = assume (neg (eq vy F.n_))
        val stays = two_cases (eq vy p) (fn e => trans (trans (cong new e) new_first) (trans (sym same) (sym e)))         (* new y = y *)
          (fn n => two_cases (eq vy q) (fn e => let val e' = trans e (sym same) in trans (trans (cong new e') new_first) (sym e) end) (fn n' => new_other (n, n')))
        val th = impE (allInE (allInE image_absent hy) hc) (impE (allInE truth_of_letter_is_open hy) no)
        val th = move (fn w => absent (tree_point w) (image c)) stays th
        val th = close_def_with [y] (letter_formula (image c)) (andIs [image_point hc, image_tree hc, allInI y names (impI (concl no) th)])
      in move letter_formula next_truth_image th end
    fun for_all_formulas th =
      allI (V "h") (allI m' (allE (Var m') (allI (V "x0") (impIs [concl h_complete, concl h_letter] (shown th)))))
    val in_turn_name = for_all_formulas (settled [] (F.name_of turn_name, F.name_of turn_name) next_is_letter_formula)
    val at_each_parameter =
      let val hq' = assume (mem (Var (V "q")) Fr.parameters)
      in allInI (V "q") Fr.parameters (for_all_formulas (settled (apart_from hq') (at_parameter hq') next_is_letter_formula)) end
  end
end;
