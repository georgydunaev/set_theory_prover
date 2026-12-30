(* program/mktds/mktds_iterated_consistency.ML: the formulas A(0), A(1), ...: A(n + 1) says A(n), and that PA with the axiom A(n) is consistent. All of
   them are true. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_arithmetic_extensions.ML";
use "mktds/mktds_true_provability.ML";
use "mktds/mktds_iteration.ML";
structure MKTDSIteratedConsistency =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSSelectorProofs
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticModel
    structure OW = MKTDSOperatorWithAxiom
    structure PC = MKTDSProvabilityConditions
    structure Pr = MKTDSProvability
    structure TP = MKTDSTreeProofs
    structure W = MKTDSTheoryTowers
    val (set_of, omega) = (A.member_set, W.omega)
    val (n, s) = (V "n", V "s")
    val (vn, vs) = (Var n, Var s)
    val always = oimp code_bot code_bot
  in
    val () = List.app define_term
      [("consistency_with", ["a"], sy "consistency_formula" [sy "provability_with_axiom" [PC.operator, va]]),
       ("and_its_consistency", ["a"], sy "code_and" [va, sy "consistency_with" [va]])]
    fun consistency_with a = sy "consistency_with" [a]
    fun and_its_consistency a = sy "and_its_consistency" [a]
    (* iteration_begins: A(0) is a theorem of logic. iteration_goes_on: for n in omega, A(n + 1) = "A(n), and PA with the axiom A(n) is consistent" *)
    val {begins = iteration_begins, goes_on = iteration_goes_on} =
      MKTDSIteration.iterate {name = "iterated_consistency", step = "consistency_step", rows = "consistency_rows", value = "iterated_value", attempt = "isConsistencyAttempt"}
        (always, and_its_consistency)
    fun iterated n = sy "iterated_consistency" [n]
    val s0 = is_set [] zero

    (* ---- the formulas are trees, and true ---- *)
    val ha = assume (mem va M.trees)
    val sa = set_of ha
    val absurd_tree = M.tree [ha] (oimp va code_bot)
    val absurd = oimp va code_bot
    val said = Pr.provable (Pr.quotation absurd)                                                   (* "PA proves a --> falsity" *)
    val consistency_is =                    (* a in trees: consistency_with(a) = "PA does not prove a --> falsity" *)
      let
        val (b, d) = (V "b", V "d")
        val value_ = allIs [b, d] (impI (concl OW.h_operator) (allSetI a OW.value_is))
        val e1 = at_with [is_set [] code_bot] [code_bot] (at_with [sa] [va] (impE (at_with [] [PC.operator, A.pa] value_) PC.provability_is_operator))
        val e2 = allSetE PC.arithmetic_provability_value (set_of absurd_tree)
        val box_ = Pr.box absurd
        val e3 = trans (unfold (body_variables box_) box_) (cong (fn w => Pr.provable (Pr.quotation w)) (TP.is_part absurd_tree))
        val whole = consistency_with va
        val def = trans (unfold [] whole) (unfold [] (sy "consistency_formula" [sy "provability_with_axiom" [PC.operator, va]]))
      in trans def (cong oneg (trans e1 (trans e2 e3))) end
    val said_tree =
      let val plain = MKTDSExtensionProvability.box_is_plain (set_of absurd_tree)
          val box_ = Pr.box absurd
          val e3 = trans (unfold (body_variables box_) box_) (cong (fn w => Pr.provable (Pr.quotation w)) (TP.is_part absurd_tree))
      in move (fn w => mem w M.trees) e3 (MKTDSExtensionReflection.plain_tree plain) end
    fun is_tree_ t = mem t M.trees
    val consistency_tree = move is_tree_ (sym consistency_is) (up_to ["code_neg"] (is_tree_ (oneg said)) (M.tree [said_tree] (oimp said code_bot)))
    val new_def = unfold [] (and_its_consistency va)
    val con = consistency_with va
    val opened_new = oimp (oimp va (oimp con code_bot)) code_bot
    fun as_new p th = move p (sym new_def) (up_to ["code_and", "code_neg"] (p (sy "code_and" [va, con])) th)
    val next_is_tree = allInI a M.trees (as_new is_tree_ (M.tree [ha, consistency_tree] opened_new))
    val next_is_true =              (* s an assignment, a in trees: if a is true at s, "a, and PA with a is consistent" is true *)
      let
        val h = assume (N.true_at va vs)
        fun true_ c = N.true_at c vs
        val sets = [N.ss, sa, set_of said_tree, set_of consistency_tree]
        fun facts c = N.truth_facts sets vs c
        val h_said = assume (true_ said)
        val proved = impE (allInE (impE (allE vs MKTDSTrueProvability.true_provability_is_proved) N.ha) absurd_tree) h_said
        val refuted = impE (allE vs (impE (allE absurd N.arithmetic_is_sound) proved)) N.ha
        val none = notI (concl h_said) (by (h :: refuted :: facts absurd) (bot ()))
        val con_true = move true_ (sym consistency_is) (up_to ["code_neg"] (true_ (oneg said)) (by (none :: facts (oimp said code_bot)) (true_ (oimp said code_bot))))
      in allI s (impI (concl N.ha) (allInI a M.trees (impI (concl h) (as_new true_ (by (h :: con_true :: facts opened_new) (true_ opened_new)))))) end
    val iteration_is_true =         (* n in omega: A(n) is a tree, and true at the assignment 0 *)
      let
        fun p n = conj (is_tree_ (iterated n)) (N.true_at (iterated n) zero)
        fun from e both = andI2 (move is_tree_ (sym e) (andE1 both)) (move (fn w => N.true_at w zero) (sym e) (andE2 both))
        val base = from iteration_begins (andI2 (M.tree [] always) (by (N.truth_facts [s0] zero always) (N.true_at always zero)))
        fun step_ hn hp = from (allInE iteration_goes_on hn) (andI2 (allInE next_is_tree (andE1 hp))
              (impE (allInE (impE (allE zero next_is_true) N.empty_assignment) (andE1 hp)) (andE2 hp)))
      in allInI n omega (W.natural_induction (n, p vn) base step_ (assume (mem vn omega))) end
  end
end;
