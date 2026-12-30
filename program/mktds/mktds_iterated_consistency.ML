(* program/mktds/mktds_iterated_consistency.ML: the formulas A(0), A(1), ...: A(n + 1) says A(n), and that PA with the axiom A(n) is consistent. All of
   them are true. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_arithmetic_extensions.ML";
use "mktds/mktds_true_provability.ML";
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
    val (element, set_of, omega) = (A.element, A.member_set, W.omega)
    val [c, j, n, s, t] = List.map V ["c", "j", "n", "s", "t"]
    val [vc, vj, vn, vs, vt] = List.map Var [c, j, n, s, t]
    fun into (u, t) su prove = A.into_class (u, t) su prove
    fun out th = A.out_of th
    val next = N.next
    val always = oimp code_bot code_bot
  in
    val () = List.app define_term
      [("consistency_with", ["a"], sy "consistency_formula" [sy "provability_with_axiom" [PC.operator, va]]),
       ("and_its_consistency", ["a"], sy "code_and" [va, sy "consistency_with" [va]])]
    fun consistency_with a = sy "consistency_with" [a]
    fun and_its_consistency a = sy "and_its_consistency" [a]
    (* ---- the recursion ----
       s is not used: the general recursion of the model has it. *)
    val () = define_term ("consistency_step", ["t", "c", "s"], class z (disj (conj (eq vc zero) (mem vz always))
               (ex_in j vc (conj (eq vc (next vj)) (mem vz (and_its_consistency (N.row2 vt vj vs)))))))
    fun step (t, c, s) = sy "consistency_step" [t, c, s]
    val (row_, equation) = N.recursion {rows = "consistency_rows", value = "iterated_value", attempt = "isConsistencyAttempt"} step
      (N.both_ways step (fn ({sub, agree, sets, ...} : N.use) => fn (t', c, s) => fn hz =>
        let val z = element hz
        in into (z, step (t', c, s)) (set_of hz) (fn goal => let val cases = out hz in orE2 cases
             (choose 1 (by [assume (case concl cases of Node (_, _, [p, _]) => p | _ => raise MKTDS "step")]) goal)
             (case concl cases of
                Node (_, _, [_, some]) => obtain (assume some) (fn (j, h) =>
                  let val [hj, e, m] = parts 3 h
                  in choose 2 (give [hj, e, move (fn w => mem z (and_its_consistency w)) (agree (allInE (open_def sub) hj) (List.last sets)) m] [Var j]) goal end)
              | _ => raise MKTDS "step") end) end))
    val () = define_term ("iterated_consistency", ["n"], sy "iterated_value" [vn, zero])
    fun iterated n = sy "iterated_consistency" [n]
    val s0 = is_set [] zero
    fun value_at sn = let val n = (case concl sn of Node (_, _, [n]) => n | _ => raise MKTDS "value_at")
      in trans (unfold [] (iterated n)) (at_with [sn, s0] [n, zero] equation) end                    (* |- A(n) = step(rows, n, 0) *)
    val rows = sy "consistency_rows" []
    fun from_empty goal h = raa goal (MKTDSTruthClasses.not_in_empty h)
    val iteration_begins =                                                          (* A(0) is a theorem of logic *)
      let
        val whole = step (rows, zero, zero)
        fun forth hz = let val z = element hz val th = out hz in orE2 th (andE2 (assume (conj (eq zero zero) (mem z always))))
              (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (_, h) => from_empty (mem z always) (andE1 h)) | _ => raise MKTDS "begins") end
        fun back hz = into (element hz, whole) (set_of hz) (choose 1 (by [refl zero, hz]))
      in trans (value_at s0) (same_class whole always forth back) end
    val iteration_goes_on =                       (* n in omega: A(n + 1) = "A(n), and PA with the axiom A(n) is consistent" *)
      let
        val hn = assume (mem vn omega)
        val sn = set_of hn
        val hs = W.next_natural hn
        val new = and_its_consistency (iterated vn)
        val whole = step (rows, next vn, zero)
        val row_n = trans (row_ [sn, s0] (vn, zero)) (sym (unfold [] (iterated vn)))                  (* |- the row at n is A(n) *)
        fun forth hz = let val z = element hz val th = out hz in orE2 th
              (case concl th of Node (_, _, [p, _]) => raa (mem z new) (notE (allSetE N.next_is_not_zero sn) (andE1 (assume p))) | _ => raise MKTDS "goes_on")
              (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (j, h) =>
                 let val [hj, e, m] = parts 3 h
                     val j_natural = allInE (open_def (allInE (open_def N.omega_is_transitive) hs)) hj
                     val same = impE (allInE (allInE (MKTDSArithmeticLaws.renamed N.next_is_injective) hn) j_natural) e
                 in move (fn w => mem z (and_its_consistency w)) row_n (move (fn w => mem z (and_its_consistency (N.row2 rows w zero))) (sym same) m) end)
               | _ => raise MKTDS "goes_on") end
        fun back hz = into (element hz, whole) (set_of hz)
              (choose 2 (give [W.own hn, refl (next vn), move (fn w => mem (element hz) (and_its_consistency w)) (sym row_n) hz] [vn]))
      in allInI n omega (trans (value_at (set_of hs)) (same_class whole new forth back)) end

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
