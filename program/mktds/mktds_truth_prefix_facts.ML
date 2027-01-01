(* program/mktds/mktds_truth_prefix_facts.ML: theorems of PA about the formula before the quantifiers of a truth formula: what the first move does with a
   formula
   that begins with "for some" or "for all", and with another formula. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_truth_prefix_facts.ML.dev.md.

   The list of the other moves is a variable, so each theorem is one closed formula, proved by completeness: it is true in each complete extension of PA. *)
use "mktds/mktds_truth_program_statements.ML";
structure MKTDSTruthPrefixFacts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure NS = MKTDSExtensionNumeralSums
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals MKTDSExtensionSets
       MKTDSExtensionAssignments
         MKTDSEvaluationFormulas MKTDSEvaluationSteps MKTDSEvaluationJoins MKTDSEvaluationValues MKTDSEvaluationConditions
    val (n, t, x, e) = (V "n'", V "t_1", V "x'", V "e'")
    val [vn, vt, vx, ve] = List.map Var [n, t, x, e]
    val (variable, element) = (A.variable, A.element)
    fun wrong s = raise MKTDS ("prefix facts: " ^ s)
  in
    (* ---- the formula before the quantifiers, for a value of the variable of the moves ---- *)
    val () = case !R.atoms of atoms_ =>
      let val old = #2 (valOf (List.find (fn (f, _) => f = "code_is_value") atoms_))
      in R.atoms := ("code_is_value", fn env => fn us => case us of
             [u, w] => (case u of Var _ => old env us | _ =>
               let val e_ = R.definition (sy "code_is_value" us) val i = R.reading env (A.equal u w)
               in move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (#2 (F.sides i))) (sym e_) i end)
           | _ => wrong "code_is_value") :: atoms_ end
    (* isTrueAfterIn(h, n, t): code_true_after(t) for the values n of n_ and t of the list of moves *)
    (* [WHY] no formula of the evaluations binds the names of this theorem, so terms can be put for them *)
    val list_name = F.x1
    val true_after = code_true_after (variable list_name)
    val () = define_form ("isTrueAfterIn", ["h", "n'", "t_1"],
          #2 (F.sides (R.reading (in_env [(F.n_, point_of vn), (list_name, point_of vt)]) true_after)))
    fun is_after n t = sy "isTrueAfterIn" [vh_, n, t]
    val () = MKTDSExtensionOpenFormulas.atom "code_true_after" (fn env => fn us => fn th =>
      F.iff_trans th (with_symbol (is_after (value_at env (variable F.n_)) (value_at env (hd us))) (#2 (F.sides th))))
    val pair_ = R.point_pair
    val true_after_is_entry =        (* the formula with the number x has the value 1 at the list e after the moves t *)
      let
        val hs as [hn, hx, he, ht] = List.map point_of [vn, vx, ve, vt]
        val same = assume (eq vn (pair_ vx ve))
        val (p, goal) = (is_after vn vt, evaluated (vx, ve, vt, one_))
        val out = impI p (with_points_ 4 (opened_fresh (assume p)) (fn hs' => fn th =>
              let val [e1, c0, e2] = parts 3 th
                  val rest = tl hs' val set_ = set_of_points rest
                  val th = move (fn w => at_entry (vx, ve, w, one_) set_) (sym e1)
                        (move (fn w => entry (pair_ w (pair_ (element (hd hs')) one_)) set_) same e2)
              in evaluated_intro (vx, ve, vt, one_) rest (c0, th) end))
        val back = impI goal (with_evaluation (assume goal) (fn hs' => fn (c0, e0) =>
              folded_ p (intro_ (body_of p) (ht :: hs') (fn q => renamed_to q (andIs [refl vt, c0,
                move (fn w => entry (pair_ w (pair_ vt one_)) (set_of_points hs')) (sym same) e0])))))
      in all_points [n, x, e, t] (impI (concl same) (iffI out back)) end

    (* ---- the formulas ----
       The first move is (sign, m). x: the number of the formula, q the quotation of a name, e the list, v and m the parts of the first move. *)
    val (n_, m_, x_, q_, e_, v_, k_) = (F.n_, F.x2, F.x3, F.x4, F.x5, F.v7, F.v8)
    fun first (sign, m, t) = F.pa_pair (F.pa_pair sign m) t
    fun after_moves t p = sy "code_for_term" [code_true_after t, p]                     (* for all n_, if n_ = p, then code_true_after(t) *)
    val is_a_pair = code_begins "pair"
    (* what n_ is, and what the move m is *)
    fun known_as p = A.equal (variable n_) p
    fun is_move (m, v, k) = A.equal m (F.pa_pair v k)
    fun may_be_move (m, v, k) = oimp (is_a_pair m) (is_move (m, v, k))                    (* [WHY] a move that is no pair can be written as any other *)
    fun and_ (c, d) = sy "code_and" [c, d]
    fun way premise (c, d) = oimp premise (oimp c d)
    fun quantified_facts (sign, quote_) (m, x, q, e, v, k, t) =
      let val (here, there) = (known_as (F.pa_pair (number quote_ [q, x]) e), F.pa_pair x (F.pa_pair (F.pa_pair q v) e))
          val (old, new) = (code_true_after (first (sign, m, t)), after_moves (first (sign, k, t)) there)
          val turn = if sign = A.pa_zero then fn (c, d) => (c, d) else fn (c, d) => (d, c)
      in [way (and_ (here, may_be_move (m, v, k))) (turn (old, new)), way (and_ (here, is_move (m, v, k))) (turn (new, old)),
          way (and_ (known_as there, A.equal m k)) (old, new), way (and_ (known_as there, A.equal m k)) (new, old)] end
    fun passed_facts (sign, begins_) (m, x, e, t) =
      let val premise = and_ (known_as (F.pa_pair x e), oneg (code_begins begins_ x))
          val (old, new) = (code_true_after (first (sign, m, t)), code_true_after t)
      in [way premise (old, new), way premise (new, old)] end
    fun closed_all ys c = List.foldr (fn (y, c) => A.forall y c) c ys
    val (some_sign, all_sign) = (A.pa_zero, A.succ A.pa_zero)

    (* ---- what they say in a complete extension ---- *)
    fun new_points q = case q of          (* the points for the first quantifiers of q, the rest of q, and the way back *)
        Node ("AllIn", [y], [_, p]) =>
          let val hz = new_point () val (hs, p', back) = new_points (put [] (element hz) y p)
          in (hz :: hs, p', fn th => renamed_to q (allInI (name_of hz) points (back th))) end
      | _ => ([], q, fn th => th)
    fun conjuncts_ (Node ("And", _, [p, q])) = p :: conjuncts_ q | conjuncts_ q = [q]
    fun is_entry hs (n, (x, e), t) =           (* |- n = (x, e) --> (code_true_after(t) for n <-> the value is 1) *)
      at_points true_after_is_entry (List.map (point hs) [n, x, e, t])
    (* |- (for all points n, if n = (x, e), then code_true_after(t) for n) <-> the value is 1 *)
    fun all_entries hs ((x, e), t) q =
      let val goal = evaluated (x, e, t, one_) val p = pair_ x e
          val hz = new_point () val z = element hz
          val same = assume (eq z p)
          val at_z = impE (is_entry (hz :: hs) (z, (x, e), t)) same
          val out = impI q (impE (iffE1 (impE (is_entry hs (p, (x, e), t)) (refl p))) (impE (allInE (assume q) (point hs p)) (refl p)))
          val back = impI goal (renamed_to q (allInI (name_of hz) points (impI (concl same) (impE (iffE2 at_z) (assume goal)))))
      in iffI out back end
    fun moved_ e (f : expr -> expr) = impI (concl e) (iffI (impI (f (left_side e)) (move f e (assume (f (left_side e)))))
          (impI (f (right_side e)) (move f (sym e) (assume (f (right_side e))))))        (* |- s = t --> (f(s) <-> f(t)) *)
    fun every_all q = case q of Node ("AllIn", _, _) => [q] | Node (_, _, us) => List.concat (List.map every_all us) | _ => []
    fun theorem_of names_ facts prove =
      NS.by_points (closed_all names_ (code_and_ facts)) (fn q =>
        let val (hs, p, back) = new_points q in back (andIs (List.map (by (prove hs p)) (conjuncts_ p))) end)
    fun values_ hs = List.map element hs
    fun quantified (sign, sign', quote_, taken, needs) =
      theorem_of [n_, list_name, m_, x_, q_, e_, v_, k_]
        (quantified_facts (sign, quote_) (variable m_, variable x_, variable q_, variable e_, variable v_, variable k_, variable list_name))
        (fn hs => fn p =>
           let
             val [hn, ht, hm, hx, hq, he, hv, hk] = hs
             val [n, t, m, x, q, e, v, k] = values_ hs
             val (whole, longer) = (symbol quote_ [q, x], pair_ (pair_ q v) e)
             fun moves m = move_ in_points (sign', m) t
             fun value_ (x, e) m = evaluated (x, e, moves m, one_)
             val entry_ = is_entry hs
             val later = hd (every_all p)
           in [entry_ (n, (whole, e), moves m), entry_ (n, (x, longer), moves m), all_entries hs ((x, longer), moves k) later,
               at_points taken [hq, hx, he, hv, hk, ht], moved_ (assume (eq m (pair_ v k))) (value_ (whole, e)), moved_ (assume (eq m k)) (value_ (x, longer)),
               at_points needs [hq, hx, he, hm, ht]] end)
    val (some_is_formula, some_is_proved) = quantified (some_sign, zero_, "code_exists", some_is_taken, some_needs_a_pair)
    val (all_is_formula, all_is_proved) = quantified (all_sign, one_, "code_forall", all_is_taken, all_needs_no_pair)
    fun passed (sign, sign', begins_, law) =
      theorem_of [n_, list_name, m_, x_, e_] (passed_facts (sign, begins_) (variable m_, variable x_, variable e_, variable list_name))
        (fn hs => fn _ =>
           let val [hn, ht, hm, hx, he] = hs val [n, t, m, x, e] = values_ hs
           in [is_entry hs (n, (x, e), move_ in_points (sign', m) t), is_entry hs (n, (x, e), t), at_points law [hx, he, hm, ht]] end)
    val (some_passed_formula, some_passed_proved) = passed (some_sign, zero_, "some", some_is_passed)
    val (all_passed_formula, all_passed_proved) = passed (all_sign, one_, "all", all_is_passed)

    (* ---- each move can be written as a pair, or need not be one ---- *)
    val moves_are_written =           (* for all m, some v, k: if m is a pair, then m = (v, k) *)
      let val (m, v, k) = (variable m_, variable v_, variable k_)
          val c = A.forall m_ (oneg (A.forall v_ (A.forall k_ (oneg (may_be_move (m, v, k))))))
      in NS.by_points c (fn q =>
           let val ([hm], p, back) = new_points q
               val m = element hm
               val all_ = (case p of Node (_, _, [r]) => r | _ => wrong "moves_are_written")
               val h = assume all_
               val yes_ = is_pair m
               fun no hv hk th = notE (allInE (allInE h hv) hk) th
           in back (notI all_ (two_cases yes_
                (fn yes => with_points_ 2 (opened_fresh yes) (fn hs2 => fn e => no (hd hs2) (List.last hs2) (impI yes_ e)))
                (fn n => no zero_point zero_point (impI yes_ (raa (eq m (pair_ zero_ zero_)) (notE n (assume yes_))))))) end) end
  end
end;
