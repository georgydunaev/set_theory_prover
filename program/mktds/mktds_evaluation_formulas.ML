(* program/mktds/mktds_evaluation_formulas.ML: the Sigma_1 formula "the formula with this number has the value 1 at this assignment, with these moves".
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md.

   An evaluation is a finite set of entries ((x, e), (s, b)): the term or formula with the number x has at the assignment e, with the moves s, the value b.
   Each entry comes from others by a rule. The rules are written once, for terms of Peano arithmetic and for the points of a complete extension. *)
use "mktds/mktds_extension_matching.ML";
use "mktds/mktds_formula_levels.ML";
structure MKTDSEvaluationFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure L = MKTDSFormulaLevels
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionSets MKTDSExtensionAssignments
    val v = A.variable
    val (a_, b_, c_, n_, z_, d_, q_, y_, w_) = (F.a_, F.b_, F.c_, F.n_, F.z_, F.d_, F.q_, F.y_, F.w_)
    fun wrong s = raise MKTDS ("evaluation: " ^ s)
  in
    (* ---- terms of two kinds ---- *)
    type terms = {pair : expr -> expr -> expr, zero : expr, next : expr -> expr, plus : expr -> expr -> expr, times : expr -> expr -> expr,
                  code : string -> expr list -> expr}
    val () = List.app (fn (f, k) =>                                                    (* the symbols number_f and point_f *)
          (ignore (MKTDSTreeCodes.tree_code (fn u => u) (sy f (List.take ([va, vb, vc, vd], k))));
           if isSome (R.entry R.value_lemmas ("number_" ^ f)) then () else R.add_point_symbol ("number_" ^ f, "point_" ^ f) k))
          [("code_exists", 2), (F.bounded_all, 4), ("code_forall", 2)]
    val in_pa : terms = {pair = F.pa_pair, zero = A.pa_zero, next = A.succ, plus = A.plus, times = A.times, code = number}
    val in_points : terms = {pair = R.point_pair, zero = zero_, next = next, plus = sum, times = product, code = symbol}
    type entry = expr * expr * expr * expr                                                              (* term or formula, assignment, moves, value *)
    fun entry_number ({pair, ...} : terms) ((x, e, s, b) : entry) = pair (pair x e) (pair s b)

    (* ---- the rules ---- *)
    datatype fact = Entry of entry | Apart of expr * expr | All_true of expr * expr * expr * expr * expr | No_some of expr | No_all of expr | No_pair of expr
    type rule = {variables : string list, made : terms -> expr list -> entry, needs : terms -> expr list -> fact list}
    fun rule xs made needs : rule = {variables = xs, made = made, needs = needs}
    fun none_ _ _ = []
    fun given ({pair, ...} : terms) (y, m) e = pair (pair y m) e                                         (* the assignment e with the value m for y *)
    fun one_of (t : terms) = #next t (#zero t)
    fun move_ (t : terms) (q, m) s = #pair t (#pair t q m) s
    val term_rules =
      [rule ["y", "v", "r"] (fn t => fn [y, v, r] => (#code t "code_var" [y], given t (y, v) r, #zero t, v) | _ => wrong "variable") none_,
       rule ["y", "p", "v", "r", "w"] (fn t => fn [y, p, v, r, b] => (#code t "code_var" [y], given t (p, v) r, #zero t, b) | _ => wrong "variable")
         (fn t => fn [y, p, v, r, b] => [Apart (y, p), Entry (#code t "code_var" [y], r, #zero t, b)] | _ => wrong "variable"),
       rule ["y"] (fn t => fn [y] => (#code t "code_var" [y], #zero t, #zero t, #zero t) | _ => wrong "variable") none_,
       rule ["e"] (fn t => fn [e] => (#code t "pa_zero" [], e, #zero t, #zero t) | _ => wrong "zero") none_,
       rule ["x", "e", "m"] (fn t => fn [x, e, m] => (#code t "pa_succ" [x], e, #zero t, #next t m) | _ => wrong "next")
         (fn t => fn [x, e, m] => [Entry (x, e, #zero t, m)] | _ => wrong "next")]
      @ List.map (fn (f, op_) => rule ["x", "y", "e", "m", "k"] (fn t => fn [x, y, e, m, k] => (#code t f [x, y], e, #zero t, op_ t m k) | _ => wrong f)
          (fn t => fn [x, y, e, m, k] => [Entry (x, e, #zero t, m), Entry (y, e, #zero t, k)] | _ => wrong f))
          [("pa_plus", fn t : terms => #plus t), ("pa_times", fn t : terms => #times t)]
    fun splitting (t : terms) (y, z, c, e, v, w, b) = (c, given t (z, w) (given t (y, v) e), #zero t, b)
    val formula_rules =
      [rule ["x", "y", "e", "m"] (fn t => fn [x, y, e, m] => (#code t "pa_eq" [x, y], e, #zero t, one_of t) | _ => wrong "equation")
         (fn t => fn [x, y, e, m] => [Entry (x, e, #zero t, m), Entry (y, e, #zero t, m)] | _ => wrong "equation"),
       rule ["x", "y", "e", "m", "k"] (fn t => fn [x, y, e, m, k] => (#code t "pa_eq" [x, y], e, #zero t, #zero t) | _ => wrong "equation")
         (fn t => fn [x, y, e, m, k] => [Entry (x, e, #zero t, m), Entry (y, e, #zero t, k), Apart (m, k)] | _ => wrong "equation"),
       rule ["e"] (fn t => fn [e] => (#code t "code_bot" [], e, #zero t, #zero t) | _ => wrong "falsity") none_,
       rule ["x", "y", "e"] (fn t => fn [x, y, e] => (#code t "code_imp" [x, y], e, #zero t, one_of t) | _ => wrong "implication")
         (fn t => fn [x, y, e] => [Entry (x, e, #zero t, #zero t)] | _ => wrong "implication"),
       rule ["x", "y", "e"] (fn t => fn [x, y, e] => (#code t "code_imp" [x, y], e, #zero t, one_of t) | _ => wrong "implication")
         (fn t => fn [x, y, e] => [Entry (y, e, #zero t, one_of t)] | _ => wrong "implication"),
       rule ["x", "y", "e"] (fn t => fn [x, y, e] => (#code t "code_imp" [x, y], e, #zero t, #zero t) | _ => wrong "implication")
         (fn t => fn [x, y, e] => [Entry (x, e, #zero t, one_of t), Entry (y, e, #zero t, #zero t)] | _ => wrong "implication"),
       rule ["y", "z", "u", "x", "e", "m"] (fn t => fn [y, z, u, x, e, m] => (#code t F.bounded_all [y, z, u, x], e, #zero t, one_of t) | _ => wrong "bounded")
         (fn t => fn [y, z, u, x, e, m] => [Entry (u, e, #zero t, m), All_true (y, z, x, e, m)] | _ => wrong "bounded"),
       rule ["y", "z", "u", "x", "e", "v", "w"] (fn t => fn [y, z, u, x, e, v, w] => (#code t F.bounded_all [y, z, u, x], e, #zero t, #zero t) | _ =>
             wrong "bounded")
         (fn t => fn [y, z, u, x, e, v, w] => [Entry (u, e, #zero t, #plus t v w), Entry (splitting t (y, z, x, e, v, w, #zero t))] | _ => wrong "bounded")]
    (* [WHY] Greedy: the moves for one kind of quantifiers go on until the formula begins with no quantifier of this kind, so that one list of moves m serves
       a block of any length. *)
    fun taken (f, sign) = rule ["y", "x", "e", "v", "m", "s"] (fn t => fn [y, x, e, v, m, s] =>
          (#code t f [y, x], e, move_ t (sign t, #pair t v m) s, one_of t) | _ => wrong f)
          (fn t => fn [y, x, e, v, m, s] => [Entry (x, given t (y, v) e, move_ t (sign t, m) s, one_of t)] | _ => wrong f)
    fun passed (no, sign) = rule ["x", "e", "m", "s"] (fn t => fn [x, e, m, s] => (x, e, move_ t (sign t, m) s, one_of t) | _ => wrong "move")
          (fn t => fn [x, e, m, s] => [no x, Entry (x, e, s, one_of t)] | _ => wrong "move")
    val move_rules =
      [taken ("code_exists", #zero), taken ("code_forall", one_of),
       rule ["y", "x", "e", "m", "s"] (fn t => fn [y, x, e, m, s] => (#code t "code_forall" [y, x], e, move_ t (one_of t, m) s, one_of t) | _ => wrong
             "no pair")
         (fn _ => fn [y, x, e, m, s] => [No_pair m] | _ => wrong "no pair"),
       passed (No_some, #zero), passed (No_all, one_of)]

    (* ---- the formulas ----
       [WHY] An entry has at most the number c_ of the set, and so all parts of the entries used have: this bounds each quantifier. code_entry has no
       bounds for its own quantifiers, so there is a second formula for it, with the same meaning. *)
    val short_set = (v a_, v b_, v c_)
    fun below y t c = sy F.bounded_ex [y, z_, t, c]
    fun code_entry_below t = sy "code_is_entry_below" [t]
    fun code_all_true (y, z, x, e, m) = sy "code_all_true" [y, z, x, e, m]
    fun code_begins f t = sy ("code_begins_" ^ f) [t]
    val vt = Var (V "t")
    val beginnings = [("some", "code_exists", "beginsWithSome"), ("all", "code_forall", "beginsWithAll")]
    val () = List.app define_term
      ([("code_is_entry_below", ["t"], sy "code_and" [below d_ (v c_) (A.equal (A.plus vt (v d_)) (v c_)),
           below q_ (v a_) (A.equal (A.times (code_modulus vt (v b_)) (v q_)) (v a_))]),
        ("code_all_true", ["y", "z", "x", "e", "t"], sy F.bounded_all [y_, w_, vt,
           code_entry_below (entry_number in_pa (splitting in_pa (Var (V "y"), Var (V "z"), Var (V "x"), Var (V "e"), v y_, v w_, one_of in_pa)))]),
        ("code_begins_pair", ["t"], below y_ vt (below w_ vt (A.equal vt (F.pa_pair (v y_) (v w_)))))]
       @ List.map (fn (s, f, _) => ("code_begins_" ^ s, ["t"], below y_ vt (below w_ vt (A.equal vt (number f [v y_, v w_]))))) beginnings)
    val () = constructors := !constructors @ ["code_is_entry_below", "code_all_true", "code_begins_pair", "code_begins_some", "code_begins_all"]
    fun code_fact fact = case fact of
        Entry e => code_entry_below (entry_number in_pa e)
      | Apart (s, t) => oneg (A.equal s t)
      | All_true us => code_all_true us
      | No_some x => oneg (code_begins "some" x) | No_all x => oneg (code_begins "all" x) | No_pair m => oneg (code_begins "pair" m)
    val rule_names = F.places @ [F.u_]
    fun code_rule (r : rule) =
      let val ys = List.take (rule_names, length (#variables r)) val us = List.map v ys
      in List.foldr (fn (y, c) => below y (v c_) c) (code_and_ (A.equal (v n_) (entry_number in_pa (#made r in_pa us)) :: List.map code_fact
            (#needs r in_pa us))) ys end
    val kinds = [("code_term_step", "isTermStepIn", term_rules), ("code_formula_step", "isFormulaStepIn", formula_rules),
          ("code_move_step", "isMoveStepIn", move_rules)]
    val () = List.app (fn (f, _, rules) => define_term (f, [], code_or_ (List.map code_rule rules))) kinds
    val step_symbols = List.map (fn (f, _, _) => sy f []) kinds
    val () = List.app define_term
      [("code_evaluation", [], sy F.bounded_all [n_, z_, v c_, oimp (code_entry_below (v n_)) (code_or_ step_symbols)]),
       ("code_is_value", ["t", "u"], A.equal vt (Var (V "u"))),
       ("code_true_after", ["t"], some_ [F.u_, a_, b_, c_] (code_and_ [sy "code_is_value" [vt, v F.u_], sy "code_evaluation" [],
          code_entry_below (F.pa_pair (v n_) (F.pa_pair (v F.u_) (one_of in_pa)))]))]
    val () = constructors := !constructors @ List.map #1 kinds @ ["code_evaluation", "code_is_value", "code_true_after"]
    fun code_true_after t = sy "code_true_after" [t]
    val true_after_is_sigma_one =                    (* for each term t over the plain names, the formula is Sigma_1 *)
      let val t = V "t" val ht = assume (mem vt L.plain_terms)
      in allInI t L.plain_terms (L.sigma_one_of [ht] (code_true_after vt)) end
  end
end;
