(* program/mktds/mktds_evaluation_conditions.ML: for each kind of term and of formula, when an evaluation of a complete extension gives it a value: a
   condition on the values of its parts. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_values.ML";
structure MKTDSEvaluationConditions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSEvaluationFormulas MKTDSEvaluationSteps MKTDSEvaluationJoins MKTDSEvaluationValues
    fun wrong s = raise MKTDS ("evaluation conditions: " ^ s)
    fun names s = List.map (V o str) (String.explode s)
    fun value_ x e v = evaluated (x, e, zero_, v)
    val pair_ = R.point_pair
    val list = given in_points                                     (* the assignment e with the value m for y *)
  in
    (* ---- the search for a proof ---- *)
    (* |- goal, built with "and", "or" and "for some point" from known facts and equations t = t; hs: the points to try *)
    fun search hs facts goal =
      let
        fun try [] = wrong "search" | try (f :: fs) = (f () handle MKTDS _ => try fs)
        fun go goal = case goal of
            Node ("And", _, [p, q]) => andI2 (go p) (go q)
          | Node ("Or", _, [p, q]) => try [fn () => orI1 q (go p), fn () => orI2 p (go q)]
          | Node ("ExIn", [x], [_, p]) => try (List.map (fn h => fn () => some_member goal h (go (put [] (element h) x p))) hs)
          | Node ("Eq", _, [s, t]) =>
              if s = t then refl s
              else (case List.find (fn th => concl th = goal orelse concl th = eq t s) facts of
                  SOME th => if concl th = goal then th else sym th | NONE => wrong "search")
          | _ => (case List.find (fn th => concl th = goal) facts of SOME th => th | NONE => wrong "search")
      in go goal end
    (* |- the point x has the form that p says, for x written with this form from the points of h1 and h2 *)
    fun has_form p (h1, h2) = folded_ p (intro_ (body_of p) [h1, h2] (fn q => case q of Node (_, _, [_, u]) => refl u | _ => wrong "has_form"))
    (* goal, from |- a value: use gets the points for the variables of a rule, the equations that remain, and what the rule needs *)
    fun inverted hs goal h use = by_evaluated goal h (fn _ => fn hs' => fn (e, facts) =>
      let val all_ = hs' @ hs
          fun refute th = (case concl th of          (* a formula or a move that has the form has it *)
              Node ("Not", _, [p as Node (f, _, [_, Node (_, _, [_, a, b])])]) =>
                if List.exists (fn g => g = f) ["beginsWithSome", "beginsWithAll", "isPairIn"]
                then (notE th (has_form p (point all_ a, point all_ b)) handle MKTDS _ => th) else th
            | _ => th)
      in let val (kept, facts) = eliminate all_ (List.map name_of hs') (solve all_ e, [], facts)
             val facts = kept @ List.map refute facts
         in case List.find (fn th => concl th = bot ()) facts of SOME no => raa goal no | NONE => use hs' facts end
         handle Clash no => raa goal no end)
    (* |- all xs. evaluated q <-> says; backs: for each case of says the number of a rule and the points for its variables, from the points of the case *)
    fun condition xs q says backs =
      let
        val hs = List.map (point_of o Var) xs
        val goal = evaluated q
        val out = impI goal (inverted hs says (assume goal) (fn hs' => fn facts => search hs' facts says))
        fun leaf hs' facts (i, choose) =
          let
            val rule_ = at_points (List.nth (made_by_rules, i)) (List.map (point (hs' @ hs)) (choose (List.map element hs')))
            fun premises th = case concl th of Node ("Imp", _, [p, _]) => premises (impE th (search [] facts p)) | _ => th
            val th = premises rule_
            fun rewrite g [] = if concl th = g then th else wrong "condition: another entry"
              | rewrite g (e :: es) = (case concl e of
                    Node ("Eq", _, [Var x, t]) => move (fn w => put [] w x g) (sym e) (rewrite (put [] t x g) es)
                  | _ => rewrite g es)
          in rewrite goal facts end
        fun go hs' facts th backs = (case concl th of
              Node ("Or", _, [p, q]) =>
                let val (th1, rest) = go hs' facts (assume p) backs val (th2, rest) = go hs' facts (assume q) rest in (orE2 th th1 th2, rest) end
            | Node ("ExIn", _, _) =>
                let val rest = ref [] in (cut_members (th, fn (h, th) => let val (th, r) = go (hs' @ [h]) facts th backs in (rest := r; th) end), !rest) end
            | _ => (leaf hs' (facts @ parts (length (conjuncts (concl th))) th) (hd backs), tl backs))
        val back = impI says (#1 (go [] [] (assume says) backs))
      in all_points xs (iffI out back) end

    (* ---- terms ---- *)
    val [q, y, m, e, v, x, z, s, u, k, w] = names "qymevxzsukw"
    val [vq, vy, vm, ve, vv, vx, vz, vs, vu, vk, vw] = List.map Var [q, y, m, e, v, x, z, s, u, k, w]
    fun variable_ y = symbol "code_var" [y]
    val value_of_listed_variable = condition [q, y, m, e, v] (variable_ vq, list (vy, vm) ve, zero_, vv)
          (disj (conj (eq vq vy) (eq vv vm)) (conj (neg (eq vq vy)) (value_ (variable_ vq) ve vv)))
          [(0, fn _ => [vy, vm, ve]), (1, fn _ => [vq, vy, vm, ve, vv])]
    val value_of_other_variable = condition [q, v] (variable_ vq, zero_, zero_, vv) (eq vv zero_) [(2, fn _ => [vq])]
    val value_of_zero = condition [e, v] (symbol "pa_zero" [], ve, zero_, vv) (eq vv zero_) [(3, fn _ => [ve])]
    val value_of_next = condition [x, e, v] (symbol "pa_succ" [vx], ve, zero_, vv) (ex_in m points (conj (eq vv (next vm)) (value_ vx ve vm)))
          [(4, fn us => [vx, ve] @ us)]
    fun value_of_two (i, f, op_) = condition [x, y, e, v] (symbol f [vx, vy], ve, zero_, vv)
          (somes_ [m, k] (conjs [eq vv (op_ vm vk), value_ vx ve vm, value_ vy ve vk])) [(i, fn us => [vx, vy, ve] @ us)]
    val value_of_sum = value_of_two (5, "pa_plus", sum)
    val value_of_product = value_of_two (6, "pa_times", product)

    (* ---- formulas without moves ---- *)
    val value_of_equation = condition [x, y, e, v] (symbol "pa_eq" [vx, vy], ve, zero_, vv)
          (disj (ex_in m points (conjs [eq vv one_, value_ vx ve vm, value_ vy ve vm]))
                (somes_ [m, k] (conjs [eq vv zero_, value_ vx ve vm, value_ vy ve vk, neg (eq vm vk)])))
          [(7, fn us => [vx, vy, ve] @ us), (8, fn us => [vx, vy, ve] @ us)]
    val value_of_falsity = condition [e, v] (symbol "code_bot" [], ve, zero_, vv) (eq vv zero_) [(9, fn _ => [ve])]
    val value_of_implication = condition [x, y, e, v] (symbol "code_imp" [vx, vy], ve, zero_, vv)
          (disj (conj (eq vv one_) (value_ vx ve zero_)) (disj (conj (eq vv one_) (value_ vy ve one_))
                (conjs [eq vv zero_, value_ vx ve one_, value_ vy ve zero_])))
          (List.map (fn i => (i, fn _ => [vx, vy, ve])) [10, 11, 12])
    val value_of_bounded_all = condition [y, z, u, x, e, v] (symbol F.bounded_all [vy, vz, vu, vx], ve, zero_, vv)
          (disj (ex_in m points (conjs [eq vv one_, value_ vu ve vm, all_evaluated (vy, vz, vx, ve, vm)]))
                (somes_ [k, w] (conjs [eq vv zero_, value_ vu ve (sum vk vw), evaluated (splitting in_points (vy, vz, vx, ve, vk, vw, zero_))])))
          [(13, fn us => [vy, vz, vu, vx, ve] @ us), (14, fn us => [vy, vz, vu, vx, ve] @ us)]

    (* ---- formulas with moves ---- *)
    fun moved sign m s = move_ in_points (sign, m) s
    fun one_taken (i, f, sign) =                       (* the first value of the move is for the variable of the quantifier *)
          condition [y, x, e, v, m, s] (symbol f [vy, vx], ve, moved sign (pair_ vv vm) vs, one_) (evaluated (vx, list (vy, vv) ve, moved sign vm vs, one_))
            [(i, fn _ => [vy, vx, ve, vv, vm, vs])]
    val some_is_taken = one_taken (15, "code_exists", zero_)
    val all_is_taken = one_taken (16, "code_forall", one_)
    fun is_pair m = begins "isPairIn" m
    val some_needs_a_pair =                            (* a move without a value is lost for "for some" ... *)
      let val hs = List.map (point_of o Var) [y, x, e, m, s]
          val h = assume (evaluated (symbol "code_exists" [vy, vx], ve, moved zero_ vm vs, one_))
          val goal = is_pair vm
      in all_points [y, x, e, m, s] (impI (concl h) (inverted hs goal h (fn hs' => fn facts => folded_ goal (search hs' facts (body_of goal))))) end
    val all_needs_no_pair =                            (* ... and won for "for all" *)
      let val no = assume (neg (is_pair vm))
      in all_points [y, x, e, m, s] (impI (concl no) (impE (at_points (List.nth (made_by_rules, 17)) (List.map (point_of o Var) [y, x, e, m, s])) no)) end
    fun passed_over (i, short, sign) =                 (* a move for the other kind of quantifiers changes nothing *)
      let val hs = List.map (point_of o Var) [x, e, m, s]
          val no = assume (neg (begins short vx))
          val q = evaluated (vx, ve, moved sign vm vs, one_)
          val rest = evaluated (vx, ve, vs, one_)
          val out = impI q (inverted hs rest (assume q) (fn hs' => fn facts =>
                let fun given_form th = (case concl th of
                          Node ("Eq", _, [t, u as Node (_, _, [_, a, b])]) => if t = vx then
                            SOME (notE no (move (begins short) (sym th) (has_form (begins short u) (point (hs' @ hs) a, point (hs' @ hs) b)))) else NONE
                        | _ => NONE) handle MKTDS _ => NONE
                in case List.mapPartial given_form facts of bad :: _ => raa rest bad | [] => search hs' facts rest end))
          val back = impI rest (impEs (at_points (List.nth (made_by_rules, i)) hs) [no, assume rest])
      in all_points [x, e, m, s] (impI (concl no) (iffI out back)) end
    val some_is_passed = passed_over (18, "beginsWithSome", zero_)
    val all_is_passed = passed_over (19, "beginsWithAll", one_)
  end
end;
