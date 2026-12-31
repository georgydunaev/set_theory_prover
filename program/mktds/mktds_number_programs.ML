(* program/mktds/mktds_number_programs.ML: the usual primitive recursive functions of several numbers. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md.

   The numbers are the numerals 0, S(0), S(S(0)), ... The arguments of a function are a list (n1, (n2, ... (nk, ∅))). A program is built from zero, the
   successor and the projections by composition and primitive recursion. A program for a list of functions (g1, ..., gk) gives the list of their values. *)
use "mktds/mktds_program_steps.ML";
structure MKTDSNumberPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure V' = MKTDSMetalemmaVerifier
    val [f, i, j, k, l, m, n, w, z1, z2] = List.map V ["f", "i", "j", "k", "l", "m", "n", "w", "z1", "z2"]
    val [vf, vi, vj, vk, vl, vm, vn, vw, vz1, vz2] = List.map Var [f, i, j, k, l, m, n, w, z1, z2]
    val (element, member_set, numerals, trees, sign_one) = (A.element, A.member_set, A.numerals, M.trees, M.sign_one)
    fun wrong _ = raise MKTDS "number_programs"
  in
    (* ---- the programs ---- *)
    val number_tags = let val two = pair zero zero in
      [zero, sign_one, two, pair zero sign_one, pair sign_one zero, pair sign_one sign_one, pair zero two, pair sign_one two] end
    val number_forms = [("function_zero", 0), ("function_successor", 0), ("function_first", 0), ("function_next", 1), ("function_composition", 2),
                 ("function_none", 0), ("function_and", 2), ("function_recursion", 2)]
    val () = List.app (fn (i, (s, n)) => define_term (s, List.take (["a", "b"], n),
          pair (List.nth (number_tags, i - 1)) (case n of 0 => zero | 1 => va | _ => pair va vb))) (numbered number_forms)
    val number_symbols = List.map #1 number_forms
    val () = constructors := !constructors @ number_symbols
    fun nform i es = sy (#1 (List.nth (number_forms, i))) es
    val number_programs = sy "number_programs" []
    val () = define_form ("isNumberProgramClosed", ["r"], conjs
      (List.map (fn (i, (_, n)) => case n of
          0 => inr (nform (i - 1) []) | 1 => all_in a vr (inr (nform (i - 1) [va]))
        | _ => all_in a vr (all_in b vr (inr (nform (i - 1) [va, vb])))) (numbered number_forms)))
    val () = define_term ("number_programs", [], least "isNumberProgramClosed")
    fun nprogram i hs = let val u = nform i (List.map element hs)      (* |- the program is one; hs: for its parts *)
      in A.in_least (u, number_programs) (is_set (List.map member_set hs) u) (fn (cs, lift) =>
           List.foldl (fn (h, c) => allInE c (lift h)) (List.nth (cs, i)) hs) end

    (* ---- the arguments ---- *)
    val number_lists = sy "number_lists" []
    val () = define_form ("isNumberListClosed", ["r"], conj (inr zero) (all_in n numerals (all_in l vr (inr (pair vn vl)))))
    val () = define_term ("number_lists", [], least "isNumberListClosed")
    val no_numbers = A.in_least (zero, number_lists) (is_set [] zero) (fn (cs, _) => hd cs)
    fun longer hn hl = let val u = pair (element hn) (element hl)
      in A.in_least (u, number_lists) (is_set (List.map member_set [hn, hl]) u) (fn (cs, lift) => allInE (allInE (List.last cs) hn) (lift hl)) end
    fun number_list hs = List.foldr (fn (h, l) => longer h l) no_numbers hs

    (* ---- the values ----
       ncomputes j x y: the program j has the value y for the arguments x. *)
    val number_computations = sy "number_computations" []
    fun ncomputes_in r j x y = mem (pair j (pair x y)) r
    val ncomputes = ncomputes_in number_computations
    fun is_number t = mem t numerals
    fun is_list t = mem t number_lists
    (* each rule: its name, its variables, what it needs of the relation r, and the program, the arguments and the value *)
    val number_rules =
      [("isZeroFunctionClosed", [l], fn r => [is_list vl], (nform 0 [], vl, A.pa_zero)),
       ("isSuccessorFunctionClosed", [n], fn r => [is_number vn], (nform 1 [], pair vn zero, A.succ vn)),
       ("isFirstArgumentClosed", [n, l], fn r => [is_number vn, is_list vl], (nform 2 [], pair vn vl, vn)),
       ("isNextArgumentClosed", [j, n, l, y], fn r => [is_number vn, ncomputes_in r vj vl vy], (nform 3 [vj], pair vn vl, vy)),
       ("isFunctionCompositionClosed", [j, k, l, z, y], fn r => [ncomputes_in r vk vl vz, ncomputes_in r vj vz vy], (nform 4 [vj, vk], vl, vy)),
       ("isNoFunctionClosed", [l], fn r => [is_list vl], (nform 5 [], vl, zero)),
       ("isFunctionListClosed", [j, k, l, y, z], fn r => [is_number vy, ncomputes_in r vj vl vy, ncomputes_in r vk vl vz], (nform 6 [vj, vk], vl, pair vy vz)),
       ("isRecursionAtZeroClosed", [j, k, l, y], fn r => [ncomputes_in r vj vl vy], (nform 7 [vj, vk], pair A.pa_zero vl, vy)),
       ("isRecursionAtNextClosed", [j, k, n, l, z, y], fn r => [is_number vn, ncomputes_in r (nform 7 [vj, vk]) (pair vn vl) vz,
          ncomputes_in r vk (pair vn (pair vz vl)) vy, is_list vl], (nform 7 [vj, vk], pair (A.succ vn) vl, vy))]
    val () = List.app (fn (s, xs, hs, (j, x, y)) => define_form (s, ["r"], all_sets xs (imps (hs vr) (ncomputes_in vr j x y)))) number_rules
    val () = define_form ("isNumberComputationClosed", ["r"], conjs (List.map (fn (s, _, _, _) => sy s [vr]) number_rules))
    val () = define_term ("number_computations", [], least "isNumberComputationClosed")
    val number_computation_induction = V'.pair_induction ("isNumberComputationClosed", number_computations)
    (* the rule i, used for theorems: vs its variables *)
    fun at_vars i vs u = let val (_, xs, _, _) = List.nth (number_rules, i)
          val ws = List.map (fn _ => fresh ()) xs
          fun all_ f u = ListPair.foldl f u
      in all_ (fn (w, v, u) => put [] v w u) (all_ (fn (x, w, u) => put [] (Var w) x u) u (xs, ws)) (ws, vs) end
    fun ncompute i vs hs =
      let val (_, _, _, (j, x, y)) = List.nth (number_rules, i)
          val z = at_vars i vs (pair j (pair x y))
          val sets = List.map member_set hs
          fun sets_of h = (case concl h of Node (_, _, [Node ("pair", _, [j, Node ("pair", _, [x, y])]), r]) =>
                if r = number_computations then let val h' = member_set h in [h'] end else [member_set h] | _ => [member_set h])
      in V'.clause number_computations i z (List.concat (List.map sets_of hs)) vs hs end

    (* ---- by which rule a value comes ---- *)
    val u' = V "u'" val v' = V "v'"
    fun rule_case i (u, v) =
      let val (_, xs, hs, (j, x, y)) = List.nth (number_rules, i)
          fun primed (V x) = V (x ^ "'") | primed _ = wrong ()          (* [WHY] else the variables of a rule would be caught *)
          fun put_all p = List.foldl (fn (x, p) => put [] (Var (primed x)) x p) p xs
      in List.foldr (fn (x, p) => ex (primed x) p) (conjs (List.map put_all (List.map (set o Var) xs) @ [eq u (put_all j), eq v (put_all (pair x y))]
           @ List.map put_all (hs number_computations))) xs end
    val rule_numbers = List.tabulate (length number_rules, fn i => i)
    fun by_some_rule (u, v) = ors (List.map (fn i => rule_case i (u, v)) rule_numbers)
    fun some_values ws q prove = case (q, ws) of
        (Node ("Ex", [x], [p]), w :: ws) => exI x p w (some_values ws (put [] w x p) prove) | _ => prove q
    val number_rule_inversion =
      let val h = assume (ncomputes vj vx vy)
          fun case_ i = fn (vs, sets, facts) =>
            let val (_, _, _, (j, x, y)) = List.nth (number_rules, i)
                val z = at_vars i vs (pair j (pair x y))
                val (j, xy) = case z of Node (_, _, [j, xy]) => (j, xy) | _ => wrong ()
                val goal = by_some_rule (j, xy)
            in choose (i + 1) (fn q => some_values vs q (fn _ => andIs (List.map (is_set sets) vs @ [refl j, refl xy] @ List.map #1 facts))) goal end
          val th = number_computation_induction (u', v', by_some_rule (Var u', Var v')) (List.map case_ rule_numbers) h
      in allSetIs [j, x, y] (impI (concl h) th) end
    fun form_number u = case u of Node (f, _, _) => (case List.find (fn (_, (s, _)) => s = f) (numbered number_forms) of SOME (i, _) => i - 1 | NONE =>
        wrong ()) | _ => wrong ()
    fun nform_parts sets e = pair_parts sets (impE (#2 (opened number_symbols (concl e))) e)
    (* goal, from |- ncomputes j x y, where j is one of the forms: use i vs (es, e, hs) gets the number i of the rule, its variables vs with |- they are sets,
       es: |- the parts of j are those of the rule, |- (x, y) = the arguments and the value of the rule, and hs: its premises *)
    fun by_rule sets goal h use =
      let
        val (j, x, y) = case concl h of Node (_, _, [Node (_, _, [j, Node (_, _, [x, y])]), _]) => (j, x, y) | _ => wrong ()
        val th = impE (at_with (List.map (is_set sets) [j, x, y]) [j, x, y] number_rule_inversion) h
        fun open_ 0 vs th k = k (List.rev vs) th
          | open_ n vs th k = obtain th (fn (v, h) => open_ (n - 1) (Var v :: vs) h k)
        fun case_ i p =
          let val (_, xs, hs, (j', _, _)) = List.nth (number_rules, i) val n = length xs
          in open_ n [] (assume p) (fn vs => fn h =>
               let val ths = parts (n + 2 + length (hs vr)) h
                   val own = List.take (ths, n)
                   val rest = List.drop (ths, n)
                   val sets' = own @ sets
                   val (e_tag, e_parts) = nform_parts sets' (hd rest)
               in if form_number j <> form_number j' then raa goal (T.tags_differ e_tag)
                  else let val es = (case length (case j of Node (_, _, us) => us | _ => []) of 0 => [] | 1 => [e_parts] | _ => let val (a,
                      b) = pair_parts sets' e_parts in [a, b] end)
                       in use i vs own (es, pair_parts sets' (List.nth (rest, 1)), List.drop (rest, 2)) end end) end
      in orE goal th (List.map (fn (i, p) => case_ (i - 1) p) (numbered (members_of th))) end
    and members_of th = case concl th of Node (_, _, ps) => ps | _ => wrong ()

    fun zero_is_no_next sets e =          (* |- Bot, from |- 0 = S(n) *)
      let val (e1, _) = pair_parts sets (trans (sym MKTDSProgramSteps.zero_parts) (trans e (MKTDSProgramSteps.succ_parts (case concl e of Node (_, _, [_,
          Node (_, _, [n])]) => n | _ => wrong ()))))
      in T.tags_differ e1 end
    fun next_parts sets e =               (* |- m = n, from |- S(m) = S(n) *)
      let fun of_ t = MKTDSProgramSteps.succ_parts (case t of Node (_, _, [n]) => n | _ => wrong ())
          val (_, e2) = pair_parts sets (trans (sym (of_ (left_side e))) (trans e (of_ (right_side e))))
      in #2 (pair_parts sets e2) end

    (* ---- each program has at most one value for the same arguments ---- *)
    val [y1, y2] = List.map V ["y1", "y2"] val [vy1, vy2] = List.map Var [y1, y2]
    val [x0, w1, w2] = List.map V ["x0", "w1", "w2"]          (* [WHY] bound inside the induction, so that x, y1 and y2 are not caught *)
    val number_programs_have_one_value =
      let
        val (sx, sy1, sy2) = (assume (set vx), assume (set vy1), assume (set vy2))
        fun one (u, v) = all_sets [x0, w1, w2] (imps [eq v (pair (Var x0) (Var w1)), ncomputes u (Var x0) (Var w2)] (eq (Var w2) (Var w1)))
        fun case_ i = fn (vs, sets, facts) =>
          let
            val (_, _, _, (j, x', y')) = List.nth (number_rules, i)
            val z = at_vars i vs (pair j (pair x' y'))
            val (j, x', y', v) = case z of Node (_, _, [j, v as Node (_, _, [x', y'])]) => (j, x', y', v) | _ => wrong ()
            val e = assume (eq v (pair (Var x0) (Var w1)))
            val h = assume (ncomputes j (Var x0) (Var w2))
            val sets = List.map (assume o set o Var) [x0, w1, w2] @ sets
            val (ex_, ey_) = pair_parts sets e
            val h' = move (fn w => ncomputes j w (Var w2)) (sym ex_) h
            fun ih k (x0, y0) (s, c) = let val (_, p) = List.nth (facts, k)      (* |- t = y0 for |- ncomputes _ x0 t *)
              in impEs (at_with (s :: is_set sets x0 :: is_set sets y0 :: sets) [x0, y0, set_name s] (valOf p)) [refl (pair x0 y0), c] end
            val goal = eq (Var w2) y'
            fun rewritten_c e_j e_x c = case concl c of     (* |- ncomputes j x t from |- ncomputes j' x' t, |- j = j', |- x = x' *)
                Node (_, _, [Node (_, _, [_, Node (_, _, [_, t])]), _]) => let val th = move (fn w => ncomputes w (right_side e_x) t) (sym e_j) c
                  in move (fn w => ncomputes (left_side e_j) w t) (sym e_x) th end | _ => wrong ()
            fun two_args e_x sets = pair_parts sets e_x
            fun find_set own v = valOf (List.find (fn s => concl s = set v) own)
            val th = by_rule sets goal h' (fn i' => fn vs' => fn own => fn (es, (e_x, e_y), hs) =>
              let val sets = own @ sets
                  fun s_of k = List.nth (own, k)
                  fun v_of k = List.nth (vs, k)
                  fun v'_of k = List.nth (vs', k)
                  fun h_of k = List.nth (hs, k)
              in case (i, i') of
                  (0, _) => e_y
                | (5, _) => e_y
                | (1, _) => trans e_y (cong A.succ (sym (#1 (two_args e_x sets))))
                | (2, _) => trans e_y (sym (#1 (two_args e_x sets)))
                | (3, _) => let val (_, e_l) = two_args e_x sets in trans e_y (ih 1 (v_of 2, v_of 3) (s_of 3, rewritten_c (hd es) e_l (h_of 1))) end
                | (4, _) => let val e_z = ih 0 (v_of 2, v_of 3) (s_of 3, rewritten_c (List.nth (es, 1)) e_x (h_of 0))
                            in trans e_y (ih 1 (v_of 3, v_of 4) (s_of 4, rewritten_c (hd es) (sym e_z) (h_of 1))) end
                | (6, _) => let val e1 = ih 1 (v_of 2, v_of 3) (s_of 3, rewritten_c (hd es) e_x (h_of 1))
                                val e2 = ih 2 (v_of 2, v_of 4) (s_of 4, rewritten_c (List.nth (es, 1)) e_x (h_of 2))
                            in trans e_y (trans (cong (fn w => pair w (v'_of 4)) e1) (cong (pair (v_of 3)) e2)) end
                | (7, 7) => let val (_, e_l) = two_args e_x sets in trans e_y (ih 0 (v_of 2, v_of 3) (s_of 3, rewritten_c (hd es) e_l (h_of 0))) end
                | (7, _) => raa goal (zero_is_no_next sets (#1 (two_args e_x sets)))
                | (8, 7) => raa goal (zero_is_no_next sets (sym (#1 (two_args e_x sets))))
                | (8, _) =>
                    let val (e_n, e_l) = two_args e_x sets
                        val e_n = next_parts sets e_n
                        val e_j = sym (trans (cong (fn w => nform 7 [w, v'_of 1]) (sym (hd es))) (cong (fn w => nform 7 [v_of 0, w]) (sym (List.nth (es, 1)))))
                        val e_nl = trans (cong (fn w => pair w (v_of 3)) e_n) (cong (pair (v'_of 2)) e_l)
                        val e_z = ih 1 (pair (v_of 2) (v_of 3), v_of 4) (s_of 4, rewritten_c e_j e_nl (h_of 1))
                        val e_zl = trans (cong (fn w => pair w (v_of 3)) (sym e_z)) (cong (pair (v'_of 4)) e_l)
                        val e_all = trans (cong (fn w => pair w (pair (v_of 4) (v_of 3))) e_n) (cong (pair (v'_of 2)) e_zl)
                    in trans e_y (ih 2 (pair (v_of 2) (pair (v_of 4) (v_of 3)), v_of 5) (s_of 5, rewritten_c (List.nth (es, 1)) e_all (h_of 2))) end
                | _ => wrong () end)
          in allSetIs [x0, w1, w2] (impIs [concl e, concl h] (trans th ey_)) end
        val (h, h') = (assume (ncomputes vj vx vy1), assume (ncomputes vj vx vy2))
        val hj = assume (set vj)
        val th = number_computation_induction (u', v', one (Var u', Var v')) (List.map case_ rule_numbers) h
      in allSetIs [j, x, y1, y2] (impIs [concl h, concl h'] (sym (impEs (at_with [sx, sy1, sy2] [vx, vy1, vy2] th) [refl (pair vx vy1), h']))) end
  end
end;
