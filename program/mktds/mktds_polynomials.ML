(* program/mktds/mktds_polynomials.ML: polynomials as terms of PA, and their Horner form. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_polynomials.ML.dev.md.

   A polynomial is a numeral or a term (((a_n * x^n + ... ) + a_2 * x^2) + a_1 * x) + a_0, where each a_i is a numeral and x^2 is x * x, x^3 is (x * x) * x.
   Its Horner form is ((a_n * x + ...) * x + a_1) * x + a_0. *)
use "mktds/mktds_chain_recursion.ML";
use "mktds/mktds_step_programs.ML";
structure MKTDSPolynomials =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
         MKTDSChainRecursion
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure S = MKTDSStepPrograms
    structure V' = MKTDSMetalemmaVerifier
    structure K = MKTDSArithmeticBounds
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    val (plus, times, equal, zero_) = (A.plus, A.times, A.equal, A.pa_zero)
    val [s, t, w, y] = List.map V ["s", "t", "w", "y"]
    val [vs, vt, vw, vy] = List.map Var [s, t, w, y]
    val h0 = M.tree [] zero
    fun wrong _ = raise MKTDS "polynomials"
  in
    (* ---- the terms ----
       [WHY] The name of the variable x is none of the names that the laws of PA bind below, so that each term can be put into a law. *)
    val _ = define_term ("polynomial_variable", [], A.variable F.n_)
    val () = constructors := !constructors @ ["polynomial_variable"]
    val variable_ = sy "polynomial_variable" []
    val powers = sy "variable_powers" []
    val higher = sy "higher_parts" []
    val horner = sy "horner_forms" []
    val () = define_form ("isPowersClosed", ["r"], conj (inr variable_) (all_in w vr (inr (times vw variable_))))
    val _ = define_term ("variable_powers", [], least "isPowersClosed")
    val () = define_form ("isHigherPartsClosed", ["r"], conj
      (all_sets [w, a] (imps [mem vw powers, mem va numerals] (inr (pair vw (times va vw)))))
      (all_sets [w, s, b] (imps [mem vw powers, inr (pair (times vw variable_) vs), mem vb numerals] (inr (pair vw (plus vs (times vb vw)))))))
    val _ = define_term ("higher_parts", [], least "isHigherPartsClosed")
    val _ = define_term ("polynomials", [], class x (disj (mem vx numerals)
      (ex_in s A.terms (ex_in b numerals (conj (mem (pair variable_ vs) higher) (eq vx (plus vs vb)))))))
    val polynomials = sy "polynomials" []
    (* the pairs (t, y) of a Horner form t and the list y of what it is made of: (a, ∅), and for (t, y) also (t * x + b, (b, (t, y))) *)
    fun next_form t b = plus (times t variable_) b
    val () = define_form ("isHornerClosed", ["r"], conj (all_in a numerals (inr (pair va zero)))
      (all_sets [t, y, b] (imps [inr (pair vt vy), mem vb numerals] (inr (pair (next_form vt vb) (pair vb (pair vt vy)))))))
    val _ = define_term ("horner_forms", [], least "isHornerClosed")

    fun known_sets hs = List.mapPartial (fn h => case concl h of Node ("In", _, _) => SOME (member_set h) | _ => NONE) hs
    (* ---- induction on relations ----
       MKTDSMetalemmaVerifier.pair_induction for a class with parameters: closed_ k is "k is closed under the clauses" *)
    fun relation_induction (closed_, K) (u, v, p) cases hm =
      let
        val (u', v') = (fresh (), fresh ())
        val spec = (u', v', conj (mem (pair (Var u') (Var v')) K) (put [] (Var v') v (put [] (Var u') u p)))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        val goal = closed_ whole
        val ys = body_variables goal
        fun walk i goal vs hs = case goal of
            Node ("AllSet", [y], [g]) => allSetI y (walk i g (vs @ [Var y]) hs)
          | Node ("AllIn", [y], [k, g]) => allInI y k (walk i g (vs @ [Var y]) (hs @ [(assume (mem (Var y) k), NONE)]))
          | Node ("Imp", _, [h, g]) => impI h (walk i g vs (hs @ [fact (List.map (fn v => assume (set v)) vs) h]))
          | Node ("In", _, [z as Node ("pair", _, [a, b]), _]) =>
              let
                val sets = List.map (fn v => assume (set v)) vs
                val sets_ = known_sets (List.map #1 hs) @ sets
                val member_ = A.in_least (z, K) (is_set sets_ z) (fn (cs, lift) =>
                  let fun apply th [] = th
                        | apply th ((h, p) :: hs) = apply (impE th (case p of SOME _ => lift h | NONE => h)) hs
                      val c = List.nth (cs, i)
                  in case concl c of
                      Node ("AllIn", _, _) => List.foldl (fn ((h, _), c) => allInE c h) c hs
                    | _ => apply (at_with sets vs c) hs end)
              in impE (#1 (in_pairs sets_ spec (a, b))) (andI2 member_ (List.nth (cases, i) (vs, sets, hs))) end
          | _ => raise MKTDS "relation_induction"
        and fact sets h = case h of
            Node ("In", _, [Node ("pair", _, [a, b]), k]) =>
              if k = whole then let val th = impE (#2 (in_pairs sets spec (a, b))) (assume h) in (andE1 th, SOME (andE2 th)) end else (assume h, NONE)
          | _ => (assume h, NONE)
        val gs = conjuncts (definiens (unfold ys goal))
        val closed_ = close_def_with ys goal (andIs (List.map (fn (i, g) => walk (i - 1) g [] []) (numbered gs)))
        val (a, b) = case element hm of Node (_, _, [a, b]) => (a, b) | _ => raise MKTDS "relation_induction"
      in andE2 (impE (#2 (in_pairs [] spec (a, b))) (A.least_in hm closed_)) end
    (* the clause i of such a class: hs: |- the premises of the clause, vs: its variables, if it is not about the members of one class *)
    fun relation_clause K i z sets vs hs = A.in_least (z, K) (is_set (known_sets hs @ sets) z) (fn (cs, lift) =>
      let val c = List.nth (cs, i)
          fun put_in h = case concl h of Node ("In", _, [_, k]) => if k = K then lift h else h | _ => h
      in case concl c of
          Node ("AllIn", _, _) => List.foldl (fn (h, c) => allInE c h) c hs
        | _ => impEs (at_with (List.map (is_set (known_sets hs @ sets)) vs) vs c) (List.map put_in hs) end)
    val horner_induction = relation_induction (fn k => sy "isHornerClosed" [k], horner)
    val higher_induction = relation_induction (fn k => sy "isHigherPartsClosed" [k], higher)

    (* ---- all these terms are inner terms: a law of PA holds for them ---- *)
    val inner_variable = move inner_term (sym (unfold [] variable_)) (S.inner_known F.n_)
    fun inner_of th (h1, h2) = let val [t1, t2] = List.map (fn h => hd (#sets (term_argument h))) [h1, h2]
                                   val [u1, u2] = List.map (fn h => case concl h of Node (_, _, [t]) => t | _ => wrong ()) [h1, h2]
      in impEs (at_with [t1, t2] [u1, u2] th) [h1, h2] end
    val inner_plus = inner_of S.inner_sum
    val inner_times = inner_of S.inner_product
    fun inner_numeral h = let val c = E.closed_numeral h
      in close_def_with [] (inner_term (element h)) (andIs (E.term_of c :: List.map (fn x => E.not_free_in (is_set [] x) c) term_names)) end
    fun next_inner t b = inner_plus (inner_times (t, inner_variable), inner_numeral b)
    val powers_are_inner = K.least_induction ("isPowersClosed", powers) inner_term
      [fn _ => inner_variable, fn hs => inner_times (valOf (#2 (hd hs)), inner_variable)]
    fun inner_power h = allInE powers_are_inner h
    fun next_power h = A.in_least (times (element h) variable_,
        powers) (is_set (member_set (#term (term_argument inner_variable)) :: [member_set h]) (times (element h) variable_))
      (fn (cs, lift) => allInE (List.last cs) (lift h))
    val first_power = A.in_least (variable_, powers) (member_set (#term (term_argument inner_variable))) (fn (cs, _) => hd cs)
    (* |- t is an inner term, and y is a tree, for |- (t, y) in horner_forms *)
    val horner_facts =
      let val (t', y') = (V "t1", V "y1")
          val h = assume (mem (pair (Var t') (Var y')) horner)
          val th = horner_induction (t', y', conj (inner_term (Var t')) (is_tree (Var y')))
            [fn (_, _, [(ha, _)]) => andI2 (inner_numeral ha) h0 | _ => wrong (),
             fn (_, _, [(_, SOME p), (hb, _)]) => andI2 (next_inner (andE1 p) hb)
                 (M.tree [allInE MKTDSTreePrograms.numerals_are_trees hb, term_tree (andE1 p),
                     andE2 p] (pair (element hb) (pair (case concl (andE1 p) of Node (_, _, [t]) => t | _ => wrong ()) (element (andE2 p))))) | _ =>
                         wrong ()] h
      in allSetI t' (allSetI y' (impI (concl h) th)) end
    fun parts_of_pair h = case element h of Node ("pair", _, [t, y]) => (t, y) | _ => wrong ()
    (* the facts for a pair of sets; sets: |- isSet of its parts *)
    fun at_pair th sets h = let val (t, y) = parts_of_pair h in impE (at_with (List.map (is_set sets) [t, y]) [t, y] th) h end
    fun horner_fact sets h = let val th = at_pair horner_facts sets h in (andE1 th, andE2 th) end
    fun form_base ha = relation_clause horner 0 (pair (element ha) zero) [] [] [ha]
    fun form_next sets h hb = let val (t, y) = parts_of_pair h val (i, hy) = horner_fact sets h
      in relation_clause horner 1 (pair (next_form t (element hb)) (pair (element hb) (pair t y))) [hd (#sets (term_argument i)), member_set hy,
          member_set (#term (term_argument inner_variable))]
           [t, y, element hb] [h, hb] end
    (* for |- (w, s) in higher_parts: s is an inner term, its operand_flag is (∅, ∅), and w is a power *)
    val higher_facts =
      let val (w', s') = (V "w1", V "s1")
          val h = assume (mem (pair (Var w') (Var s')) higher)
          fun flag_of (o', f, i, i') =
            let val u = f (element (term_tree i)) (element (term_tree i'))
            in move (fn w => flag_is w tag) (sym (unfold (body_variables u) u))
                 (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed sum_flag) [M.tree [] (sy o' []), term_tree i, term_tree i']) end
          val th = higher_induction (w', s', conjs [inner_term (Var s'), flag_is (Var s') tag, mem (Var w') powers])
            [fn (_, _, [(hw, _), (ha, _)]) =>
                andIs [inner_times (inner_numeral ha, inner_power hw), flag_of ("times_sign", times, inner_numeral ha, inner_power hw), hw] | _ => wrong (),
             fn (_, _, [(hw, _), (_, SOME p), (hb, _)]) =>
               let val (i, i') = (andE1 p, inner_times (inner_numeral hb, inner_power hw)) in
                   andIs [inner_plus (i, i'), flag_of ("plus_sign", plus, i, i'), hw] end | _ => wrong ()] h
      in allSetI w' (allSetI s' (impI (concl h) th)) end
  end
end;
