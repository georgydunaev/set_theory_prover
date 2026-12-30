(* program/mktds/mktds_step_programs.ML: one program decides "a rule leads to n from the smaller numbers in the set", from a program that decides "less than n
   and in the set". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   The formulas of the rules are made of equations, code_checked, "and", "or" and "for some y up to n". For each of these there is a theorem with variables, and
   decide goes through a formula with them. *)
use "mktds/mktds_checked_programs.ML";
use "mktds/mktds_layer_programs.ML";
structure MKTDSStepPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSEquationPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSCheckedPrograms
    structure A = MKTDSArithmetic
    structure C = MKTDSArithmeticSearch
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSRuleFormulas
    structure J = MKTDSJudgements
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure V' = MKTDSMetalemmaVerifier
    val (element, member_set, trees, codes) = (A.element, A.member_set, M.trees, V'.codes)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    fun no_ x c = sy "NotFreeIn" [x, c]
    val [m, p, q, t'] = List.map V ["m", "p", "q", "t'"]
    val [vm, vp, vq, vt'] = List.map Var [m, p, q, t']
    val variable = A.variable
    fun use_ th ts hs = impEs (at_with [] ts th) hs
  in
    (* ---- formulas and terms without the names that the programs use ---- *)
    val terms_are_codes = K.least_induction ("isTermClosed", A.terms) (fn u => mem u codes)
      [fn hs => C.code [#1 (hd hs)] (variable (element (#1 (hd hs)))), fn _ => C.code [] zero_,
       fn hs => C.code (List.mapPartial #2 hs) (succ (element (#1 (hd hs)))),
       fn hs => C.code (List.mapPartial #2 hs) (plus (element (#1 (hd hs))) (element (#1 (List.last hs)))),
       fn hs => C.code (List.mapPartial #2 hs) (times (element (#1 (hd hs))) (element (#1 (List.last hs))))]
    val more_names = atom_names
    fun raw u = case #1 (opened atom_names (eq u u)) of Node (_, _, [_, v]) => v | _ => wrong ()
    fun absent_raw facts sets_ x u = E.given sets_ (up_to atom_names (no_ x u) (#not_free (MKTDSSideConditions.prover (facts @ sets_)) x (raw u)))
    fun inner_parts n h = parts n (open_def h)
    fun term_facts h = inner_parts (1 + length term_names) h
    fun formula_facts h = inner_parts 8 h
    (* |- isInnerTerm(t) for t = f(s1, ..., sn), from such theorems and |- t in pa_terms *)
    fun inner_term_by facts sets_ term =
      let val t = element term in close_def_with [] (inner_term t) (andIs (term :: List.map (fn x => absent_raw facts sets_ x t) term_names)) end
    fun inner_formula_by facts sets_ code =
      let val u = element code in close_def_with [] (inner_formula u) (andIs (code :: List.map (fn x => absent_raw facts sets_ x u) used_names)) end
    val [s1, s2] = List.map V ["s1", "s2"] val [vs1, vs2] = List.map Var [s1, s2]
    val [i1, i2] = List.map (assume o inner_term) [vs1, vs2]
    fun term_lemma xs hs make =
      let val facts = List.concat (List.map (tl o term_facts) hs) val ts = List.map (hd o term_facts) hs
      in allIs xs (impIs (List.map concl hs) (inner_term_by facts (List.map member_set ts) (make ts))) end
    val inner_sum = term_lemma [s1, s2] [i1, i2] (fn [a, b] => A.plus_term a b | _ => wrong ())
    val inner_product = term_lemma [s1, s2] [i1, i2] (fn [a, b] => A.times_term a b | _ => wrong ())
    val inner_succ = term_lemma [s1] [i1] (fn [a] => A.succ_term a | _ => wrong ())
    val inner_zero = inner_term_by [] [] A.zero_term
    val inner_variable = allI y (impI (concl h_name) (inner_term_by name_facts sets (A.variable_term hy)))
    (* the variables of the outer formula are such terms too *)
    fun inner_known x = inner_term_by [] [] (A.variable_term (F.name_of x))

    (* ---- a function symbol of PA terms: its value, and that it gives such a term ---- *)
    val [e1, e2] = List.map (assume o evaluable vm vd) [vs1, vs2]
    val start = [h_context, h_domain]
    (* [WHY] all quantifiers first, so that at_with can name them all apart *)
    fun quantifiers_first xs hs th =
      allIs ([m, d] @ xs) (impIs (List.map concl (start @ hs)) (impEs (let val th = impEs (at_with [] [vm, vd] th) start in if null xs then th else at_with [] (List.map Var xs) th end) hs))
    val bases = [("pa_plus", (inner_sum, quantifiers_first [s1, s2] [i1, i2, e1, e2] sum_is_evaluable)),
                 ("pa_times", (inner_product, quantifiers_first [s1, s2] [i1, i2, e1, e2] product_is_evaluable)),
                 ("pa_succ", (inner_succ, quantifiers_first [s1] [i1, e1] succ_is_evaluable))]
    val symbols_ = ref bases
    (* hs: |- isInnerTerm(t) and |- isEvaluable(m, d, t) for known terms t; own: |- isContext(m) and |- d is a class of trees *)
    fun term_of_ own hs u =
      case List.find (fn (i, _) => case concl i of Node (_, _, [t]) => t = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("pa_zero", _, _) => (inner_zero, use_ zero_is_evaluable (context_and_domain own) own)
        | Node (f, [], us) =>
            let val (inner_, value_) = symbol_ (f, length us)
                val ths = List.map (term_of_ own hs) us
            in (use_ inner_ us (List.map #1 ths), use_ value_ (context_and_domain own @ us) (own @ List.map #1 ths @ List.map #2 ths)) end
        | _ => wrong ())
    and context_and_domain own = List.map (fn h => case concl h of Node (_, _, u :: _) => u | _ => wrong ()) own
    and symbol_ (f, n) =
      case List.find (fn (g, _) => g = f) (!symbols_) of
        SOME (_, p) => p
      | NONE =>
          let
            val xs = List.tabulate (n, fn i => V ("s" ^ Int.toString (i + 1)))
            val us = List.map Var xs
            val u = sy f us
            val e = unfold (body_variables u) u
            val hs = List.map (fn u => (assume (inner_term u), assume (evaluable vm vd u))) us
            val (i, v) = term_of_ start hs (definiens e)
            val inner_ = allIs xs (impIs (List.map (concl o #1) hs) (move inner_term (sym e) i))
            val value_ = allIs ([m, d] @ xs) (impIs (List.map concl start @ List.map (concl o #1) hs @ List.map (concl o #2) hs) (move (evaluable vm vd) (sym e) v))
          in (symbols_ := (f, (inner_, value_)) :: !symbols_; (inner_, value_)) end

    (* ---- the connectives ---- *)
    val falsity_is_decidable =
      let val at_ = (vm, vx, code_bot, oneg code_bot)
      in allIs [m, d] (impIs (List.map concl start) (open_context h_context (fn opened =>
           with_sentence opened (M.tree [] (oneg code_bot), A.in_pa [] (oneg code_bot) (Lam (code_bot, Hyp code_bot))) (fn (l, _) =>
             some_decision code_bot (fn hi => fn done => derive_in (place_of hi (input hi) [] [] opened) l (fn j =>
               done (choice_run hi hno (#proof j), second_of at_ (#proof j, #holds j)))))))) end
    val hq = assume (inner_formula vq)
    val [ip, iq] = [h_formula, hq]
    val [dp, dq] = List.map (assume o decidable vm vd) [vp, vq]
    val [cp, cq] = List.map (hd o formula_facts) [ip, iq]
    val [tp, tq] = List.map M.code_tree [cp, cq]
    fun implication_of h1 h2 d1 d2 =       (* |- a --> b is decidable *)
      impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed (impEs (at_with [] [vm, vd] implication_is_decidable) start)) [h1, h2]) [d1, d2]
    val tbot = M.tree [] code_bot
    val dbot = use_ falsity_is_decidable [vm, vd] start
    fun negated h dh = up_to ["code_neg"] (decidable vm vd (oneg (element h))) (implication_of h tbot dh dbot)
    fun not_tree h = M.tree [h] (oneg (element h))
    fun formula_lemma xs hs code th =
      let val facts = List.concat (List.map (tl o formula_facts) hs) val ts = List.map (hd o formula_facts) hs val u = code
          val own = C.code ts u
      in (allIs xs (impIs (List.map concl hs) (inner_formula_by facts (List.map member_set ts) own)),
          fn ds => allIs ([m, d] @ xs) (impIs (List.map concl (start @ hs @ ds)) th)) end
    val not_lemma = let val (i, f) = formula_lemma [p] [ip] (oneg vp) (negated tp dp) in (i, f [dp]) end
    val or_lemma =
      let val u = sy "code_or" [vp, vq] val th = up_to ["code_or"] (decidable vm vd u) (implication_of (not_tree tp) tq (negated tp dp) dq)
          val (i, f) = formula_lemma [p, q] [ip, iq] u th in (i, f [dp, dq]) end
    val and_lemma =
      let val u = sy "code_and" [vp, vq]
          val inner_ = implication_of tp (not_tree tq) dp (negated tq dq)
          val th = up_to ["code_and"] (decidable vm vd u) (negated (M.tree [tp, tq] (oimp vp (oneg vq))) inner_)
          val (i, f) = formula_lemma [p, q] [ip, iq] u th in (i, f [dp, dq]) end

    (* ---- the atoms ---- *)
    val equation_lemma =
      let val u = equal vs1 vs2
          val [f1, f2] = List.map term_facts [i1, i2]
          val cs = List.map (fn f => allInE terms_are_codes (hd f)) [f1, f2]
          val own = C.code cs u
      in (allIs [s1, s2] (impIs (List.map concl [i1, i2]) (inner_formula_by (tl f1 @ tl f2) (List.map member_set cs) own)),
          quantifiers_first [s1, s2] [i1, i2, e1, e2] equation_is_decidable) end
    val checked_lemma =
      let val f = term_facts h_term
          val c = allInE terms_are_codes (hd f)
          val own = allInE (MKTDSArithmeticLaws.renamed G.checked_code) c
      in (allI t' (impI (concl h_term) (inner_formula_by (tl f) [member_set c] own)), checked_is_decidable) end

    (* ---- "for some y up to t, p" ---- *)
    val m_ = layer vm vy val d_ = value_layer vd vy
    val inner_context = impE (allE vm (allInE (MKTDSArithmeticLaws.renamed layer_is_context) hy)) h_context
    val inner_domain = impEs (at_with [] [vd, vy] value_layer_is_domain) [h_domain, h_name]
    val some_lemma =
      let
        val u = sy "bounded_ex" [vy, F.z_, vt', vp]
        val f = term_facts h_term
        val cs = [allInE terms_are_codes (hd f), cp]
        val own = C.code (hy :: F.name_of F.z_ :: cs) u
        val inner_ = allIs [y, p, t'] (impIs (List.map concl [h_name, h_formula, h_term]) (inner_formula_by (name_facts @ tl f) (sets @ List.map member_set cs) own))
        val no_y = assume (no_ vy vt')
        val decided_ = assume (decidable m_ d_ vp)
        val (inner_no, decided_no) = (use_ (#1 not_lemma) [vp] [h_formula], use_ (#2 not_lemma) [m_, d_, vp] [inner_context, inner_domain, h_formula, decided_])
        val all_ = impEs (at_with [] [vy, oneg vp, vt'] (impEs (at_with [] [vm, vd] bounded_all_is_decidable) start)) [h_name, inner_no, h_term, no_y, evaluable_, decided_no]
        val tall = M.tree [ty, tp, term_tree h_term] (sy "bounded_all" [vy, F.z_, vt', oneg vp])
        val th = up_to ["bounded_ex"] (decidable vm vd u) (negated tall all_)
      in (inner_, allIs [m, d, y, p, t'] (impIs (List.map concl (start @ [h_name, h_formula, h_term, no_y, evaluable_, decided_])) th)) end

    (* ---- all formulas of the rules ----
       a level is a context m and a class d, with the values of the variables so far and |- isLookup(m, d) *)
    type level = {m : expr, d : expr, own : thm list, values : (thm * thm) list, lookup : thm}
    val h_n = assume (evaluable vm vd (variable F.n_))
    val first_level : level = {m = vm, d = vd, own = start, values = [(inner_known F.n_, h_n)], lookup = h_lookup}
    val inner_names_ = List.map (fn x => (x, close_def_with [] (inner_name x) (andIs (F.name_of x :: List.map (F.apart x) (used_names @ outer_names))))) F.places
    fun inner_name_of x = #2 (valOf (List.find (fn (y, _) => y = x) inner_names_))
    (* a variable is the name of a closed term: MKTDSExtensionTruth.closed_variables *)
    fun absent_term x (i, _) = case concl i of
        Node (_, _, [Var y]) => (case List.find (fn h => element h = Var y) MKTDSExtensionTruth.closed_variables of SOME h => E.not_free_in (is_set [] x) h | NONE => wrong ())
      | Node (_, _, [t]) => F.absent_of [] [] x t
      | _ => wrong ()
    fun next_level ({m, d, own, values, lookup} : level) x : level =
      let val hx = inner_name_of x
          val given_ = own @ [hx]
          fun lifted_ (i, v) = let val t = case concl i of Node (_, _, [t]) => t | _ => wrong () in (i, use_ lifted_value [m, d, x, t] (given_ @ [i, absent_term x (i, v), v])) end
          val (m', d') = (layer m x, value_layer d x)
      in {m = m', d = d', own = [impE (allE m (allInE (MKTDSArithmeticLaws.renamed layer_is_context) (F.name_of x))) (hd own), use_ value_layer_is_domain [d, x] [List.last own, hx]],
          values = (inner_known x, use_ new_value [m, d, x] given_) :: List.map lifted_ values, lookup = use_ lifted_lookup [m, d, x] (given_ @ [lookup])} end
    (* (the code, |- isInnerFormula(code), |- isDecidable(m, d, code)); next: the levels below, one for each variable *)
    fun decide ((level as {m, d, own, values, lookup}) :: next) form =
      let
        val md = [m, d]
        fun two name (inner_, dec) (p, q) =
          let val ((a, i1, d1), (b, i2, d2)) = (decide (level :: next) p, decide (level :: next) q)
          in (sy name [a, b], use_ inner_ [a, b] [i1, i2], use_ dec (md @ [a, b]) (own @ [i1, i2, d1, d2])) end
      in case form of
           F.Equal (u, v) =>
             let val ((i1, e1), (i2, e2)) = (term_of_ own values u, term_of_ own values v)
             in (equal u v, use_ (#1 equation_lemma) [u, v] [i1, i2], use_ (#2 equation_lemma) (md @ [u, v]) (own @ [i1, i2, e1, e2])) end
         | F.And pq => two "code_and" and_lemma pq
         | F.Or pq => two "code_or" or_lemma pq
         | F.Not p => let val (a, i, d1) = decide (level :: next) p in (oneg a, use_ (#1 not_lemma) [a] [i], use_ (#2 not_lemma) (md @ [a]) (own @ [i, d1])) end
         | F.Known (c, _, _, _) =>
             let val t = case c of Node ("code_checked", _, [t]) => t | _ => wrong ()
                 val (i, e) = term_of_ own values t
             in (c, use_ (#1 checked_lemma) [t] [i], use_ (#2 checked_lemma) (md @ [t]) (own @ i :: List.map (fn x => absent_term x (i, e)) outer_names @ [e, lookup])) end
         | F.Some (x, t, p) =>
             let val v = variable t val hx = inner_name_of x
                 val () = case next of ({m, ...} : level) :: _ => if m = layer (#m level) x then () else raise MKTDS "decide: another variable" | [] => raise MKTDS "decide: no level"
                 val (a, i, d1) = decide next p
                 val (it, e) = term_of_ own values v
             in (sy "bounded_ex" [x, F.z_, v, a], use_ (#1 some_lemma) [x, a, v] [hx, i, it], use_ (#2 some_lemma) (md @ [x, a, v]) (own @ [hx, i, it, absent_term x (it, e), e, d1])) end
         | F.All _ => raise MKTDS "decide: all" end
      | decide [] _ = raise MKTDS "decide"
    val levels = List.rev (List.foldl (fn (x, (l :: ls)) => next_level l x :: l :: ls | (_, []) => []) [first_level] F.places)
    fun rule_is_decidable (r : J.rule) =
      let val (c, i, d_) = decide levels (G.rule_form G.env_numbers r)
          val names = G.rule_symbol r :: G.short_symbols
          val u = G.rule_code r
      in (up_to names (inner_formula u) i, up_to names (decidable vm vd u) d_) end
    val decided_rules = List.map rule_is_decidable J.rules
    (* "a rule leads to n from the smaller numbers in the set": all rules, joined as code_step joins them *)
    val (step_is_inner, step_is_decidable) =
      let fun either ((i1, d1), (i2, d2)) =
            let val [a, b] = List.map (fn h => case concl h of Node (_, _, [u]) => u | _ => wrong ()) [i1, i2]
            in (use_ (#1 or_lemma) [a, b] [i1, i2], use_ (#2 or_lemma) [vm, vd, a, b] (start @ [i1, i2, d1, d2])) end
          fun join [x] = x | join (x :: xs) = either (x, join xs) | join [] = wrong ()
          val names = MKTDSTrueNumbers.step_symbols
          val (i, th) = join decided_rules
      in (up_to names (inner_formula MKTDSTrueNumbers.code_step) i,
          allIs [m, d] (impIs (List.map concl (start @ [h_lookup, h_n])) (up_to names (decidable vm vd MKTDSTrueNumbers.code_step) th))) end
  end
end;
