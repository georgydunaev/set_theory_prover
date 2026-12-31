(* program/mktds/mktds_decision_programs.ML: programs that prove or refute formulas of PA, for all inputs of a class d. Untrusted: every theorem is a value
   of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   A choice (∅, u) has a proof u of the first of two formulas, and a choice ((∅, ∅), u) one of the second. So "c is decidable on d in the context m" says
   that one program gives for each x in d a proof of c or one of "not c", under the assumptions x, and says which. *)
use "mktds/mktds_proof_contexts.ML";
structure MKTDSDecisionPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, pa, programs) = (A.element, A.member_set, M.trees, A.pa, T.programs)
    val [k, m, w, a', b'] = List.map V ["k", "m", "w", "a'", "b'"]
    val [vk, vm, vw, va', vb'] = List.map Var [k, m, w, a', b']
    val [hx, ha, hb, hc, hu, hv] = List.map (assume o is_tree) [vx, va, vb, vc, vu, vv]
    fun tree_all hs p = List.foldr (fn (x, p) => all_in x trees p) p hs
  in
    val yes = zero
    val no = pair zero zero
    fun chosen (m, x, a, w) flag = ex_in u trees (conj (eq w (pair flag vu)) (under m x a vu))
    val () = List.app define_form
      [("isChoiceUnder", ["m", "x", "a", "b", "w"], disj (chosen (vm, vx, va, vw) yes) (chosen (vm, vx, vb, vw) no)),
       ("isSetting", ["m", "d"], conj (context vm) (sub vd trees)),
       ("isDecidable", ["m", "d", "c"], ex_in k programs (all_in x vd (gives_w vk vx (fn w => sy "isChoiceUnder" [vm, vx, vc, oneg vc, w]))))]
    fun choice_under m x a b w = sy "isChoiceUnder" [m, x, a, b, w]
    fun setting m d = sy "isSetting" [m, d]
    fun decidable m d c = sy "isDecidable" [m, d, c]

    (* ---- choices ---- *)
    val (hyes, hno) = (M.tree [] yes, M.tree [] no)
    val zero_side = Leaf T.zero_leaf
    val no_side = Pair (hyes, hyes)
    (* the run of the choice from the run of its proof; flag: |- the flag is a tree *)
    fun choice_run hx flag (r : run) = both hx (constant hx flag) r
    (* |- the choice with the proof of r is one, where holds: |- r gives a proof of a, or of b *)
    fun choice_with flag side (m, x, a, b) (r : run, holds) =
      let val w = pair flag (result_of r)
          fun inner u = conj (eq w (pair flag u)) (under m x (if flag = yes then a else b) u)
      in close_def_with [u] (choice_under m x a b w) (side (chosen (m, x, a, w) yes, chosen (m, x, b, w) no) (exInI u (inner vu) (#result r) (andI2 (refl w) holds))) end
    val first_of = choice_with yes (fn (_, q) => orI1 q)
    val second_of = choice_with no (fn (p, _) => orI2 p)
    (* |- goal from |- isChoiceUnder(m, x, a, b, w), for the run r with the result w: each case gets the run of the flag, the side, the run of the proof and
       what it proves. The runs have the same programs in both cases *)
    fun by_choice hx (r : run) h on_yes on_no =
      let fun case_ flag side go p = members (assume p, fn (hu, h) =>
                let val r' = renamed_result (andE1 h) r
                    val two = (flag, hu)
                in go (left hx r' two, side, right hx r' two, andE2 h) end)
          val th = open_def h
          val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "by_choice"
      in orE2 th (case_ hyes zero_side on_yes p) (case_ hno no_side on_no q) end

    (* ---- the common start: |- m is a context, |- d is a class of trees ---- *)
    val h_setting = assume (setting vm vd)
    val (h_context, h_domain) = let val th = open_def h_setting in (andE1 th, andE2 th) end
    val hxd = assume (mem vx vd)
    val tx = allInE (open_def h_domain) hxd
    fun setting_intro h h' = close_def_with [] (setting (set_name h) (left_side h')) (andI2 h h')
    (* a theorem for each setting; hs: its other premises, as assumptions *)
    fun for_settings xs hs th = allIs (m :: d :: xs) (impIs (List.map concl (h_setting :: hs)) th)
    (* a place for the input x of the class d itself, and for the input (x, ...) of a rule *)
    fun place_of hi rx known constants opened : place = {hx = hi, x = rx, known = known, constants = constants, context = opened}
    (* a rule: |- some k in programs. for all x and proofs u1 ... un of the premises, k gives for (x, (u1, ...)) a proof of the conclusion. All formulas are
       constant, and s is a derivation from the judgements of the premises, with the provers of theorems of PA *)
    fun rule_text m ns ps q k =
      let val us = List.map (fn (i, _) => Var (V ("u" ^ Int.toString i))) (numbered ps)
          fun typed (h, p) = case concl h of Node (_, _, [Var x, t]) => all_in x t p | _ => raise MKTDS "rule_text"
      in (us, all_in x trees (List.foldr typed (List.foldr (fn (Var u, p) => all_in u trees p | (_, p) => p)
           (imps (ListPair.map (fn (u, p) => under m vx p u) (us, ps)) (gives_w k (tuple (vx :: List.map element ns @ us)) (under m vx q))) us) ns)) end
    (* ns: |- n in numerals, for variables n *)
    fun rule_with (opened : opened) ns constants ps q derivation =
      let
        val m = #m opened
        val (us, _) = rule_text m ns ps q vk
        val hus = List.map (assume o is_tree) us
        val premises = ListPair.map (fn (u, p) => assume (under m vx p u)) (us, ps)
        val n_trees = List.map (allInE T.numerals_are_trees) ns
        val run_ = ref NONE
        val th = with_input (hx :: n_trees @ hus) (fn (hi, rx :: rs) =>
            let val p = place_of hi rx rs constants opened
                val rus = List.drop (rs, length ns)
                val js = ListPair.map (fn (r, (c, h)) => J {tree = M.tree (n_trees @ constants) c, proof = r, holds = h}) (rus, ListPair.zip (ps, premises))
            in derive_in p (derivation js) (fn j => (run_ := SOME (#proof j); result_is hi (#proof j) (under m vx q) (#holds j))) end
          | _ => raise MKTDS "rule")
        val run = valOf (!run_)
      in exInI k (#2 (rule_text m ns ps q vk)) (#program run) (all_trees (hx :: ns @ hus) (impIs (List.map concl premises) th)) end
    (* its use: rx, rns, rus: the runs of x, of the numerals (with |- n in numerals) and of the proofs; hs: that they are proofs of the premises. The run of
       the proof, and that it is one *)
    fun rule_input hi (rx : run) rns rus = tuple_run hi (rx :: List.map #1 rns @ rus)
    fun use_rule_with hi (hk, law) (rx : run) (rns : (run * thm) list) (rus : run list) hs use =
      members (impEs (at_typed law (#result rx :: List.map #2 rns @ List.map #result rus)) hs, fn (hw, h) =>
        use (after hi (rule_input hi rx rns rus) (hk, hw, andE1 h), andE2 h))

    (* ---- programs for typed inputs ----
       |- some k in programs. for all hs, if premises, k gives for the input (made of the hs) a result w with q w. body gets the tree of the input, the runs of
       the hs and the function for the end, which takes a run and |- q of its result *)
    fun typed_all hs p = List.foldr (fn (h, p) => case concl h of Node (_, _, [Var x, t]) => all_in x t p | _ => raise MKTDS "typed_all") p hs
    fun as_tree h = case concl h of
        Node (_, _, [_, Node ("tree_programs", _, _)]) => raise MKTDS "as_tree"
      | Node (_, _, [_, t]) => if t = trees then h else if t = A.numerals then allInE T.numerals_are_trees h else allInE (open_def (if t = vd then h_domain else assume (sub t trees))) h
      | _ => raise MKTDS "as_tree"
    fun exists_program hs premises input_ q body =
      let
        val ts = List.map as_tree hs
        val hi = M.tree ts input_
        val run_ = ref NONE
        val th = body (hi, leaves hi ts (input hi)) (fn (r, h) => (run_ := SOME r; result_is hi r q h))
        val run = valOf (!run_)
        val text = typed_all hs (imps premises (gives_w vk input_ q))
      in exInI k text (#program run) (all_trees hs (impIs premises th)) end
    fun all_law th hs premises = impEs (at_typed th hs) premises
    (* use gets the run of the program (|- k in programs, |- for all hs ...) for the run r of its input, and |- q of its result *)
    fun run_program hi (hk, law) r hs premises use = members (all_law law hs premises, fn (hw, h) => use (after hi r (hk, hw, andE1 h), andE2 h))
    (* recursion: qs: the typed theorems of the fixed inputs. base: |- some j in programs. for all qs, j gives for (qs) a result with phi 0; step: |- some k in
       programs. for all qs, m in numerals and v in trees, if phi m v, k gives for (((qs), m), v) a result with phi (S m).
       |- some p in programs. for all qs and n in numerals, p gives for ((qs), n) a result with phi n. premises: about the qs, in base and step *)
    val (vm', vv') = (Var (V "m'"), Var (V "v'"))
    val (hm', hv') = (assume (mem vm' A.numerals), assume (is_tree vv'))
    fun step_input qs = pair (pair (tuple (List.map element qs)) vm') vv'
    fun loop qs premises phi base step =
      let
        val vn = Var (V "n'") val hn = assume (mem vn A.numerals)
        val q = tuple (List.map element qs)
        val tq = M.tree (List.map as_tree qs) q
        val facts = List.map assume premises
      in members (base, fn (hj, j_law) => members (step, fn (hk, k_law) => members (at_typed numeral_recursion [hj, hk], fn (hp, law) =>
        let
          val p = element hp
          val law = MKTDSArithmeticLaws.renamed (allInE (open_def law) tq)
          fun goal u = gives_w p (pair q u) (phi u)
          fun give u (hy, c, h) = gives_result p (pair q u) (phi u) (hy, c, h)
          val zero_ = members (all_law j_law qs facts, fn (hy, h) => give A.pa_zero (hy, impE (allInE (andE1 law) hy) (andE1 h), andE2 h))
          fun next (hm, ih) = members (ih, fn (hv, h) => members (all_law k_law (qs @ [hm, hv]) (facts @ [andE2 h]), fn (hy, h') =>
            give (A.succ (element hm)) (hy, impEs (List.foldl (fn (h, th) => allInE th h) (andE2 law) [allInE T.numerals_are_trees hm, hv, hy]) [andE1 h, andE1 h'], andE2 h')))
          val th = MKTDSArithmeticEquations.numeral_induction (V "n'", goal) zero_ next
          val th = all_trees (qs @ [hn]) (impIs premises (allInE th hn))
        in exInI k (typed_all (qs @ [hn]) (imps premises (gives_w vk (pair q vn) (phi vn)))) hp th end))) end

    (* ---- what a program does with a choice ----
       An outcome is what a program does in one of the two cases, with the run of the proof u: real gives a run and a fact about its result to its last
       argument, and other gives the same program where the case is the other one, so that nothing is known of u.
       two_ways: for |- isChoiceUnder(m, x, a, b, w) and the run r of w, an outcome for each case *)
    type outcome = {other : run -> run, real : run * thm -> (run * thm -> thm) -> thm}
    fun two_ways hi (r : run) h (o1 : outcome, o2 : outcome) done =
      by_choice hi r h (fn (f, side, ru, p) => #real o1 (ru, p) (fn (r1, fact) => done (choose hi f (r1, #other o2 ru) side, fact)))
                       (fn (f, side, ru, p) => #real o2 (ru, p) (fn (r2, fact) => done (choose hi f (#other o1 ru, r2) side, fact)))
    (* the outcome that looks at one more choice, of |- h with the run r; inner: its two outcomes, from the proof of the first choice.
       Its program is the same in all cases, so other takes it from any case, with a fact that says nothing *)
    fun further hi r h (inner : run * thm -> outcome * outcome) : outcome =
      let
        val no_fact = refl zero
        fun program_only (o_ : outcome) : outcome = {other = #other o_, real = fn (ru, _) => fn use => use (#other o_ ru, no_fact)}
        fun other ru =
          let val found = ref NONE
              val (o1, o2) = inner (ru, no_fact)
              val _ = two_ways hi r h (program_only o1, program_only o2) (fn (r, _) => (found := SOME r; no_fact))
          in valOf (!found) end
      in {other = other, real = fn u => two_ways hi r h (inner u)} end
    (* the outcome that answers with the proof itself: flag and result_ as in answers *)
    fun answered hi (flag, result_) : outcome =
      {other = choice_run hi flag, real = fn (r, h) => fn use => use (choice_run hi flag r, result_ (r, h))}
    (* first another proof is made of the proof u, then the outcome o_ follows: program (u, h) gives it with its fact, and guess the same program where nothing is
       known of u *)
    fun through (guess, program) (o_ : outcome) : outcome =
      {other = #other o_ o guess, real = fn u => fn use => program u (fn u => #real o_ u use)}
    fun restated f = through (fn ru => ru, fn (ru, h) => fn use => use (ru, f h))
    (* the outcome by the rule r with the numerals ns; more: the proofs before the last one, with their facts *)
    fun by_rule hi rx (r as (hk, _) : thm * thm) ns more is =
      through (fn ru => guessed hi (rule_input hi rx ns (List.map #1 more @ [ru])) hk,
               fn (ru, p) => use_rule_with hi r rx ns (List.map #1 more @ [ru]) (List.map #2 more @ [p])) (answered hi is)
    (* the answers "c" and "not c": the flag, and |- the choice with a proof is one *)
    fun answers_of at_ = ((hyes, first_of at_), (hno, second_of at_))                (* at_: (m, x, a, b), for the choice between a and b *)
    fun answers (m, x, c) = answers_of (m, x, c, oneg c)
    fun some_decision c body = close_def_with [k, x, w] (decidable vm vd c) (exists_program [hxd] [] vx (choice_under vm vx c (oneg c)) (fn (hi, _) => body hi))

    (* ---- implication ---- *)
    fun theorem_of ts (q, t) = (M.tree ts q, A.in_pa (List.map member_set ts) q t)
    fun raa_proof q th = App (Classical q, Lam (oneg q, th))
    val implication_is_decidable =
      let
        val (a_, b_) = (assume (decidable vm vd va), assume (decidable vm vd vb))
        val q = oimp va vb
        val (no_a, no_b) = (oneg va, oneg vb)
        val [by_no_a, by_b, by_both] = List.map (theorem_of [ha, hb])
          [(oimp no_a q, Lam (no_a, Lam (va, raa_proof vb (App (Hyp no_a, Hyp va))))),
           (oimp vb q, Lam (vb, Lam (va, Hyp vb))),
           (oimp va (oimp no_b (oneg q)), Lam (va, Lam (no_b, Lam (q, App (Hyp no_b, App (Hyp q, Hyp va))))))]
        fun with_rule opened law ps c use = with_prover opened law (fn t =>
              members (rule_with opened [] [ha, hb] ps c (fn js => List.foldl (fn (j, s) => Mp (s, j)) (Th t) js), use))
        val (is_yes, is_no) = answers (vm, vx, q)
        val th = open_context h_context (fn opened =>
          with_rule opened by_no_a [no_a] q (fn r1 => with_rule opened by_b [vb] q (fn r2 => with_rule opened by_both [va, no_b] (oneg q) (fn r3 =>
          members (open_def a_, fn a_program => members (open_def b_, fn b_program =>
            some_decision q (fn hi => fn done =>
              let val rx = input hi
                  fun by r more is = by_rule hi rx r [] more is
              in run_program hi a_program rx [hxd] [] (fn (ra, a_choice) => run_program hi b_program rx [hxd] [] (fn (rb, b_choice) =>
                   two_ways hi ra a_choice
                     (further hi rb b_choice (fn a_proof => (by r2 [] is_yes, by r3 [a_proof] is_no)),
                      by r1 [] is_yes) done)) end)))))))
      in for_settings [a, b] [ha, hb, a_, b_] th end
  end
end;
