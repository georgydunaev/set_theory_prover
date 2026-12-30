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
       ("isDecider", ["m", "d", "a", "b", "k"], all_in x vd (gives_w vk vx (fn w => sy "isChoiceUnder" [vm, vx, va, vb, w]))),
       ("isDecidable", ["m", "d", "c"], ex_in k programs (sy "isDecider" [vm, vd, vc, oneg vc, vk]))]
    fun choice_under m x a b w = sy "isChoiceUnder" [m, x, a, b, w]
    fun decider m d a b k = sy "isDecider" [m, d, a, b, k]
    fun decidable m d c = sy "isDecidable" [m, d, c]

    (* ---- choices ----
       the run of the choice from the run of its proof: flag: |- the flag is a tree *)
    val (hyes, hno) = (M.tree [] yes, M.tree [] no)
    val zero_side = Leaf T.zero_leaf
    val no_side = Pair (hyes, hyes)
    fun choice_run hx flag (r : run) = both hx (constant hx flag) r
    fun first_of (m, x, a, b) (r : run, holds) =
      let val w = pair yes (result_of r)
          fun some a flag = chosen (m, x, a, w) flag
      in close_def_with [u] (choice_under m x a b w) (orI1 (some b no) (exInI u (conj (eq w (pair yes vu)) (under m x a vu)) (#result r) (andI2 (refl w) holds))) end
    fun second_of (m, x, a, b) (r : run, holds) =
      let val w = pair no (result_of r)
          fun some a flag = chosen (m, x, a, w) flag
      in close_def_with [u] (choice_under m x a b w) (orI2 (some a yes) (exInI u (conj (eq w (pair no vu)) (under m x b vu)) (#result r) (andI2 (refl w) holds))) end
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

    (* ---- the common start: |- isContext(m), |- d is a class of trees ---- *)
    val h_context = assume (context vm)
    val h_domain = assume (sub vd trees)
    val hxd = assume (mem vx vd)
    val tx = allInE (open_def h_domain) hxd
    fun domain_all xs th = List.foldr (fn (x, th) => allI x th) (impIs [concl h_context, concl h_domain] th) (m :: d :: xs)
    fun some_decider c body = close_def_with [k] (decidable vm vd c) (program_for_all (decider vm vd c (oneg c)) [x, w] [hxd] [] body)
    (* a place for the input x of the class d itself, and for the input (x, ...) of a rule *)
    fun place_of hi rx known constants opened : place = {hx = hi, x = rx, known = known, constants = constants, context = opened}
    (* a rule: |- some k in programs. for all x and proofs u1 ... un of the premises, k gives for (x, (u1, ...)) a proof of the conclusion. All formulas are
       constant, and s is a derivation from the judgements of the premises, with the provers of theorems of PA *)
    fun rule_text m ps q k =
      let val us = List.map (fn (i, _) => Var (V ("u" ^ Int.toString i))) (numbered ps)
      in (us, all_in x trees (List.foldr (fn (Var u, p) => all_in u trees p | (_, p) => p)
           (imps (ListPair.map (fn (u, p) => under m vx p u) (us, ps)) (gives_w k (tuple (vx :: us)) (under m vx q))) us)) end
    fun rule (opened : opened) constants ps q derivation =
      let
        val m = #m opened
        val (us, _) = rule_text m ps q vk
        val hus = List.map (assume o is_tree) us
        val premises = ListPair.map (fn (u, p) => assume (under m vx p u)) (us, ps)
        val run_ = ref NONE
        val th = with_input (hx :: hus) (fn (hi, rx :: rus) =>
            let val p = place_of hi rx rus constants opened
                val js = ListPair.map (fn (r, (c, h)) => J {tree = M.tree constants c, proof = r, holds = h}) (rus, ListPair.zip (ps, premises))
            in derive_in p (derivation js) (fn j => (run_ := SOME (#proof j); result_is hi (#proof j) (under m vx q) (#holds j))) end
          | _ => raise MKTDS "rule")
        val run = valOf (!run_)
      in exInI k (#2 (rule_text m ps q vk)) (#program run) (all_trees (hx :: hus) (impIs (List.map concl premises) th)) end
    (* its use: rx, rus: the runs of x and the proofs; hs: that they are proofs of the premises. The run of the proof, and that it is one *)
    fun rule_input hi (rx : run) rus = tuple_run hi (rx :: rus)
    fun use_rule hi (hk, law) rx (rus : run list) hs use =
      members (impEs (opened_all law (List.map #result (rx :: rus))) hs, fn (hw, h) => use (after hi (rule_input hi rx rus) (hk, hw, andE1 h), andE2 h))
    and opened_all law hs = List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed law) hs
    fun other_rule hi (hk, _) rx rus = guessed hi (rule_input hi rx rus) hk          (* the same program where the premises fail *)

    (* ---- implication ---- *)
    fun in_pa ts q t = A.in_pa (List.map member_set ts) q t
    fun theorem_of ts (q, t) = (M.tree ts q, in_pa ts q t)
    fun raa_proof q th = App (Classical q, Lam (oneg q, th))
    val implication_is_decidable =
      let
        val (a_, b_) = (assume (decidable vm vd va), assume (decidable vm vd vb))
        val q = oimp va vb
        val ts = [ha, hb]
        val th = open_context h_context (fn opened =>
          with_prover opened (theorem_of ts (oimp (oneg va) q, Lam (oneg va, Lam (va, raa_proof vb (App (Hyp (oneg va), Hyp va)))))) (fn t1 =>
          with_prover opened (theorem_of ts (oimp vb q, Lam (vb, Lam (va, Hyp vb)))) (fn t2 =>
          with_prover opened (theorem_of ts (oimp va (oimp (oneg vb) (oneg q)), Lam (va, Lam (oneg vb, Lam (q, App (Hyp (oneg vb), App (Hyp q, Hyp va))))))) (fn t3 =>
          members (rule opened ts [oneg va] q (fn js => Mp (Th t1, hd js)), fn r1 =>
          members (rule opened ts [vb] q (fn js => Mp (Th t2, hd js)), fn r2 =>
          members (rule opened ts [va, oneg vb] (oneg q) (fn js => Mp (Mp (Th t3, hd js), List.last js)), fn r3 =>
          members (open_def a_, fn (hj, j_law) => members (open_def b_, fn (hk, k_law) =>
          some_decider q (fn done =>
            let
              val rx = input tx
              fun law th = allInE (open_def_with [fresh (), fresh ()] th) hxd
            in members (law j_law, fn (hw1, h1) => members (law k_law, fn (hw2, h2) =>
              let
                val run1 = after tx rx (hj, hw1, andE1 h1) val run2 = after tx rx (hk, hw2, andE1 h2)
                fun finish (f1, s1) (f2, s2) (o1, o2, o3) holds =
                  let val r = choose tx f1 (choose tx f2 (o2, o3) s2, o1) s1
                  in done (r, result_is tx r (choice_under vm vx q (oneg q)) holds) end
                val at_ = (vm, vx, q, oneg q)
                fun outcomes (u1, u2) = (choice_run tx hyes (other_rule tx r1 rx [u1]), choice_run tx hyes (other_rule tx r2 rx [u2]), choice_run tx hno (other_rule tx r3 rx [u1, u2]))
              in by_choice tx run1 (andE2 h1)
                   (fn (f1, s1, u1, p1) => by_choice tx run2 (andE2 h2)
                      (fn (f2, s2, u2, p2) => use_rule tx r2 rx [u2] [p2] (fn (r, p) =>
                         let val (o1, _, o3) = outcomes (u1, u2) in finish (f1, s1) (f2, s2) (o1, choice_run tx hyes r, o3) (first_of at_ (r, p)) end))
                      (fn (f2, s2, u2, p2) => use_rule tx r3 rx [u1, u2] [p1, p2] (fn (r, p) =>
                         let val (o1, o2, _) = outcomes (u1, u2) in finish (f1, s1) (f2, s2) (o1, o2, choice_run tx hno r) (second_of at_ (r, p)) end)))
                   (fn (f1, s1, u1, p1) => by_choice tx run2 (andE2 h2)
                      (fn (f2, s2, u2, p2) => use_rule tx r1 rx [u1] [p1] (fn (r, p) =>
                         let val (_, o2, o3) = outcomes (u1, u2) in finish (f1, s1) (f2, s2) (choice_run tx hyes r, o2, o3) (first_of at_ (r, p)) end))
                      (fn (f2, s2, u2, p2) => use_rule tx r1 rx [u1] [p1] (fn (r, p) =>
                         let val (_, o2, o3) = outcomes (u1, u2) in finish (f1, s1) (f2, s2) (choice_run tx hyes r, o2, o3) (first_of at_ (r, p)) end)))
              end)) end))))))))))
      in domain_all [] (allInI a trees (allInI b trees (impIs [concl a_, concl b_] th))) end
  end
end;
