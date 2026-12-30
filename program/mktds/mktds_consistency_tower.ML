(* program/mktds/mktds_consistency_tower.ML: PA, PA + Con(PA), ...: each theory proves the consistency of the one before, none proves its own, and their
   union is consistent. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_iterated_consistency.ML";
structure MKTDSConsistencyTower =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSAddedAxiom MKTDSIteratedConsistency
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticModel
    structure SP = MKTDSSelectorProofs
    structure X = MKTDSArithmeticExtensions
    structure W = MKTDSTheoryTowers
    val renamed = MKTDSArithmeticLaws.renamed
    val (element, set_of, omega, pa) = (A.element, A.member_set, W.omega, A.pa)
    val n = V "n" val vn = Var n
    val hn = assume (mem vn omega)
    val sn = set_of hn
    val sc = assume (set vc)
    val next = N.next
    fun shows p = proves pa p
    fun consistent_ d = sy "isConsistent" [d]
    fun set_name_ h = case concl h of Node (_, _, [t]) => t | _ => raise MKTDS "set_name_"
  in
    (* the axiom that the theory n + 1 adds: PA with the axiom A(n) is consistent *)
    val rule_ = (V "@x", V "@y", eq (Var (V "@y")) (consistency_with (iterated (Var (V "@x")))))
    val () = define_term ("consistency_axioms", [], let val (x, y, p) = rule_ in pairs_with x y p end)
    val axioms = sy "consistency_axioms" []
    val () = define_term ("consistency_tower", [], sy "extension_tower" [pa, axioms])
    val tower = sy "consistency_tower" []
    fun stage n = sy "theory_at" [tower, n]
    val tower_def = unfold [] tower
    fun in_tower p th = move p (sym tower_def) th
    val a_tree = andE1 (allInE iteration_is_true hn)
    val con_n = consistency_with (iterated vn)
    val con_tree = allInE (allInI a M.trees consistency_tree) a_tree
    val axiom_value =
      let val sets = [sn, set_of con_tree]
          val e = SP.value_of_pairs sets rule_ (vn, con_n) (refl con_n) (fn _ => fn h => h)
      in move (fn w => eq (sy "value" [w, vn]) con_n) (sym (unfold (N.own_names axioms) axioms)) e end
    val stages_begin =              (* the first theory is PA *)
      in_tower (fn t => all_set a (iff (mem va (sy "theory_at" [t, zero])) (mem va pa))) (at_with [] [pa, axioms] W.tower_begins)
    val stages_go_on =              (* n in omega: the theory n + 1 has one more axiom, that PA with A(n) is consistent *)
      let val sa = assume (set va)
          val th = at_with [sa] [va] (allInE (at_with [] [pa, axioms] W.tower_goes_on) hn)
          val th = move (fn w => iff (mem va (sy "theory_at" [sy "extension_tower" [pa, axioms], next vn])) (disj (mem va (sy "theory_at" [sy "extension_tower" [pa, axioms], vn])) (eq va w))) axiom_value th
      in in_tower (fn t => all_in n omega (all_set a (iff (mem va (sy "theory_at" [t, next vn])) (disj (mem va (sy "theory_at" [t, vn])) (eq va con_n)))))
           (allInI n omega (allSetI a th)) end

    (* ---- the same members, the same theorems ---- *)
    val same_theorems =             (* all classes d e. if d is included in e, e proves what d proves *)
      let val (d, e) = (V "d", V "e'") val (vd, ve) = (Var d, Var e)
          val (h, s) = (assume (proves vd vc), assume (sub vd ve))
      in allIs [d, e, c] (impIs [concl s, concl h] (with_proof h (fn (w, p) => proves_intro (impEs (at_with [] [Var w, vc, vd, ve] (renamed SP.more_axioms)) [s, p])))) end
    fun carried s h = case (concl s, concl h) of
        (Node (_, _, [d, e]), Node (_, _, [_, c])) => impEs (at_with [] [d, e, c] same_theorems) [s, h] | _ => raise MKTDS "carried"
    fun included t u f = let val z = fresh () in close_def_with [z] (sub t u) (allInI z t (f (assume (mem (Var z) t)))) end
    fun out_member h = A.out_of h
    (* a in trees, c a set: to prove c from "a, and PA with a is consistent" is to prove it from the two *)
    val two_axioms =
      let
        val (ha, con, new) = (assume (mem va M.trees), consistency_with va, and_its_consistency va)
        val sets = [set_of ha, set_of consistency_tree, sc]
        val opened_ = oimp (oimp va (oimp con code_bot)) code_bot
        val (h1, h2) = (assume (shows (oimp va (oimp con vc))), assume (shows (oimp new vc)))
        val nc = oneg vc
        val th1 = A.in_pa sets (oimp opened_ vc) (Lam (opened_, App (Classical vc, Lam (nc, App (Hyp opened_,
              Lam (va, Lam (con, App (Hyp nc, App (App (Known h1, Hyp va), Hyp con)))))))))
        val th1 = as_new (fn w => shows (oimp w vc)) th1
        val inside = oimp va (oimp con code_bot)
        val h2' = move (fn w => shows (oimp w vc)) (up_to ["code_and", "code_neg"] (eq new opened_) (unfold [] new)) h2
        val th2 = A.in_pa sets (oimp va (oimp con vc)) (Lam (va, Lam (con, App (Known h2', Lam (inside, App (App (Hyp inside, Hyp va), Hyp con))))))
      in allInI a M.trees (allSetI c (iffI (impI (concl h1) th1) (impI (concl h2) th2))) end
    (* all n in omega. the theory n contains propositional logic, and for all sets c it proves c exactly if PA proves A(n) --> c *)
    val stage_is_extension =
      let
        fun p n = conj (sy "isTheory" [stage n]) (all_set c (iff (proves (stage n) vc) (shows (oimp (iterated n) vc))))
        fun theory_of (hs, s) = case (concl hs, concl s) of            (* a class that includes a theory is a theory *)
            (Node (_, _, [t]), Node (_, _, [_, u])) => close_def_with [] (sy "isTheory" [u]) (included propositional u (fn h => allInE (open_def s) (allInE (open_def (open_def hs)) h)))
          | _ => raise MKTDS "theory_of"
        val always = oimp code_bot code_bot
        val base =
          let
            fun way f (t, u) = included t u (fn h => impE (f (allSetE stages_begin (set_of h))) h)
            val (down, up) = (way iffE1 (stage zero, pa), way iffE2 (pa, stage zero))
            val h1 = assume (proves (stage zero) vc)
            val h2 = assume (shows (oimp (iterated zero) vc))
            val th1 = A.in_pa [sc] (oimp always vc) (Lam (always, Known (carried down h1)))
            val th1 = move (fn w => shows (oimp w vc)) (sym iteration_begins) th1
            val h2' = move (fn w => shows (oimp w vc)) iteration_begins h2
            val th2 = carried up (A.in_pa [sc] vc (App (Known h2', Lam (code_bot, Hyp code_bot))))
          in andI2 (theory_of (A.arithmetic_is_theory, up)) (allSetI c (iffI (impI (concl h1) th1) (impI (concl h2) th2))) end
        fun step hn' hp =
          let
            val n = element hn'
            val (t, t', con, a) = (stage n, stage (next n), consistency_with (iterated n), iterated n)
            val members_ = allInE stages_go_on hn'
            val a_tree = andE1 (allInE iteration_is_true hn')
            val con_tree = allInE (allInI (V "a") M.trees consistency_tree) a_tree
            val (s_con, s_a) = (set_of con_tree, set_of a_tree)
            val whole = with_axiom t con
            val down = included t' whole (fn h => A.into_class (element h, whole) (set_of h) (by [impE (iffE1 (allSetE members_ (set_of h))) h]))
            val up = included whole t' (fn h => impE (iffE2 (allSetE members_ (set_of h))) (out_member h))
            val (t_theory, so_far) = (andE1 hp, andE2 hp)
            val theory_ = theory_of (impE (at_with [] [t, con] theory_with_axiom_is_theory) t_theory, up)
            val from_axiom = at_with [s_con, sc] [con, vc] (impE (at_with [] [t] deduction_theorem) t_theory)
            val from_a = allSetE so_far (is_set [s_con, sc] (oimp con vc))
            val both = allSetE (allInE (renamed two_axioms) a_tree) sc
            val new = move (fn w => iff (shows (oimp a (oimp con vc))) (shows (oimp w vc))) (sym (allInE iteration_goes_on hn')) both
            fun same (u, v, s1, s2) = [impI (proves u vc) (carried s1 (assume (proves u vc))), impI (proves v vc) (carried s2 (assume (proves v vc)))]
          in andI2 theory_ (allSetI c (by (from_axiom :: from_a :: new :: same (t', whole, down, up)) (iff (proves t' vc) (shows (oimp (iterated (next n)) vc))))) end
      in allInI n omega (W.natural_induction (n, p vn) base step hn) end
    fun at_stage hn' sc' = allSetE (andE2 (allInE stage_is_extension hn')) sc'

    (* ---- the results ---- *)
    val at_n = at_stage hn
    val new_stage = at_stage (W.next_natural hn)
    val (s_a, s_con) = (set_of a_tree, set_of con_tree)
    val stage_is_consistent =       (* n in omega: the theory n is consistent, since A(n) is true in the standard model *)
      let
        val h = assume (proves (stage vn) code_bot)
        val refuted = impE (iffE1 (at_n (is_set [] code_bot))) h
        val false_ = impE (allE zero (impE (allE (oimp (iterated vn) code_bot) N.arithmetic_is_sound) refuted)) N.empty_assignment
        val sets = [is_set [] zero, s_a]
      in allInI n omega (close_def_with [] (consistent_ (stage vn)) (notI (concl h) (by (andE2 (allInE iteration_is_true hn) :: false_ :: N.truth_facts sets zero (oimp (iterated vn) code_bot)) (bot ())))) end
    val con_is_formula = unfold [] con_n                       (* the axiom is the consistency formula of PA with A(n) *)
    val stage_proves_consistency_before =     (* n in omega: the theory n + 1 proves that PA with A(n) is consistent, and the theory n does not *)
      let
        val m = impE (iffE2 (allSetE (allInE stages_go_on hn) s_con)) (by [refl con_n] (disj (mem con_n (stage vn)) (eq con_n con_n)))
        val yes = impE (at_with [s_con] [stage (next vn), con_n] (renamed proves_axiom)) m
        (* PA with A(n) is consistent, for it proves what the theory n proves *)
        val with_a = with_axiom pa (iterated vn)
        fun same sc' = by [at_n sc', at_with [s_a, sc'] [iterated vn, set_name_ sc'] (impE (at_with [] [pa] deduction_theorem) A.arithmetic_is_theory)]
                          (iff (proves with_a (set_name_ sc')) (proves (stage vn) (set_name_ sc')))
        val h = assume (proves with_a code_bot)
        val sane = close_def_with [] (consistent_ with_a) (notI (concl h) (notE (open_def (allInE stage_is_consistent hn)) (impE (iffE1 (same (is_set [] code_bot))) h)))
        val silent = impE (allSetE X.extension_does_not_prove_consistency s_a) sane
        val silent = move (fn w => neg (proves with_a w)) (sym con_is_formula) silent
        val k = assume (proves (stage vn) con_n)
        val no_ = notI (concl k) (notE silent (impE (iffE2 (same s_con)) k))
      in allInI n omega (andI2 yes no_) end
    val union_is_consistent =       (* the union of all these theories is consistent *)
      in_tower (fn t => consistent_ (image t omega)) (impE (at_with [] [pa, axioms] W.tower_is_consistent)
        (move (fn t => all_in n omega (consistent_ (sy "theory_at" [t, vn]))) tower_def stage_is_consistent))
    val proof_from_union =          (* a proof from the union is a proof from one of the theories *)
      let val u = V "u"
      in in_tower (fn t => all u (all (V "a") (imp (proof vu va (image t omega)) (ex_in (V "j") omega (proof vu va (sy "theory_at" [t, Var (V "j")]))))))
           (allIs [u, V "a"] (at_with [] [vu, va, pa, axioms] (renamed W.proof_in_tower))) end
  end
end;
