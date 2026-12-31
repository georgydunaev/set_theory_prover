(* program/mktds/mktds_operator_with_axiom.ML: a provability operator b of a theory d gives one of d with one more axiom a: "c is provable from a" says
   that a --> c is provable. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_added_axiom.ML";
structure MKTDSOperatorWithAxiom =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSSelectorProofs MKTDSAddedAxiom
    val renamed = MKTDSArithmeticLaws.renamed
    fun operator b d = sy "isProvabilityOperator" [b, d]
    val e = V "e"
  in
    val (h_theory, h_operator, sa) = (assume (theory vd), assume (operator vb vd), assume (set va))
    val () =
      let val (x', y') = (V "@x", V "@y")
      in define_term ("provability_with_axiom", ["b", "a"], pairs_with x' y' (eq (Var y') (box vb (oimp va (Var x'))))) end
    val operator' = sy "provability_with_axiom" [vb, va]
    val whole = with_axiom vd va
    fun box' c = box operator' c
    fun long c = box vb (oimp va c)
    fun all_of th = impE (iffE2 (at_with [sa, assume (set vc)] [va, vc] (impE (allE vd deduction_theorem) h_theory)))
    (* set c |- b'(c) = b(a --> c) *)
    val sc = assume (set vc)
    val value_is =
      let val (x', y') = (V "@x", V "@y")
          val s_value = formula_set [sa, sc] (long vc)
          val th = value_of_pairs [sa, sc, s_value] (x', y', eq (Var y') (box vb (oimp va (Var x')))) (vc, long vc) (refl (long vc)) (fn _ => fn h => h)
      in allSetI c (move (fn w => eq (box w vc) (long vc)) (sym (unfold [V "@pair", x', y'] operator')) th) end
    fun value_at sc' = allSetE value_is sc'                       (* |- b'(c) = b(a --> c) *)
    fun as_box sc' p th = move p (sym (value_at sc')) th
    (* T proves p, from "d proves a --> p" *)
    val law = impE (allE vd deduction_theorem) h_theory
    fun in_whole sp th = case concl sp of Node (_, _, [p]) => impE (iffE2 (at_with [sa, sp] [va, p] law)) th | _ => raise MKTDS "in_whole"
    fun out_whole sp th = case concl sp of Node (_, _, [p]) => impE (iffE1 (at_with [sa, sp] [va, p] law)) th | _ => raise MKTDS "out_whole"
    fun weaker sets p th = prove_in sets [p] (oimp va p) (Lam (va, Known th))                     (* d proves a --> p, from "d proves p" *)
    val (ve_, se) = (Var e, assume (set (Var e)))

    val operator_with_axiom =       (* a theory d, a provability operator b of d, a set a: b' is one of d with a *)
      let
        val sets = [sa, sc, se]
        fun st t = formula_set sets t
        val one = allSetI c (as_box sc set (st (long vc)))
        val two =
          let val h = assume (proves whole vc)
              val th = nec sets (out_whole sc h)
          in allSetI c (impI (concl h) (as_box sc (proves whole) (in_whole (st (long vc)) (weaker sets (long vc) th)))) end
        val three =
          let
            val (p1, p2, p3) = (long (oimp vc ve_), long vc, long ve_)
            val s_axiom = nec sets (derive sets vd (oimp (oimp va (oimp vc ve_)) (oimp (oimp va vc) (oimp va ve_)))
                  (Lam (oimp va (oimp vc ve_), Lam (oimp va vc, Lam (va, App (App (Hyp (oimp va (oimp vc ve_)), Hyp va), App (Hyp (oimp va vc), Hyp va)))))))
            val th = prove_in sets [p1, p2, p3, box vb (oimp (oimp va vc) (oimp va ve_)), box vb (oimp (oimp va (oimp vc ve_)) (oimp (oimp va vc) (oimp va ve_)))] (oimp va (oimp p1 (oimp p2 p3)))
                  (Lam (va, Lam (p1, Lam (p2, App (App (Known (dist sets (oimp va vc) (oimp va ve_)),
                     App (App (Known (dist sets (oimp va (oimp vc ve_)) (oimp (oimp va vc) (oimp va ve_))), Known s_axiom), Hyp p1)), Hyp p2)))))
            val th = in_whole (st (oimp p1 (oimp p2 p3))) th
            val i = oimp vc ve_
            val th = as_box (is_set sets i) (fn w => proves whole (oimp w (oimp p2 p3))) th
            val th = as_box sc (fn w => proves whole (oimp (box' i) (oimp w p3))) th
          in allSetIs [c, e] (as_box se (fn w => proves whole (oimp (box' i) (oimp (box' vc) w))) th) end
        val four =
          let
            val p = long vc
            val k_axiom = nec sets (derive (st p :: sets) vd (oimp p (oimp va p)) (Lam (p, Lam (va, Hyp p))))
            val th = prove_in sets [box vb p, box vb (oimp va p), box vb (oimp p (oimp va p))] (oimp va (oimp p (long p)))
                  (Lam (va, Lam (p, App (App (Known (dist sets p (oimp va p)), Known k_axiom), App (Known (again (oimp va vc, is_set sets (oimp va vc))), Hyp p)))))
            val th = in_whole (st (oimp p (long p))) th
            val th = as_box (st p) (fn w => proves whole (oimp p w)) th
          in allSetI c (as_box sc (fn w => proves whole (oimp w (box' w))) th) end
      in prove [b, d] [theory vd, operator vb vd] (allSetI a (close_def_with [c, e] (operator operator' whole) (andIs [one, two, three, four]))) end
    val fixed_points_with_axiom =   (* the same for fixed points: from g <-> (b(g) --> (a --> x)) comes b(g) --> x for x *)
      let
        val h_fixed = assume (sy "hasFixedPoints" [vb, vd])
        val sets = [sa, sc]
        fun result g = conjs [set (Var g), proves whole (oimp (Var g) (oimp (box' (Var g)) vc)), proves whole (oimp (oimp (box' (Var g)) vc) (Var g))]
        val g' = fresh ()
        val th = obtain (allSetE (open_def h_fixed) (is_set sets (oimp va vc))) (fn (g, hg) =>
          let
            val g = Var g
            val [sg, forth, back] = parts 3 hg
            val sets = sg :: sets
            val bg = box vb g
            val h = oimp bg vc
            val p = oimp va h
            val bp = box vb p
            val there = prove_in sets [p] (oimp g p) (Lam (g, Lam (va, Lam (bg, App (App (App (Known forth, Hyp g), Hyp bg), Hyp va)))))
            val here = prove_in sets [p] (oimp p g) (Lam (p, App (Known back, Lam (bg, Lam (va, App (App (Hyp p, Hyp va), Hyp bg))))))
            fun carry (q, q', th) = prove_in sets [box vb q, box vb q', box vb (oimp q q')] (oimp (box vb q) (box vb q')) (Lam (box vb q, App (App (Known (dist sets q q'), Known (nec sets th)), Hyp (box vb q))))
            val (up, down) = (carry (g, p, there), carry (p, g, here))
            val sh = formula_set sets h
            fun prove_ q t = in_whole (formula_set sets q) (prove_in sets [q] (oimp va q) (Lam (va, t)))
            val one = prove_ (oimp h (oimp bp vc)) (Lam (h, Lam (bp, App (Hyp h, App (Known down, Hyp bp)))))
            val two = prove_ (oimp (oimp bp vc) h) (Lam (oimp bp vc, Lam (bg, App (Hyp (oimp bp vc), App (Known up, Hyp bg)))))
            val one = as_box sh (fn w => proves whole (oimp h (oimp w vc))) one
            val two = as_box sh (fn w => proves whole (oimp (oimp w vc) h)) two
          in exI g' (result g') h (andIs [sh, one, two]) end)
      in prove [b, d] [theory vd, operator vb vd, concl h_fixed] (allSetI a (close_def_with [c, g'] (sy "hasFixedPoints" [operator', whole]) (allSetI c th))) end
    val provability_with_axiom_is_provability =       (* together: a notion of provability for d gives one for d with a *)
      let val h = assume (sy "isProvabilityNotion" [vb, vd])
          val [h1, h2, h3] = parts 3 (open_def h)
          val theory' = impE (at [vd, va] (renamed theory_with_axiom_is_theory)) h1
          val th = close_def_with [] (sy "isProvabilityNotion" [operator', whole])
                     (andIs [theory', allSetE (impEs (at [vb, vd] operator_with_axiom) [h1, h2]) sa, allSetE (impEs (at [vb, vd] fixed_points_with_axiom) [h1, h2, h3]) sa])
      in prove [b, d] [concl h] (allSetI a th) end
    (* e says that x is a proof of a --> falsity, x its free variable: such a proof is one of falsity from a. If d recognises these proofs and the other
       numbers, then d proves "it is provable from a that x is no such proof": the consistency scheme of d with a. [WHY] By cases: a number that is a
       proof makes "not a" provable, and then everything is provable from a. *)
    val own_consistency_scheme =
      let
        val ne = oneg ve_
        val absurd = oimp va code_bot
        val h_proof = assume (proves vd (oimp ve_ (box vb absurd)))
        val h_other = assume (proves vd (oimp ne (box vb ne)))
        val sets = [sa, se]
        val goal = box vb (oimp va ne)
        val all_ = derive sets vd (oimp absurd (oimp va ne)) (Lam (absurd, Lam (va, Lam (ve_, App (Hyp absurd, Hyp va)))))
        val keep = derive sets vd (oimp ne (oimp va ne)) (Lam (ne, Lam (va, Hyp ne)))
        val fs = [box vb absurd, box vb ne, goal, box vb (oimp absurd (oimp va ne)), box vb (oimp ne (oimp va ne))]
        fun step (q, th, t) = App (App (Known (dist sets q (oimp va ne)), Known (nec sets th)), t)
        val no = oneg goal
        val th = prove_in sets fs goal (App (Classical goal, Lam (no, App (Hyp no,
              step (ne, keep, App (Known h_other, Lam (ve_, App (Hyp no, step (absurd, all_, App (Known h_proof, Hyp ve_))))))))))
        val th = as_box (formula_set sets ne) (proves vd) th
      in prove [b, d] [theory vd, operator vb vd] (allSetIs [a, e] (impIs [concl h_proof, concl h_other] th)) end
  end
end;
