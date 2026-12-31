(* program/mktds/mktds_number_tree_programs.ML: each primitive recursive function of numbers is computed by a program on trees. Untrusted: every theorem is
   a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md. *)
use "mktds/mktds_number_programs.ML";
structure MKTDSNumberTreePrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSNumberPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSArithmeticLaws
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val [j, k, n, p] = List.map V ["j", "k", "n", "p"]
    val [vj, vk, vn, vp] = List.map Var [j, k, n, p]
    val (element, member_set, numerals, trees, programs) = (A.element, A.member_set, A.numerals, M.trees, T.programs)
    fun wrong _ = raise MKTDS "number_tree_programs"
    fun tree_of h = allInE T.numerals_are_trees h

  in
    val number_lists_are_trees = K.least_induction ("isNumberListClosed", number_lists) is_tree
      [fn _ => M.tree [] zero, fn [(hn, _), (hl, SOME tl)] => M.tree [tree_of hn, tl] (pair (element hn) (element hl)) | _ => wrong ()]
    val number_computations_are_trees =         (* the arguments and the value are trees *)
      let
        fun both v = all_sets [x0, w1] (imp (eq v (pair (Var x0) (Var w1))) (conj (is_tree (Var x0)) (is_tree (Var w1))))
        fun case_ i = fn (vs, sets, facts) =>
          let
            val (_, _, _, (j, x', y')) = List.nth (number_rules, i)
            val (x', y') = case at_vars i vs (pair j (pair x' y')) of Node (_, _, [_, Node (_, _, [x', y'])]) => (x', y') | _ => wrong ()
            fun known (h, NONE) = (case concl h of Node (_, _, [_, c]) => if c = numerals then [tree_of h] else [allInE number_lists_are_trees h] | _ =>
                wrong ())
              | known (h, SOME p) = (case concl h of Node (_, _, [Node (_, _, [_, Node (_, _, [x, y])]), _]) =>
                  let val th = impE (at_with [is_set sets x, is_set sets y] [x, y] p) (refl (pair x y)) in [andE1 th, andE2 th] end | _ => wrong ())
            val hs = List.concat (List.map known facts)
            val e = assume (eq (pair x' y') (pair (Var x0) (Var w1)))
            val (e1, e2) = pair_parts (List.map (assume o set o Var) [x0, w1] @ sets) e
          in allSetIs [x0, w1] (impI (concl e) (andI2 (move is_tree e1 (M.tree hs x')) (move is_tree e2 (M.tree hs y')))) end
        val h = assume (ncomputes vj vx vy)
        val th = number_computation_induction (u', v', both (Var v')) (List.map case_ rule_numbers) h
        val sets = List.map (assume o set) [vx, vy]
      in allSetIs [j, x, y] (impI (concl h) (impE (at_with sets [vx, vy] th) (refl (pair vx vy)))) end
    fun ends_are_trees sets h = case concl h of
        Node (_, _, [Node (_, _, [j, Node (_, _, [x, y])]), _]) => let val th = impE (at_with (List.map (is_set sets) [j, x, y]) [j, x,
            y] number_computations_are_trees) h
          in (andE1 th, andE2 th) end
      | _ => wrong ()

    (* ---- the program on trees ---- *)
    fun simulates j p = all_sets [x0, w1] (imp (ncomputes j (Var x0) (Var w1)) (computes p (Var x0) (Var w1)))
    fun simulated sets law h = case concl h of
        Node (_, _, [Node (_, _, [_, Node (_, _, [x, y])]), _]) => impE (at_with (List.map (is_set sets) [x, y]) [x, y] law) h | _ => wrong ()
    (* a rule of the form j: body gets |- the arguments are a tree and |- the value is one, and gives |- the program computes it *)
    fun simulation sj j hp body =
      let val h = assume (ncomputes j (Var x0) (Var w1))
          val sets = List.map (assume o set o Var) [x0, w1] @ sj
          val (tx, ty) = ends_are_trees sets h
      in exInI p (simulates j vp) hp (allSetIs [x0, w1] (impI (concl h) (by_rule sets (computes (element hp) (Var x0) (Var w1)) h (body sets (tx, ty))))) end

    (* |- computes p x0 w1, from the same for the arguments and the value of the rule *)
    fun back p (e_x, e_y) c = move (fn w => computes p w (Var w1)) (sym e_x) (move (computes p (right_side e_x)) (sym e_y) c)

    val right_ = T.program 3 []

    (* what the program that the rule uses for the part number i of j does, from |- j = the part of the rule *)
    fun use_part sets law e h = case concl h of
        Node (_, _, [Node (_, _, [_, Node (_, _, [x, y])]), _]) => simulated sets law (move (fn w => ncomputes w x y) (sym e) h) | _ => wrong ()

    val at_zero = simulation [] (nform 0 []) (#program (constant (M.tree [] zero) (M.tree [] A.pa_zero))) (fn _ => fn (tx, _) => fn _ => fn _ => fn _ =>
        fn (_, (_, e_y), _) =>
          move (fn w => computes (T.form 0 [A.pa_zero]) (Var x0) w) (sym e_y) (#computes (constant tx (M.tree [] A.pa_zero))))
    val at_none = simulation [] (nform 5 []) (#program (constant (M.tree [] zero) (M.tree [] zero))) (fn _ => fn (tx, _) => fn _ => fn _ => fn _ => fn (_,
        (_, e_y), _) =>
          move (fn w => computes (T.form 0 [zero]) (Var x0) w) (sym e_y) (#computes (constant tx (M.tree [] zero))))
    (* the run at the arguments (n, l), for |- n in numerals and |- l is a tree *)
    fun split_run (tn, tl) = let val hx = M.tree [tn, tl] (pair (element tn) (element tl)) val r = input hx in (hx, left hx r (tn, tl), right hx r (tn, tl)) end
    val successor_program = let val th = assume (is_tree vx) val (hx, r, _) = split_run (th, M.tree [] zero) in #program (run_for hx [r] [] (A.succ vx)) end
    val at_successor = simulation [] (nform 1 []) successor_program (fn _ => fn _ => fn _ => fn _ => fn _ => fn (_, es, hs) =>
          let val (hx, r, _) = split_run (tree_of (hd hs), M.tree [] zero)
          in back (element successor_program) es (#computes (run_for hx [r] [] (A.succ (element (hd hs))))) end)
    val at_first = simulation [] (nform 2 []) (T.program 2 []) (fn _ => fn _ => fn _ => fn _ => fn _ => fn (_, es, hs) =>
          let val (_, r, _) = split_run (tree_of (hd hs), allInE number_lists_are_trees (List.nth (hs, 1))) in back (T.form 2 []) es (#computes r) end)
    fun at_next (hj, ih) = members (ih, fn (hp, law) =>
      let val sj = member_set hj
      in simulation [sj] (nform 3 [element hj]) (T.program 5 [hp, right_]) (fn sets => fn _ => fn _ => fn _ => fn own => fn (es, e, hs) =>
           let val sets = own @ sets val h = List.nth (hs, 1)
               val (tl, ty) = ends_are_trees sets h
               val (hx, _, r) = split_run (tree_of (hd hs), tl)
           in back (T.form 5 [element hp, T.form 3 []]) e (#computes (after hx r (hp, ty, use_part sets law (hd es) h))) end) end)
    fun two_parts i program_ use ((hj, ih1), (hk, ih2)) = members (ih1, fn (hp1, law1) => members (ih2, fn (hp2, law2) =>
      let val sets_ = [member_set hj, member_set hk] val hp = program_ (hp1, hp2)
      in simulation sets_ (nform i [element hj, element hk]) hp (fn sets => fn _ => fn _ => fn _ => fn own => fn (es, e, hs) =>
           let val sets = own @ sets
           in back (element hp) e (use sets (hp1, hp2) (fn h => use_part sets law1 (hd es) h, fn h => use_part sets law2 (List.nth (es, 1)) h) hs) end) end))
    val at_composition = two_parts 4 (fn (hp1, hp2) => T.program 5 [hp1, hp2]) (fn sets => fn (hp1, hp2) => fn (use1, use2) => fn hs =>
          let val (h1, h2) = (hd hs, List.nth (hs, 1))
              val (tx, tz) = ends_are_trees sets h1 val (_, ty) = ends_are_trees sets h2
              val r = {program = hp2, result = tz, computes = use2 h1}
          in T.compute 7 (T.form 5 [element hp1, element hp2], element tx, element ty) (List.map member_set [hp1, hp2, tx, tz, ty])
               [element hp1, element hp2, element tx, element tz, element ty] [#computes r, use1 h2] end)
    val at_and = two_parts 6 (fn (hp1, hp2) => T.program 4 [hp1, hp2]) (fn sets => fn (hp1, hp2) => fn (use1, use2) => fn hs =>
          let val (h1, h2) = (List.nth (hs, 1), List.nth (hs, 2))
              val (tx, ty) = ends_are_trees sets h1 val (_, tz) = ends_are_trees sets h2
          in #computes (both tx {program = hp1, result = ty, computes = use1 h1} {program = hp2, result = tz, computes = use2 h2}) end)
    (* recursion on trees has the number as the second part of the input: (l, n) for (n, l), and ((l, n), z) for (n, (z, l)) *)
    fun swapped (hs, ht) = let val hx = M.tree [hs, ht] (pair (element hs) (element ht)) val r = input hx in (hx, both hx (right hx r (hs,
        ht)) (left hx r (hs, ht))) end
    fun step_input (hl, hn, hz) =
      let val hln = M.tree [hl, hn] (pair (element hl) (element hn))
          val hx = M.tree [hln, hz] (pair (element hln) (element hz))
          val r = input hx val (r1, rz) = (left hx r (hln, hz), right hx r (hln, hz))
      in (hx, both hx (right hx r1 (hl, hn)) (both hx rz (left hx r1 (hl, hn)))) end
    val [ha, hb, hc] = List.map (assume o is_tree) [va, vb, vc]
    val at_recursion = fn ((hj, ih1), (hk, ih2)) => members (ih1, fn (hp1, law1) => members (ih2, fn (hp2, law2) =>
      let
        val step_program = T.program 5 [hp2, #program (#2 (step_input (ha, hb, hc)))]
        val swap = #program (#2 (swapped (ha, hb)))
      in members (allInE (allInE (L.renamed numeral_recursion) hp1) step_program, fn (hr, law) =>
        let
          val (j0, k0) = (element hj, element hk)
          val rec_ = nform 7 [j0, k0]
          val r0 = element hr
          val l = V "l0" val vl = Var l         (* [WHY] not l', which is bound in the rules *)
          fun claim n = all_sets [l, w1] (imp (ncomputes rec_ (pair n vl) (Var w1)) (computes r0 (pair vl n) (Var w1)))
          val sets_ = List.map (assume o set) [vl, Var w1] @ [member_set hj, member_set hk]
          fun law_at_list tl = L.renamed (allInE (open_def law) tl)
          fun prove tn body =
            let val n = element tn val h = assume (ncomputes rec_ (pair n vl) (Var w1))
                val sets = member_set tn :: sets_
            in allSetIs [l, w1] (impI (concl h) (by_rule sets (computes r0 (pair vl n) (Var w1)) h (body sets))) end
          fun raa_zero sets e = raa (computes r0 (pair vl (left_side e)) (Var w1)) (zero_is_no_next sets e)
          val base = prove (tree_of E.zero_numeral) (fn sets => fn i => fn _ => fn own => fn (es, (e_x, e_y), hs) =>
                let val sets = own @ sets val (e_n, e_l) = pair_parts sets e_x
                in if i = 8 then raa_zero sets e_n
                   else let val h = hd hs val (tl, ty) = ends_are_trees sets h
                            val c = impE (allInE (andE1 (law_at_list tl)) ty) (use_part sets law1 (hd es) h)
                        in move (fn w => computes r0 (pair w A.pa_zero) (Var w1)) (sym e_l) (move (computes r0 (right_side (cong (fn w =>
                            pair w A.pa_zero) e_l))) (sym e_y) c) end end)
          fun next (hn, ih) = prove (tree_of (E.succ_numeral hn)) (fn sets => fn i => fn _ => fn own => fn (es, (e_x, e_y), hs) =>
                let val sets = member_set hn :: own @ sets val (e_n, e_l) = pair_parts sets e_x
                    val sn = A.succ (element hn)
                in if i = 7 then raa (computes r0 (pair vl sn) (Var w1)) (zero_is_no_next sets (sym e_n))
                   else
                     let
                       val e_n = next_parts sets e_n
                       val [hm, h1, h2, hl] = hs
                       val tn = tree_of hn
                       val tl = allInE number_lists_are_trees hl
                       val e_j = trans (cong (fn w => nform 7 [w, k0]) (hd es)) (cong (fn w => nform 7 [right_side (hd es), w]) (List.nth (es, 1)))
                       val (args, z) = case concl h1 of Node (_, _, [Node (_, _, [_, Node (_, _, [a, z])]), _]) => (a, z) | _ => wrong ()
                       val h1 = move (fn w => ncomputes w args z) (sym e_j) h1
                       val h1 = move (fn w => ncomputes rec_ (pair w (element tl)) z) (sym e_n) h1
                       val (_, tz) = ends_are_trees sets h1
                       val y0 = right_side e_y
                       val h2 = move (fn w => ncomputes (right_side (List.nth (es, 1))) (pair w (pair z (element tl))) y0) (sym e_n) h2
                       val (_, ty) = ends_are_trees sets h2
                       val c1 = impE (at_with (List.map (is_set sets) [element tl, z]) [element tl, z] ih) h1
                       val (hx, r) = step_input (tl, tn, tz)
                       val c2 = #computes (after hx r (hp2, ty, use_part sets law2 (List.nth (es, 1)) h2))
                       val c = impEs (List.foldl (fn (h, th) => allInE th h) (andE2 (law_at_list tl)) [tn, tz, ty]) [c1, c2]
                     in move (fn w => computes r0 (pair w sn) (Var w1)) (sym e_l) (move (computes r0 (pair (right_side e_l) sn)) (sym e_y) c) end end)
          val all_n = E.numeral_induction (n, claim) base next
          val hp = T.program 5 [hr, swap]
          val sets = List.map (assume o set o Var) [x0, w1] @ [member_set hj, member_set hk]
          val h = assume (ncomputes rec_ (Var x0) (Var w1))
          val (tx, ty) = ends_are_trees sets h
          (* the arguments begin with a number, by the two rules *)
          fun finish own (hn, tl) e_x =
            let val n = element hn val sets = own @ sets
                val h' = move (fn w => ncomputes rec_ w (Var w1)) e_x h
                val c = impE (at_with [member_set tl, List.nth (sets, length own + 1)] [element tl, Var w1] (allInE all_n hn)) h'
                val (hx, r) = swapped (tree_of hn, tl)
            in move (fn w => computes (element hp) w (Var w1)) (sym e_x) (#computes (after hx r (hr, ty, c))) end
          val th = by_rule sets (computes (element hp) (Var x0) (Var w1)) h (fn i => fn _ => fn own => fn (_, (e_x, _), hs) =>
                if i = 7 then finish own (E.zero_numeral, #1 (ends_are_trees (own @ sets) (hd hs))) e_x
                else finish own (E.succ_numeral (hd hs), allInE number_lists_are_trees (List.nth (hs, 3))) e_x)
        in exInI p (simulates rec_ vp) hp (allSetIs [x0, w1] (impI (concl h) th)) end) end))

    val number_programs_are_tree_programs =
      let fun one f [h] = f (fact h) | one _ _ = wrong ()
          and two f [h1, h2] = f (fact h1, fact h2) | two _ _ = wrong ()
          and fact (h, SOME p) = (h, p) | fact _ = wrong ()
      in K.least_induction ("isNumberProgramClosed", number_programs) (fn j => ex_in p programs (simulates j vp))
           [fn _ => at_zero, fn _ => at_successor, fn _ => at_first, one at_next, two at_composition, fn _ => at_none, two at_and, two at_recursion] end
  end
end;
