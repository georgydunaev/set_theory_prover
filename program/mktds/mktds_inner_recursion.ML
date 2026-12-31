(* program/mktds/mktds_inner_recursion.ML: recursion along the numerals of Peano arithmetic, in a complete extension: from a program f and a tree s a
   program g with g(0) = s and g(S q) = f(q, g(q)) for all points q that are trees. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_programs.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_inner_runs.ML";
use "mktds/mktds_inner_programs.ML";
structure MKTDSInnerRecursion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSInnerRuns MKTDSInnerPrograms
    val (programs, trees) = (T.programs, M.trees)
    val pair_ = R.point_pair
    val [f, s, g, e, q, y', w'] = List.map V ["f", "s", "g", "e", "q", "y'", "w'"]
    val [vf, vs, vg, ve, vq, vy', vw'] = List.map Var [f, s, g, e, q, y', w']
    val [hf, hg, he] = List.map (fn v => assume (mem v programs)) [vf, vg, ve]
    val hs = assume (mem vs trees)
    val [hq, hy, hy', hw'] = List.map point_of [vq, vy, vy', vw']
    val hz = M.tree [] zero
    val zero_tree = (zero_point, true_tree [] [] zero_)
    fun seq h1 h2 = T.program 5 [h1, h2]                                     (* the first after the second *)
    fun two h1 h2 = T.program 4 [h1, h2]
    (* |- the input is a tree and |- the result is one, from |- p in programs and |- p gives y for x *)
    fun ends_are_trees hp th = case concl th of
        Node (_, _, [_, _, x, y]) => let val pt = point [hq, hy, hy', hw'] val [_, tx, ty] = parts 3 (impE (at_points run_trees [tree_point_in (program_tree hp), pt x, pt y]) th)
                                     in (tx, ty) end
      | _ => raise MKTDS "ends_are_trees"
  in
    (* ---- the programs ----
       [WHY] Recursion on trees looks at both parts of a pair. S(q) is ((0, 0), (sign S, q)), and the sign S and 0 are pairs (1, name). At an input
       ((0, (a, b)), (z, z')) with the results z and z' for a and b the step gives s, if a is 0 or 1 (the numeral 0); it gives z', if the right part of
       a is a pair (the inner pair of S(q)); else it gives f(q, z'), where q is the right part of b. Other inputs do not matter: each program has a
       result for each tree. *)
    val [id_, left_, right_] = [T.program 1 [], T.program 2 [], T.program 3 []]
    val pair_program = seq right_ left_                                      (* the parts of the input: (a, b), a, b, z', q, and the right part of a *)
    val (a_, b_, z_) = (seq left_ pair_program, seq right_ pair_program, seq right_ right_)
    val (q_, flag_) = (seq right_ b_, seq right_ a_)
    val new_value = seq hf (two q_ z_)
    val inner_choice = seq (choice_program new_value z_) (two id_ flag_)
    val start_ = T.program 0 [hs]
    val step_program = seq (choice_program start_ inner_choice) (two id_ a_)
    val on_pairs = T.program 6 [start_, step_program]                        (* for the input (0, q) *)
    val with_zero = two (T.program 0 [hz]) id_
    val () = define_term ("numeral_recursion", ["s", "f"], element (seq on_pairs with_zero))
    fun numeral_recursion s f = sy "numeral_recursion" [s, f]
    val () = constructors := !constructors @ ["numeral_recursion"]
    val G = numeral_recursion vs vf
    val opened_G = unfold [] G
    val numeral_recursion_is_program = allInI s trees (allInI f programs (move (fn w => mem w programs) (sym opened_G) (seq on_pairs with_zero)))

    (* ---- its runs ---- *)
    val (r_, p_) = (element on_pairs, element step_program)
    fun outside th = case concl th of Node (n, _, [h, _, x, y]) => move (fn w => Node (n, [], [h, tree_point w, x, y])) (sym opened_G) th | _ => raise MKTDS "outside"
    (* G gives y for q, from |- the recursion gives y for (0, q) *)
    fun from_pairs (hq, tq) (hy, ty, th) =
      let val hi = (hq, tq)
          val zero_run = renamed_result (point_of_tree_term [] zero) (constant hi hz)
      in outside (#gives (after hi (both hi zero_run (input hi)) (on_pairs, hy, ty, th))) end
    (* the step at ((0, (a, b)), (z, z')): |- the recursion gives a result for (0, (a, b)). value gives the run of the step, from the runs for the input
       and the parts a, b, z' *)
    fun on_pair (a as (ha, ta)) (b as (hb, tb)) (r1 : run) (r2 : run) value =
      let
        val points_ = [zero_point, ha, hb, #result r1, #result r2]
        val trees_ = [#2 zero_tree, ta, tb, #is_tree r1, #is_tree r2]
        fun it u = (point points_ u, true_tree points_ trees_ u)
        val ab = pair_ (element ha) (element hb) val x = pair_ zero_ ab val zz = pair_ (result_of r1) (result_of r2)
        val hi = it (pair_ x zz)
        val i = input hi
        val l = left hi i (it x, it zz)
        val m = right hi l (zero_tree, it ab)
        val (ra, rb) = (left hi m (a, b), right hi m (a, b))
        val rz = right hi (right hi i (it x, it zz)) (it (result_of r1), it (result_of r2))
        val r : run = value hi (ra, rb, rz)
        val th = impEs (at_points (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed recursion_at_pair) [start_, step_program])
                   [zero_point, ha, hb, #result r1, #result r2, #result r]) [#gives r1, #gives r2, #gives r]
      in {program = on_pairs, result = #result r, is_tree = #is_tree r, gives = th} : run end
    fun at_zero_and hx use = with_total on_pairs (let val u = pair_ zero_ (element (#1 hx)) in (point [#1 hx] u, true_tree [#1 hx] [#2 zero_tree, #2 hx] u) end) use
    fun moved_input e (r : run) = case concl (#gives r) of
        Node (n, _, [h, p, x, y]) => move (fn w => Node (n, [], [h, p, pair_ zero_ w, y])) e (#gives r) | _ => raise MKTDS "moved_input"
    (* |- u = (.., ..), with the parts opened too, as far as said *)
    fun opened_to_pair u = let val e = R.definition u in case definiens e of Node ("point_pair", _, _) => e | v => trans e (opened_to_pair v) end
    fun halves u = case u of Node ("point_pair", _, [_, a, b]) => (a, b) | _ => raise MKTDS "halves"
    fun closed_it u = (point [] u, true_tree [] [] u)

    val recursion_starts =         (* all s in trees, f in programs: G gives s for the numeral 0 *)
      let
        val e = opened_to_pair (symbol "pa_zero" [])
        val (a, b) = halves (definiens e)
        val th = at_zero_and (closed_it a) (fn r1 => at_zero_and (closed_it b) (fn r2 =>
          let val r = on_pair (closed_it a) (closed_it b) r1 r2 (fn hi => fn (ra, _, _) => choose hi ra (start_, inner_choice) (constant hi hs))
          in from_pairs (closed_it (symbol "pa_zero" [])) (#result r, #is_tree r, moved_input (sym e) r) end))
      in allInI s trees (allInI f programs th) end
    val recursion_goes_on =        (* all points q, y, y': G gives y for q --> f gives y' for (q, y) --> G gives y' for S(q) *)
      let
        val (h1, h2) = (assume (gives G vq vy), assume (gives vf (pair_ vq vy) vy'))
        val hG = allInE (allInE numeral_recursion_is_program hs) hf
        val ((tq, _), (_, ty')) = (ends_are_trees hG h1, ends_are_trees hf h2)
        val (q0, q) = (q, (hq, tq))
        val succ_ = symbol "pa_succ" [vq]
        val sign = symbol "succ_sign" []
        val e_sign = opened_to_pair sign
        val (one, name) = halves (definiens e_sign)
        val e_name = opened_to_pair name
        val sign' = pair_ one (definiens e_name)
        val e_sign = trans e_sign (cong (pair_ one) e_name)                                 (* the sign = (1, (u, v)) *)
        val (u, v) = halves (definiens e_name)
        val e = opened_to_pair succ_
        val (tag, inner) = halves (definiens e)
        val e = trans e (cong (fn w => pair_ tag (pair_ w vq)) e_sign)
        val two_zeros = pair_ zero_ zero_
        val inner = pair_ sign' vq
        fun it u = (point [hq] u, true_tree [hq] [tq] u)
        val r0 = fn use => at_zero_and q (fn r =>                    (* the recursion gives y for (0, q) *)
              let val th = from_pairs q (#result r, #is_tree r, #gives r)
                  val same = impEs (at_points runs_have_one_result [tree_point_in (program_tree hG), hq, hy, #result r]) [h1, th]
              in use (renamed_result same r) end)
        val th = r0 (fn r =>
          at_zero_and (closed_it sign') (fn r1 =>
            let
              (* the inner pair (sign, q) gives the same as q *)
              val r2 = on_pair (closed_it sign') q r1 r (fn hi => fn (ra, _, rz) =>
                let val flag = right hi ra (closed_it one, closed_it (pair_ u v))
                    val inner_run = choose_at_pair hi flag (new_value, z_) (closed_it u, closed_it v) rz
                in choose_at_pair hi ra (start_, inner_choice) (closed_it one, closed_it (pair_ u v)) inner_run end)
            in at_zero_and (closed_it two_zeros) (fn r3 =>
              let
                val r4 = on_pair (closed_it two_zeros) (it inner) r3 r2 (fn hi => fn (ra, rb, rz) =>
                  let val flag = right hi ra (zero_tree, zero_tree)
                      val rq = right hi rb (closed_it sign', q)
                      val new = after hi (both hi rq rz) (hf, hy', ty', h2)
                      val inner_run = choose hi flag (new_value, z_) new
                  in choose_at_pair hi ra (start_, inner_choice) (zero_tree, zero_tree) inner_run end)
              in from_pairs (it succ_) (hy', ty', moved_input (sym e) r4) end) end))
      in allInI s trees (allInI f programs (all_points [q0, y, y'] (impIs [concl h1, concl h2] th))) end

    (* ---- a program that also gets its input ---- all g, e in programs: g gives y for q --> e gives w for (q, y) --> with_input(e, g) gives w for q *)
    val () = define_term ("program_with_input", ["e", "g"], T.form 5 [ve, T.form 4 [T.form 1 [], vg]])
    val () = constructors := !constructors @ ["program_with_input"]
    fun with_input e g = sy "program_with_input" [e, g]
    val with_input_is_program = allInI e programs (allInI g programs (move (fn w => mem w programs) (sym (unfold [] (with_input ve vg))) (seq he (two id_ hg))))
    val with_input_gives =
      let
        val (h1, h2) = (assume (gives vg vq vy), assume (gives ve (pair_ vq vy) vw'))
        val (tq, ty) = ends_are_trees hg h1
        val hi = (hq, tq)
        val r = both hi (input hi) {program = hg, result = hy, is_tree = ty, gives = h1}
        val th = #gives (after hi r (he, hw', #2 (ends_are_trees he h2), h2))
        val th = move (fn w => gives w vq vw') (sym (unfold [] (with_input ve vg))) th
      in allInI e programs (allInI g programs (all_points [q, y, w'] (impIs [concl h1, concl h2] th))) end
  end
end;
