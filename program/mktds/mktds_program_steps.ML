(* program/mktds/mktds_program_steps.ML: primitive recursive programs on trees, put together from parts: pairs, parts of the input, a choice between two
   programs, and recursion on a numeral of PA. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_decision_programs.ML.dev.md.

   A run is what one program does with one input: |- the program is one, |- the result is a tree, |- the program has this result for the input. *)
use "mktds/mktds_tree_programs.ML";
use "mktds/mktds_tree_proofs.ML";
structure MKTDSProgramSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals, programs) = (A.element, A.member_set, M.trees, A.numerals, T.programs)
    val (V_p, V_q) = (V "p", V "q")
    val [f, h, j, k, n] = List.map V ["f", "h", "j", "k", "n"]
    val [vf, vh, vj, vk, vn] = List.map Var [f, h, j, k, n]
  in
    type run = {program : thm, result : thm, computes : thm}
    fun is_tree u = mem u trees
    (* |- p(t1, ..., tn), from |- for all x1 in A1, ..., xn in An: p(x1, ..., xn) and hs: |- ti in Ai *)
    fun at_typed th hs = List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) hs
    fun tree_of h = allInE T.numerals_are_trees h             (* |- n in trees, from |- n in numerals *)
    fun all_law th hs facts = impEs (at_typed th hs) facts
    (* the same for the terms ts of |- for all x1, ..., xn: if p1, ..., pk, then q, and hs: |- pi *)
    fun by_law th ts hs = impEs (at_with [] ts th) hs
    fun is_program u = mem u programs
    val computes = T.computes
    fun result_of (r : run) = element (#result r)
    fun program_of (r : run) = element (#program r)

    (* ---- the seven kinds of programs, for the input of hx: |- x in trees ---- *)
    fun input hx : run = let val x = element hx in {program = T.program 1 [], result = hx, computes = T.compute 1 (T.form 1 [], x, x) [member_set hx] [x] [hx]} end
    fun constant hx ha : run =
      let val (x, a) = (element hx, element ha)
      in {program = T.program 0 [ha], result = ha, computes = T.compute 0 (T.form 0 [a], x, a) (List.map member_set [ha, hx]) [a, x] [ha, hx]} end
    fun both hx (r1 : run) (r2 : run) : run =
      let val (x, u, v) = (element hx, result_of r1, result_of r2)
          val (p, q) = (program_of r1, program_of r2)
          val hs = [#program r1, #program r2, hx, #result r1, #result r2]
      in {program = T.program 4 [#program r1, #program r2], result = M.tree [#result r1, #result r2] (pair u v),
          computes = T.compute 6 (T.form 4 [p, q], x, pair u v) (List.map member_set hs) [p, q, x, u, v] [#computes r1, #computes r2]} end
    (* |- y = z, for two results of one program for one input *)
    fun unique sets (c1, c2) = case (concl c1, concl c2) of
        (Node (_, _, [Node (_, _, [j, Node (_, _, [x, y])]), _]), Node (_, _, [Node (_, _, [_, Node (_, _, [_, z])]), _])) =>
          sym (impEs (at_with (List.map (is_set sets) [j, x, y, z]) [j, x, y, z] T.programs_have_one_result) [c1, c2])
      | _ => raise MKTDS "unique"
    (* the program of (hj, hy, c) after the run r: c says that it has the result y for the result of r. After the identity nothing is put *)
    fun after hx (r : run) (hj, hy, c) : run =
      if program_of r = T.form 1 [] then
        let val (x, u) = (element hx, result_of r)
            val c' = if x = u then c
                     else move (fn w => computes (element hj) w (element hy)) (unique (List.map member_set [T.program 1 [], hx, #result r]) (#computes r, #computes (input hx))) c
        in {program = hj, result = hy, computes = c'} end else
      let val (x, u, y) = (element hx, result_of r, element hy)
          val (p, q) = (element hj, program_of r)
          val hs = [hj, #program r, hx, #result r, hy]
      in {program = T.program 5 [hj, #program r], result = hy, computes = T.compute 7 (T.form 5 [p, q], x, y) (List.map member_set hs) [p, q, x, u, y] [#computes r, c]} end
    (* the parts of a result (s, t), from |- s in trees and |- t in trees *)
    fun left hx r (hs, ht) = let val (s, t) = (element hs, element ht)
      in after hx r (T.program 2 [], hs, T.compute 3 (T.form 2 [], pair s t, s) (List.map member_set [hs, ht]) [s, t] [hs, ht]) end
    fun right hx r (hs, ht) = let val (s, t) = (element hs, element ht)
      in after hx r (T.program 3 [], ht, T.compute 5 (T.form 3 [], pair s t, t) (List.map member_set [hs, ht]) [s, t] [hs, ht]) end
    (* the runs for the leaves of a result that is made of pairs; hs: |- the leaves are trees *)
    fun leaves hx hs (r : run) =
      let fun go r = if List.exists (fn h => element h = result_of r) hs then [r] else case result_of r of
              Node ("pair", _, [s, t]) => let val two = (M.tree hs s, M.tree hs t) in go (left hx r two) @ go (right hx r two) end
            | _ => [r]
      in go r end

    (* ---- the result u, from known runs ----
       A term without variables is a constant; a symbol with arguments has a program of its own, program_of_f, defined at its first use. *)
    fun closed_term u = case u of Var _ => false | Node (_, [], us) => List.all closed_term us | _ => false
    val closed_trees = ref [] : (expr * thm) list ref
    val shared_trees = ref [] : thm list ref          (* [WHY] for large closed terms, which must not be opened inside others: a library adds them here *)
    fun closed_tree u = case List.find (fn (v, _) => v = u) (!closed_trees) of
        SOME (_, th) => th | NONE => let val th = M.tree (!shared_trees) u in (closed_trees := (u, th) :: !closed_trees; th) end
    val symbol_programs = ref [] : (string * (thm * thm)) list ref
    fun tuple [u] = u | tuple (u :: us) = pair u (tuple us) | tuple [] = zero
    fun tuple_tree hs = M.tree hs (tuple (List.map element hs))
    val argument_names = List.map (fn i => V ("a" ^ Int.toString i)) [1, 2, 3, 4, 5, 6]
    fun run_for hx known constants u : run =
      case List.find (fn r => result_of r = u) known of
        SOME r => r
      | NONE => (case List.find (fn h => element h = u) constants of
          SOME h => constant hx h
        | NONE =>
          if closed_term u then constant hx (closed_tree u) else case u of
            Node ("pair", _, [s, t]) => both hx (run_for hx known constants s) (run_for hx known constants t)
          | Node ("singleton", _, [Node ("singleton", _, [t])]) =>
              let val {program, computes = c, ...} = run_for hx known constants (pair t t)
              in {program = program, result = M.tree (constants @ List.map #result known) u, computes = move (computes (element program) (element hx)) (M.doubled t) c} end
          | Node (f, [], us) =>
              let val (hp, th) = symbol_program (f, length us)
                  val rs = List.map (run_for hx known constants) us
                  fun all_of [r] = r | all_of (r :: rs) = both hx r (all_of rs) | all_of [] = raise MKTDS "run_for"
                  val c = List.foldl (fn (r, th) => allInE th (#result r)) (renamed_in (length us) th) rs
              in after hx (all_of rs) (hp, M.tree (List.map #result rs) u, c) end
          | _ => raise MKTDS "run_for: no program")
    (* the quantifiers "for all x in trees" with new names, so that no term put for one of them is caught by another *)
    and renamed_in n th = MKTDSArithmeticLaws.renamed th
    and symbol_program (f, n) =
      case List.find (fn (g, _) => g = f) (!symbol_programs) of
        SOME (_, p) => p
      | NONE =>
          let
            val xs = List.take (argument_names, n)
            val hs = List.map (fn x => assume (is_tree (Var x))) xs
            val hx = tuple_tree hs
            val u = Node (f, [], List.map Var xs)
            val e = unfold (body_variables u) u
            val known = leaves hx hs (input hx)
            val r = run_for hx known [] (definiens e)
            val name = "program_of_" ^ f
            val () = define_term (name, [], program_of r)
            val () = constructors := !constructors @ [name]
            val own = sym (unfold [] (sy name []))
            val c = move (fn w => computes w (element hx) u) own (move (fn w => computes (program_of r) (element hx) w) (sym e) (#computes r))
            val p = (move is_program own (#program r), List.foldr (fn (x, th) => allInI x trees th) c xs)
          in (symbol_programs := (f, p) :: !symbol_programs; p) end
    fun tuple_run hx [r] = r | tuple_run hx (r :: rs) = both hx r (tuple_run hx rs) | tuple_run _ [] = raise MKTDS "tuple_run"

    (* ---- a program that exists ----
       th: |- some j in programs. all x1 ... xn. facts --> computes j (tuple of the xi) y. use gets |- j in programs and the rest. *)
    fun with_program th use = members (th, use)
    fun some_program p (r : run) prove = exInI j (p vj) (#program r) prove
    (* a result that is only known to exist: for |- j in programs and a run r *)
    val total =      (* [WHY] the same as programs_are_total with unusual bound names, so that no input is caught *)
      let val [j', x', y'] = List.map V ["@j", "@x", "@y"]
          val (hj, hx) = (assume (is_program (Var j')), assume (is_tree (Var x')))
      in allInI j' programs (allInI x' trees (members (allInE (allInE T.programs_are_total hj) hx, fn (hy, c) =>
           exInI y' (computes (Var j') (Var x') (Var y')) hy c))) end
    fun with_total hj hx use = members (allInE (allInE total hj) hx, use)
    fun with_result hx r hj use = with_total hj (#result r) (fn (hy, c) => use (after hx r (hj, hy, c)))

    (* ---- a choice ----
       choice(j, k) has for the input (x, f) the result of j for x, if f is a leaf, else that of k for x. *)
    val () = define_term ("program_choice", ["a", "b"], T.form 6 [T.form 5 [va, T.form 2 []], T.form 5 [vb, T.form 5 [T.form 2 [], T.form 2 []]]])
    fun choice_of j k = sy "program_choice" [j, k]
    val () = constructors := !constructors @ ["program_choice"]
    val (hj, hk, hx, hf) = (assume (is_program vj), assume (is_program vk), assume (is_tree vx), assume (is_tree vf))
    fun opened_choice j k = unfold [] (choice_of j k)
    val choice_is_program = allInI j programs (allInI k programs (move is_program (sym (opened_choice vj vk))
          (T.program 6 [T.program 5 [hj, T.program 2 []], T.program 5 [hk, T.program 5 [T.program 2 [], T.program 2 []]]])))
    val (hy, ha, hb) = (assume (is_tree vy), assume (is_tree va), assume (is_tree vb))
    (* the two programs of a recursion, and its runs *)
    fun recursion_at_leaf (hj, hk) (hq, ht) l (hy, c) =          (* l: |- t is a leaf; c: |- computes j (q, t) y *)
      let val (q, t) = (element hq, element ht)
          val [p', t'] = [fresh (), fresh ()]
          val x = pair q t
          fun inside q1 t1 = conjs [set q1, T.leaf t1, eq x (pair q1 t1)]
          val some = exI p' (ex t' (inside (Var p') (Var t'))) q (exI t' (inside q (Var t')) t (andIs [member_set hq, l, refl x]))
          val base = close_def_with [p', t'] (T.base_input x) (orI2 (T.leaf x) some)
          val (j, k) = (element hj, element hk)
      in T.compute 8 (T.form 6 [j, k], x, element hy) (List.map member_set [hj, hk, M.tree [hq, ht] x, hy]) [j, k, x, element hy] [base, c] end
    fun recursion_at_pair (hj, hk) (hq, hs, ht) (h1, c1) (h2, c2) (hy, c) =
      let val us = List.map element [hj, hk, hq, hs, ht, h1, h2, hy]
          val [j, k, q, s, t, _, _, y] = us
      in T.compute 9 (T.form 6 [j, k], pair q (pair s t), y) (List.map member_set [hj, hk, hq, hs, ht, h1, h2, hy]) us [c1, c2, c] end
    val choice_at_leaf =       (* all j k in programs, x f y in trees. f is a leaf --> computes j x y --> computes choice(j, k) (x, f) y *)
      let val (l, c) = (assume (T.leaf vf), assume (computes vj vx vy))
          val hq = M.tree [hx, hf] (pair vx vf)
          val r = after hq (left hq (input hq) (hx, hf)) (hj, hy, c)
          val th = recursion_at_leaf (#program r, T.program 5 [hk, T.program 5 [T.program 2 [], T.program 2 []]]) (hx, hf) l (hy, #computes r)
          val th = move (fn w => computes w (pair vx vf) vy) (sym (opened_choice vj vk)) th
      in List.foldr (fn ((x, t), th) => allInI x t th) (impIs [concl l, concl c] th) [(j, programs), (k, programs), (x, trees), (f, trees), (y, trees)] end
    val choice_at_pair =       (* the same for f = (a, b), with k *)
      let val c = assume (computes vk vx vy)
          val hab = M.tree [ha, hb] (pair va vb)
          val hq = M.tree [hx, hab] (pair vx (pair va vb))
          val first = T.program 5 [hj, T.program 2 []]
          val second = T.program 5 [hk, T.program 5 [T.program 2 [], T.program 2 []]]
          val rec_ = T.program 6 [first, second]
          fun part hs use = members (allInE (allInE T.programs_are_total rec_) (M.tree [hx, hs] (pair vx (element hs))), use)
          val th = part ha (fn (h1, c1) => part hb (fn (h2, c2) =>
            let val two = M.tree [h1, h2] (pair (element h1) (element h2))
                val hw = M.tree [hq, two] (pair (element hq) (element two))
                (* left after left, as the definition has it *)
                val ll = T.program 5 [T.program 2 [], T.program 2 []]
                val c_ll = T.compute 7 (T.form 5 [T.form 2 [], T.form 2 []], element hw, vx) (List.map member_set [T.program 2 [], T.program 2 [], hw, hq, hx])
                             [T.form 2 [], T.form 2 [], element hw, element hq, vx]
                             [T.compute 3 (T.form 2 [], element hw, element hq) (List.map member_set [hq, two]) [element hq, element two] [hq, two],
                              T.compute 3 (T.form 2 [], element hq, vx) (List.map member_set [hx, hab]) [vx, pair va vb] [hx, hab]]
                val whole = after hw {program = ll, result = hx, computes = c_ll} (hk, hy, c)
            in recursion_at_pair (first, second) (hx, ha, hb) (h1, c1) (h2, c2) (hy, #computes whole) end))
          val th = move (fn w => computes w (pair vx (pair va vb)) vy) (sym (opened_choice vj vk)) th
      in List.foldr (fn ((x, t), th) => allInI x t th) (impI (concl c) th) [(j, programs), (k, programs), (x, trees), (a, trees), (b, trees), (y, trees)] end

    (* the run after which nothing is known of the result but that it exists: the assumptions of the result stay in result and computes, but
       program has none of them *)
    fun guessed hx r hj : run = let val y = Var (fresh ()) in after hx r (hj, assume (is_tree y), assume (computes (element hj) (result_of r) y)) end
    datatype side = Leaf of thm | Pair of thm * thm          (* |- f is a leaf, or |- a, b in trees for f = (a, b) *)
    (* the choice between the runs r1 and r2 by the result f of the run flag *)
    fun choose hx (flag : run) (r1 : run, r2 : run) side : run =
      let val hp = allInE (allInE choice_is_program (#program r1)) (#program r2)
          val both_ = [#program r1, #program r2, hx]
          val (hy, c) = case side of
              Leaf l => (#result r1, all_law choice_at_leaf (both_ @ [#result flag, #result r1]) [l, #computes r1])
            | Pair (ha, hb) => (#result r2, all_law choice_at_pair (both_ @ [ha, hb, #result r2]) [#computes r2])
      in after hx (both hx (input hx) flag) (hp, hy, c) end
    (* a run with another name for its result, from |- result = u *)
    fun renamed_result e (r : run) : run = let val x = case concl (#computes r) of Node (_, _, [Node (_, _, [_, Node (_, _, [x, _])]), _]) => x | _ => raise MKTDS "renamed_result"
      in {program = #program r, result = move is_tree e (#result r), computes = move (computes (program_of r) x) e (#computes r)} end

    (* ---- recursion on numerals ----
       For programs j and k there is a program p with p(q, 0) = j(q) and p(q, S(n)) = k((q, n), p(q, n)).
       [WHY] Recursion on trees looks at both parts of a pair. S(n) is (sign of an application, (the sign S, n)), and the numeral 0 begins with a leaf.
       So the recursion below gives at a pair (a, b) the pair of its result for b and the new value; where a is a leaf, the value is j(q). *)
    val () = List.app define_form
      [("isNumeralRecursion", ["j", "k", "p"], all_in V_q trees (conj (all_in y trees (imp (computes vj (Var V_q) vy) (computes (Var V_p) (pair (Var V_q) A.pa_zero) vy)))
          (all_in n trees (all_in x trees (all_in y trees (imps [computes (Var V_p) (pair (Var V_q) vn) vx, computes vk (pair (pair (Var V_q) vn) vx) vy]
             (computes (Var V_p) (pair (Var V_q) (A.succ vn)) vy)))))))]
    fun recursion_of j k p = sy "isNumeralRecursion" [j, k, p]
    val zero_parts =             (* 0 = ({∅}, its name) *)
      let val e = unfold [] A.pa_zero val e' = unfold [] (definiens e) in trans e e' end
    val sign_parts = let val e = unfold [] (sy "succ_sign" []) in trans e (unfold [] (definiens e)) end          (* the sign S is a pair *)
    fun succ_parts u =           (* S(u) = ((∅, ∅), (the sign S, u)) *)
      let val e = unfold [] (A.succ u) val e' = unfold [] (definiens e)
          val (tag2, inner) = case definiens e' of Node (_, _, [t, q]) => (t, q) | _ => raise MKTDS "succ_parts"
          val th = trans (trans e e') (cong (fn w => pair w inner) (sym (M.doubled zero)))
      in trans th (cong (fn w => pair (pair zero zero) (pair w u)) sign_parts) end
    local
    (* The step of the recursion on trees, at the input ((q, (a, b)), (z1, z2)), where z1 and z2 are the results at a and b: the pair (0, j(q)) if a is a
       leaf, else (z2, k((q, n), v)), where n is the right part of b, and v the right part of the left part of z2. base and value make the runs of j and k *)
    val (left_, right_) = (T.program 2 [], T.program 3 [])
    val left_of = computes (T.form 2 []) val right_of = computes (T.form 3 [])
    val [q, z, z1, z2, v, a1, a2] = List.map V ["q", "z", "z1", "z2", "v", "a1", "a2"]
    val [vq, vz, vz1, vz2, vv, va1, va2] = List.map Var [q, z, z1, z2, v, a1, a2]
    val [hq, hn, hz, h1, h2, hv, ha1, ha2] = List.map (assume o is_tree) [vq, vn, vz, vz1, vz2, vv, va1, va2]
    fun step_input_tree (hq, ha, hb, h1, h2) =
      M.tree [hq, ha, hb, h1, h2] (pair (pair (element hq) (pair (element ha) (element hb))) (pair (element h1) (element h2)))
    fun step_run (parts as (hq, ha, hb, h1, h2)) side base value =
      let
        val hi = step_input_tree parts
        val r = input hi
        fun two h h' = M.tree [hq, ha, hb, h1, h2] (pair (element h) (element h'))
        val (h_ab, h_12) = (two ha hb, two h1 h2)
        val h_qab = M.tree [hq, h_ab] (pair (element hq) (element h_ab))
        val r1 = left hi r (h_qab, h_12)
        val (rq, r_ab, rz2) = (left hi r1 (hq, h_ab), right hi r1 (hq, h_ab), right hi (right hi r (h_qab, h_12)) (h1, h2))
        val (ra, rb) = (left hi r_ab (ha, hb), right hi r_ab (ha, hb))
      in choose hi ra (both hi (constant hi (M.tree [] zero)) (base hi rq), both hi rz2 (value hi (rq, rb, rz2))) side end
    fun unknown_base hi rq = guessed hi rq hj
    fun unknown_value hi (rq, rb, rz) = guessed hi (both hi (both hi rq (guessed hi rb right_)) (guessed hi (guessed hi rz left_) right_)) hk
    val step_program = #program (step_run (hq, ha, hb, h1, h2) (Leaf (assume (T.leaf va))) unknown_base unknown_value)
    val step_computes = computes (element step_program)
    fun for_trees hs facts th = List.foldr (fn (h, th) => case concl h of Node (_, _, [Var x, _]) => allInI x trees th | _ => raise MKTDS "for_trees") (impIs (List.map concl facts) th) hs
    val step_at_leaf =
      let val (l, c) = (assume (T.leaf va), assume (computes vj vq vy))
          val r = step_run (hq, ha, hb, h1, h2) (Leaf l) (fn hi => fn rq => after hi rq (hj, hy, c)) unknown_value
      in for_trees [hq, ha, hb, h1, h2, hy] [l, c] (#computes r) end
    val step_at_pair =         (* a = (a1, a2) *)
      let val cs as [cn, cz, cv, cy] = List.map assume [right_of vb vn, left_of vz2 vz, right_of vz vv, computes vk (pair (pair vq vn) vv) vy]
          val r = step_run (hq, M.tree [ha1, ha2] (pair va1 va2), hb, h1, h2) (Pair (ha1, ha2)) unknown_base (fn hi => fn (rq, rb, rz) =>
                after hi (both hi (both hi rq (after hi rb (right_, hn, cn))) (after hi (after hi rz (left_, hz, cz)) (right_, hv, cv))) (hk, hy, cy))
      in for_trees [hq, ha1, ha2, hb, h1, h2, hn, hz, hv, hy] cs (#computes r) end

    (* the recursion with this step, and the program that takes the right part of its result *)
    val recursion_program = T.program 6 [hj, step_program]
    val value_program = T.program 5 [right_, recursion_program]
    val (recursion_gives, value_gives) = (computes (element recursion_program), computes (element value_program))
    val recursion_next =       (* the result at (a, b), from the result z at b, and from the step for each result at a *)
      let val c = assume (recursion_gives (pair vq vb) vz)
          val next = assume (all_in z1 trees (step_computes (pair (pair vq (pair va vb)) (pair vz1 vz)) vy))
      in for_trees [hq, ha, hb, hz, hy] [c, next] (with_total recursion_program (M.tree [hq, ha] (pair vq va)) (fn (h1, c1) =>
           recursion_at_pair (hj, step_program) (hq, ha, hb) (h1, c1) (hz, c) (hy, allInE next h1))) end
    fun part_of k (hs, ht) = let val (s, t) = (element hs, element ht) val sets = List.map member_set [hs, ht]          (* the left or right part of (s, t) *)
      in if k = 2 then T.compute 3 (T.form 2 [], pair s t, s) sets [s, t] [hs, ht] else T.compute 5 (T.form 3 [], pair s t, t) sets [s, t] [hs, ht] end
    val value_of_result =      (* the result (z, y) at (q, a) gives the value y *)
      let val c = assume (recursion_gives (pair vq va) (pair vz vy))
          val hi = M.tree [hq, ha] (pair vq va)
      in for_trees [hq, ha, hz, hy] [c] (#computes (after hi {program = recursion_program, result = M.tree [hz, hy] (pair vz vy), computes = c} (right_, hy, part_of 3 (hz, hy)))) end
    fun halves u = case u of Node (_, _, [s, t]) => (s, t) | _ => raise MKTDS "halves"
    val h0 = M.tree [] zero
    val value_at_zero =        (* 0 = (a leaf, its name): j(q) = y gives the value y at 0 *)
      let
        val c = assume (computes vj vq vy)
        val whole = definiens zero_parts
        val (h_tag, h_name) = let val (s, t) = halves whole in (M.tree [] s, M.tree [] t) end
        val th = with_total recursion_program (M.tree [hq, h_name] (pair vq (element h_name))) (fn (h2, c2) =>
          let val next = allInI z1 trees (all_law step_at_leaf [hq, h_tag, h_name, h1, h2, hy] [T.one_leaf, c])
              val at_zero = all_law recursion_next [hq, h_tag, h_name, h2, M.tree [hy] (pair zero vy)] [c2, next]
          in all_law value_of_result [hq, M.tree [] whole, h0, hy] [at_zero] end)
      in for_trees [hq, hy] [c] (move (fn w => value_gives (pair vq w) vy) (sym zero_parts) th) end
    val value_at_succ =        (* S(n) = ((0, 0), (S, n)): the value x at n and k((q, n), x) = y give the value y at S(n) *)
      let
        val (c1, c2) = (assume (value_gives (pair vq vn) vx), assume (computes vk (pair (pair vq vn) vx) vy))
        val whole = definiens (succ_parts vn)
        val (_, inner) = halves whole
        val h_sign = M.tree [] (#1 (halves inner))
        val h_inner = M.tree [hn] inner
        val (hs1, hs2) = let val (s, t) = halves (element h_sign) in (M.tree [] s, M.tree [] t) end
        val th = with_total recursion_program (M.tree [hq, hn] (pair vq vn)) (fn (hz, at_n) => with_total right_ hz (fn (hv, cv) =>
          let
            val value_n = after (M.tree [hq, hn] (pair vq vn)) {program = recursion_program, result = hz, computes = at_n} (right_, hv, cv)
            val e = unique (List.map member_set [value_program, hq, hn, hx, hv]) (#computes value_n, c1)                       (* v = x *)
            val right_is_x = move (right_of (element hz)) e cv
            (* the result at (S, n) is a pair (z, y1), where z is the result at n; y1 does not matter *)
            fun at_inner use = with_total right_ hn (fn (hn', cn) => with_total left_ hz (fn (hz', cz) => with_total right_ hz' (fn (hv', cv') =>
              with_total hk (M.tree [hq, hn', hv'] (pair (pair vq (element hn')) (element hv'))) (fn (hy1, cy1) =>
                let val next = allInI z1 trees (all_law step_at_pair [hq, hs1, hs2, hn, h1, hz, hn', hz', hv', hy1] [cn, cz, cv', cy1])
                in use (hy1, all_law recursion_next [hq, h_sign, hn, hz, M.tree [hz, hy1] (pair (element hz) (element hy1))] [at_n, next]) end))))
          in at_inner (fn (hy1, inner_result) =>
               let
                 val h2 = M.tree [hz, hy1] (pair (element hz) (element hy1))
                 val next = allInI z1 trees (all_law step_at_pair [hq, h0, h0, h_inner, h1, h2, hn, hz, hx, hy] [part_of 3 (h_sign, hn), part_of 2 (hz, hy1), right_is_x, c2])
                 val at_succ = all_law recursion_next [hq, M.tree [] (pair zero zero), h_inner, h2, M.tree [h2, hy] (pair (element h2) vy)] [inner_result, next]
               in all_law value_of_result [hq, M.tree [hn] whole, h2, hy] [at_succ] end) end))
      in for_trees [hq, hn, hx, hy] [c1, c2] (move (fn w => value_gives (pair vq w) vy) (sym (succ_parts vn)) th) end
    in
    val numeral_recursion =      (* all j k in programs. some p in programs. isNumeralRecursion(j, k, p) *)
      let val law = close_def_with [q, y, n, x] (recursion_of vj vk (element value_program))
                (allInI q trees (andI2 (allInE value_at_zero hq) (allInE value_at_succ hq)))
      in allInI j programs (allInI k programs (exInI V_p (recursion_of vj vk (Var V_p)) value_program law)) end
    end
  end
end;
