(* program/mktds/mktds_inner_programs.ML: programs for given functions of points in a complete extension of Peano arithmetic: pairs, parts of the input,
   symbols, filled templates, and a choice between two programs. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md.

   A program is a tree p, the same in each complete extension h. gives p x y: some point of h is a run of p on the point x with the result y. *)
use "mktds/mktds_arithmetic.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_formulas.ML";
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_complete_extensions.ML";
use "mktds/mktds_program_runs.ML";
use "mktds/mktds_program_steps.ML";
use "mktds/mktds_provability.ML";
use "mktds/mktds_tree_programs.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_reflection.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_inner_runs.ML";
use "mktds/mktds_inner_run_values.ML";
structure MKTDSInnerPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSLetterTemplates
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure PR = MKTDSProgramRuns
    structure PS = MKTDSProgramSteps
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    structure X = MKTDSCompleteExtensions
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionReflection
         MKTDSInnerRuns MKTDSInnerRunValues
    val (programs, trees, sign_one) = (T.programs, M.trees, M.sign_one)
    val pair_ = R.point_pair
    val [j, k, p, m, s] = List.map V ["j", "k", "p'", "m'", "s"]
    val [vj, vk, vp, vm, vs] = List.map Var [j, k, p, m, s]
    val (hj, hk) = (assume (mem vj programs), assume (mem vk programs))
    val [hx, hy, hz, ha, hb, hm] = List.map point_of [vx, vy, vz, va, vb, vm]
    val law = MKTDSArithmeticLaws.renamed
    fun at_programs th hs = List.foldl (fn (h, th) => allInE th h) (law th) hs
    fun for_programs th = allInI j programs (allInI k programs th)
  in
    fun gives p x y = has_run (tree_point p, x, y)
    fun program_tree hp = allInE PR.programs_are_trees hp                                   (* |- p in trees, from |- p in tree_programs *)
    (* |- in each complete extension h: p, from |- p in the complete extension h; and back *)
    fun in_extensions th = P.shown (let val h = V "h" in allI h (impI (X.complete (Var h)) th) end)
    fun in_this_extension th = impE (allE vh_ th) P.hh
    fun tree_is_true ht = truth [ht] ("says_tree", [element ht]) []                           (* |- the point of t is a tree of h, for |- t in trees *)

    (* ---- the steps of a run, for programs that are trees ---- *)
    fun named hs u = sym (point_of_tree_term (List.map program_tree hs) u)
    fun named_result e th = move (fn w => case concl th of Node (f, _, [h, _, x, y]) => Node (f, [], [h, w, x, y]) | _ => raise MKTDS "named_result") e th
    fun at_two i = named [hj, hk] (T.form i [vj, vk])
    val (tj, tk) = (tree_point_in (program_tree hj), tree_point_in (program_tree hk))
    fun two_lemma i th n xs =
      let val th = at_points th (tj :: tk :: List.map (point_of o Var) xs)
          val hs = List.map assume (n (concl th))
      in for_programs (all_points xs (impIs (List.map concl hs) (named_result (at_two i) (impEs th hs)))) end
    fun two_premises (Node (_, _, [p, Node (_, _, [q, _])])) = [p, q] | two_premises _ = raise MKTDS "two_premises"
    val both_gives = two_lemma 4 has_pairing two_premises [x, y, z]              (* j x y --> k x z --> pair(j, k) x (y, z) *)
    val after_gives = two_lemma 5 has_after two_premises [x, z, y]               (* k x z --> j z y --> after(j, k) x y *)
    val constant_gives =                                                        (* all a in trees *)
      let val ht = assume (mem va trees) val h = assume (tree vx)
      in allInI a trees (all_points [x] (impI (concl h) (named_result (sym (point_of_tree_term [ht] (T.form 0 [va])))
           (impEs (at_points has_constant [tree_point_in ht, hx]) [tree_is_true ht, h])))) end
    fun plain i th = named_result (named [] (T.form i [])) th
    fun plain_lemma i th xs premises = let val hs = List.map assume premises
      in all_points xs (impIs premises (plain i (impEs (at_points th (List.map (point_of o Var) xs)) hs))) end
    val identity_gives = plain_lemma 1 has_identity [x] [tree vx]
    val left_gives = plain_lemma 2 has_left [a, b] [tree va, tree vb]
    val right_gives = plain_lemma 3 has_right [a, b] [tree va, tree vb]

    (* ---- a run: what one program does with one input ----
       |- the program is one, |- the result is a point, |- it is a tree, |- the program gives it for the input. hi: |- x in points and |- x is a tree *)
    type run = {program : thm, result : thm, is_tree : thm, gives : thm}
    fun program_of (r : run) = element (#program r)
    fun result_of (r : run) = element (#result r)
    val identity = T.program 1 []
    fun input (hx, tx) : run = {program = identity, result = hx, is_tree = tx, gives = impE (at_points identity_gives [hx]) tx}
    fun constant (hx, tx) ht : run =
      {program = T.program 0 [ht], result = tree_point_in ht, is_tree = tree_is_true ht, gives = impE (at_points (allInE (law constant_gives) ht) [hx]) tx}
    fun renamed_result e (r : run) : run =                                                    (* from |- result = u *)
      {program = #program r, result = move (fn w => mem w points) e (#result r), is_tree = move tree e (#is_tree r),
       gives = case concl (#gives r) of Node (f, _, [h, p, x, _]) => move (fn w => Node (f, [], [h, p, x, w])) e (#gives r) | _ => raise MKTDS "renamed_result"}
    fun both (hx, _) (r1 : run) (r2 : run) : run =
      let val (hu, hv) = (#result r1, #result r2) val w = pair_ (element hu) (element hv)
      in {program = T.program 4 [#program r1, #program r2], result = point [hu, hv] w, is_tree = true_tree [hu, hv] [#is_tree r1, #is_tree r2] w,
          gives = impEs (at_points (at_programs both_gives [#program r1, #program r2]) [hx, hu, hv]) [#gives r1, #gives r2]} end
    (* the program hp after the run r, from |- it gives the result y for the result of r *)
    fun after (hx, _) (r : run) (hp, hy, ty, h) : run =
      if program_of r = element identity andalso result_of r = element hx then {program = hp, result = hy, is_tree = ty, gives = h}
      else {program = T.program 5 [hp, #program r], result = hy, is_tree = ty,
            gives = impEs (at_points (at_programs after_gives [hp, #program r]) [hx, #result r, hy]) [#gives r, h]}
    (* the parts of a result (s, t), from |- that s and t are points and trees *)
    fun part i (th, first) hi r ((hs, ts), (ht, tt)) =
      after hi r (T.program i [], if first then hs else ht, if first then ts else tt, impEs (at_points th [hs, ht]) [ts, tt])
    fun left hi r two = part 2 (left_gives, true) hi r two
    fun right hi r two = part 3 (right_gives, false) hi r two
    (* the runs for the parts of the result of r that are not pairs or are known: hs, |- in points, and ts, |- is a tree *)
    fun leaves_of hi (hs, ts) r =
      let fun go r = if List.exists (fn h => element h = result_of r) hs then [r] else case result_of r of
              Node ("point_pair", _, [_, u, v]) =>
                let val two = ((point hs u, true_tree hs ts u), (point hs v, true_tree hs ts v)) in go (left hi r two) @ go (right hi r two) end
            | _ => [r]
      in go r end

    (* ---- templates are programs ---- *)
    fun template_program_in p z = all_in m points (imp (tree vm) (gives p vm (L.filled z vm)))
    val programs_fill_templates =       (* all z in letter_templates. some p in programs. in each complete extension h: p gives the filled template *)
      let
        fun in_h p z = all (V "h") (imp (X.complete vh_) (template_program_in p z))
        fun claim z = ex_in p programs (in_h vp z)
        val tm = assume (tree vm)
        val hi = (hm, tm)
        (* hs: |- p in programs and |- z in templates; run gives the run, whose result is made to filled(z, m) by the equation e *)
        fun pack z (r : run) e =
          let val r = renamed_result (sym e) r
          in exInI p (in_h vp z) (#program r) (in_extensions (all_points [m] (impI (concl tm) (#gives r)))) end
        fun at_m th = at_points th [hm]
        val one_ = R.definition (sy "point_pa_succ" [vh_, zero_])
        val tag = fn t => M.tree [] t
        fun constant_at t = renamed_result (point_of_tree_term [] t) (constant hi (tag t))
        fun plain_case (z, r, e) = pack z r e
        fun two_case [(h1, SOME i1), (h2, SOME i2)] =
              members (i1, fn (hp1, l1) => members (i2, fn (hp2, l2) =>
                let
                  fun one h hp l = let val th = impE (at_points (in_this_extension l) [hm]) tm
                    in {program = hp, result = L.filled_point hm h, is_tree = List.nth (parts 3 (impE (at_points run_trees [tree_point_in (program_tree hp), hm, L.filled_point hm h]) th), 2), gives = th} end
                  val r = both hi (one h1 hp1 l1) (one h2 hp2 l2)
                in pack (MKTDSArithmeticFormulas.pa_pair (element h1) (element h2)) r (L.filled_of "pa_pair" hm [h1, h2]) end))
          | two_case _ = raise MKTDS "programs_fill_templates"
      in K.least_induction ("isTemplateClosed", L.templates) claim
          [fn _ => pack (A.variable MKTDSArithmeticFormulas.n_) (input hi) (at_m L.filled_of_hole),
           fn _ => pack A.pa_zero (constant_at zero) (at_m L.zero_value),
           fn _ => pack (A.succ A.pa_zero) (constant_at sign_one) (at_m L.one_value),
           fn hs => members (A.out_of (#1 (hd hs)), fn (ht, e) => move claim (sym e)
             (pack (Pr.quotation (element ht)) (constant hi ht) (allInE (at_m L.filled_of_quotation) ht))),
           two_case] end
    (* use gets |- p in programs, |- z in templates and the law in this extension *)
    fun with_template hz use = members (allInE (law programs_fill_templates) hz, fn (hp, h) => use (hp, hz, in_this_extension h))
    fun template_run hi (hp, hz, h) (r : run) : run =
      let val th = impE (at_points h [#result r]) (#is_tree r) val hw = L.filled_point (#result r) hz
      in after hi r (hp, hw, List.nth (parts 3 (impE (at_points run_trees [tree_point_in (program_tree hp), #result r, hw]) th), 2), th) end

    (* A template filled with a tree is a tree, the same one in each complete extension. *)
    val filled_trees_are_trees =       (* all z in letter_templates, t in trees. some c in trees. in each complete extension h: filled_template(h, z, t) = c *)
      let
        val (hz, ht) = (assume (mem vz L.templates), assume (mem vs trees))
        fun same c = all (V "h") (imp (X.complete vh_) (eq (L.filled vz (tree_point vs)) (tree_point c)))
        val th = with_template hz (fn (hp, hz, h) => PS.with_total hp ht (fn (hc, computes_) =>
          let
            val r = template_run (tree_point_in ht, tree_is_true ht) (hp, hz, h) (input (tree_point_in ht, tree_is_true ht))
            val run_ = impE (allSetE (allInE (allInE (law computations_run_in_extensions) (program_tree hp)) ht) (A.member_set hc)) computes_
            val e = impEs (at_points runs_have_one_result [tree_point_in (program_tree hp), tree_point_in ht, tree_point_in hc, #result r]) [run_, #gives r]
          in exInI k (same vk) hc (in_extensions e) end))
      in allInI z L.templates (allInI s trees th) end

    (* ---- the program for a term of points ----
       run_for hi known u: the run with the result u, a term built from known runs, points of trees, filled templates, and symbols whose definitions
       open to pairs. A symbol with arguments has a program of its own, inner_program_of_f, defined at its first use. *)
    type known = {runs : run list, trees : thm list, templates : (thm * thm * thm) list}
    val symbol_programs = ref [] : (string * (thm * thm)) list ref
    fun tuple [u] = u | tuple (u :: us) = pair_ u (tuple us) | tuple [] = zero_
    fun name_after prefix f = String.extract (f, size prefix, NONE)
    (* |- t in trees, for a closed t. [WHY] As a code, if it is one: a large formula, such as a part of truth_from, must not be opened to its names *)
    val closed_trees = ref [] : (expr * thm) list ref
    fun closed_tree t = case List.find (fn (u, _) => u = t) (!closed_trees) of
        SOME (_, th) => th
      | NONE => let val th = plain_tree (R.over [] t) handle MKTDS _ => PS.closed_tree t in (closed_trees := (t, th) :: !closed_trees; th) end
    fun constant_as hi t = renamed_result (point_of_tree_term [] t) (constant hi (closed_tree t))             (* for a closed tree t, with its own symbol *)
    fun run_for hi (known as {runs, trees, templates} : known) u : run =
      case List.find (fn r => result_of r = u) runs of
        SOME r => r
      | NONE => (case u of
          Node ("point_pair", _, [_, s, t]) => both hi (run_for hi known s) (run_for hi known t)
        | Node ("point_zero", _, _) => constant_as hi zero
        | Node ("point_next", _, [_, Node ("point_zero", _, _)]) => constant_as hi sign_one
        | Node ("point_of_tree", _, [_, t]) => constant hi (case List.find (fn h => element h = t) trees of SOME h => h | NONE => closed_tree t)
        | Node ("filled_template", _, [_, z, v]) => (case List.find (fn (_, hz, _) => element hz = z) templates of
              SOME t => template_run hi t (run_for hi known v) | NONE => raise MKTDS "run_for: an unknown template")
        | Node (f, _, [_]) => constant_as hi (sy (name_after "point_" f) [])
        | Node (f, _, _ :: us) =>
            let val rs = List.map (run_for hi known) us
                val (hp, th) = symbol_program (f, length us)
                fun all_of [r] = r | all_of (r :: rs) = both hi r (all_of rs) | all_of [] = raise MKTDS "run_for"
                val (hs, ts) = (List.map #result rs, List.map #is_tree rs)
            in after hi (all_of rs) (hp, point hs u, true_tree hs ts u, impEs (at_points th hs) ts) end
        | _ => raise MKTDS "run_for: no program")
    and symbol_program (f, n) =
      case List.find (fn (g, _) => g = f) (!symbol_programs) of
        SOME (_, p) => p
      | NONE =>
          let
            val xs = List.take (PS.argument_names, n)
            val us = List.map Var xs
            val u = Node (f, [], vh_ :: us)
            val e = R.definition u
            val name = "inner_program_of_" ^ name_after "point_" f
            val {program, law} = program_of_term {names = xs, input = tuple us, trees = [], templates = []} (definiens e)
            val () = define_term (name, [], element program)
            val () = constructors := !constructors @ [name]
            val own = sym (unfold [] (sy name []))
            val hs = List.map (assume o tree) us
            val th = move (gives (sy name []) (tuple us)) (sym e) (move (fn w => gives w (tuple us) (definiens e)) own (impEs (at_points law (List.map point_of us)) hs))
            val p = (move (fn w => mem w programs) own program, all_points xs (impIs (List.map concl hs) th))
          in (symbol_programs := (f, p) :: !symbol_programs; p) end
    (* |- p in programs, and |- for all points names: if they are trees, p gives u for input, a term of pairs of these names *)
    and program_of_term {names, input = v, trees, templates} u : {program : thm, law : thm} =
      let
        val hs = List.map (point_of o Var) names
        val ts = List.map (assume o tree o Var) names
        val hi = (point hs v, true_tree hs ts v)
        val r = run_for hi {runs = leaves_of hi (hs, ts) (input hi), trees = trees, templates = templates} u
      in {program = #program r, law = all_points names (impIs (List.map concl ts) (#gives r))} end

    (* ---- programs that are only known to have a result ---- *)
    fun with_total hp (hx, tx) use =          (* use gets the run of the program hp for the point of hx *)
      with_result [hx] (allInE (law programs_are_total_in_extensions) hp) tx (fn (hy, h) =>
        use {program = hp, result = hy, is_tree = List.nth (parts 3 (impE (at_points run_trees [tree_point_in (program_tree hp), hx, hy]) h), 2), gives = h})

    (* ---- recursion on trees ----
       at_zero, at_one: j (q, t) y --> rec(j, k) (q, t) y for t = 0 and t = 1 *)
    fun base_lemma th t = for_programs (all_points [x, y] (
      let val h = assume (gives vj (pair_ vx t) vy)
      in impI (concl h) (named_result (at_two 6) (impEs (at_points th [hx, tj, tk, hy]) [tree_is_true (program_tree hk), h])) end))
    val (recursion_at_zero, recursion_at_one) = (base_lemma has_base_pair_zero zero_, base_lemma has_base_pair_one one_)
    val recursion_at_pair =         (* rec (q, a) y --> rec (q, b) z --> k ((q, (a, b)), (y, z)) w --> rec (q, (a, b)) w *)
      let
        val rec_ = T.form 6 [vj, vk]
        val [w, q] = List.map V ["w'", "q'"] val (vw, vq) = (Var w, Var q)
        val [h1, h2, h3] = List.map assume [gives rec_ (pair_ vq va) vy, gives rec_ (pair_ vq vb) vz, gives vk (pair_ (pair_ vq (pair_ va vb)) (pair_ vy vz)) vw]
        fun opened_ h = named_result (point_of_tree_term (List.map program_tree [hj, hk]) rec_) h
        val th = impEs (at_points has_step [tj, tk, point_of vq, ha, hb, hy, hz, point_of vw]) [opened_ h1, opened_ h2, h3]
      in for_programs (all_points [q, a, b, y, z, w] (impIs (List.map concl [h1, h2, h3]) (named_result (at_two 6) th))) end

    (* ---- a choice ---- choice(j, k) (MKTDSProgramSteps) gives for (x, f) what j gives for x, if f is 0 or 1, else what k gives for x *)
    fun choice_program hj hk = allInE (allInE (law PS.choice_is_program) hj) hk
    val (left_, tx) = (T.program 2 [], assume (tree vx))
    val (first_, second_) = (T.program 5 [hj, left_], T.program 5 [hk, T.program 5 [left_, left_]])
    val opened_choice = unfold [] (PS.choice_of vj vk)
    fun as_choice th = named_result (cong tree_point (sym opened_choice)) th
    fun choice_leaf (th, t) = for_programs (all_points [x, y] (
      let val h = assume (gives vj vx vy)
          val [_, tx, ty] = parts 3 (impE (at_points run_trees [tj, hx, hy]) h)
          val hs = [hx] val ts = [tx] val v = pair_ vx t
          val hi = (point hs v, true_tree hs ts v)
          val r = after hi (left hi (input hi) ((hx, tx), (point [] t, true_tree [] [] t))) (hj, hy, ty, h)
      in impI (concl h) (as_choice (impE (at_points (at_programs th [#program r, second_]) [hx, hy]) (#gives r))) end))
    val (choice_at_zero, choice_at_one) = (choice_leaf (recursion_at_zero, zero_), choice_leaf (recursion_at_one, one_))
    val choice_at_pair = for_programs (all_points [x, a, b, y] (
      let val h = assume (gives vk vx vy) val (ta, tb) = (assume (tree va), assume (tree vb))
          val [_, tx, ty] = parts 3 (impE (at_points run_trees [tk, hx, hy]) h)
          val rec_ = T.program 6 [first_, second_]
          val (hs, ts) = ([hx, ha, hb], [tx, ta, tb])
          fun input_of u = (point hs u, true_tree hs ts u)
          val ab = pair_ va vb val xf = pair_ vx ab
          val th = with_total rec_ (input_of (pair_ vx va)) (fn r1 => with_total rec_ (input_of (pair_ vx vb)) (fn r2 =>
            let
              val zz = pair_ (result_of r1) (result_of r2)
              val hz = (point [#result r1, #result r2] zz, true_tree [#result r1, #result r2] [#is_tree r1, #is_tree r2] zz)
              val w = pair_ xf zz
              val hi = (point [#1 (input_of xf), #1 hz] w, true_tree [#1 (input_of xf), #1 hz] [#2 (input_of xf), #2 hz] w)
              val i2 = input_of xf
              val ll = left i2 (input i2) ((hx, tx), input_of ab)                              (* left of (x, f) *)
              val two = T.program 5 [left_, left_]
              val c = impEs (at_points (at_programs after_gives [left_, left_]) [#1 hi, #1 i2, hx]) [impEs (at_points left_gives [#1 i2, #1 hz]) [#2 i2, #2 hz], #gives ll]
              val r = after hi {program = two, result = hx, is_tree = tx, gives = c} (hk, hy, ty, h)
            in impEs (at_points (at_programs recursion_at_pair [first_, second_]) [hx, ha, hb, #result r1, #result r2, hy]) [#gives r1, #gives r2, #gives r] end))
      in impIs (List.map concl [ta, tb, h]) (as_choice th) end))
    (* the choice by the result 0 or 1 of the run flag; hp1, hp2: the two programs, and r is the run of the chosen one *)
    fun choose hi (flag : run) (hp1, hp2) (r : run) : run =
      let
        val f = result_of flag
        val th = if f = zero_ then choice_at_zero else if f = one_ then choice_at_one else raise MKTDS "choose"
        val h = impE (at_points (at_programs th [hp1, hp2]) [#1 hi, #result r]) (#gives r)
      in after hi (both hi (input hi) flag) (choice_program hp1 hp2, #result r, #is_tree r, h) end
    fun choose_at_pair hi (flag : run) (hp1, hp2) ((ha, ta), (hb, tb)) (r : run) : run =          (* for |- a, b in points and trees, flag gives (a, b) *)
      after hi (both hi (input hi) flag) (choice_program hp1 hp2, #result r, #is_tree r,
        impEs (at_points (at_programs choice_at_pair [hp1, hp2]) [#1 hi, ha, hb, #result r]) [ta, tb, #gives r])
  end
end;
