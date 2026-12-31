(* program/mktds/mktds_list_programs_recursion.ML: programs that go along a list of names, given by a code of the list. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md. *)
use "mktds/mktds_list_programs_members.ML";
structure MKTDSListRecursion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSListMembers
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure TE = MKTDSTreeEncodings
    structure S = MKTDSTruthProgramStatements
    val (element, member_set, trees) = (A.element, A.member_set, M.trees)
    val (names, lists, decodes) = (S.object_names, S.name_lists, TE.decodes)
    fun wrong s = raise MKTDS ("list_recursion: " ^ s)
    val t = V "t" val vt = Var t
    val h0 = M.tree [] zero
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    val decoder_set = member_set TE.decoder_is_program
    val zero_side = Leaf T.zero_leaf
  in
    (* ---- programs for typed inputs ----
       as MKTDSDecisionPrograms.exists_program; hs: |- x in A for the variables, ts: |- u in trees for the parts of the input *)
    fun program_on hs ts premises input_ q body =
      let
        val hi = M.tree ts input_
        val run_ = ref NONE
        val th = body (hi, leaves hi ts (input hi)) (fn (r, h) => (run_ := SOME r; result_is hi r q h))
        val run = valOf (!run_)
      in exInI (V "k") (D.typed_all hs (imps premises (gives_w (Var (V "k")) input_ q))) (#program run) (all_trees hs (impIs premises th)) end

    (* ---- what a code of a list begins with ---- *)
    val one_is_no_list =          (* {∅} is no list *)
      list_induction (fn l => neg (eq l (one zero))) MKTDSSetFacts.zero_is_not_one
        (fn (hy, hl, _) => at_all M.pair_is_not_one [member_set hy, member_set hl])
    val [hx, hs, ht, ha, hb] = List.map (assume o is_tree) [vx, vs, vt, va, vb]
    val hl = assume (mem (Var (V "l")) lists)
    val vl = element hl
    fun same_tree hx hd (d, h) =          (* |- d = l, for two results for x *)
      unique (List.map member_set [TE.decoder_is_program, two (h0, hx), hd, hl]) (TE.decoded d, h)
    val leaf_is_empty_list =      (* x a leaf that decodes to the list l: l = ∅ *)
      let val (l_, h) = (assume (T.leaf vx), assume (decodes vx vl))
      in allInI x trees (allInI (V "l") lists (impIs [concl l_, concl h] (sym (same_tree hx h0 (TE.leaf_decoded hx l_, h))))) end
    (* the result for the pair (s, t) from the results d1 for s and d2 for t *)
    fun pair_decoded (hs, ht) (r1, r2) sides = TE.decode_pair (hs, ht) (r1, r2) sides
    val decoder_total = with_total TE.decoder_is_program
    fun result_for hs use = decoder_total (two (h0, hs)) (fn (hd, c) => use (hd, c))
    val first_leaf_is_empty_list =       (* s a leaf, and (s, t) decodes to the list l: l = ∅ *)
      let
        val l_ = assume (T.leaf vs)
        fun claim t = imp (decodes (pair vs t) vl) (eq vl zero)
        val th = result_for hs (fn (hd1, c1) => T.by_tree_cases claim ht
          (fn l' => result_for ht (fn (hd2, c2) => let val h = assume (decodes (pair vs vt) vl)
              in impI (concl h) (sym (same_tree (two (hs, ht)) h0
                    (#computes (pair_decoded (hs, ht) ((hd1, TE.raw c1), (hd2, TE.raw c2)) (Leaf l_, Leaf l')), h))) end))
          (fn (ha, hb) => let val hp = two (ha, hb) in result_for hp (fn (hd2, c2) =>
              let val h = assume (decodes (pair vs (element hp)) vl)
                  val e = same_tree (two (hs, hp)) (M.tree [] (one zero))
                        (#computes (pair_decoded (hs, hp) ((hd1, TE.raw c1), (hd2, TE.raw c2)) (Leaf l_, Pair (ha, hb))), h)
              in impI (concl h) (raa (eq vl zero) (notE (allInE one_is_no_list hl) (sym e))) end) end))
      in allInI s trees (allInI t trees (allInI (V "l") lists (impI (concl l_) th))) end
    val (y1, l1) = (V "y1", V "l1")
    fun parts_form (x, t, l) (y, l') = conjs [eq l (pair y l'), decodes x y, decodes t l']
    fun some_parts (x, t, l) = ex_in y1 names (ex_in l1 lists (parts_form (x, t, l) (Var y1, Var l1)))
    val pair_begins_with_name =          (* ((a, b), t) decodes to the list l: l = (y1, l1), (a, b) decodes to y1 and t to l1 *)
      let
        val hp = two (ha, hb)
        val h = assume (decodes (pair (element hp) vt) vl)
        val goal = some_parts (element hp, vt, vl)
        val th = result_for hp (fn (hd1, c1) => result_for ht (fn (hd2, c2) =>
          let
            val r = pair_decoded (hp, ht) ((hd1, TE.raw c1), (hd2, TE.raw c2)) (Pair (ha, hb), Leaf (assume (T.leaf vt)))
            val e = same_tree (two (hp, ht)) (#result r) (#computes r, h)                                  (* (d1, d2) = l *)
            val (d1, d2) = (element hd1, element hd2)
            val sets = [member_set hd1, member_set hd2]
            (* for l' = l: a case for each form of l' *)
            fun claim l' = imp (eq (pair d1 d2) l') (some_parts (element hp, vt, l'))
            fun from_name (hy, hl') =
              let val l' = pair (element hy) (element hl')
                  val k = assume (eq (pair d1 d2) l')
                  val (e1, e2) = pair_parts (sets @ [member_set hy, member_set hl']) k
                  val th = andIs [refl l', move (decodes (element hp)) e1 c1, move (decodes vt) e2 c2]
              in impI (concl k) (exInI y1 (ex_in l1 lists (parts_form (element hp, vt, l') (Var y1, Var l1))) hy
                   (exInI l1 (parts_form (element hp, vt, l') (element hy, Var l1)) hl' th)) end
            val by_forms = list_induction claim
              (impI (eq (pair d1 d2) zero) (raa (some_parts (element hp, vt, zero)) (nonempty sets (assume (eq (pair d1 d2) zero)))))
              (fn (hy, hl', _) => from_name (hy, hl'))
          in impE (allInE by_forms hl) e end))
      in List.foldr (fn ((x, t), th) => allInI x t th) (impI (concl h) th) [(a, trees), (b, trees), (t, trees), (V "l", lists)] end

    (* ---- recursion along a list ----
       A result for a list l is a tree w with phi l w. qs: the typed theorems of the fixed inputs, each with |- it is a tree; q: the tree of these inputs.
       silent: typed variables that only the statement has.
       base: |- some j in programs. for all qs, if premises, j gives for q a result for the empty list.
       step: |- some k in programs. for all qs, codes x2 and z2 of a list l2 and a name y2, and results v2 for l2, k gives for ((q, (z2, x2)), v2) a
       result for (y2, l2); step_program makes it, from the runs of qs and of z2, x2, v2. list_program makes both.
       |- some p in programs. for all qs, x2 in trees and l2 in name_lists, if premises and x2 decodes to l2, p gives for (q, x2) a result for l2 *)
    val step_vars as [x2, z2, y2, l2, v2] = List.map V ["x2", "z2", "y2", "l2", "v2"]
    val [vx2, vz2, vy2, vl2, vv2] = List.map Var step_vars
    val [hx2, hz2, hy2, hl2, hv2] = List.map assume [is_tree vx2, is_tree vz2, mem vy2 names, mem vl2 lists, is_tree vv2]
    fun typed_of (qs : (thm * thm) list) = List.map #1 qs
    fun trees_of (qs : (thm * thm) list) = List.map #2 qs
    fun tuple_of qs = tuple (List.map element (typed_of qs))
    fun tuple_tree_of qs = M.tree (trees_of qs) (tuple_of qs)
    val decoded_x = assume (decodes vx2 vl2) val decoded_z = assume (decodes vz2 vy2)
    fun step_premises phi = [concl decoded_x, concl decoded_z, phi vl2 vv2]
    fun base_program (qs, silent) premises phi body = program_on (typed_of qs @ silent) (trees_of qs) premises (tuple_of qs) (phi zero) body
    fun step_program (qs, silent) premises phi body =
      program_on (typed_of qs @ silent @ [hx2, hz2, hy2, hl2, hv2]) (trees_of qs @ [hz2, hx2, hv2]) (premises @ step_premises phi)
        (pair (pair (tuple_of qs) (pair vz2 vx2)) vv2) (phi (pair vy2 vl2)) (fn (hi, rs) => fn done =>
          let val n = length rs - 3 in body (hi, List.take (rs, n), (List.nth (rs, n), List.nth (rs, n + 1), List.nth (rs, n + 2))) done end)
    fun along_lists (qs, silent) premises phi base step = members (base, fn (hj, j_law) => members (step, fn (hk, k_law) =>
      let
        val hq = tuple_tree_of qs
        val typed = typed_of qs @ silent
        val facts = List.map assume premises
        (* the two programs of the recursion on trees *)
        fun first_run (ht : thm) j_run = let val hi = two (hq, ht) in j_run hi (left hi (input hi) (hq, ht)) end
        fun step_run (hs, ht, r1, r2) side (j_run, k_run) =
          let
            val (h_st, h_r) = (two (hs, ht), two (r1, r2))
            val h_q = two (hq, h_st)
            val hw = two (h_q, h_r)
            val r_whole = left hw (input hw) (h_q, h_r)
            val r_st = right hw r_whole (hq, h_st)
            val r_v = right hw (right hw (input hw) (h_q, h_r)) (r1, r2)
          in choose hw (left hw r_st (hs, ht)) (j_run hw (left hw r_whole (hq, h_st)), k_run hw (both hw r_whole r_v)) side end
        fun guess h hi r = guessed hi r h
        val (g1, g2, g3, g4) = case List.map (fn _ => assume (is_tree (Var (fresh ())))) [1, 2, 3, 4] of [a, b, c, d] => (a, b, c, d) | _ => wrong "along_lists"
        val jp = #program (first_run g1 (guess hj))
        val kp = #program (step_run (g1, g2, g3, g4) (Leaf (assume (T.leaf (element g1)))) (guess hj, guess hk))
        val hp = T.program 6 [jp, kp]
        val p = element hp
        val q = element hq
        fun claim x = all_in l2 lists (imp (decodes x vl2) (gives_w p (pair q x) (phi vl2)))
        fun enter x body = let val h = assume (decodes x vl2) in allInI l2 lists (impI (concl h) (body h)) end
        fun give x l (hy, c, h) = gives_result p (pair q x) (phi l) (hy, c, h)
        val base_result = all_law j_law typed facts                                     (* what j gives for q *)
        fun known_run h (hy, c) hi r = after hi r (h, hy, c)
        fun empty_from x e c_of = members (base_result, fn (hy, h) =>                    (* the list is empty, by |- l2 = ∅ *)
              move (fn l => gives_w p (pair q x) (phi l)) (sym e) (give x zero (hy, c_of (hy, andE1 h), andE2 h)))
        fun on_leaf hx l_ = enter (element hx) (fn h =>
              empty_from (element hx) (impEs (at_all leaf_is_empty_list [hx, hl2]) [l_, h])
                (fn (hy, c) => recursion_at_leaf (jp, kp) (hq, hx) l_ (hy, #computes (first_run hx (known_run hj (hy, c))))))
        fun on_pair (hs, ht) ih =
          with_total hp (two (hq, hs)) (fn (r1, c1) =>
            let
              fun first_leaf l_ = enter (pair (element hs) (element ht)) (fn h => with_total hp (two (hq, ht)) (fn (r2, c2) =>
                    empty_from (pair (element hs) (element ht)) (impEs (at_all first_leaf_is_empty_list [hs, ht, hl2]) [l_, h])
                      (fn (hy, c) => recursion_at_pair (jp, kp) (hq, hs, ht) (r1, c1) (r2, c2)
                         (hy, #computes (step_run (hs, ht, r1, r2) (Leaf l_) (known_run hj (hy, c), guess hk))))))
              fun first_pair (ha, hb) =
                let val hs' = two (ha, hb) val x = pair (element hs') (element ht)
                in with_total hp (two (hq, hs')) (fn (r1, c1) => enter x (fn h =>
                     members (impE (at_all pair_begins_with_name [ha, hb, ht, hl2]) h, fn (hy, th) => members (th, fn (hl1, th) => case parts 3 th of
                       [e, dz, dx] => members (impE (at_all ih [hl1]) dx, fn (r2, h2) =>
                         members (all_law k_law (typed @ [ht, hs', hy, hl1, r2]) (facts @ [dx, dz, andE2 h2]), fn (hw, h3) =>
                           let
                             val c = #computes (step_run (hs', ht, r1, r2) (Pair (ha, hb)) (guess hj, known_run hk (hw, andE1 h3)))
                             val c' = recursion_at_pair (jp, kp) (hq, hs', ht) (r1, c1) (r2, andE1 h2) (hw, c)
                           in move (fn l => gives_w p (pair q x) (phi l)) (sym e) (give x (pair (element hy) (element hl1)) (hw, c', andE2 h3)) end))
                     | _ => wrong "along_lists")))) end
            in T.by_tree_cases (fn s => claim (pair s (element ht))) hs first_leaf first_pair end)
        val total = M.tree_induction (x2, claim) (on_leaf h0 T.zero_leaf) (on_leaf (M.tree [] (one zero)) T.one_leaf)
              (fn ((hs, _), (ht, ih)) => on_pair (hs, ht) ih)
        val th = impE (at_all total [hx2, hl2]) decoded_x
        val typed_ = typed @ [hx2, hl2]
        val premises_ = premises @ [concl decoded_x]
      in exInI (V "k") (D.typed_all typed_ (imps premises_ (gives_w (Var (V "k")) (pair q vx2) (phi vl2)))) hp (all_trees typed_ (impIs premises_ th)) end))
    fun list_program inputs premises phi base step =
      along_lists inputs premises phi (base_program inputs premises phi base) (step_program inputs premises phi step)
  end
end;
