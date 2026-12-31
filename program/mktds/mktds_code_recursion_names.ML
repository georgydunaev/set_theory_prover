(* program/mktds/mktds_code_recursion_names.ML: one program gives for a code of an object expression a code of a list with the names of all its variables.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_code_recursion.ML.dev.md. *)
use "mktds/mktds_code_recursion.ML";
use "mktds/mktds_code_recursion_expressions.ML";
structure MKTDSCodeNames =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSCodeCases
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeEncodings
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSTreePrograms
    structure T = MKTDSTruthProgramStatements
    val (element, member_set, trees, programs) = (A.element, A.member_set, M.trees, P.programs)
    val (object_names, name_lists, names_in, expressions) = (T.object_names, T.name_lists, T.names_in, T.expressions)
    fun wrong s = raise MKTDS ("code_names: " ^ s)
    val renamed = MKTDSArithmeticLaws.renamed
    val h0 = M.tree [] zero
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    val [l, m, n, w, l1, l2, l3, x1, x2] = List.map V ["l", "m", "n", "w", "l1", "l2", "l3", "x1", "x2"]
    val [vl, vm, vn, vw, vl1, vl2, vl3, vx1, vx2] = List.map Var [l, m, n, w, l1, l2, l3, x1, x2]
    val occurrences = sy "name_occurrences" []
    val codes_over = Fr.codes_over
  in
    (* ---- lists of names ---- *)
    val hy = assume (mem vy object_names)
    val hl = assume (mem vl name_lists)
    val no_names = A.in_least (zero, name_lists) (is_set [] zero) (fn (cs, _) => hd cs)
    fun more_names (hy, hl) = let val u = pair (element hy) (element hl)
      in A.in_least (u, name_lists) (is_set (List.map member_set [hy, hl]) u) (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift hl)) end
    fun name_tree hy = M.name_tree (MKTDSVariableLists.name_of_listed hy)
    val lists_are_trees = K.least_induction ("isNameListClosed", name_lists) (fn u => is_tree u)
      [fn _ => h0, fn [(hy, _), (_, SOME h)] => two (name_tree hy, h) | _ => wrong "lists_are_trees"]
    fun list_tree hl = allInE lists_are_trees hl

    (* (z, l) is in name_occurrences *)
    fun occurs z l = mem (pair z l) occurrences
    fun first_occurs (hy, hl) = let val (y, l) = (element hy, element hl) val u = pair y (pair y l)
      in A.in_least (u, occurrences) (is_set (List.map member_set [hy, hl]) u) (fn (cs, _) => allInE (allInE (hd cs) hy) hl) end
    (* |- z is in (y, l), from |- y in the names and |- z is in l *)
    fun later_occurs sets (hy, h) =
      let val (z, l) = case element h of Node (_, _, [z, l]) => (z, l) | _ => wrong "later_occurs"
          val u = pair z (pair (element hy) l) val sets = member_set hy :: sets
      in A.in_least (u, occurrences) (is_set sets u) (fn (cs, lift) =>
           impE (at_with (List.map (is_set sets) [z, l]) [z, l] (allInE (List.last cs) hy)) (lift h)) end
    (* |- all u in name_occurrences. q(u), from first: q(y, (y, l)) for members hy, hl, and later: q(y, (z, l)) for a member hz, from |- (y, l) occurs
       and |- q(y, l) *)
    fun by_occurrence q first later =
      let
        val body = conj (mem vw occurrences) (q vw)
        val k = class w body
        val goal = sy "isOccurrenceClosed" [k]
        val ys = body_variables goal
        fun into_ sets own th = impEs (class_intro w body (element own)) [is_set sets (element own), andI2 own th]
        val (p1, p2) = case definiens (unfold ys goal) of Node (_, _, [p1, p2]) => (p1, p2) | _ => wrong "by_occurrence"
        val c1 = case p1 of Node (_, [y0], [k1, Node (_, [l0], [k2, _])]) =>
              let val (hy, hl) = (assume (mem (Var y0) k1), assume (mem (Var l0) k2))
              in allInI y0 k1 (allInI l0 k2 (into_ (List.map member_set [hy, hl]) (first_occurs (hy, hl)) (first (hy, hl)))) end
          | _ => wrong "first"
        fun sets_in (Node ("AllSet", [y], [p])) use = allSetI y (sets_in p (fn hs => use (assume (set (Var y)) :: hs)))
          | sets_in p use = use [] p
        val c2 = case p2 of Node (_, [z0], [k1, p]) =>
              let val hz = assume (mem (Var z0) k1)
              in allInI z0 k1 (sets_in p (fn sets => fn p => case p of
                   Node (_, _, [h, _]) =>
                     let val h' = assume h val own = impE (class_elim w body (element h')) h'
                     in impI h (into_ (member_set hz :: sets) (later_occurs sets (hz, andE1 own)) (later sets hz (andE1 own, andE2 own))) end
                 | _ => wrong "later")) end
          | _ => wrong "later"
        val closed_ = close_def_with ys goal (andI2 c1 c2)
      in fn h => andE2 (impE (class_elim w body (element h)) (A.least_in h closed_)) end
    val sets_zyl as [sz_, _, sl_] = List.map (assume o set) [vz, vy, vl]
    val [z', y', l'] = List.map V ["@z", "@y", "@l"] val vars' as [vars_z, vars_y, vars_l] = List.map Var [z', y', l']
    val sets' = List.map (assume o set) vars'
    val occurrences_are_found =       (* all sets z, y, l: if z is in (y, l), then z = y or z is in l *)
      let
        fun says w = all_sets [z', y', l'] (imp (eq w (pair vars_z (pair vars_y vars_l))) (disj (eq vars_z vars_y) (occurs vars_z vars_l)))
        fun shown sets own f =          (* f gets |- z' = z, |- y' = y and |- l' = l *)
          let val e = assume (eq (element own) (pair vars_z (pair vars_y vars_l)))
              val (e1, e') = pair_parts (sets' @ sets) e val (e2, e3) = pair_parts (sets' @ sets) e'
          in allSetIs [z', y', l'] (impI (concl e) (f (e1, e2, e3))) end
        fun first (hy, hl) = shown (List.map member_set [hy, hl]) (first_occurs (hy, hl)) (fn (e1, e2, _) => orI1 (occurs vars_z vars_l) (trans (sym e1) e2))
        fun later sets hz (own, _) = shown (member_set hz :: sets) (later_occurs sets (hz, own)) (fn (e1, _, e3) =>
              let val l0 = case element own of Node (_, _, [_, l0]) => l0 | _ => wrong "found"
              in orI2 (eq vars_z vars_y) (move (fn w => occurs vars_z w) e3 (move (fn w => occurs w l0) e1 own)) end)
        val h = assume (occurs vz (pair vy vl))
      in allSetIs [z, y, l] (impI (concl h) (impE (at_with sets_zyl [vz, vy, vl] (by_occurrence says first later h)) (refl (element h)))) end
    fun is_name_in h = case element h of             (* |- z in names_in_list(l), from |- z occurs in l *)
        Node (_, _, [z, l]) => (fn sz => A.into_class (z, names_in l) sz (fn _ => h)) | _ => wrong "is_name_in"
    fun included l l' f = close_def_with [x] (sub (names_in l) (names_in l')) (allInI x (names_in l)
          (let val h = assume (mem vx (names_in l)) in is_name_in (f (member_set h) (A.out_of h)) (member_set h) end))
    fun contains l l' = sub (names_in l) (names_in l')
    fun up s h = allInE (open_def s) h
    fun up_occurs s sz h = A.out_of (up s (is_name_in h sz))
    val includes_itself = fn l => included l l (fn _ => fn h => h)
    fun includes_more hy sl = let val (y, l) = (element hy, set_name sl) in included l (pair y l) (fn sz => fn h => later_occurs [sz, sl] (hy, h)) end
    fun chained l l' s1 s2 = included l l' (fn sz => fn h => up_occurs s2 sz (up_occurs s1 sz h))
    (* |- (y, l) has at most the names of (y, l'), from the same for l and l' *)
    fun longer_included hy (hl, hl') s =
      let val (y, l, l') = (element hy, element hl, element hl')
          val sets as [_, _, sl'] = List.map member_set [hy, hl, hl']
      in included (pair y l) (pair y l') (fn sz => fn h => orE2 (impE (at_with (sz :: sets) [case element h of Node (_, _, [z, _]) => z | _ =>
          vx, y, l] occurrences_are_found) h)
           (let val e = assume (eq vx y) in move (fn w => occurs w (pair y l')) (sym e) (first_occurs (hy, hl')) end)
           (later_occurs [sz, sl'] (hy, up_occurs s sz (assume (occurs vx l))))) end

    val nothing_occurs =        (* no z is in the empty list *)
      let
        fun says w = all_sets [z', l'] (imp (eq w (pair vars_z vars_l)) (neg (eq vars_l zero)))
        val sets_ = [hd sets', List.last sets']
        fun shown sets own =
          let val e = assume (eq (element own) (pair vars_z vars_l)) val e2 = #2 (pair_parts (sets_ @ sets) e) val e0 = assume (eq vars_l zero)
              val (y0, l0) = case left_side e2 of Node (_, _, [y0, l0]) => (y0, l0) | _ => wrong "nothing_occurs"
          in allSetIs [z', l'] (impI (concl e) (notI (concl e0) (P.not_empty sets (y0, l0) (trans e2 e0)))) end
        fun first (hy, hl) = shown (List.map member_set [hy, hl]) (first_occurs (hy, hl))
        fun later sets hz (own, _) = shown (member_set hz :: sets) (later_occurs sets (hz, own))
        val h = assume (occurs vz zero)
        val th = notE (impE (at_with [sz_, is_set [] zero] [vz, zero] (by_occurrence says first later h)) (refl (element h))) (refl zero)
      in allSetI z (impI (concl h) th) end
    fun nothing_is_in sz h = impE (allSetE nothing_occurs sz) h

    (* ---- codes of lists: one program puts two lists together ---- *)
    val pair_decodes =          (* codes (s1, s2) of a and t of b give the code ((s1, s2), t) of (a, b) *)
      let
        val [s1, s2, t] = List.map V ["s1", "s2", "t"]
        val hs as [h1, h2, ht, ha, hb] = List.map (assume o is_tree) [Var s1, Var s2, Var t, va, vb]
        val (k1, k2) = (assume (decodes (pair (Var s1) (Var s2)) va), assume (decodes (Var t) vb))
        val d = C.decode_pair (two (h1, h2), ht) ((ha, C.raw k1), (hb, C.raw k2)) (Pair (h1, h2), Leaf (assume (P.leaf (Var t))))
      in all_trees hs (impIs [concl k1, concl k2] (C.decoded (#computes d))) end
    fun a_list w q = ex_in l3 name_lists (conj (decodes w vl3) (q vl3))
    fun list_intro w q (hl, d, h) = exInI l3 (conj (decodes w vl3) (q vl3)) hl (andI2 d h)
    fun with_list h use = members (h, fn (hl, h) => use (hl, andE1 h, andE2 h))
    fun joined (l1, l2) l = conj (contains l1 l) (contains l2 l)
    fun joins j (x1, x2, l1, l2) = gives_w j (pair x2 x1) (fn w => a_list w (joined (l1, l2)))
    (* some j in programs. for all codes x1 of a list l1 and x2 of l2, j gives for (x2, x1) a code of a list with the names of both *)
    val lists_are_joined =
      let
        fun input_tree (hu, hs, ht, h1, h2) = two (two (hu, two (hs, ht)), two (h1, h2))
        fun step_run (hu, hs, ht, h1, h2) side =
          let val hi = input_tree (hu, hs, ht, h1, h2)
              val r = input hi
              val (h_ust, h_st, h_w) = (two (hu, two (hs, ht)), two (hs, ht), two (h1, h2))
              val r1 = left hi r (h_ust, h_w)
              val rs = left hi (right hi r1 (hu, h_st)) (hs, ht)
          in choose hi rs (left hi r1 (hu, h_st), both hi rs (right hi (right hi r (h_ust, h_w)) (h1, h2))) side end
        val hs5 = List.map (assume o is_tree o Var o V) ["@u", "@s", "@t", "@w1", "@w2"]
        val second = #program (step_run (case hs5 of [a, b, c, d, e] => (a, b, c, d, e) | _ => wrong "hs5") (Leaf (assume (P.leaf (Var (V "@s"))))))
        val both_ = (left_, second)
        val j_ = P.program 6 [left_, second]
        val vj = Var (V "j")
        fun claim l1 = all_in x1 trees (all_in x2 trees (all_in l2 name_lists (imps [decodes vx1 l1, decodes vx2 vl2] (joins (element j_) (vx1, vx2, l1,
            vl2)))))
        val [h1, h2] = List.map (assume o is_tree) [vx1, vx2] val hl2 = assume (mem vl2 name_lists)
        fun at_list hl1 prove =
          let val (d1, d2) = (assume (decodes vx1 (element hl1)), assume (decodes vx2 vl2))
          in allInI x1 trees (allInI x2 trees (allInI l2 name_lists (impIs [concl d1, concl d2] (prove (d1, d2))))) end
        fun total_ ht use = with_total j_ (two (h2, ht)) use
        fun step_result (hs, ht) (ha, ca) (hb, cb) side = let val r = step_run (h2, hs, ht, ha, hb) side
              val () = if program_of r = element second then () else wrong "another program"
          in (#result r, recursion_at_pair both_ (h2, hs, ht) (ha, ca) (hb, cb) (#result r, #computes r)) end
        val of_empty = at_list no_names (fn (d1, d2) =>
          let
            fun give z (hw, c) = gives_result (element j_) (pair vx2 z) (fn w => a_list w (joined (zero, vl2))) (hw, c, list_intro vx2 (joined (zero, vl2))
                  (hl2, d2, andI2 (included zero vl2 (fn sz => fn h => raa (occurs vx vl2) (nothing_is_in sz h))) (includes_itself vl2)))
            fun goal z = joins (element j_) (z, vx2, zero, vl2)
            fun at_pair (hs, ht) l = total_ hs (fn r1 => total_ ht (fn r2 => give (pair (element hs) (element ht)) (step_result (hs, ht) r1 r2 (Leaf l))))
          in impE (P.by_tree_cases (fn z => imp (decodes z zero) (goal z)) h1
               (fn l => impI (concl d1) (give vx1 (h2, recursion_at_leaf both_ (h2, h1) l (h2, #computes (left (two (h2, h1)) (input (two (h2, h1))) (h2,
                   h1))))))
               (fn (hs, ht) => impE (P.by_tree_cases (fn s => imp (is_tree s) (imp (decodes (pair s (element ht)) zero) (goal (pair s (element ht))))) hs
                    (fn l => impI (concl hs) (impI (decodes (pair (element hs) (element ht)) zero) (at_pair (hs, ht) l)))
                    (fn (ha, hb) => let val z = pair (pair (element ha) (element hb)) (element ht) val d = assume (decodes z zero)
                       in impI (is_tree (pair (element ha) (element hb))) (impI (concl d) (raa (goal z) (with_trees 2 (impE (allInE (renamed code_of_zero)
                           (two (two (ha, hb), ht))) d) (fn hs => fn th =>
                            case (hs, parts 4 th) of
                              ([hk, _], c :: l :: _) =>
                                let val e = unique (List.map member_set [left_, two (two (ha, hb), ht), hk, two (ha, hb)]) (c, left_of (two (ha, hb), ht))
                                in P.leaf_is_no_pair (List.map member_set [ha, hb]) l e end
                            | _ => wrong "of_empty")))) end)) hs)) d1 end)
        fun of_more (hy, hl, ih) =
          let val ty = name_tree hy val tl = list_tree hl val hl' = more_names (hy, hl) val y0 = element hy
          in at_list hl' (fn (d1, d2) => with_trees 3 (impE (at_typed code_of_pair [h1, ty, tl]) d1) (fn hs => fn th => case (hs, parts 3 th) of
               ([ha, hb, ht], [e, k1, k2]) =>
                 members (impEs (at_typed ih [ht, h2, hl2]) [k2, d2], fn (hw, k) => with_list (andE2 k) (fn (hl3, d3, both_names) => total_ (two (ha,
                     hb)) (fn r1 =>
                   let
                     val hs = two (ha, hb)
                     val (hr, c) = step_result (hs, ht) r1 (hw, andE1 k) (Pair (ha, hb))
                     val hl3' = more_names (hy, hl3)
                     val d = impEs (at_typed pair_decodes [ha, hb, hw, ty, list_tree hl3]) [k1, d3]
                     val s1 = longer_included hy (hl, hl3) (andE1 both_names)
                     val s2 = chained vl2 (element hl3') (andE2 both_names) (includes_more hy (member_set hl3))
                     val q = joined (element hl', vl2)
                   in gives_result (element j_) (pair vx2 vx1) (fn w => a_list w q) (hr, move (fn z => computes (element j_) (pair vx2 z) (element hr))
                       (sym e) c,
                        list_intro (element hr) q (hl3', d, andI2 s1 s2)) end)))
             | _ => wrong "of_more")) end
        val th = K.least_induction ("isNameListClosed", name_lists) claim
              [fn _ => of_empty, fn [(hy, _), (hl, SOME ih)] => of_more (hy, hl, ih) | _ => wrong "lists_are_joined"]
        val hl1 = assume (mem vl1 name_lists)
        fun text j = all_in l1 name_lists (all_in x1 trees (all_in x2 trees (all_in l2 name_lists (imps [decodes vx1 vl1, decodes vx2 vl2] (joins j (vx1,
            vx2, vl1, vl2))))))
      in exInI (V "j") (text vj) j_ (allInI l1 name_lists (allInE th hl1)) end

    (* ---- the programs for the symbols ----
       The recursion gives a program the readings (z, (a, q)) of the parts, where z is a code of a and q the quotation of a, and the results r for them. *)
    val encoding_program =      (* some q in programs. for a tree e that decodes to t, q gives for (∅, e) a code of t that is a pair *)
      let
        val names_ = List.map V ["@r1", "@q1", "@r2", "@q2"]
        val hs as [hr1, hq1, hr2, hq2] = List.map (assume o is_tree o Var) names_
        val hx = two (hr1, hr2)
        val [k1, k2] = [assume (C.encodes (element hr1) (element hq1)), assume (C.encodes (element hr2) (element hq2))]
        val r = input hx
        val th = gives_result (program_of r) (element hx) (fn w => C.encodes w (pair (element hq1) (element hq2))) (#result r, #computes r, C.pair_of k1 k2)
      in C.along_trees C.encodes (C.code_tree C.zero_code, C.zero_code) (C.code_tree C.one_code, C.one_code)
           (exInI (V "j") (C.pair_step C.encodes (Var (V "j"))) (#program r) (all_trees hs (impIs [concl k1, concl k2] th))) end
    (* |- (w, r) decodes to (y, l), from |- w is a pair and a code of y, and |- r decodes to l *)
    fun longer_code k (hr, tl, d) = case C.parts_of k of
        [_, ty, some, dw] => members (some, fn (ha, h) => members (h, fn (hb, e) =>
          let val (w, y, r, l) = (C.code_of k, C.value_of k, element hr, element tl)
              val th = impEs (at_typed pair_decodes [ha, hb, hr, ty, tl]) [move (fn w => decodes w y) e dw, d]
          in move (fn w => decodes (pair w r) (pair y l)) (sym e) th end))
      | _ => wrong "longer_code"
    val typed_ = List.map (fn x => assume (is_tree (Var (V x))))
    val [u_, z1, a1, q1, r1, z2, a2, q2, r2] = typed_ ["u", "z", "a", "q", "r", "z'", "b", "q'", "s"]
    val (hl1, hl2) = (assume (mem vl1 name_lists), assume (mem vl2 name_lists))
    fun reading_of (z, a, q) = pair (element z) (pair (element a) (element q))
    fun code_fact (z, t) = assume (decodes (element z) (element t))
    fun with_encoding hi (hq, law) (r : run) (ha, d) use =          (* use gets the run of a code of a that is a pair, and |- it is one *)
      members (impE (at_typed law [#result r, ha]) d, fn (hw, k) => use (after hi (both hi (constant hi h0) r) (hq, hw, andE1 k), andE2 k))
    val name_program =          (* for (u, (z, (y, q))) with a code z of y a code of the list (y, ∅) *)
      members (encoding_program, fn (hq, law) => let val law = renamed law val d = code_fact (z1, a1) in
        exists_program [u_, z1, a1, q1] [concl d] (pair (element u_) (reading_of (z1, a1, q1))) (fn w => decodes w (pair (element a1) zero)) (fn (hi, rs) =>
            fn done =>
          with_encoding hi (hq, law) (List.nth (rs, 1)) (a1, d) (fn (rw, k) =>
            done (both hi rw (constant hi h0), longer_code k (h0, h0, C.decoded (C.leaf_decoded h0 P.zero_leaf))))) end)
    val same_program =          (* for (u, ((z, (a, q)), r)) the result r *)
      exists_program [u_, z1, a1, q1, r1] [] (pair (element u_) (pair (reading_of (z1, a1, q1)) (element r1))) (fn w => eq w (element r1)) (fn (_, rs) =>
          fn done =>
        done (List.last rs, refl (element r1)))
    val empty_program = exists_program [u_] [] (element u_) (fn w => decodes w zero) (fn (hi, _) => fn done => done (constant hi h0,
        C.decoded (C.leaf_decoded h0 P.zero_leaf)))
    val two_program =           (* for (u, ((reading of a, r), (reading of b, s))) with codes r and s of lists a code of a list with the names of both *)
      members (lists_are_joined, fn (hj, law) =>
        let val law = renamed law val (d1, d2) = (code_fact (r1, hl1), code_fact (r2, hl2))
            val input_ = pair (element u_) (pair (pair (reading_of (z1, a1, q1)) (element r1)) (pair (reading_of (z2, a2, q2)) (element r2)))
        in exists_program [u_, z1, a1, q1, r1, z2, a2, q2, r2, hl1, hl2] [concl d1, concl d2] input_ (fn w => a_list w (joined (vl1, vl2))) (fn (hi, rs) =>
            fn done =>
             run_program hi (hj, law) (both hi (List.nth (rs, 8)) (List.nth (rs, 4))) [hl1, r1, r2, hl2] [d1, d2] done) end)
    val binder_program =        (* for (u, (reading of b, (reading of a, r))) with codes z of b and r of a list l a code of the list (b, l) *)
      members (encoding_program, fn (hq, law) =>
        let val law = renamed law val (d1, d2) = (code_fact (z1, a1), code_fact (r1, hl1))
            val input_ = pair (element u_) (pair (reading_of (z1, a1, q1)) (pair (reading_of (z2, a2, q2)) (element r1)))
        in exists_program [u_, z1, a1, q1, z2, a2, q2, r1, hl1] [concl d1, concl d2] input_ (fn w => decodes w (pair (element a1) vl1)) (fn (hi, rs) =>
            fn done =>
             with_encoding hi (hq, law) (List.nth (rs, 1)) (a1, d1) (fn (rw, k) =>
               done (both hi rw (List.nth (rs, 7)), longer_code k (r1, list_tree hl1, d2)))) end)

    (* ---- the names of an expression ---- *)
    val expressions_are_trees = K.least_induction ("isObjectExpressionClosed", expressions) is_tree
      (let fun two_ f [(_, SOME h), (_, SOME k)] = M.tree [h, k] (sy f [element h, element k]) | two_ _ _ = wrong "expressions_are_trees"
       in [fn [(hy, _)] => M.tree [name_tree hy] (A.variable (element hy)) | _ => wrong "variable", fn _ => M.tree [] A.pa_zero, fn _ => M.tree [] code_bot,
           fn [(_, SOME h)] => M.tree [h] (A.succ (element h)) | _ => wrong "successor"] @ List.map (fn (_, f) => two_ f) T.two_symbols @
          [fn [(hy, _), (_, SOME h)] => M.tree [name_tree hy, h] (A.forall (element hy) (element h)) | _ => wrong "for all"] end)
    fun expression_tree h = allInE expressions_are_trees h
    (* |- u in codes_over(names in l), from this for its parts and |- y in the names in l; other symbols are opened *)
    fun over hs l u =
      let val n = names_in l
          fun name y = case List.find (fn h => concl h = mem y n) hs of SOME h => h | NONE => wrong "over"
      in case List.find (fn h => concl h = mem u (codes_over n)) hs of
          SOME h => h
        | NONE => (case u of
              Node ("code_var", _, [y]) => Fr.over_clause n 0 u [name y]
            | Node ("code_const", _, [y]) => Fr.over_clause n 1 u [MKTDSArithmeticSearch.name [] y]
            | Node ("code_app", _, [a, b]) => Fr.over_clause n 2 u [over hs l a, over hs l b]
            | Node ("code_bind", _, [y, a]) => Fr.over_clause n 3 u [name y, over hs l a]
            | Node _ => let val e = unfold (body_variables u) u in move (fn w => mem w (codes_over n)) (sym e) (over hs l (definiens e)) end
            | _ => wrong "over") end
    fun over_more s h = case (concl s, concl h) of          (* from |- the names in l are in l', and |- u in codes_over(names in l) *)
        (Node (_, _, [m, n]), _) => allInE (impE (at_with [] [m, n] (renamed Fr.codes_over_more)) s) h | _ => wrong "over_more"
    fun lists w c = sy "isNameListOf" [w, c]
    fun lists_body w c l = conj (decodes w l) (T.uses_only (c, l))
    fun lists_intro (w, c) (hl, d, h) = close_def_with [l] (lists w c) (exInI l (lists_body w c vl) hl (andI2 d h))
    fun with_names h use = members (open_def h, fn (hl, h) => use (hl, andE1 h, andE2 h))
    val names_are_listed =
      members (name_program, fn (j0, law0) => members (empty_program, fn (j1, law1) => members (same_program, fn (j2, law2) =>
      members (two_program, fn (j3, law3) => members (binder_program, fn (j8, law8) =>
      members (at_typed MKTDSCodeRecursion.formula_recursion [j0, j1, j2, j3, j3, j3, j1, j3, j8], fn (hp, rec_) =>
        let
          val [law0, law1, law2, law3, law8] = List.map renamed [law0, law1, law2, law3, law8]
          val p_ = element hp
          val facts = List.map (renamed o open_def) (parts 9 (open_def rec_))
          val hx = assume (is_tree vx)
          fun gives c x = gives_w p_ (pair zero x) (fn w => lists w c)
          fun claim c = all_in x trees (imp (decodes vx c) (gives c vx))
          fun at_expression c prove = let val d = assume (decodes vx c) in allInI x trees (impI (concl d) (prove d)) end
          fun done c (hw, cw) (hl, d, h) = gives_result p_ (pair zero vx) (fn w => lists w c) (hw, cw, lists_intro (element hw, c) (hl, d, h))
          (* the results for a part: use gets |- r in trees, |- p gives r, |- l in name_lists, |- r decodes to l, |- the part is over l *)
          fun with_part ih (hz, d) use = members (impE (at_typed ih [hz]) d, fn (hr, k) => with_names (andE2 k) (fn (hl, d, h) => use (hr, andE1 k, hl, d, h)))
          fun quote h = C.quotation_tree h
          fun of_variable [(hy, _)] = let val c = A.variable (element hy) val ty = name_tree hy in at_expression c (fn d =>
                members (impE (at_typed (List.nth (facts, 0)) [h0, hx, ty]) d, fn (hz, k) =>
                members (impE (at_typed law0 [h0, hz, ty, quote ty]) (andE1 k), fn (hw, kw) =>
                  let val hl' = more_names (hy, no_names)
                      val l' = element hl'
                      val own = is_name_in (first_occurs (hy, no_names)) (member_set hy)
                  in done c (hw, impE (at_typed (andE2 k) [hw]) (andE1 kw)) (hl', andE2 kw, over [own] l' c) end))) end
            | of_variable _ = wrong "of_variable"
          fun of_constant i c _ = at_expression c (fn d => members (at_typed law1 [h0], fn (hw, kw) =>
                done c (hw, impE (at_typed (impE (at_typed (List.nth (facts, i)) [h0, hx]) d) [hw]) (andE1 kw)) (no_names, andE2 kw, over [] zero c)))
          fun of_next [(ha, SOME ih)] = let val c = A.succ (element ha) val ta = expression_tree ha in at_expression c (fn d =>
                members (impE (at_typed (List.nth (facts, 2)) [h0, hx, ta]) d, fn (hy, k) => with_part ih (hy, andE1 k) (fn (hr, cr, hl, dr, h) =>
                members (at_typed law2 [h0, hy, ta, quote ta, hr], fn (hw, kw) =>
                  let val cw = move (fn w => computes (element j2) (pair zero (pair (T.reading (element hy, element ha)) (element hr))) w) (andE2 kw) (andE1 kw)
                  in done c (hr, impEs (at_typed (andE2 k) [hr, hr]) [cr, cw]) (hl, dr, over [h] (element hl) c) end)))) end
            | of_next _ = wrong "of_next"
          fun of_two i f [(ha, SOME iha), (hb, SOME ihb)] =
                let val c = sy f [element ha, element hb] val (ta, tb) = (expression_tree ha, expression_tree hb)
                in at_expression c (fn d => members (open_def (impE (at_typed (List.nth (facts, i)) [h0, hx, ta, tb]) d), fn (hy, k) => members (k, fn (hz,
                    k) =>
                  let val [dy, dz, law] = parts 3 k
                  in with_part iha (hy, dy) (fn (hr, cr, hl1, dr, h1) => with_part ihb (hz, dz) (fn (hs, cs, hl2, ds, h2) =>
                     members (impEs (at_typed law3 [h0, hy, ta, quote ta, hr, hz, tb, quote tb, hs, hl1, hl2]) [dr, ds], fn (hw, kw) =>
                       with_list (andE2 kw) (fn (hl3, dw, both_) =>
                         done c (hw, impEs (at_typed law [hr, hs, hw]) [cr, cs, andE1 kw])
                           (hl3, dw, over [over_more (andE1 both_) h1, over_more (andE2 both_) h2] (element hl3) c))))) end))) end
            | of_two _ _ _ = wrong "of_two"
          fun of_all [(hb, _), (ha, SOME ih)] =
                let val c = A.forall (element hb) (element ha) val (tb, ta) = (name_tree hb, expression_tree ha)
                in at_expression c (fn d => members (impE (at_typed (List.nth (facts, 8)) [h0, hx, tb, ta]) d, fn (hz, k) => members (k, fn (hy, k) =>
                  let val [dz, dy, law] = parts 3 k
                  in with_part ih (hy, dy) (fn (hr, cr, hl, dr, h) =>
                     members (impEs (at_typed law8 [h0, hz, tb, quote tb, hy, ta, quote ta, hr, hl]) [dz, dr], fn (hw, kw) =>
                       let val hl' = more_names (hb, hl)
                           val own = is_name_in (first_occurs (hb, hl)) (member_set hb)
                       in done c (hw, impEs (at_typed law [hr, hw]) [cr, andE1 kw])
                            (hl', andE2 kw, over [own, over_more (includes_more hb (member_set hl)) h] (element hl') c) end)) end))) end
            | of_all _ = wrong "of_all"
          val all_ = renamed (K.least_induction ("isObjectExpressionClosed", expressions) claim
                ([of_variable, of_constant 1 A.pa_zero, of_constant 6 code_bot, of_next] @
                 ListPair.map (fn (i, (_, f)) => of_two i f) ([3, 4, 5, 7], T.two_symbols) @ [of_all]))
          val hc = assume (mem vc expressions)
          val d = assume (decodes vx vc)
        in exists_program [hx, hc] [concl d] vx (fn w => lists w vc) (fn (hi, _) => fn done_ =>
             run_program hi (hp, impE (at_typed all_ [hc, hx]) d) (both hi (constant hi h0) (input hi)) [] [] done_) end))))))
  end
end;
