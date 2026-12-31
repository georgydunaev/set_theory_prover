(* program/mktds/mktds_tree_order.ML: trees compared by their numbers. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   isBelow(s, t): the tree s has a smaller number than the tree t. A part is below the whole, and a pair grows with its parts. below finds
   such a proof for two given trees. *)
use "mktds/mktds_arithmetic_numbers.ML";
structure MKTDSTreeOrder =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    val [k, l, m, n] = List.map V ["k", "l", "m", "n"]
    val [vk, vl, vm, vn] = List.map Var [k, l, m, n]
    open E.Numbers
    val (has, trees) = (M.has, M.trees)
    val p0 = A.pa_zero
    val code_pair = M.code_pair
    fun sides th = case concl th of Node (_, _, [_, Node (_, _, [s, t])]) => (s, t) | _ => raise MKTDS "sides"
    fun tr u = mem u trees
    fun square u = times u u
    fun sum us = List.foldr (fn (u, v) => plus u v) (List.last us) (List.take (us, length us - 1))
  in
    (* ---- sums ----
       The number of a pair (a, b) is s * s + a + 2 for the sum s = a + b. A larger sum gives a larger number, whatever happens to a:
       s * s + a + 2 is less than (s + S(x)) * (s + S(x)) + (a + more) + 2, and square_by(more, s, x) is the difference, less 1. *)
    fun square_by (more, s, x) = sum [times s (succ x), times s (succ x), times x (succ x), x, more]
    val square_grows =
      let val hs = List.map closed_ [a, b, c, d]
          fun f (s, a) = succ (succ (plus (square s) a))
      in L.law [a, b, c, d] [] (L.calculate hs (plus (f (vc, va)) (succ (square_by (vb, vc, vd)))) (f (plus vc (succ vd), plus va vb))) end
    (* the number of (a, b) is less than that of (a', b'), from PA |- (a + b) + S(x) = a' + b' and PA |- a + more = a' *)
    fun larger_sum hs (a, b, more, x) (sums, firsts) =
      let val s = plus a b
      in L.chain hs [L.law_at square_grows hs [a, more, s, x] [],
                     L.rewritten hs [sums, firsts] (succ (succ (plus (square (plus s (succ x))) (plus a more))))] end
    (* a larger first part, or a larger second part: a + S(l) = c, or b + S(l) = c *)
    fun first_grows_by (a, b, l) = square_by (succ l, plus a b, l)
    fun second_grows_by (a, b, l) = square_by (p0, plus a b, l)
    val [first_grows, second_grows] =
      let
        val hs = List.map closed_ [a, b, c, l]
        fun law e whole more firsts = L.law [a, b, c, l] [concl e] (larger_sum hs (va, vb, more, vl)
              (L.chain hs [L.calculate hs (plus (plus va vb) (succ vl)) whole, L.rewritten hs [e] whole], firsts))
        val (e1, e2) = (assume (is (plus va (succ vl)) vc), assume (is (plus vb (succ vl)) vc))
      in [law e1 (plus (plus va (succ vl)) vb) (succ vl) e1, law e2 (plus va (plus vb (succ vl))) p0 (L.calculate hs (plus va p0) va)] end
    (* a + a + S(l) = c: the number of (a, a) is less than that of (c, d) *)
    fun doubled_by (a, d, l) = square_by (plus a (succ l), plus a a, plus l d)
    val doubled_grows =
      let
        val hs = List.map closed_ [a, c, d, l]
        val twice = plus (plus va va) (succ vl)
        val e = assume (is twice vc)
        val (x, more) = (plus vl vd, plus va (succ vl))
      in L.law [a, c, d, l] [concl e] (larger_sum hs (va, va, more, x)
           (L.chain hs [L.calculate hs (plus (plus va va) (succ x)) (plus twice vd), L.rewritten hs [e] (plus twice vd)],
            L.chain hs [L.calculate hs (plus va more) twice, e])) end
    (* the number of a pair is greater than those of its parts *)
    val first_by = succ (square (plus va vb))
    val first_below = let val hs = [closed_ a, closed_ b] in L.law [a, b] [] (L.calculate hs (plus va (succ first_by)) (code_pair va vb)) end
    fun has_difference u v = ex_in l closed_terms (is (plus u (succ vl)) v)
    fun difference hs (u, v) w e = exInI l (is (plus u (succ vl)) v) (L.closed hs w) e
    (* for all b, by the cases b = 0 and b = S(k); p(b) is a formula "some l in closed_terms ..." about closed terms *)
    fun by_number xs f g (zero_by, succ_by) =
      let
        val base = List.map closed_ xs
        val th = MKTDSArithmeticDivisibility.numeral_cases b (fn u => has_difference (f u) (g u))
          (let val hs = base in difference hs (f p0, g p0) zero_by (L.calculate hs (plus (f p0) (succ zero_by)) (g p0)) end)
          (fn h => let val k = A.element h val hs = number_closed h :: base val w = succ_by k val u = succ k
                   in difference hs (f u, g u) w (L.calculate hs (plus (f u) (succ w)) (g u)) end)
      in List.foldr (fn (x, th) => allInI x closed_terms th) th xs end
    (* b < (a, b): for b = S(k) the square of a + b has b as a part *)
    val second_below = by_number [a] (fn b => b) (fn b => code_pair va b)
      (plus (times va va) (succ va), fn k => sum [times va va, times va (succ k), times va (succ k), times k (succ k), succ va])
    (* v + v < (v, w), and w + w < (v, w) *)
    val double_first = by_number [a] (fn b => plus b b) (fn b => code_pair b va)
      (plus (times va va) (succ p0), fn k => sum [times va va, times va (succ k), times va (succ k), times k (succ k), succ p0])
    val double_second = by_number [a] (fn b => plus b b) (fn b => code_pair va b)
      (plus (times va va) (succ va), fn k => sum [times va va, times va (succ k), times va (succ k), times k k, va, p0])

    (* ---- trees ---- *)
    val () = define_form ("isLess", ["u", "v"], has_difference vu vv)
    fun less u v = sy "isLess" [u, v]
    val (t, vt) = (V "t", Var (V "t"))
    val () = define_form ("isBelow", ["s", "t"], ex_in m numerals (ex_in n numerals (conjs [mem vs trees, mem vt trees, has vs vm, has vt vn, less vm vn])))
    fun below_ s t = sy "isBelow" [s, t]
    (* A numbered tree is a triple of |- m in numerals, |- has t m and |- t in trees. k gets one for a tree *)
    fun with_number ht k = members (allInE M.trees_have_numbers ht, fn (hm, h) => k (hm, h, ht))
    (* of the pair of two trees with numbers: k gets its number k and |- PA proves code_pair m n = k *)
    fun with_pair ((hm, h1, hs_), (hn, h2, ht)) k_ =
      let
        val (s, m) = M.ends h1
        val (t, n) = M.ends h2
        val hs = [number_closed hm, number_closed hn]
      in members (allInE E.closed_terms_have_values (L.closed hs (code_pair m n)), fn (hk, e) =>
           k_ ((hk, M.clause 2 (pair (pair s t) (A.element hk)) (List.map A.member_set [hs_, ht, hm, hn, hk]) [s, t, m, n, A.element hk] [h1, h2, hk, e],
                M.tree [hs_, ht] (pair s t)), e)) end
    (* |- isBelow(s, t), from numbers m and n, PA |- u = m, PA |- v = n, and some difference of u and v *)
    fun below_by hs ((hm, h1, hs_), e1) ((hn, h2, ht), e2) d = members (d, fn (hl, e) =>
      let
        val (s, m) = M.ends h1
        val (t, n) = M.ends h2
        val l' = A.element hl
        val hs = hl :: number_closed hm :: number_closed hn :: hs
        val u = #1 (sides e1)
        val th = L.chain hs [L.symmetric hs (L.rewritten hs [e1] (plus u (succ l'))), e, e2]
        val le = close_def_with [l] (less m n) (exInI l (is (plus m (succ vl)) n) hl th)
      in close_def_with [V "m", V "n"] (below_ s t) (exInI (V "m") (ex_in (V "n") numerals (conjs [mem s trees, mem t trees, has s vm, has t vn, less vm vn])) hm
           (exInI (V "n") (conjs [mem s trees, mem t trees, has s m, has t vn, less m vn]) hn (andIs [hs_, ht, h1, h2, le]))) end)
    (* k gets the numbers of s and t, and |- m + S(l) = n *)
    fun with_below th k = members (open_def_with [m, n] th, fn (hm, th) => members (th, fn (hn, th) =>
      let val [hs_, ht, h1, h2, d] = parts 5 th in members (open_def_with [l] d, fn (hl, e) => k ((hm, h1, hs_), (hn, h2, ht), (hl, e))) end))
    (* a tree has one number: |- m = n *)
    fun same_number (hm, h1, ht) (hn, h2, _) =
      let val (t, m) = M.ends h1 val (_, n) = M.ends h2
          val sets = List.map A.member_set [ht, hm, hn]
          val one_ = impE (at_with sets [t, m] M.number_is_unique) h1
      in impE (iffE1 (impE (at_with sets [t, n] one_) h2)) (refl t) end
    val [hs_, ht, hu, hv] = List.map (fn v => assume (mem v trees)) [vs, vt, vu, vv]
    fun closed_numbers ps = List.map (number_closed o #1) ps
    fun self hs h = L.reflexive hs h
    fun apply law hs us ths = L.law_at law hs us ths
    val first_part_is_below = allInI s trees (allInI t trees (with_number hs_ (fn p => with_number ht (fn q => with_pair (p, q) (fn (r1, e) =>
      let val hs = closed_numbers [p, q] val (m, n) = (A.element (#1 p), A.element (#1 q))
      in below_by hs (p, self hs m) (r1, e)
           (difference hs (m, code_pair m n) (put [] m a (put [] n b first_by)) (apply first_below hs [m, n] [])) end)))))
    val second_part_is_below = allInI s trees (allInI t trees (with_number hs_ (fn p => with_number ht (fn q => with_pair (p, q) (fn (r1, e) =>
      let val hs = closed_numbers [p, q] val (m, n) = (A.element (#1 p), A.element (#1 q))
      in below_by hs (q, self hs n) (r1, e) (allInE (L.law_at second_below hs [m] []) (#1 q)) end)))))
    val below_is_transitive =
      let val (h1, h2) = (assume (below_ vs vt), assume (below_ vt vu))
      in allIs [s, t, u] (impIs [concl h1, concl h2] (with_below h1 (fn (p, q, (hl, e1)) => with_below h2 (fn (q', r', (hr, e2)) =>
           let
             val hs = hl :: hr :: closed_numbers [p, q, q', r']
             val (m, n, n', k, l1, l2) = (A.element (#1 p), A.element (#1 q), A.element (#1 q'), A.element (#1 r'), A.element hl, A.element hr)
             val e1' = move (fn w => is (plus m (succ l1)) w) (same_number q q') e1
             val w = succ (plus l1 l2)
             val th = L.chain hs [L.calculate hs (plus m (succ w)) (plus (plus m (succ l1)) (succ l2)), L.rewritten hs [e1'] (plus (plus m (succ l1)) (succ l2)), e2]
           in below_by hs (p, self hs m) (r', self hs k) (difference hs (m, k) w th) end)))) end
    (* a pair grows with its first part (s < u), with its second part (t < v), and so with both *)
    val pairs_grow =
      let
        val (h1, h2) = (assume (below_ vs vu), assume (below_ vt vv))
        (* the changed part is the second one, or the first one; fixed: |- the other part is a tree *)
        fun grow second h fixed = with_below h (fn (p, p', (hl, e)) => with_number fixed (fn q =>
          let
            fun ordered p = if second then (q, p) else (p, q)
            val number = A.element o #1
            fun code p = let val (p1, p2) = ordered p in code_pair (number p1) (number p2) end
          in with_pair (ordered p) (fn (r1, e1) => with_pair (ordered p') (fn (r2, e2) =>
               let
                 val hs = hl :: closed_numbers [p, p', q]
                 val (m, n) = (number (#1 (ordered p)), number (#2 (ordered p)))
                 val l' = A.element hl
                 val (law, by_) = if second then (second_grows, second_grows_by) else (first_grows, first_grows_by)
               in below_by hs (r1, e1) (r2, e2) (difference hs (code p, code p') (by_ (m, n, l')) (apply law hs [m, n, number p', l'] [e])) end)) end))
        val (first, second) = (grow false h1, grow true h2)
        val both = with_below h1 (fn (_, (_, _, hu), _) => with_below h2 (fn ((_, _, ht), _, _) =>
          impEs (at_with [] [pair vs vt, pair vu vt, pair vu vv] below_is_transitive) [first ht, second hu]))
      in {both = allIs [s, t, u, v] (impIs [concl h1, concl h2] both), first = allIs [s, u] (allInI t trees (impI (concl h1) (first ht))),
          second = allIs [t, v] (allInI s trees (impI (concl h2) (second hs_)))} end

    (* ---- a pair below another whose first part has room for two ----
       For trees v, w, a and x, where x = v or x is below v: (v, x) is below ((v, w), a). In the same way for w in place of v.
       (v, v) is below ((v, w), a), because v + v is less than the number of (v, w); and if x is below v, (v, x) is below (v, v). *)
    val doubled_pairs =
      let
        val [hv, hw, ha] = List.map (fn v => assume (mem v trees)) [vv, Var (V "w"), va]
        fun make second =
          let
            val (one_, other) = if second then (hw, hv) else (hv, hw)
            val u = A.element one_
            val m = A.element o #1
            val same = with_number one_ (fn pu => with_number other (fn po => with_number ha (fn pa => with_pair (pu, pu) (fn (r1, e) =>
              with_pair (if second then (po, pu) else (pu, po)) (fn (r2, e') => with_pair (r2, pa) (fn (r3, e'') =>
                let val hs = closed_numbers [pu, po, pa, r2]
                in members (allInE (L.law_at (if second then double_second else double_first) hs [m po] []) (#1 pu), fn (hl, d) =>
                     let val hs = hl :: hs val l' = A.element hl
                     in below_by hs (r1, e) (r3, e'') (difference hs (code_pair (m pu) (m pu), code_pair (m r2) (m pa)) (doubled_by (m pu, m pa, l'))
                          (apply doubled_grows hs [m pu, m r2, m pa, l'] [L.chain hs [d, e']])) end) end))))))
            val h = assume (below_ vx u)
            val whole = (case concl same of Node (_, _, [_, whole]) => whole | _ => raise MKTDS "doubled_pairs")
            val smaller = impEs (at_with [] [pair u vx, pair u u, whole] below_is_transitive)
                            [impE (allInE (at_with [] [vx, u] (#second pairs_grow)) one_) h, same]
            fun for_trees th = allInI v trees (allInI (V "w") trees (allInI a trees th))
          in (for_trees same, for_trees (allI x (impI (concl h) smaller))) end
      in {first = make false, second = make true} end

    (* ---- 0 and {0} ---- *)
    val sign_one = one zero
    val (number_0, number_1) = ((E.zero_numeral, M.clause 0 (pair zero p0) [] [] [], M.tree [] zero),
                                (E.succ_numeral E.zero_numeral, M.clause 1 (pair sign_one (succ p0)) [] [] [], M.tree [] sign_one))
    val zero_below_one = let val e = L.reflexive [] in below_by [] (number_0, e p0) (number_1, e (succ p0)) (difference [] (p0, succ p0) p0 (L.calculate [] (plus p0 (succ p0)) (succ p0))) end
    fun constant_below (p, u, more) = allInI s trees (allInI t trees (with_number hs_ (fn q => with_number ht (fn q' => with_pair (q, q') (fn (r1, e) =>
      let
        val hs = closed_numbers [q, q']
        val (m, n) = (A.element (#1 q), A.element (#1 q'))
        val w = more (plus (square (plus m n)) m)
      in below_by hs (p, self hs u) (r1, e) (difference hs (u, code_pair m n) w (L.calculate hs (plus u (succ w)) (code_pair m n))) end)))))
    val zero_below_pairs = constant_below (number_0, p0, succ)
    val one_below_pairs = constant_below (number_1, succ p0, fn u => u)

    (* ---- the search ----
       below ts hyps (s, t): SOME (|- isBelow(s, t)) or NONE; ts: |- u in trees for the parts, hyps: known theorems isBelow *)
    fun has_variables u = case u of Var _ => true | Node (_, _, us) => List.exists has_variables us | _ => true
    fun turned (s, s', e) (t, t', e') th =       (* from s' below t': s below t, for |- s = s' and |- t = t' *)
      move (fn w => below_ s w) (sym e') (move (fn w => below_ w t') (sym e) th)
    fun view u =         (* (u', |- u = u'), where u' is a pair, if it can be *)
      case u of
        Node ("pair", _, _) => (u, refl u)
      | Node ("empty_class", _, _) => (u, refl u)
      | Node ("singleton", _, [Node ("singleton", _, [t])]) => (pair t t, sym (M.doubled t))
      | Node ("singleton", _, _) => (u, refl u)
      | Node (_, [], us) => let val def = unfold (body_variables u) u val (v, e) = view (definiens def) in (v, trans def e) end
      | _ => (u, refl u)
    fun joined (s, t, u) (first, second) = case (first, second) of       (* s <= t and t <= u, not both equations: NONE stands for = *)
        (NONE, th) => valOf th | (th, NONE) => valOf th
      | (SOME th1, SOME th2) => impEs (at_with [] [s, t, u] below_is_transitive) [th1, th2]
    (* |- u in trees, from the theorems ts. [WHY] one lemma for each symbol: M.tree opens the definitions again at each use, and that made up most
       of the time of the search *)
    val tree_lemmas = ref [] : (string * thm) list ref
    fun tree_from ts u =
      case List.find (fn h => A.element h = u) ts of
        SOME h => h
      | NONE => (case u of
          Node ("singleton", _, _) => M.tree ts u
        | Node (f, [], us) =>
            let
              val n = length us
              val xs = List.take (List.map V ["p", "q", "p'", "q'"], n)
              val key = f ^ Int.toString n
              val th = case List.find (fn (g, _) => g = key) (!tree_lemmas) of
                  SOME (_, th) => th
                | NONE =>
                    let val hs = List.map (fn x => assume (mem (Var x) trees)) xs
                        val th = L.renamed (List.foldr (fn (x, th) => allInI x trees th) (M.tree hs (Node (f, [], List.map Var xs))) xs)
                    in (tree_lemmas := (key, th) :: !tree_lemmas; th) end
            in List.foldl (fn (u, th) => allInE th (tree_from ts u)) th us end
        | _ => M.tree ts u)
    fun at_trees ts th us = List.foldl (fn (u, th) => allInE th (tree_from ts u)) th us
    (* The pairs that a comparison opens, looked for without proofs first. [WHY] a branch that fails late would else have built theorems in vain. *)
    fun shape u = case u of
        Node ("pair", _, _) => u | Node ("empty_class", _, _) => u
      | Node ("singleton", _, [Node ("singleton", _, [t])]) => pair t t | Node ("singleton", _, _) => u
      | Node (_, [], us) => shape (definiens (unfold (body_variables u) u))
      | _ => u
    (* [WHY] a table of the answers: the same two trees are compared again on many branches, which made the search exponential *)
    val answers = ref [] : (((expr * expr) list * expr * expr) * bool) list ref
    fun can_most hyps (s, t) = s = t orelse can hyps (s, t)
    and can hyps (s, t) =
      case List.find (fn ((hs, s', t'), _) => s' = s andalso t' = t andalso hs = hyps) (!answers) of
        SOME (_, b) => b
      | NONE => let val b = look hyps (s, t) in (answers := ((hyps, s, t), b) :: !answers; b) end
    and look hyps (s, t) =
      s <> t andalso not (has_variables s andalso not (has_variables t)) andalso
        (List.exists (fn (s', r) => s' = s andalso can_most (List.filter (fn h => h <> (s', r)) hyps) (r, t)) hyps orelse
         (case shape t of
            Node ("pair", _, [c, d]) =>
              can_most hyps (s, c) orelse can_most hyps (s, d) orelse
                (case shape s of
                   Node ("pair", _, [a, b]) => (a, b) <> (c, d) andalso can_most hyps (a, c) andalso can_most hyps (b, d)
                 | Node ("empty_class", _, _) => true | Node ("singleton", _, _) => true | _ => false)
          | Node ("singleton", _, _) => s = zero
          | _ => false))
    fun facts_of hyps = List.map (fn h => case concl h of Node (_, _, [s, t]) => (s, t) | _ => raise MKTDS "below") hyps
    (* the proof, along the way that the search finds *)
    fun at_most ts hyps (s, t) = if s = t then NONE else SOME (prove_below ts hyps (s, t))
    and prove_below ts hyps (s, t) =
      let
        val known = facts_of hyps
        fun without h = List.filter (fn h' => concl h' <> concl h) hyps
        fun usable h = case concl h of Node (_, _, [s', r]) => s' = s andalso can_most (facts_of (without h)) (r, t) | _ => false
      in case List.find usable hyps of
          SOME h => (case concl h of
            Node (_, _, [_, r]) => joined (s, r, t) (SOME h, at_most ts (without h) (r, t)) | _ => raise MKTDS "prove_below")
        | NONE =>
            let val (t', e') = view t
            in case t' of
                Node ("pair", _, [c, d]) =>
                  let
                    fun by_part (part, th) = move (fn w => below_ s w) (sym e') (joined (s, part, t') (at_most ts hyps (s, part), SOME (at_trees ts th [c, d])))
                  in if can_most known (s, c) then by_part (c, first_part_is_below)
                     else if can_most known (s, d) then by_part (d, second_part_is_below)
                     else
                       let
                         val (s', e) = view s
                         val th = case s' of
                             Node ("pair", _, [a, b]) => (case (at_most ts hyps (a, c), at_most ts hyps (b, d)) of
                                 (SOME h1, NONE) => impE (allInE (at_with [] [a, c] (#first pairs_grow)) (tree_from ts b)) h1
                               | (NONE, SOME h2) => impE (allInE (at_with [] [b, d] (#second pairs_grow)) (tree_from ts a)) h2
                               | (SOME h1, SOME h2) => impEs (at_with [] [a, b, c, d] (#both pairs_grow)) [h1, h2]
                               | _ => raise MKTDS "prove_below")
                           | Node ("empty_class", _, _) => at_trees ts zero_below_pairs [c, d]
                           | Node ("singleton", _, _) => at_trees ts one_below_pairs [c, d]
                           | _ => raise MKTDS "prove_below"
                       in turned (s, s', e) (t, t', e') th end end
              | _ => zero_below_one end
      end
    fun below ts hyps (s, t) = (answers := []; if can (facts_of hyps) (s, t) then SOME (prove_below ts hyps (s, t)) else NONE)

    (* ---- parts of trees ---- *)
    val parts_are_trees =
      let
        val [p, q] = List.map V ["p", "q"]      (* a and b are bound in the clauses *)
        val [vp, vq] = List.map Var [p, q]
        fun says u = all_sets [p, q] (imp (eq u (pair vp vq)) (conj (tr vp) (tr vq)))
        val [sa, sb] = List.map (assume o set) [vp, vq]
        fun none u no = allSetIs [p, q] (let val e = eq u (pair vp vq) in impI e (raa (conj (tr vp) (tr vq)) (no (assume e))) end)
        val at0 = none zero (fn e => notE (impE (at_with [sa, sb] [vp, vq] MKTDSSetFacts.pair_is_not_empty) sa) (sym e))
        val at1 = none (one zero) (fn e => notE (at_with [sa, sb] [vp, vq] M.pair_is_not_one) (sym e))
        fun at2 [(h1, _), (h2, _)] =
              let val u = pair (A.element h1) (A.element h2)
                  val e = eq u (pair vp vq)
                  val (e1, e2) = pair_parts (sa :: sb :: List.map A.member_set [h1, h2]) (assume e)
              in allSetIs [p, q] (impI e (andI2 (move tr e1 h1) (move tr e2 h2))) end
          | at2 _ = raise MKTDS "parts_are_trees"
        val th = MKTDSArithmeticBounds.least_induction ("isTreeClosed", trees) says [fn _ => at0, fn _ => at1, at2]
        val h = assume (tr (pair va vb))
        val sets = List.map (assume o set) [va, vb]
      in allSetIs [a, b] (impI (concl h) (impE (at_with sets [va, vb] (allInE th h)) (refl (pair va vb)))) end
    (* the trees that a tree is built from: |- u in trees for the variables and other parts without a definition *)
    fun tree_parts sets h =
      let val u = A.element h
      in if not (has_variables u) then [] else case u of
          Node ("pair", _, [s, t]) =>
            let val th = impE (at_with (List.map (is_set sets) [s, t]) [s, t] parts_are_trees) h in tree_parts sets (andE1 th) @ tree_parts sets (andE2 th) end
        | Var _ => [h]
        | _ => let val (u', e) = view u in if u' = u then [h] else tree_parts sets (move tr e h) end end
  end
end;
