(* program/mktds/mktds_arithmetic_model.ML: coded Peano arithmetic is consistent. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md.

   The standard model: the numbers are the members of omega, with + and * defined by recursion. meaning(c, s) is the value of the code c
   at the assignment s. It is defined for all sets c, because the axioms of PA speak of all sets. Each axiom is true at each assignment,
   modus ponens keeps this, and code_bot is not true. *)
use "mktds/mktds_theory_towers.ML";
use "mktds/mktds_substitution_values.ML";
structure MKTDSArithmeticModel =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure S = MKTDSSelectorProofs
    structure T = MKTDSTruthClasses
    structure W = MKTDSTheoryTowers
    structure V = MKTDSSubstitutionValues
    val [e, i, j, k, m, n, q, t, w] = List.map V ["e", "i", "j", "k", "m", "n", "q", "t", "w"]
    val [ve, vi, vj, vk, vm, vn, vq, vt, vw] = List.map Var [e, i, j, k, m, n, q, t, w]
    val omega = W.omega
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    fun set_of h = A.member_set h
    fun trans_class k = sy "isTransClass" [k]
    (* u in {w | p}, the class given by itself or by the name that a definition gives it *)
    fun out th = case concl th of
        Node ("In", _, [u, Node ("Class", [w], [p])]) => impE (class_elim w p u) th | _ => A.out_of th
    fun into (u, t) su prove = case t of
        Node ("Class", [w], [p]) => impEs (class_intro w p u) [su, prove (put [] u w p)] | _ => A.into_class (u, t) su prove
    (* |- t = u from  h: z in t |- z in u  and the converse *)
    fun same_class t u f g =
      let
        val b = V "@e"
        fun way (t, u, f) = let val z = fresh () val h = mem (Var z) t in allI b (allE (Var b) (allI z (impI h (f (assume h))))) end
      in impEs (at [t, u] extensional) [way (t, u, f), way (u, t, g)] end
    fun set_name th = case concl th of Node (_, _, [u]) => u | _ => raise MKTDS "set_name"
    fun below t u f = let val z = fresh () in close_def_with [z] (sub t u) (allInI z t (f (assume (mem (Var z) t)))) end
    fun by_sub hs h = allInE (open_def hs) h
    (* k is transitive: from c in k and d in c, d in k *)
    fun by_trans hk hc hd = by_sub (allInE (open_def hk) hc) hd
    fun transitive t f = let val z = fresh () in close_def_with [z] (trans_class t) (allInI z t (below (Var z) t (f (assume (mem (Var z) t))))) end
    (* |- goal from facts, with the witnesses ws of its outer quantifiers "for some" *)
    fun give facts ws goal = case (goal, ws) of
        (Node ("Ex", [y], [p]), w :: ws) => exI y p w (give facts ws (put [] w y p))
      | (Node ("ExIn", [y], [t, p]), w :: ws) => exInI y p (by facts (mem w t)) (give facts ws (put [] w y p))
      | _ => by facts goal
    (* |- goal, from a proof of its member i *)
    fun choose i prove goal = case goal of
        Node ("Or", _, ps) => MKTDSDeduction.into i ps (prove (List.nth (ps, i - 1))) | _ => raise MKTDS "choose"
  in
    (* ---- classes of pairs as functions ----
       row(r, a) is the class of all z with (a, z) in r. So a class of pairs is a function whose values are classes: graph x t is the
       function that takes a set x to the class t. *)
    val () = define_term ("row", ["r", "a"], class z (mem (pair va vz) vr))
    fun row r a = sy "row" [r, a]
    fun row2 r a b = row (row r a) b
    val inner = V "@z"
    fun graph x t = pairs_with x inner (mem (Var inner) t)
    (* what holds for a new variable that is a set holds for s: the terms put in are caught by no binder of a graph *)
    fun for_new sets s f =
      let val r = fresh () in allSetE (allSetI r (f (assume (set (Var r))) (Var r))) (is_set sets s) end
    (* |- row(g, s) = t[s/x], for g = graph x t *)
    fun row_of sets (x, t) s0 = for_new sets s0 (fn hs => fn s =>
      let
        val sets = [hs]
        val spec = (x, inner, mem (Var inner) t)
        val g = graph x t
        val value = put [] s x t
        fun pairs h = in_pairs (set_of h :: sets) spec (s, A.element h)
      in same_class (row g s) value (fn h => impE (#2 (pairs h)) (out h))
           (fn h => into (A.element h, row g s) (set_of h) (fn _ => impE (#1 (pairs h)) h)) end)
    (* the same for a name g of graph x t *)
    fun own_names g = case g of
        Node (s, _, _) => (case List.find (fn d => #name d = s) (definitions ()) of
          SOME d => List.map (fn MV y => V y | y => y) (auxiliary d) | NONE => raise MKTDS "own_names") | _ => raise MKTDS "own_names"
    fun named_row sets g (x, t) s =
      let val def = unfold (own_names g) g
          val th = row_of sets (x, t) s
      in if definiens def = graph x t then trans (cong (fn u => row u s) def) th else raise MKTDS "named_row" end
    fun named_row2 sets g (x, y, t) (r0, s0) = for_new sets r0 (fn hr => fn r => for_new sets s0 (fn hs => fn s =>
      let val th = named_row [hr] g (x, graph y t) r
      in trans (cong (fn u => row u s) th) (row_of [hs] (y, put [] r x t) s) end))

    (* ---- induction on the elements of sets ---- *)
    (* If a set is in c whenever all its elements are, then every set is in c: by regularity. *)
    val element_induction =
      let
        val step = all_set x (imp (sub vx vc) (mem vx vc))
        val (hs, sx, no) = (assume step, assume (set vx), assume (neg (mem vx vc)))
        val bad = class z (neg (mem vz vc))
        val x_bad = into (vx, bad) sx (fn _ => no)
        val minimal = impE (allE bad (axiom "regularity" none)) (exI (V "u") (mem (Var (V "u")) bad) vx x_bad)
        val absurd = obtain minimal (fn (u, hu) =>
          let
            val u = Var u
            val none_in = andE2 hu
            val v = fresh ()
            val inside = close_def_with [v] (sub u vc) (allInI v u
              (let val hv = assume (mem (Var v) u)
               in raa_not (mem (Var v) vc) (notE none_in (exI x (conj (mem vx u) (mem vx bad)) (Var v)
                    (andI2 hv (into (Var v, bad) (set_of hv) assume)))) end))
          in notE (out (andE1 hu)) (impE (allSetE hs (set_of (andE1 hu))) inside) end)
      in allI c (impI step (allSetI x (raa_not (mem vx vc) absurd))) end
    (* The same, where the parts of a set may lie deeper: x is in c if it is included in a transitive class w that is included in c. *)
    val part_induction =
      let
        val step = all_set x (all w (imps [trans_class vw, sub vx vw, sub vw vc] (mem vx vc)))
        val hs = assume step
        fun body z = ex w (conjs [trans_class vw, sub vw vc, mem z vw])
        val good = class z (body vz)
        fun enter h1 h2 h3 = case (concl h1, concl h3) of
            (Node (_, _, [u]), Node (_, _, [z, _])) => into (z, good) (set_of h3) (fn _ => exI w (conjs [trans_class vw, sub vw vc, mem z vw]) u (andIs [h1, h2, h3]))
          | _ => raise MKTDS "enter"
        fun used h f = obtain (out h) (fn (_, h) => let val [h1, h2, h3] = parts 3 h in f (h1, h2, h3) end)
        val good_trans = transitive good (fn hz => fn hy => used hz (fn (h1, h2, h3) => enter h1 h2 (by_trans h1 h3 hy)))
        val good_in = below good vc (fn hz => used hz (fn (_, h2, h3) => by_sub h2 h3))
        val sx = assume (set vx)
        val hx = assume (sub vx good)
        val x_in = impEs (at_with [sx] [vx, good] hs) [good_trans, hx, good_in]
        val larger = class z (disj (mem vz good) (eq vz vx))
        fun in_larger h = into (A.element h, larger) (set_of h) (by [h])
        val larger_trans = transitive larger (fn hz => fn hy => orE2 (out hz)
          (in_larger (by_trans good_trans (assume (mem (A.element hz) good)) hy))
          (in_larger (by_sub hx (move (mem (A.element hy)) (assume (eq (A.element hz) vx)) hy))))
        val larger_in = below larger vc (fn hz => orE2 (out hz) (by_sub good_in (assume (mem (A.element hz) good)))
          (move (fn u => mem u vc) (sym (assume (eq (A.element hz) vx))) x_in))
        val own = into (vx, larger) sx (by [refl vx])
        val every = impE (allE good element_induction) (allSetI x (impI (sub vx good) (enter larger_trans larger_in own)))
      in allI c (impI step (allSetI x (by_sub good_in (allSetE every sx)))) end

    (* ---- definition by recursion ----
       step(t, c, s) is a class that depends only on the values row2 t d of the elements d of c, and of what lies deeper in c.
       same makes |- step(t, c, s) = step(t', c, s) from |- isTransClass(k), |- c included in k and equations for the d in k.
       The result: the defined terms rows and value(c, s), and |- value(c, s) = step(rows, c, s) for all sets c and s.
       An attempt is a class t of values that obeys the equation on a transitive class k. Two attempts have the same values. *)
    type use = {trans : thm, sub : thm, agree : thm -> thm -> thm, sets : thm list}
    fun recursion {rows, value, attempt} step same =
      let
        val () = define_form (attempt, ["t", "k"], conj (trans_class vk) (all_in c vk (all_set s (eq (row2 vt vc vs) (step (vt, vc, vs))))))
        fun tries t k = sy attempt [t, k]
        fun some_try (c, s, z) (k, t) = conjs [tries t k, mem c k, mem z (row2 t c s)]
        val () = define_term (value, ["c", "s"], class z (ex k (ex t (some_try (vc, vs, vz) (vk, vt)))))
        fun value_ c s = sy value [c, s]
        val () = define_term (rows, [], graph c (graph s (value_ vc vs)))
        val g = sy rows []
        fun value_row sets (c', s') = named_row2 sets g (c, s, value_ vc vs) (c', s')            (* |- row2 g c s = value(c, s) *)
        fun try_parts h = let val th = open_def h in (andE1 th, fn hc => fn ss => allSetE (allInE (andE2 th) hc) ss) end
        (* two attempts have the same value at c *)
        val [h1, h2] = List.map assume [tries vt vk, tries vq vj]
        val ((k_trans, k_eq), (j_trans, j_eq)) = (try_parts h1, try_parts h2)
        val unique =
          let
            fun p x = imps [mem x vk, mem x vj] (all_set s (eq (row2 vt x vs) (row2 vq x vs)))
            val agree = class x (p vx)
            val [sx, w1, w2, w3, x1, x2, ss] = List.map assume [set vx, trans_class vw, sub vx vw, sub vw agree, mem vx vk, mem vx vj, set vs]
            val common = class z (conjs [mem vz vw, mem vz vk, mem vz vj])
            fun in_common a b c = into (A.element a, common) (set_of a) (by [a, b, c])
            val common_trans = transitive common (fn hz => fn hy =>
              let val [a, b, c] = parts 3 (out hz) in in_common (by_trans w1 a hy) (by_trans k_trans b hy) (by_trans j_trans c hy) end)
            val inside = below vx common (fn h => in_common (by_sub w2 h) (by_trans k_trans x1 h) (by_trans j_trans x2 h))
            fun at_part hd ss' = let val [a, b, c] = parts 3 (out hd) in allSetE (impEs (out (by_sub w3 a)) [b, c]) ss' end
            val same_step = same {trans = common_trans, sub = inside, agree = at_part, sets = [sx, ss]} (vt, vq, vx, vs)
            val th = trans (k_eq x1 ss) (trans same_step (sym (j_eq x2 ss)))
            val member = into (vx, agree) sx (fn _ => impIs [mem vx vk, mem vx vj] (allSetI s th))
            val every = impE (allE agree part_induction) (allSetI x (allI w (impIs (List.map concl [w1, w2, w3]) member)))
          in allIs [t, k, q, j] (allSetI x (impIs (List.map concl [h1, h2]) (out (allSetE every sx)))) end
        (* the value at c is that of each attempt *)
        fun value_is h hc ss =
          let
            val (t, k) = case concl h of Node (_, _, [t, k]) => (t, k) | _ => raise MKTDS "value_is"
            val (c, s) = (A.element hc, case concl ss of Node (_, _, [s]) => s | _ => raise MKTDS "value_is")
            val sc = set_of hc
            fun forth hz = obtain (out hz) (fn (k', th) => obtain th (fn (t', th) =>
              let val [a, b, m] = parts 3 th
                  val e = allSetE (impEs (at_with [sc] [Var t', Var k', t, k, c] unique) [a, h, b, hc]) ss
              in move (mem (A.element hz)) e m end))
            fun back hz = let val z = A.element hz in into (z, value_ c s) (set_of hz) (give [h, hc, hz] [k, t]) end
          in trans (value_row [sc, ss] (c, s)) (same_class (value_ c s) (row2 t c s) forth back) end
        val covered = class x (ex k (ex t (conj (tries vt vk) (mem vx vk))))
        fun with_try hx f = obtain (out hx) (fn (_, th) => obtain th (fn (_, th) => f (andE1 th) (andE2 th)))
        fun is_covered h hx = case concl h of
            Node (_, _, [t0, k0]) => into (A.element hx, covered) (set_of hx) (fn _ =>
              exI k (ex t (conj (tries vt vk) (mem (A.element hx) vk))) k0 (exI t (conj (tries vt k0) (mem (A.element hx) k0)) t0 (andI2 h hx)))
          | _ => raise MKTDS "is_covered"
        val covered_trans = transitive covered (fn hz => fn hy => with_try hz (fn h => fn hk => is_covered h (by_trans (#1 (try_parts h)) hk hy)))
        (* the equation for the sets that an attempt covers *)
        fun covered_eq hx ss = with_try hx (fn h => fn hk =>
          let
            val (k_trans, k_eq) = try_parts h
            val (t0, k0) = case concl h of Node (_, _, [t, k]) => (t, k) | _ => raise MKTDS "covered_eq"
            val (x0, s0) = (A.element hx, set_name ss)
            val inside = below x0 k0 (fn h => by_trans k_trans hk h)
            val same_step = same {trans = k_trans, sub = inside, agree = fn hd => fn ss' => sym (value_is h hd ss'), sets = [set_of hx, ss]} (t0, g, x0, s0)
          in trans (value_is h hk ss) (trans (k_eq hk ss) same_step) end)
        (* every set is covered: one more set by the values of step *)
        val every =
          let
            val (sx, hx) = (assume (set vx), assume (sub vx covered))
            val larger = class z (disj (mem vz covered) (eq vz vx))
            fun in_larger h = into (A.element h, larger) (set_of h) (by [h])
            fun inside hd = orE2 (out hd) (below (A.element hd) covered (by_trans covered_trans (assume (mem (A.element hd) covered))))
              (move (fn u => sub u covered) (sym (assume (eq (A.element hd) vx))) hx)
            val larger_trans = transitive larger (fn hz => fn hy => in_larger (by_sub (inside hz) hy))
            val new = graph c (graph s (step (g, vc, vs)))
            fun new_row sets (r, u) = trans (cong (fn z => row z u) (row_of sets (c, graph s (step (g, vc, vs))) r)) (row_of sets (s, step (g, r, vs)) u)
            fun at_part hd ss = trans (covered_eq hd ss) (sym (new_row [set_of hd, ss] (A.element hd, set_name ss)))
            val (c', s') = (fresh (), fresh ())              (* graph binds c and s *)
            val (hc, ss) = (assume (mem (Var c') larger), assume (set (Var s')))
            val th = trans (new_row [set_of hc, ss] (Var c', Var s'))
                       (same {trans = covered_trans, sub = inside hc, agree = at_part, sets = [set_of hc, ss]} (g, new, Var c', Var s'))
            val try_ = close_def_with [c', s'] (tries new larger) (andI2 larger_trans (allInI c' larger (allSetI s' th)))
            val step_ = allSetI x (impI (sub vx covered) (is_covered try_ (into (vx, larger) sx (by [refl vx]))))
          in impE (allE covered element_induction) step_ end
        val (c', s') = (fresh (), fresh ())
        val (sc, ss) = (assume (set (Var c')), assume (set (Var s')))
        val th = allSetIs [c', s'] (trans (sym (value_row [sc, ss] (Var c', Var s'))) (covered_eq (allSetE every sc) ss))
        val th = allSetIs [c, s] (at [vc, vs] th)
      in (value_row, th) end

    (* ---- the numbers: + and * on omega ---- *)
    val () = define_term ("sum_step", ["t", "c", "s"], class z (disj (mem vz vs) (ex_in j vc (eq vz (row2 vt vj vs)))))
    fun sum_step (t, c, s) = sy "sum_step" [t, c, s]
    (* both directions of an equation, from one that works for each pair of classes *)
    fun both_ways step half ({trans, sub, agree, sets} : use) (t, t', c, s) =
      same_class (step (t, c, s)) (step (t', c, s))
        (half {trans = trans, sub = sub, agree = agree, sets = sets} (t', c, s))
        (half {trans = trans, sub = sub, agree = fn h => fn ss => sym (agree h ss), sets = sets} (t, c, s))
    val (sum_row, sum_equation) = recursion {rows = "sum_rows", value = "sum_value", attempt = "isSumAttempt"} sum_step
      (both_ways sum_step (fn ({sub, agree, sets, ...} : use) => fn (t', c, s) => fn hz =>
        let val z = A.element hz
        in into (z, sum_step (t', c, s)) (set_of hz) (fn goal => let val cases = out hz in orE2 cases (choose 1 (by [assume (mem z s)]) goal)
             (case concl cases of
                Node (_, _, [_, some]) => obtain (assume some) (fn (j, h) =>
                  choose 2 (give [andE1 h, trans (andE2 h) (agree (by_sub sub (andE1 h)) (List.last sets))] [Var j]) goal)
              | _ => raise MKTDS "sum") end) end))
    fun next a = sy "successor" [a]
    (* m + k and m * k. The recursion is on k, so k is the first argument of the symbol. *)
    fun sum m k = sy "sum_value" [k, m]
    fun product m k = sy "product_value" [k, m]
    fun into_next h t = into (A.element h, next t) (set_of h) (by [h, refl (A.element h)])     (* h: m in t; m = t *)
    val (sm, sk) = (assume (set vm), assume (set vk))
    fun rewrite_member z e h = move (fn u => mem z u) e h
    fun from_empty goal h = raa goal (T.not_in_empty h)
    val sum_zero =                                                                  (* all sets m. m + 0 = m *)
      let
        val def = at_with [is_set [] zero, sm] [zero, vm] sum_equation
        val c = sum_step (sy "sum_rows" [], zero, vm)
        fun forth hz = let val th = out hz in orE2 th (assume (mem (A.element hz) vm))
              (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (_, h) => from_empty (mem (A.element hz) vm) (andE1 h)) | _ => raise MKTDS "sum_zero") end
      in allSetI m (trans def (same_class c vm forth (fn hz => into (A.element hz, c) (set_of hz) (choose 1 (by [hz]))))) end
    val sum_next =                                                      (* all sets m k. m + S(k) = S(m + k) *)
      let
        val (sj, g) = (W.next_set sk, sy "sum_rows" [])
        val (def, def_k) = (at_with [sj, sm] [next vk, vm] sum_equation, at_with [sk, sm] [vk, vm] sum_equation)
        val (c, c_k) = (sum_step (g, next vk, vm), sum_step (g, vk, vm))
        val total = sum vm vk
        fun forth hz =
          let
            val z = A.element hz
            val goal = mem z (next total)
            fun old f = into_next (rewrite_member z (sym def_k) (into (z, c_k) (set_of hz) f)) total
            val th = out hz
          in orE2 th (old (choose 1 (by [assume (mem z vm)]))) (case concl th of
               Node (_, _, [_, p]) => obtain (assume p) (fn (j, h) =>
                 let val j = Var j
                     val last = trans (andE2 h) (trans (cong (fn u => row2 g u vm) (assume (eq j vk))) (sum_row [sk, sm] (vk, vm)))
                 in orE2 (out (andE1 h)) (old (choose 2 (give [assume (mem j vk), andE2 h] [j])))
                      (into (z, next total) (set_of hz) (by [last])) end) | _ => raise MKTDS "sum_next") end
        fun back hz =
          let
            val z = A.element hz
            fun new f = into (z, c) (set_of hz) f
            val inner = let val old = rewrite_member z def_k (assume (mem z total)) val th = out old
              in orE2 th (new (choose 1 (by [assume (mem z vm)]))) (case concl th of
                   Node (_, _, [_, p]) => obtain (assume p) (fn (j, h) => new (choose 2 (give [into_next (andE1 h) vk, andE2 h] [Var j])))
                 | _ => raise MKTDS "sum_next") end
            val own = into (vk, next vk) sk (by [refl vk])
            val last = new (choose 2 (give [own, trans (assume (eq z total)) (sym (sum_row [sk, sm] (vk, vm)))] [vk]))
          in orE2 (out hz) inner last end
      in allSetIs [m, k] (trans def (same_class c (next total) forth back)) end
    val () = define_term ("product_step", ["t", "c", "s"], class z (ex_in j vc (mem vz (sum (row2 vt vj vs) vs))))
    fun product_step (t, c, s) = sy "product_step" [t, c, s]
    val (product_row, product_equation) = recursion {rows = "product_rows", value = "product_value", attempt = "isProductAttempt"} product_step
      (both_ways product_step (fn ({sub, agree, sets, ...} : use) => fn (t', c, s) => fn hz =>
        into (A.element hz, product_step (t', c, s)) (set_of hz) (fn goal => obtain (out hz) (fn (j, h) =>
          give [andE1 h, move (fn u => mem (A.element hz) (sum u s)) (agree (by_sub sub (andE1 h)) (List.last sets)) (andE2 h)] [Var j] goal))))
    val product_zero =                                                            (* all sets m. m * 0 = 0 *)
      let val c = product_step (sy "product_rows" [], zero, vm)
      in allSetI m (trans (at_with [is_set [] zero, sm] [zero, vm] product_equation)
           (same_class c zero (fn hz => obtain (out hz) (fn (_, h) => from_empty (mem (A.element hz) zero) (andE1 h)))
              (fn hz => from_empty (mem (A.element hz) c) hz))) end
    val product_next =                        (* all sets m k. if m * k is a set, m * S(k) = m * k + m *)
      let
        val (sj, g, so_far) = (W.next_set sk, sy "product_rows" [], product vm vk)
        val sp = assume (set so_far)
        val (def, def_k) = (at_with [sj, sm] [next vk, vm] product_equation, at_with [sk, sm] [vk, vm] product_equation)
        val (c, c_k) = (product_step (g, next vk, vm), product_step (g, vk, vm))
        val total = sum so_far vm
        val values = product_row [sk, sm] (vk, vm)
        fun forth hz =
          let val z = A.element hz
          in obtain (out hz) (fn (j, h) =>
               let
                 val j = Var j
                 val sum_def = at_with [sm, sp] [vm, so_far] sum_equation
                 val old = rewrite_member z (sym def_k) (into (z, c_k) (set_of hz) (give [assume (mem j vk), andE2 h] [j]))
                 val old = rewrite_member z (sym sum_def) (into (z, sum_step (sy "sum_rows" [], vm, so_far)) (set_of hz) (choose 1 (by [old])))
                 val new = move (fn u => mem z (sum u vm)) (trans (cong (fn u => row2 g u vm) (assume (eq j vk))) values) (andE2 h)
               in orE2 (out (andE1 h)) old new end) end
        fun back hz = into (A.element hz, c) (set_of hz)
          (give [into (vk, next vk) sk (by [refl vk]), move (fn u => mem (A.element hz) (sum u vm)) (sym values) hz] [vk])
      in allSetIs [m, k] (impI (set so_far) (trans def (same_class c total forth back))) end
    val (hm, hk) = (assume (mem vm omega), assume (mem vk omega))
    val sum_is_natural =
      let fun q u = mem (sum vm u) omega
          val sm = set_of hm
          val base = move (fn u => mem u omega) (sym (at_with [sm] [vm] sum_zero)) hm
          fun step hn hp = move (fn u => mem u omega) (sym (at_with [sm, set_of hn] [vm, A.element hn] sum_next)) (W.next_natural hp)
      in allInI m omega (allInI k omega (W.natural_induction (x, q vx) base step hk)) end
    val product_is_natural =
      let fun q u = mem (product vm u) omega
          val sm = set_of hm
          val base = move (fn u => mem u omega) (sym (at_with [sm] [vm] product_zero)) W.zero_natural
          fun step hn hp = move (fn u => mem u omega) (sym (impE (at_with [sm, set_of hn] [vm, A.element hn] product_next) (set_of hp)))
                             (allInE (allInE sum_is_natural hp) hm)
      in allInI m omega (allInI k omega (W.natural_induction (x, q vx) base step hk)) end
    val omega_is_transitive =
      let val h = assume (mem vk omega)
          val base = below zero omega (fn h => from_empty (mem (A.element h) omega) h)
          fun step hn hp = let val u = A.element hn in below (next u) omega (fn h => orE2 (out h) (by_sub hp (assume (mem (A.element h) u)))
                (move (fn z => mem z omega) (sym (assume (eq (A.element h) u))) hn)) end
      in transitive omega (fn hz => fn hy => by_sub (W.natural_induction (x, sub vx omega) base step hz) hy) end
    val next_is_not_zero =                                              (* all sets n. not S(n) = 0 *)
      let val (sn, e) = (assume (set vn), eq (next vn) zero)
      in allSetI n (notI e (T.not_in_empty (rewrite_member vn (assume e) (into (vn, next vn) sn (by [refl vn]))))) end
    val next_is_injective =                          (* m, n in omega, S(m) = S(n): m = n *)
      let
        val hn = assume (mem vn omega)
        fun no_loop hx = (* not x in x, for x in omega *)
          W.natural_induction (x, neg (mem vx vx)) (notI (mem zero zero) (T.not_in_empty (assume (mem zero zero))))
            (fn hx => fn no =>
              let
                val x = A.element hx
                val (y, h) = (next x, mem (next x) (next x))
                val own = into (x, y) (set_of hx) (by [refl x])
                val x_trans = allInE W.natural_is_transitive hx
                val loop = orE2 (out (assume h)) (allInE (allInE x_trans (assume (mem y x))) own) (rewrite_member x (assume (eq y x)) own)
              in notI h (notE no loop) end) hx
        val e = eq (next vm) (next vn)
        fun one hm (a, b) e = orE2 (out (rewrite_member a e (into (a, next a) (set_of hm) (by [refl a]))))
          (orI1 (eq a b) (assume (mem a b))) (orI2 (mem a b) (assume (eq a b)))
        val (c1, c2) = (one hm (vm, vn) (assume e), one hn (vn, vm) (sym (assume e)))
        val loop = notE (no_loop hm) (allInE (allInE (allInE W.natural_is_transitive hm) (assume (mem vn vm))) (assume (mem vm vn)))
        val th = orE2 c1 (orE2 c2 (raa (eq vm vn) loop) (sym (assume (eq vn vm)))) (assume (eq vm vn))
      in allInI m omega (allInI n omega (impI e th)) end

    (* ---- sets inside a universe (Tarski's axiom) ---- *)
    (* f gets, for a universe u that has the set a (sa: isSet a) as a member: |- isSet u, |- a in u, |- isClassUniverse(u) *)
    fun with_universe sa f = obtain (allSetE (axiom "tarski" none) sa) (fn (_, h) =>
      let val th = andE2 h in f (andE1 h, andE1 th, parts 6 (open_def (andE2 th))) end)
    val subset_is_set =                                                        (* all sets a. all b included in a. isSet b *)
      let val h = assume (sub vb va)
          val th = with_universe (assume (set va)) (fn (_, ha, us) => set_of (impE (allE vb (allInE (open_def (List.nth (us, 2))) ha)) h))
      in allSetI a (allI b (impI (sub vb va) th)) end
    val omega_is_set = with_universe (is_set [] zero) (fn (_, _, us) => set_of (hd us))
    fun included_in sa h = case (concl h, concl sa) of
        (Node (_, _, [b, a]), Node (_, _, [_])) => impE (at_with [sa] [a, b] subset_is_set) h | _ => raise MKTDS "included_in"
    (* a and b in a universe: (a, b) too *)
    fun pair_in_universe us ha hb =
      let
        val pairful = open_def (List.nth (us, 5))
        fun two ha hb = allInE (allInE pairful ha) hb
        val (a, b, u) = (A.element ha, A.element hb, case concl ha of Node (_, _, [_, u]) => u | _ => raise MKTDS "universe")
        val one_ = move (fn w => mem w u) (sym (unfold [] (one a))) (two ha ha)
      in move (fn w => mem w u) (sym (unfold [] (pair a b))) (two one_ (two ha hb)) end

    (* ---- assignments ----
       An assignment s gives to each name y the number row(s, y); so ∅ gives 0 to each name. update(s, y, n) gives n to y, else it is s. *)
    val u' = V "u" val vu' = Var u'
    fun updated (s, y, n) u = class e (disj (conj (eq u y) (mem ve n)) (conj (neg (eq u y)) (mem ve (row s u))))
    val () = define_term ("update", ["s", "y", "n"], graph u' (updated (vs, vy, vn) vu'))
    val () = define_form ("isAssignment", ["s"], conj (set vs) (all_set y (mem (row vs vy) omega)))
    fun update s y n = sy "update" [s, y, n]
    fun assignment s = sy "isAssignment" [s]
    val [ss, sy_, sn, sz] = List.map (assume o set) [vs, vy, vn, vz]
    val update_same =                                                      (* all sets s y n. update(s, y, n) at y is n *)
      let val def = named_row [sy_] (update vs vy vn) (u', updated (vs, vy, vn) vu') vy
      in allSetIs [s, y, n] (trans def (same_class (updated (vs, vy, vn) vy) vn
           (fn h => by [out h, refl vy] (mem (A.element h) vn)) (fn h => into (A.element h, updated (vs, vy, vn) vy) (set_of h) (by [h, refl vy])))) end
    val update_other =                                       (* all sets s y n z. if not z = y, update(s, y, n) at z is s at z *)
      let val no = assume (neg (eq vz vy))
          val def = named_row [sz] (update vs vy vn) (u', updated (vs, vy, vn) vu') vz
      in allSetIs [s, y, n, z] (impI (concl no) (trans def (same_class (updated (vs, vy, vn) vz) (row vs vz)
           (fn h => by [out h, no] (mem (A.element h) (row vs vz)))
           (fn h => into (A.element h, updated (vs, vy, vn) vz) (set_of h) (by [h, no]))))) end
    (* |- update(s, y, n) = update(s', y', n')  from same w: |- the values at a set w are equal *)
    fun same_update (one_, two_) f =
      let
        val w = fresh ()
        val th = f (assume (set (Var w)))
        fun named (s, y, n) = unfold (own_names (update s y n)) (update s y n)
        fun class_ a = graph u' (updated a vu')
        fun way a b e h = obtain (out h) (fn (_, h') => obtain h' (fn (r, h') =>
          let val [hw, hz, is_pair, m] = parts 4 h'
              val e' = allSetE (allSetI w e) hw
              val pair_in = impE (#1 (in_pairs [hw, hz] (u', inner, mem (Var inner) (updated b vu')) (set_name hw, Var r))) (rewrite_member (Var r) e' m)
          in move (fn z => mem z (class_ b)) (sym is_pair) pair_in end))
      in trans (named one_) (trans (same_class (class_ one_) (class_ two_) (way one_ two_ th) (way two_ one_ (sym th))) (sym (named two_))) end
    (* the values of an update at w, for by *)
    fun update_facts sets (s, y, n) w z =
      let val at_y = at_with sets [s, y, n] update_same
          val other = at_with sets [s, y, n, w] update_other
          val e = eq w y
          fun iff_of e = let val (l, r) = case concl e of Node (_, _, [l, r]) => (l, r) | _ => raise MKTDS "update_facts"
                         in iffI (impI (mem z l) (rewrite_member z e (assume (mem z l)))) (impI (mem z r) (rewrite_member z (sym e) (assume (mem z r)))) end
      in [impI e (iff_of (trans (cong (row (update s y n)) (assume e)) at_y)), impI (neg e) (iff_of (impE other (assume (neg e))))] end
    fun updated_same sets (one_, two_) facts w =
      let fun way a b h = into (A.element h, updated b w) (set_of h) (by (out h :: facts (A.element h)))
      in same_class (updated one_ w) (updated two_ w) (way one_ two_) (way two_ one_) end

    (* ---- sets that are assignments ---- *)
    val update_is_set =                                                           (* all sets s y n. isSet(update(s, y, n)) *)
      let
        val sets = [ss, sy_, sn]
        val whole = pair vs (pair vy vn)
        val g = graph u' (updated (vs, vy, vn) vu')
        val def = unfold (own_names (update vs vy vn)) (update vs vy vn)
        val th = with_universe (is_set sets whole) (fn (su, hw, us) =>
          let
            val ht = List.nth (us, 1)
            val u = case concl su of Node (_, _, [u]) => u | _ => raise MKTDS "update_is_set"
            fun parts_in h (a, b) = T.components ht sets (a, b) (fn _ => fn hz => by_trans ht h hz)
            val (hs, hp) = parts_in hw (vs, pair vy vn)
            val (hy, hn) = parts_in hp (vy, vn)
            val inside = below g u (fn h => obtain (out h) (fn (_, h') => obtain h' (fn (r, h') =>
              let
                val [hw, hz, is_pair, m] = parts 4 h'
                val (w, r) = (set_name hw, Var r)
                val (new, old) = (conj (eq w vy) (mem r vn), conj (neg (eq w vy)) (mem r (row vs w)))
                val case1 = pair_in_universe us (move (fn z => mem z u) (sym (andE1 (assume new))) hy) (by_trans ht hn (andE2 (assume new)))
                val case2 = by_trans ht hs (out (andE2 (assume old)))
              in move (fn z => mem z u) (sym is_pair) (orE2 (out m) case1 case2) end)))
          in included_in su inside end)
      in allSetIs [s, y, n] (move set (sym def) th) end
    val update_is_assignment =                             (* s an assignment, y a set, n in omega: update(s, y, n) is an assignment *)
      let
        val (ha, hn) = (assume (assignment vs), assume (mem vn omega))
        val (ss, values) = let val th = open_def ha in (andE1 th, andE2 th) end
        val sets = [ss, sy_, set_of hn, sz]
        val s' = update vs vy vn
        val e = eq vz vy
        fun moved e h = move (fn u => mem u omega) (sym e) h
        val case1 = moved (trans (cong (row s') (assume e)) (at_with sets [vs, vy, vn] update_same)) hn
        val case2 = moved (impE (at_with sets [vs, vy, vn, vz] update_other) (assume (neg e))) (allSetE values sz)
        val th = by [impI e case1, impI (neg e) case2] (mem (row s' vz) omega)
      in allI s (impI (concl ha) (allSetI y (allInI n omega (close_def_with [z] (assignment s')
           (andI2 (at_with sets [vs, vy, vn] update_is_set) (allSetI z th)))))) end
    val empty_assignment =                                                                    (* ∅ is an assignment *)
      let val th = same_class (row zero vy) zero (fn h => from_empty (mem (A.element h) zero) (out h)) (fn h => from_empty (mem (A.element h) (row zero vy)) h)
      in close_def_with [y] (assignment zero) (andI2 (is_set [] zero) (allSetI y (move (fn u => mem u omega) (sym th) W.zero_natural))) end
    val update_twice =                                  (* all sets s y m n. update(update(s, y, m), y, n) = update(s, y, n) *)
      let
        val sets = [ss, sy_, sm, sn]
        val (one_, two_) = ((update vs vy vm, vy, vn), (vs, vy, vn))
      in allSetIs [s, y, m, n] (same_update (one_, two_) (fn sw =>
           updated_same sets (one_, two_) (fn z => update_facts (sw :: sets) (vs, vy, vm) (set_name sw) z) (set_name sw))) end
    val updates_commute =              (* all sets s y m x n. if not x = y, the update at y and that at x can be made in both orders *)
      let
        val sx = assume (set vx)
        val sets = [ss, sy_, sm, sx, sn]
        val no = assume (neg (eq vx vy))
        val (one_, two_) = ((update vs vy vm, vx, vn), (update vs vx vn, vy, vm))
      in allSetIs [s, y, m, x, n] (impI (concl no) (same_update (one_, two_) (fn sw =>
           let val w = set_name sw
               val both = conj (eq w vx) (eq w vy)
               val apart = notI both (notE no (trans (sym (andE1 (assume both))) (andE2 (assume both))))
           in updated_same sets (one_, two_) (fn z => apart :: update_facts (sw :: sets) (vs, vy, vm) w z @ update_facts (sw :: sets) (vs, vx, vn) w z) w end))) end

    (* ---- the meaning of codes ----
       meaning(c, s) is a class for any sets c and s: a number if c is a term and s an assignment, and for a formula it has ∅ as a member
       exactly if the formula is true. The meaning of an application is the value of a function: a sign means a graph. A set that is
       no code means ∅, that is 0 or "false".
       An argument is cut down to its numbers first, so that it is a set. This changes no number, and it keeps "∅ is a member". *)
    val () = define_term ("number_part", ["x"], class z (conj (mem vz vx) (mem vz omega)))
    fun number_part x = sy "number_part" [x]
    val vp = Var (V "p")
    val () = List.app define_term
      [("equality_value", ["m", "k"], class z (conj (eq vz zero) (eq vm vk))),
       ("implication_value", ["p", "q"], class z (conj (eq vz zero) (imp (mem zero vp) (mem zero vq))))]
    fun equality_value m k = sy "equality_value" [m, k]
    fun implication_value p q = sy "implication_value" [p, q]
    datatype graph_of = One of expr | Two of expr                              (* a function of m, or of m and k *)
    val signs =
      [("succ_sign", "succ_meaning", One (next vm)), ("plus_sign", "plus_meaning", Two (sum vm vk)),
       ("times_sign", "times_meaning", Two (product vm vk)), ("equality_sign", "equality_meaning", Two (equality_value vm vk)),
       ("implication_sign", "implication_meaning", Two (implication_value vm vk)), ("universal_sign", "universal_meaning", One vm)]
    val () = List.app (fn (_, name, One t) => define_term (name, [], graph m t) | (_, name, Two t) => define_term (name, [], graph m (graph k t))) signs
    (* the values that a class r gives for each number that y can have *)
    val () = define_term ("all_values", ["r", "s", "y"], class z (all_in n omega (mem vz (row vr (update vs vy vn)))))
    fun all_values r s y = sy "all_values" [r, s, y]
    val () = define_term ("meaning_step", ["t", "c", "s"], class z (Node ("Or", [],
      [ex y (conjs [set vy, eq vc (A.variable vy), mem vz (row vs vy)]),
       ex a (ex b (conjs [set va, set vb, eq vc (code_app va vb), mem vz (row (row2 vt va vs) (number_part (row2 vt vb vs)))])),
       ex y (ex a (conjs [set vy, set va, eq vc (code_bind vy va), mem vz (all_values (row vt va) vs vy)]))] @
      List.map (fn (sign, name, _) => conj (eq vc (sy sign [])) (mem vz (sy name []))) signs)))
    fun meaning_step (t, c, s) = sy "meaning_step" [t, c, s]
    (* the case i of a member of meaning_step: k gets the sets of the witnesses, the equation c = ... and |- z in ... *)
    fun with_case i h k =
      if i = 1 then obtain h (fn (_, h) => let val [a, e, m] = parts 3 h in k ([a], e, m) end)
      else if i <= 3 then obtain h (fn (_, h) => obtain h (fn (_, h) => let val [a, b, e, m] = parts 4 h in k ([a, b], e, m) end))
      else k ([], andE1 h, andE2 h)
    fun by_cases goal th f = case concl th of
        Node ("Or", _, ps) => orE goal th (List.map (fn (i, p) => with_case i (assume p) (f i)) (numbered ps)) | _ => raise MKTDS "by_cases"
    val code_names = ["code_var", "code_const", "code_app", "code_bind", "pa_zero", "code_bot"] @ List.map #1 signs
    fun opened_code e = impE (#2 (opened code_names (concl e))) e
    val (meaning_row, meaning_equation) = recursion {rows = "meaning_rows", value = "meaning", attempt = "isMeaningAttempt"} meaning_step
      (both_ways meaning_step (fn ({trans = hk, sub, agree, sets} : use) => fn (t', c, s) => fn hz =>
        into (A.element hz, meaning_step (t', c, s)) (set_of hz) (fn goal => by_cases goal (out hz) (fn i => fn (ws, e, m) =>
          let
            val z = A.element hz
            val ss = List.last sets
            fun deeper () =             (* the two parts of an application or a binder are in k *)
              let
                val e = opened_code e
                fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "meaning"
                val whole = split (definiens e)
                val (_, h) = T.components hk (ws @ sets) whole (fn w => fn h => by_sub sub (rewrite_member w (sym e) h))
              in T.components hk (ws @ sets) (split (#2 whole)) (fn _ => fn h' => by_trans hk h h') end
            val names = List.map set_name ws
          in choose i (case i of
               1 => give (ws @ [e, m]) names
             | 2 => let val (ha, hb) = deeper () val (a, b) = (hd names, List.last names)
                        val (ea, eb) = (agree ha ss, agree hb ss)
                        val row_b = case concl eb of Node (_, _, [u, _]) => u | _ => raise MKTDS "meaning"
                        val th = move (fn u => mem z (row (row2 t' a s) (number_part u))) eb (move (fn u => mem z (row u (number_part row_b))) ea m)
                    in give (ws @ [e, th]) names end
             | 3 => let val (_, ha) = deeper () val (y0, a) = (hd names, List.last names)
                        val whole = all_values (row t' a) s y0
                        val th = into (z, whole) (set_of hz) (fn goal => case goal of
                            Node (_, [n'], _) => allInI n' omega
                              (let val hn = assume (mem (Var n') omega)
                                   val su = at_with [ss, hd ws, set_of hn] [s, y0, Var n'] update_is_set
                               in rewrite_member z (agree ha su) (allInE (out m) hn) end)
                          | _ => raise MKTDS "all_values")
                    in give (ws @ [e, th]) names end
             | _ => by [e, m]) goal end))))
    fun meaning c s = sy "meaning" [c, s]
    val rows = sy "meaning_rows" []

    (* ---- the meaning of each kind of code ---- *)
    fun code_parts sets e = case concl e of                   (* codes of the same kind; only their own definition is opened *)
        Node (_, _, [s, t]) => pair_parts sets (trans (sym (unfold [] s)) (trans e (unfold [] t))) | _ => raise MKTDS "code_parts"
    (* codes of different kinds, or different signs, are not equal *)
    fun not_equal_codes sets e =
      let val (tags, rest) = pair_parts sets (opened_code e)
          fun same th = case concl th of Node (_, _, [s, t]) => s = t | _ => false
      in if not (same tags) then T.tags_differ tags
         else case concl rest of Node (_, _, [s, t]) => notE (MKTDSSideConditions.different s t) rest | _ => raise MKTDS "not_equal_codes" end
    (* |- meaning(c, s) = u, where c is of the kind i, or of no kind if i = 0 *)
    fun meaning_is sets (c, s) i u forth back =
      let
        val step = meaning_step (rows, c, s)
      in trans (at_with (List.map (is_set sets) [c, s]) [c, s] meaning_equation) (same_class step u
           (fn hz => let val goal = mem (A.element hz) u in by_cases goal (out hz) (fn j => fn (ws, e, m) =>
              if i = j then forth (ws, e, m) else raa goal (not_equal_codes (ws @ sets) e)) end)
           (fn hz => if i = 0 then from_empty (mem (A.element hz) step) hz else into (A.element hz, step) (set_of hz) (choose i (back hz)))) end
    fun meaning_of_variable sets (y, s) =                                        (* meaning(code_var(y), s) = row(s, y) *)
      let val c = A.variable y
      in meaning_is sets (c, s) 1 (row s y) (fn (ws, e, m) => move (fn u => mem (A.element m) (row s u)) (sym (#2 (code_parts (ws @ sets) e))) m)
           (fn hz => give [is_set sets y, refl c, hz] [y]) end
    fun two_parts sets (ws, e) = pair_parts (ws @ sets) (#2 (code_parts (ws @ sets) e))
    fun meaning_of_application sets (f, a, s) =
      let
        val c = code_app f a
        val u = row (meaning f s) (number_part (meaning a s))
        val (ef, ea) = (meaning_row sets (f, s), meaning_row sets (a, s))
        fun q z (f, a) = mem z (row f (number_part a))
        fun forth (ws, e, m) =
          let
            val z = A.element m
            val [f', a'] = List.map set_name ws
            val (e1, e2) = two_parts sets (ws, e)
            val (e1, e2) = (trans (cong (fn w => row2 rows w s) (sym e1)) ef, trans (cong (fn w => row2 rows w s) (sym e2)) ea)
          in move (fn w => q z (meaning f s, w)) e2 (move (fn w => q z (w, row2 rows a' s)) e1 m) end
        fun back hz =
          let val z = A.element hz
              val th = move (fn w => q z (row2 rows f s, w)) (sym ea) (move (fn w => q z (w, meaning a s)) (sym ef) hz)
          in give [is_set sets f, is_set sets a, refl c, th] [f, a] end
      in meaning_is sets (c, s) 2 u forth back end
    fun meaning_of_binder sets (y, a, s) =
      let
        val c = code_bind y a
        fun forth (ws, e, m) =
          let val z = A.element m
              val [y', a'] = List.map set_name ws
              val (e1, e2) = two_parts sets (ws, e)
          in move (fn w => mem z (all_values (row rows a) s w)) (sym e1) (move (fn w => mem z (all_values (row rows w) s y')) (sym e2) m) end
      in meaning_is sets (c, s) 3 (all_values (row rows a) s y) forth (fn hz => give [is_set sets y, is_set sets a, refl c, hz] [y, a]) end
    (* from |- z in meaning(code_bind(y, a), s) and |- n in omega: z in meaning(a, update(s, y, n)); and back *)
    fun update_set sets (s, y, hn) = at_with (set_of hn :: sets) [s, y, A.element hn] update_is_set
    fun leave_binder sets (y, a, s) hz hn =
      let val m = allInE (out (rewrite_member (A.element hz) (meaning_of_binder sets (y, a, s)) hz)) hn
      in rewrite_member (A.element hz) (meaning_row (update_set sets (s, y, hn) :: sets) (a, update s y (A.element hn))) m end
    fun enter_binder sets (y, a, s) (z, sz) f =
      let
        val w = fresh ()
        val hn = assume (mem (Var w) omega)
        val th = rewrite_member z (sym (meaning_row (update_set sets (s, y, hn) :: sets) (a, update s y (Var w)))) (f hn)
        val m = into (z, all_values (row rows a) s y) sz (fn goal => case goal of
            Node (_, [v], _) => allInI v omega (allInE (allInI w omega th) (assume (mem (Var v) omega))) | _ => raise MKTDS "enter_binder")
      in rewrite_member z (sym (meaning_of_binder sets (y, a, s))) m end
    (* the meaning of the sign number i, from 1; pa_zero and code_bot mean ∅ *)
    fun meaning_of_sign sets (i, s) =
      let val (sign, name, _) = List.nth (signs, i - 1) val c = sy sign []
      in meaning_is sets (c, s) (i + 3) (sy name []) (fn (_, _, m) => m) (fn hz => by [refl c, hz]) end
    fun means_nothing sets (c, s) = meaning_is sets (c, s) 0 zero (fn _ => raise MKTDS "means_nothing") (fn _ => raise MKTDS "means_nothing")

    val number_part_is_set =                                                              (* all x. isSet(number_part(x)) *)
      let val c = number_part vx in allI x (included_in omega_is_set (below c omega (fn h => andE2 (out h)))) end
    val number_part_of_number =                                                           (* all n in omega. number_part(n) = n *)
      let val hn = assume (mem vn omega)
      in allInI n omega (same_class (number_part vn) vn (fn h => andE1 (out h)) (fn h =>
           into (A.element h, number_part vn) (set_of h) (by [h, by_trans omega_is_transitive hn h]))) end
    fun cut u = allE u number_part_is_set
    (* the meaning of sign(a) and sign(a, b), for the sign number i *)
    fun meaning_of_one sets i (a, s) =
      let
        val (sign, name, t) = List.nth (signs, i - 1)
        val t = case t of One t => t | _ => raise MKTDS "meaning_of_one"
        val u = number_part (meaning a s)
      in trans (meaning_of_application sets (sy sign [], a, s)) (trans (cong (fn w => row w u) (meaning_of_sign sets (i, s)))
           (named_row [cut (meaning a s)] (sy name []) (m, t) u)) end
    fun meaning_of_two sets i (a, b, s) =
      let
        val (sign, name, t) = List.nth (signs, i - 1)
        val t = case t of Two t => t | _ => raise MKTDS "meaning_of_two"
        val (u, v) = (number_part (meaning a s), number_part (meaning b s))
        val half = trans (meaning_of_application sets (sy sign [], a, s)) (cong (fn w => row w u) (meaning_of_sign sets (i, s)))
      in trans (meaning_of_application sets (code_app (sy sign []) a, b, s)) (trans (cong (fn w => row w v) half)
           (named_row2 [cut (meaning a s), cut (meaning b s)] (sy name []) (m, k, t) (u, v))) end

    (* ---- truth ---- *)
    val () = define_form ("isTrueAt", ["c", "s"], mem zero (meaning vc vs))
    fun true_at c s = sy "isTrueAt" [c, s]
    val [sa, sb, sc] = List.map (assume o set) [va, vb, vc]
    fun iff_by p q f g = iffI (impI p (f (assume p))) (impI q (g (assume q)))
    val zero_set = is_set [] zero
    fun into_part h = into (zero, number_part (case concl h of Node (_, _, [_, t]) => t | _ => raise MKTDS "into_part")) zero_set (by [h, W.zero_natural])
    fun meaning_named names (c, s) th = case concl th of
        Node (_, _, [_, u]) => up_to names (eq (meaning c s) u) th | _ => raise MKTDS "meaning_named"
    val truth_of_implication =                    (* all sets a b s. a --> b is true at s iff a is not true at s or b is *)
      let
        val sets = [sa, sb, ss]
        val c = oimp va vb
        val th = meaning_named ["code_imp"] (c, vs) (meaning_of_two sets 5 (va, vb, vs))
        val (p1, q1) = (mem zero (number_part (meaning va vs)), mem zero (number_part (meaning vb vs)))
        fun cut_iff c = iff_by (true_at c vs) (mem zero (number_part (meaning c vs))) (into_part o open_def) (fn h => close_def_with [] (true_at c vs) (andE1 (out h)))
        val value = implication_value (number_part (meaning va vs)) (number_part (meaning vb vs))
        val whole = iff_by (true_at c vs) (imp p1 q1) (fn h => andE2 (out (rewrite_member zero th (open_def h))))
                      (fn h => close_def_with [] (true_at c vs) (rewrite_member zero (sym th) (into (zero, value) zero_set (by [refl zero, h]))))
      in allSetIs [a, b, s] (by [whole, cut_iff va, cut_iff vb] (iff (true_at c vs) (imp (true_at va vs) (true_at vb vs)))) end
    val truth_of_equation =
      let
        val sets = [sa, sb, ss]
        val c = A.equal va vb
        val th = meaning_named ["pa_eq"] (c, vs) (meaning_of_two sets 4 (va, vb, vs))
        val (u, v) = (number_part (meaning va vs), number_part (meaning vb vs))
      in allSetIs [a, b, s] (iff_by (true_at c vs) (eq u v) (fn h => andE2 (out (rewrite_member zero th (open_def h))))
           (fn h => close_def_with [] (true_at c vs) (rewrite_member zero (sym th) (into (zero, equality_value u v) zero_set (by [refl zero, h]))))) end
    val truth_of_universal =         (* all sets y a s. "for all y, a" is true at s iff a is true at update(s, y, n) for all n in omega *)
      let
        val sets = [sy_, sa, ss]
        val c = A.forall vy va
        val inner = code_app (sy "universal_sign" []) va
        val same = up_to ["code_forall"] (eq (code_bind vy inner) c) (refl (code_bind vy inner))
        fun at_s w = mem zero (meaning w vs)
        val each_n = all_in n omega (true_at va (update vs vy vn))
        val hn = assume (mem vn omega)
        fun inside hn = let val su = update_set sets (vs, vy, hn) val s' = update vs vy (A.element hn) in (s', meaning_of_one (su :: sets) 6 (va, s')) end
        fun forth h =
          let val h = move at_s (sym same) (open_def h)
              val (s', e) = inside hn
          in allInI n omega (close_def_with [] (true_at va s') (andE1 (out (rewrite_member zero e (leave_binder sets (vy, inner, vs) h hn))))) end
        fun back h = close_def_with [] (true_at c vs) (move at_s same
          (enter_binder sets (vy, inner, vs) (zero, zero_set) (fn hn =>
             let val (_, e) = inside hn in rewrite_member zero (sym e) (into_part (open_def (allInE h hn))) end)))
      in allSetIs [y, a, s] (iff_by (true_at c vs) each_n forth back) end
    val falsity_is_not_true =                                                         (* all sets s. code_bot is not true at s *)
      allSetI s (notI (true_at code_bot vs) (T.not_in_empty (rewrite_member zero (means_nothing [ss] (code_bot, vs)) (open_def (assume (true_at code_bot vs))))))

    (* ---- the values of terms ---- *)
    fun succ_value sets (a, s) = meaning_named ["pa_succ"] (A.succ a, s) (meaning_of_one sets 1 (a, s))
    fun plus_value sets (a, b, s) = meaning_named ["pa_plus"] (A.plus a b, s) (meaning_of_two sets 2 (a, b, s))
    fun times_value sets (a, b, s) = meaning_named ["pa_times"] (A.times a b, s) (meaning_of_two sets 3 (a, b, s))
    fun zero_value sets s = means_nothing sets (A.pa_zero, s)
    fun whole_number hn = allInE number_part_of_number hn                                     (* n in omega: number_part(n) = n *)
    fun natural e h = move (fn u => mem u omega) (sym e) h
    val term_value_is_natural =                                    (* all t in pa_terms. at each assignment t means a number *)
      let
        fun p c = all s (imp (assignment vs) (mem (meaning c vs) omega))
        val good = class c (p vc)
        val ha = assume (assignment vs)
        val (ss, values) = (andE1 (open_def ha), andE2 (open_def ha))
        fun enter t st th = into (t, good) st (fn _ => allI s (impI (concl ha) th))
        fun value_of h = impE (allE vs (out h)) ha
        val [h1, h2] = List.map assume [mem va good, mem vb good]
        val [sa, sb] = List.map set_of [h1, h2]
        val sets = [sa, sb, ss]
        val hy = assume (mem vy A.names)
        val sy_ = set_of hy
        val (na, nb) = (value_of h1, value_of h2)
        fun part na = natural (whole_number na) na                                              (* number_part(n) in omega *)
        fun is_set_ t = is_set sets t
        val on_variable = enter (A.variable vy) (is_set [sy_] (A.variable vy)) (natural (meaning_of_variable [sy_, ss] (vy, vs)) (allSetE values sy_))
        val on_zero = enter A.pa_zero (is_set [] A.pa_zero) (natural (zero_value [ss] vs) W.zero_natural)
        val on_succ = enter (A.succ va) (is_set_ (A.succ va)) (natural (succ_value sets (va, vs)) (W.next_natural (part na)))
        fun both th = allInE (allInE th (part na)) (part nb)
        val on_plus = enter (A.plus va vb) (is_set_ (A.plus va vb)) (natural (plus_value sets (va, vb, vs)) (both sum_is_natural))
        val on_times = enter (A.times va vb) (is_set_ (A.times va vb)) (natural (times_value sets (va, vb, vs)) (both product_is_natural))
        val closed_ = close_def_with [y, a, b] (sy "isTermClosed" [good]) (andIs
          [allInI y A.names on_variable, on_zero, allInI a good on_succ, allInI a good (allInI b good on_plus), allInI a good (allInI b good on_times)])
      in allInI t A.terms (out (A.least_in (assume (mem vt A.terms)) closed_)) end

    (* ---- names that are not free, and substitution ---- *)
    (* all sets x. if x is not free in c, the number of x does not matter: meaning(c, update(s, x, n)) = meaning(c, s) *)
    val meaning_without_name =
      let
        val sx = assume (set vx)
        fun p c = all_sets [s, n] (eq (meaning c (update vs vx vn)) (meaning c vs))
        val good = class c (p vc)
        val s' = update vs vx vn
        val ss' = at_with [ss, sx, sn] [vs, vx, vn] update_is_set
        fun enter c sc th = into (c, good) sc (fn _ => allSetIs [s, n] th)
        val at_s = [sx, ss, sn, ss']
        val [hy, hz] = List.map assume [mem vy good, mem vz good]
        fun used h sets ts = at_with sets ts (out h)
        val on_variable =
          let val no = assume (neg (eq vx vy))
              val no' = notI (eq vy vx) (notE no (sym (assume (eq vy vx))))
              val c = A.variable vy
              val at_s = sy_ :: at_s
          in enter c (is_set at_s c) (trans (meaning_of_variable at_s (vy, s')) (trans (impE (at_with at_s [vs, vx, vn, vy] update_other) no')
               (sym (meaning_of_variable at_s (vy, vs))))) end
        val on_constant =                 (* no case of a sign speaks of the assignment *)
          let
            val c = sy "code_const" [vy]
            val sets = is_set [sy_] c :: at_s
            fun way s s' ss' hz =
              let val goal = mem (A.element hz) (meaning c s')
              in by_cases goal (out (rewrite_member (A.element hz) (at_with sets [c, s] meaning_equation) hz)) (fn i => fn (ws, e, m) =>
                   if i <= 3 then raa goal (not_equal_codes (ws @ sy_ :: sets) e)
                   else rewrite_member (A.element hz) (sym (at_with sets [c, s'] meaning_equation))
                          (into (A.element hz, meaning_step (rows, c, s')) (set_of hz) (choose i (by [e, m])))) end
          in enter c (hd sets) (same_class (meaning c s') (meaning c vs) (way s' vs ss) (way vs s' ss')) end
        val on_application =
          let
            val c = code_app vy vz
            val sets = [set_of hy, set_of hz] @ at_s
            val (e1, e2) = (used hy [ss, sn] [vs, vn], used hz [ss, sn] [vs, vn])
            val same = trans (cong (fn w => row w (number_part (meaning vz s'))) e1) (cong (fn w => row (meaning vy vs) (number_part w)) e2)
          in enter c (is_set sets c) (trans (meaning_of_application sets (vy, vz, s')) (trans same (sym (meaning_of_application sets (vy, vz, vs))))) end
        (* a binder of a name u: same hm is |- meaning(b, update(s', u, m)) = meaning(b, update(s, u, m)) *)
        fun on_binder sets (u, b) same =
          let
            val c = code_bind u b
            fun way s s' f = fn hz => enter_binder sets (u, b, s') (A.element hz, set_of hz) (fn hm =>
              rewrite_member (A.element hz) (f (same hm)) (leave_binder sets (u, b, s) hz hm))
          in same_class (meaning c s') (meaning c vs) (way s' vs (fn e => e)) (way vs s' sym) end
        fun twice hm = at_with (set_of hm :: at_s) [vs, vx, vn, A.element hm] update_twice
        val own_binder = enter (code_bind vx vy) (is_set [sx, sy_] (code_bind vx vy)) (on_binder (sy_ :: at_s) (vx, vy) (fn hm => cong (meaning vy) (twice hm)))
        val other_binder =
          let
            val sets = set_of hz :: sy_ :: at_s
            val goal = eq (meaning (code_bind vy vz) s') (meaning (code_bind vy vz) vs)
            val e = eq vy vx
            val own = move (fn u => eq (meaning (code_bind u vz) s') (meaning (code_bind u vz) vs)) (sym (assume e))
                        (on_binder sets (vx, vz) (fn hm => cong (meaning vz) (twice hm)))
            val other = on_binder sets (vy, vz) (fn hm =>
              let val m = A.element hm
              in trans (cong (meaning vz) (impE (at_with (set_of hm :: sets) [vs, vx, vn, vy, m] updates_commute) (assume (neg e))))
                   (used hz [update_set sets (vs, vy, hm), sn] [update vs vy m, vn]) end)
          in enter (code_bind vy vz) (is_set sets (code_bind vy vz)) (by [impI e own, impI (neg e) other] goal) end
        val clauses = andIs
          [allSetI y (impI (neg (eq vx vy)) on_variable), allSetI y on_constant,
           allI y (allI z (impIs [mem vy good, mem vz good] on_application)), allSetI y own_binder,
           allSetI y (allI z (impI (mem vz good) other_binder))]
        val h = assume (sy "NotFreeIn" [vx, vc])
      in allSetI x (allI c (impI (concl h) (out (impE (allE good (open_def_with [V "@r", y, z] h)) clauses)))) end

    (* The substitution lemma: if e is c with the term t for the variable x, then e means at s what c means at update(s, x, value of t). *)
    val meaning_of_substitution =
      let
        val ht = assume (mem vt A.terms)
        val (sx, st) = (assume (set vx), set_of ht)
        fun new s = update s vx (meaning vt s)
        fun p (e, c) = all s (imp (assignment vs) (eq (meaning e vs) (meaning c (new vs))))
        val ha = assume (assignment vs)
        fun set_of_assignment ha = andE1 (open_def ha)
        fun number ha = impE (allE (set_name ha) (allInE term_value_is_natural ht)) ha
        val hv = number ha
        val base = [sx, st, set_of_assignment ha, set_of hv]
        val snew = at_with base [vs, vx, meaning vt vs] update_is_set
        fun each th = allI s (impI (concl ha) th)
        fun used i ha = impE (allE (set_name ha) i) ha
        fun without no ss' sn' c = at_with [ss', sn'] [set_name ss', set_name sn'] (impE (allE c (allSetE meaning_without_name (hd no))) (List.last no))
        fun on_variable _ = each (sym (trans (meaning_of_variable (snew :: base) (vx, new vs)) (at_with base [vs, vx, meaning vt vs] update_same)))
        fun on_absent sets (u, no) = each (sym (without [sx, no] (set_of_assignment ha) (set_of hv) u))
        fun on_app sets ((a, a', _, i1), (b, b', _, i2)) =
          let
            val sets = snew :: base @ sets
            val (e1, e2) = (used i1 ha, used i2 ha)
            val same = trans (cong (fn w => row w (number_part (meaning b' vs))) e1) (cong (fn w => row (meaning a (new vs)) (number_part w)) e2)
          in each (trans (meaning_of_application sets (a', b', vs)) (trans same (sym (meaning_of_application sets (a, b, new vs))))) end
        fun on_bind sets (u, differ, no) (a, a', _, i) =
          let
            val su = is_set sets u
            val sets = snew :: base @ sets
            val no' = notI (eq vx u) (notE differ (sym (assume (eq vx u))))
            (* for a number m of the binder *)
            fun same hm =
              let
                val m = A.element hm
                val ha' = allInE (allSetE (impE (allE vs update_is_assignment) ha) su) hm
                val value_same = without [su, no] (set_of_assignment ha) (set_of hm) vt
                val order = impE (at_with (set_of hm :: sets) [vs, u, m, vx, meaning vt vs] updates_commute) no'
              in trans (used i ha') (cong (meaning a) (trans (cong (update (update vs u m) vx) value_same) order)) end
            fun way (a, s) (a', s') f = fn hz => enter_binder sets (u, a', s') (A.element hz, set_of hz) (fn hm =>
              rewrite_member (A.element hz) (f (same hm)) (leave_binder sets (u, a, s) hz hm))
          in each (same_class (meaning (code_bind u a') vs) (meaning (code_bind u a) (new vs)) (way (a', vs) (a, new vs) (fn e => e)) (way (a, new vs) (a', vs) sym)) end
        val h = assume (A.substitution ve vc vx vt)
        val th = V.substitution_induction (fn e => fn c => p (e, c)) (on_variable, on_absent, on_app, on_bind) h
        val th = impE (impI (set vt) th) st
      in allSetI x (allInI t A.terms (allIs [e, c] (impI (concl h) th))) end

    (* ---- the axioms are true ---- *)
    val () = define_term ("arithmetic_truths", [], class c (all s (imp (assignment vs) (true_at vc vs))))
    val truths = sy "arithmetic_truths" []
    val ha = assume (assignment vs)
    val ss = andE1 (open_def ha)
    val s_values = andE2 (open_def ha)
    fun is_truth sets c th = into (c, truths) (is_set sets c) (fn goal => case goal of
        Node (_, [v], _) => allI v (allE (Var v) (allI s (impI (assignment vs) th))) | _ => raise MKTDS "is_truth")
    (* what truth at s means for the implications and Bot in the formula f, for by *)
    fun truth_facts sets s f = case f of
        Node ("code_imp", _, [a, b]) => at_with (List.map (is_set sets) [a, b, s]) [a, b, s] truth_of_implication :: truth_facts sets s a @ truth_facts sets s b
      | Node ("code_neg", _, [a]) => truth_facts sets s (oimp a code_bot)
      | _ => if f = code_bot then [allSetE falsity_is_not_true (is_set sets s)] else []
    (* |- c in truths, from facts about truth at s *)
    fun by_truth sets facts c =
      let val c' = plain c
      in is_truth sets c (up_to ["code_neg"] (true_at c vs) (by (facts @ truth_facts (ss :: sets) vs c') (true_at c' vs))) end
    val propositional_truths = T.is_theory truths (fn f => fn sets => by_truth sets [] f)
    (* |- each member of the class of axioms with this name is in truths; f gets the n witnesses and |- the description of an axiom *)
    fun scheme name n f =
      let
        val h = assume (mem vx (sy name []))
        fun open_all 0 ws th = f (List.rev ws) th
          | open_all n ws th = obtain th (fn (w, th) => open_all (n - 1) (Var w :: ws) th)
      in close_def_with [x] (sub (sy name []) truths) (allInI x (sy name []) (open_all n [] (out h))) end
    fun is_axiom e th = move (fn u => mem u truths) (sym e) th                                              (* x = q, q in truths *)
    fun number_of ht ha = impE (allE (set_name ha) (allInE term_value_is_natural ht)) ha
    (* sub: |- isSubstitution(e, c, y, t): |- e is true at s <-> c is true at update(s, y, value of t) *)
    fun substituted sy_ ht sub ha =
      let
        val (e, c, y, t) = case concl sub of Node (_, _, [e, c, y, t]) => (e, c, y, t) | _ => raise MKTDS "substituted"
        val s = set_name ha
        val eq_ = impE (allE s (impE (at [e, c] (allInE (allSetE meaning_of_substitution sy_) ht)) sub)) ha
        val s' = update s y (meaning t s)
        fun way (c, s) (c', s') e h = close_def_with [] (true_at c' s') (rewrite_member zero e (open_def h))
      in iff_by (true_at e s) (true_at c s') (way (e, s) (c, s') eq_) (way (c, s') (e, s) (sym eq_)) end
    (* |- "for all y, a" is true at s <-> a is true at update(s, y, n) for all n in omega *)
    fun universal_at sets (y, a, s) = at_with (List.map (is_set sets) [y, a, s]) [y, a, s] truth_of_universal
    fun at_number sets (y, a, s) h hn = allInE (impE (iffE1 (universal_at sets (y, a, s))) h) hn
    fun implied sets s (a, b) h = by [at_with (List.map (is_set sets) [a, b, s]) [a, b, s] truth_of_implication, h] (imp (true_at a s) (true_at b s))
    val instantiation_truths = scheme "instantiation_axioms" 4 (fn [y, c, t, e] => (fn th =>
      let
        val [hy, ht, sub, is_] = parts 4 th
        val sets = set_of hy :: set_of ht :: A.substitution_sets sub
        val h = true_at (A.forall y c) vs
        val th = impI h (impE (iffE2 (substituted (set_of hy) ht sub ha)) (at_number (ss :: sets) (y, c, vs) (assume h) (number_of ht ha)))
      in is_axiom is_ (by_truth sets [th] (oimp (A.forall y c) e)) end) | _ => raise MKTDS "scheme")
    val hn = assume (mem vn omega)
    val distribution_truths = scheme "distribution_axioms" 3 (fn [y, a, b] => (fn th =>
      let
        val [hy, sa, sb, is_] = parts 4 th
        val sets = [set_of hy, sa, sb]
        val all_sets_ = ss :: sets
        val s' = update vs y vn
        val ss' = update_set all_sets_ (vs, y, hn)
        val (h, k) = (true_at (A.forall y (oimp a b)) vs, true_at (A.forall y a) vs)
        val at_n = impE (implied (ss' :: all_sets_) s' (a, b) (at_number all_sets_ (y, oimp a b, vs) (assume h) hn)) (at_number all_sets_ (y, a, vs) (assume k) hn)
        val th = impIs [h, k] (impE (iffE2 (universal_at all_sets_ (y, b, vs))) (allInI n omega at_n))
      in is_axiom is_ (by_truth sets [th] (oimp (A.forall y (oimp a b)) (oimp (A.forall y a) (A.forall y b)))) end) | _ => raise MKTDS "scheme")
    val vacuous_truths = scheme "vacuous_axioms" 2 (fn [y, a] => (fn th =>
      let
        val [hy, sa, no, is_] = parts 4 th
        val sets = [set_of hy, sa]
        val h = true_at a vs
        val same = at_with [ss, set_of hn] [vs, vn] (impE (allE a (allSetE meaning_without_name (set_of hy))) no)
        val at_n = close_def_with [] (true_at a (update vs y vn)) (rewrite_member zero (sym same) (open_def (assume h)))
        val th = impI h (impE (iffE2 (universal_at (ss :: sets) (y, a, vs))) (allInI n omega at_n))
      in is_axiom is_ (by_truth sets [th] (oimp a (A.forall y a))) end) | _ => raise MKTDS "scheme")
    (* |- "a = b" is in truths from the equation of the meanings *)
    fun equation_is_truth sets (a, b) e =
      let val th = cong number_part e
      in is_truth sets (A.equal a b) (impE (iffE2 (at_with (List.map (is_set (ss :: sets)) [a, b, vs]) [a, b, vs] truth_of_equation)) th) end
    (* the equation of the meanings of two terms, if a = b is true at s *)
    fun values_equal sets (hs, ht) h =
      let
        val (a, b) = (A.element hs, A.element ht)
        val e = impE (iffE1 (at_with (List.map (is_set (ss :: sets)) [a, b, vs]) [a, b, vs] truth_of_equation)) h
      in trans (sym (whole_number (number_of hs ha))) (trans e (whole_number (number_of ht ha))) end
    val reflexivity_truths = scheme "reflexivity_axioms" 1 (fn [t] => (fn th =>
      let val (ht, is_) = (andE1 th, andE2 th)
      in is_axiom is_ (equation_is_truth [set_of ht] (t, t) (refl (meaning t vs))) end) | _ => raise MKTDS "scheme")
    val replacement_truths = scheme "replacement_axioms" 6 (fn [y, c, s1, t, a, b] => (fn th =>
      let
        val [hy, hs, ht, sub_a, sub_b, is_] = parts 6 th
        val sets = List.map set_of [hy, hs, ht] @ A.substitution_sets sub_a @ A.substitution_sets sub_b
        val (h, k) = (true_at (A.equal s1 t) vs, true_at a vs)
        val e = values_equal sets (hs, ht) (assume h)
        val at_c = impE (iffE1 (substituted (set_of hy) hs sub_a ha)) (assume k)
        val th = impIs [h, k] (impE (iffE2 (substituted (set_of hy) ht sub_b ha)) (move (fn u => true_at c (update vs y u)) e at_c))
      in is_axiom is_ (by_truth sets [th] (oimp (A.shown_context y c) (oimp (A.equal s1 t) (oimp a b)))) end) | _ => raise MKTDS "scheme")
    val induction_truths = scheme "induction_axioms" 4 (fn [y, c, a, e] => (fn th =>
      let
        val [hy, sub_a, sub_e, is_] = parts 4 th
        val sy_ = set_of hy
        val sets = sy_ :: A.substitution_sets sub_a @ A.substitution_sets sub_e
        val all_sets_ = ss :: sets
        val whole = A.forall y (oimp c e)
        val (h, k) = (true_at a vs, true_at whole vs)
        fun at_u u = true_at c (update vs y u)
        val base = move at_u (zero_value [ss] vs) (impE (iffE1 (substituted sy_ A.zero_term sub_a ha)) (assume h))
        fun step hx hp =
          let
            val u = A.element hx
            val s' = update vs y u
            val ha' = allInE (allSetE (impE (allE vs update_is_assignment) ha) sy_) hx
            val ss' = andE1 (open_def ha')
            val in_e = impE (implied (ss' :: all_sets_) s' (c, e) (at_number all_sets_ (y, oimp c e, vs) (assume k) hx)) hp
            val next_term = A.succ_term (A.variable_term hy)
            val sets' = ss' :: set_of hx :: all_sets_
            val y_value = trans (meaning_of_variable sets' (y, s')) (at_with sets' [vs, y, u] update_same)
            val value = trans (succ_value sets' (A.variable y, s'))
                          (cong next (trans (cong number_part y_value) (whole_number hx)))
            val in_c = impE (iffE1 (substituted sy_ next_term sub_e ha')) in_e
            val twice = at_with (set_of (W.next_natural hx) :: sets') [vs, y, u, next u] update_twice
          in move (true_at c) twice (move (fn w => true_at c (update s' y w)) value in_c) end
        val every = allInI n omega (W.natural_induction (w, at_u vw) base step hn)
        val th = impIs [h, k] (impE (iffE2 (universal_at all_sets_ (y, c, vs))) every)
      in is_axiom is_ (by_truth sets [th] (oimp a (oimp whole (A.forall y c)))) end) | _ => raise MKTDS "scheme")
    (* the axioms for S, + and *: f gives the proofs for the pair of axioms from the terms s1 and t *)
    fun pair_scheme name f = scheme name 2 (fn [s1, t] => (fn th =>
      let
        val [hs, ht, cases] = parts 3 th
        val sets = [set_of hs, set_of ht]
        val numbers = (number_of hs ha, number_of ht ha)
        val (first, second) = f (sets, hs, ht, numbers)
      in case concl cases of
           Node (_, _, [e1, e2]) => orE2 cases (is_axiom (assume e1) first) (is_axiom (assume e2) second)
         | _ => raise MKTDS "pair_scheme" end) | _ => raise MKTDS "scheme")
    (* the values of S(a), a + b and a * b at s without number_part *)
    fun two_whole f (na, nb) =
      let val (a, b) = (A.element na, A.element nb)
      in trans (cong (fn w => f w (number_part b)) (whole_number na)) (cong (f a) (whole_number nb)) end
    fun succ_is sets a na = trans (succ_value (ss :: sets) (a, vs)) (cong next (whole_number na))
    fun plus_is sets (a, b) ns = trans (plus_value (ss :: sets) (a, b, vs)) (two_whole sum ns)
    fun times_is sets (a, b) ns = trans (times_value (ss :: sets) (a, b, vs)) (two_whole product ns)
    val successor_truths = pair_scheme "successor_axioms" (fn (sets, hs, ht, (na, nb)) =>
      let
        val (a, b) = (A.element hs, A.element ht)
        val (sa, sb) = (A.succ_term hs, A.succ_term ht)
        val h0 = true_at (A.equal (A.succ a) A.pa_zero) vs
        val e0 = trans (sym (succ_is sets a na)) (trans (values_equal sets (sa, A.zero_term) (assume h0)) (zero_value [ss] vs))
        val not_zero = notI h0 (notE (allSetE next_is_not_zero (set_of na)) e0)
        val h1 = true_at (A.equal (A.succ a) (A.succ b)) vs
        val e1 = trans (sym (succ_is sets a na)) (trans (values_equal sets (sa, sb) (assume h1)) (succ_is sets b nb))
        val same = impE (allInE (allInE next_is_injective na) nb) e1
        val th = impI h1 (impE (iffE2 (at_with (ss :: sets) [a, b, vs] truth_of_equation)) (cong number_part same))
      in (by_truth sets [not_zero] (oneg (A.equal (A.succ a) A.pa_zero)), by_truth sets [th] (oimp (A.equal (A.succ a) (A.succ b)) (A.equal a b))) end)
    val addition_truths = pair_scheme "addition_axioms" (fn (sets, hs, ht, (na, nb)) =>
      let
        val (a, b) = (A.element hs, A.element ht)
        val zero_number = natural (zero_value [ss] vs) W.zero_natural
        val nsb = number_of (A.succ_term ht) ha
        val e0 = trans (plus_is sets (a, A.pa_zero) (na, zero_number)) (trans (cong (sum (meaning a vs)) (zero_value [ss] vs)) (allSetE sum_zero (set_of na)))
        val e1 = trans (plus_is sets (a, A.succ b) (na, nsb)) (trans (cong (sum (meaning a vs)) (succ_is sets b nb))
                   (at_with [set_of na, set_of nb] [meaning a vs, meaning b vs] sum_next))
        val total = trans (succ_is sets (A.plus a b) (number_of (A.plus_term hs ht) ha)) (cong next (plus_is sets (a, b) (na, nb)))
      in (equation_is_truth sets (A.plus a A.pa_zero, a) e0, equation_is_truth sets (A.plus a (A.succ b), A.succ (A.plus a b)) (trans e1 (sym total))) end)
    val multiplication_truths = pair_scheme "multiplication_axioms" (fn (sets, hs, ht, (na, nb)) =>
      let
        val (a, b) = (A.element hs, A.element ht)
        val zero_number = natural (zero_value [ss] vs) W.zero_natural
        val nsb = number_of (A.succ_term ht) ha
        val e0 = trans (times_is sets (a, A.pa_zero) (na, zero_number)) (trans (cong (product (meaning a vs)) (zero_value [ss] vs))
                   (trans (allSetE product_zero (set_of na)) (sym (zero_value [ss] vs))))
        val so_far = allInE (allInE product_is_natural na) nb
        val e1 = trans (times_is sets (a, A.succ b) (na, nsb)) (trans (cong (product (meaning a vs)) (succ_is sets b nb))
                   (impE (at_with [set_of na, set_of nb] [meaning a vs, meaning b vs] product_next) (set_of so_far)))
        val total = trans (plus_is sets (A.times a b, a) (number_of (A.times_term hs ht) ha, na)) (cong (fn w => sum w (meaning a vs)) (times_is sets (a, b) (na, nb)))
      in (equation_is_truth sets (A.times a A.pa_zero, A.pa_zero) e0,
          equation_is_truth sets (A.times a (A.succ b), A.plus (A.times a b) a) (trans e1 (sym total))) end)
    val universal_truths =                                                           (* with a, "for all y, a" is in truths *)
      let
        val (hy, h) = (assume (mem vy A.names), assume (mem va truths))
        val sets = [set_of hy, set_of h]
        val ha' = allInE (allSetE (impE (allE vs update_is_assignment) ha) (set_of hy)) hn
        val at_n = impE (allE (update vs vy vn) (out h)) ha'
      in allInI y A.names (allInI a truths (is_truth sets (A.forall vy va)
           (impE (iffE2 (universal_at (ss :: sets) (vy, va, vs))) (allInI n omega at_n)))) end

    (* ---- the results ---- *)
    (* every axiom of PA is true at each assignment *)
    val arithmetic_axioms_are_true =
      let
        val closed_ = close_def_with [y, a] (sy "isArithmeticClosed" [truths]) (andIs [open_def propositional_truths, instantiation_truths,
          distribution_truths, vacuous_truths, reflexivity_truths, replacement_truths, induction_truths, successor_truths, addition_truths,
          multiplication_truths, universal_truths])
      in close_def_with [x] (sub A.pa truths) (allInI x A.pa (A.least_in (assume (mem vx A.pa)) closed_)) end
    (* PA proves only what is true at each assignment *)
    val arithmetic_is_sound =
      let
        val h = proves A.pa va
        val th = induction A.pa (x, mem vx truths) (fn _ => fn m => by_sub arithmetic_axioms_are_true m)
          (fn (a, b) => fn f => fn g =>
             let val (sb, sa) = (assume (set b), set_of g)
             in is_truth [sb] b (by ([impE (allE vs (out f)) ha, impE (allE vs (out g)) ha] @ truth_facts [sa, sb, ss] vs (oimp a b)) (true_at b vs)) end)
          (assume h)
        val at_s = close_def_with [] (true_at va vs) (open_def (impE (allE vs (out th)) ha))
      in allI a (impI h (allI s (impI (assignment vs) at_s))) end
    val arithmetic_is_consistent =
      let
        val h = proves A.pa code_bot
        val true_bot = impE (allE zero (impE (allE code_bot arithmetic_is_sound) (assume h))) empty_assignment
      in close_def_with [] (consistent A.pa) (notI h (notE (allSetE falsity_is_not_true (is_set [] zero)) true_bot)) end
  end
end;
