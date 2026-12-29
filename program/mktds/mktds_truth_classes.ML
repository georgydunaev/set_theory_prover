(* program/mktds/mktds_truth_classes.ML: examples that satisfy the hypotheses of mktds_selector_proofs.ML.
   Untrusted: every theorem is a value of MKTDSPedestal.thm.

   A truth class t for a class w of atoms holds the formulas that are true when the atoms in w are true and the others
   false. It exists for each w: a value is given by recursion on implications, and the recursion ends because no set is
   built from implications without end (regularity). A truth class is a consistent theory. *)
use "mktds/mktds_selector_proofs.ML";
structure MKTDSTruthClasses =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure S = MKTDSSelectorProofs
    fun swap p z e th = impE (replace z p e) th
    fun value f a = sy "value" [f, a]
    fun trans_class t = sy "isTransClass" [t]
    fun truth t w = sy "isTruthClass" [t, w]
    fun implication t = sy "isImplication" [t]
    val w = V "w" val vw = Var w
    val t = V "t" val vt = Var t
    val bot_set = is_set [] code_bot
    fun prove xs hs th = allIs xs (impIs hs th)
  in
    val () = List.app define_form
      [("isImplication", ["c"], ex a (ex b (conjs [set va, set vb, eq vc (oimp va vb)]))),
       ("isTruthClass", ["t", "w"], conjs
          [neg (mem code_bot vt),
           all_sets [a, b] (iff (mem (oimp va vb) vt) (imp (mem va vt) (mem vb vt))),
           all_set a (imp (neg (implication va)) (iff (mem va vt) (conj (mem va vw) (neg (eq va code_bot)))))])]

    (* ---- implications ---- *)
    val formula_codes = ["code_imp", "code_app", "code_bot", "code_const"]
    (* all sets a b c d. (a --> b) = (c --> d) --> a = c & b = d *)
    val implication_injective =
      let
        val h = eq (oimp va vb) (oimp vc vd)
        val opened_h = impE (#2 (opened ["code_imp", "code_app"] h)) (assume h)
        val (_, outer) = pair_parts [] opened_h                 (* (sign --> a, b) = (sign --> c, d) *)
        val (left, right) = pair_parts [] outer
        val (_, inner) = pair_parts [] left
        val (_, same) = pair_parts [] inner
      in allSetIs [a, b, c, d] (impI h (andI2 same right)) end
    (* {∅} is not {{∅}}, so Bot is no implication *)
    val bot_no_implication =
      let
        val h = implication code_bot
        val z = fresh ()
        val th = obtain (open_def (assume h)) (fn (_, h) => obtain h (fn (_, h) =>
          let
            val [sa, sb, e] = parts 3 h
            val tags = #1 (pair_parts [sa, sb] (impE (#2 (opened formula_codes (concl e))) e))                  (* {0} = {{0}} *)
            val inside = swap (mem zero (Var z)) z tags (impE (allE zero S.self_member) (is_set [] zero))
            val def = trans (unfold [] (one (one zero))) (unfold [x] (sy "upair" [one zero, one zero]))
            val (y, p) = case definiens def of Node (_, [y], [p]) => (y, p) | _ => raise MKTDS "tags"
            val same = impE (class_elim y p zero) (swap (mem zero (Var z)) z def inside)
          in by [same, zero_is_not_one] (bot ()) end))
      in notI h th end
    fun implication_intro (u, v) su sv =     (* |- isImplication(u --> v) *)
      let val (x', y') = (V "@x", V "@y") val e = oimp u v
      in close_def_with [x', y'] (implication e)
           (exI x' (ex y' (conjs [set (Var x'), set (Var y'), eq e (oimp (Var x') (Var y'))])) u
             (exI y' (conjs [set u, set (Var y'), eq e (oimp u (Var y'))]) v (andIs [su, sv, refl e]))) end

    (* ---- induction on implications ---- *)
    (* |- s in t  and  |- u in t, for a transitive class t (ht); subset z th: from th |- z in (s, u) to z in t *)
    fun components ht sets (s, u) subset =
      let
        val whole = pair s u
        val t = case concl ht of Node (_, _, [t]) => t | _ => raise MKTDS "components"
        val z = fresh ()
        fun is_member (r, r') sr first =      (* r in {r, r'} *)
          let val def = unfold [V "@w"] (sy "upair" (if first then [r, r'] else [r', r]))
              val (w, p) = case definiens def of Node (_, [w], [p]) => (w, p) | _ => raise MKTDS "components"
          in swap (mem r (Var z)) z (sym def) (impEs (class_intro w p r) [sr, by [refl r] (put [] r w p)]) end
        val pr = sy "upair" [s, u]
        val spr = is_set sets pr
        (* {s, u} is in (s, u) = {{s}, {s, u}} *)
        val top = swap (mem pr (Var z)) z (sym (unfold [] whole)) (is_member (pr, one s) spr false)
        val within = subset pr top
        fun lower r m = allInE (open_def (allInE (open_def ht) within)) m
      in (lower s (is_member (s, u) (is_set sets s) true), lower u (is_member (u, s) (is_set sets u) false)) end
    (* the same for a and b, where the subset or element is (a --> b) *)
    fun implication_parts ht sets (u, v) subset =
      let
        val whole = oimp u v
        val (_, into, _) = opened ["code_imp", "code_app"] (mem whole vx)
        val z = fresh ()
        fun name_of p = case p of Node ("In", _, [w, _]) => w | _ => raise MKTDS "implication_parts"
        val plain_whole = case concl into of Node (_, _, [_, q]) => name_of q | _ => raise MKTDS "implication_parts"
        val same = let val (n, f, _) = opened ["code_imp", "code_app"] (eq whole whole)
                       val (_, _, b) = opened ["code_imp", "code_app"] (eq plain_whole whole)
                   in impE b (refl plain_whole) end                       (* plain_whole = whole *)
        fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "implication_parts"
        fun inside p m = fn w => fn th => allInE (open_def (allInE (open_def ht) m)) th        (* m: p in t *)
        val (_, second) = components ht sets (split plain_whole) (fn w => fn th => subset w (swap (mem w (Var z)) z same th))
        val rest = #2 (split plain_whole)
        val (first, hv) = components ht sets (split rest) (inside rest second)
        val inner = #1 (split rest)
        val (_, h) = components ht sets (split inner) (inside inner first)
        val (_, hu) = components ht sets (split (#2 (split inner))) (inside (#2 (split inner)) h)
      in (hu, hv) end

    (* If a set is in c whenever it is no implication, or an implication of elements of c, then every set is in c. *)
    val implication_induction =
      let
        val whole_step = all_set x (imp (all_sets [a, b] (imps [eq vx (oimp va vb)] (conj (mem va vc) (mem vb vc)))) (mem vx vc))
        val hstep = assume whole_step
        (* the sets below which there is a set that is not in c *)
        val below = all t (imps [trans_class vt, mem vz vt] (mem va vt))
        val bad_body = ex a (conjs [set va, neg (mem va vc), below])
        val bad = class z bad_body
        val q = V "@q" val vq = Var q val hq = assume (neg (mem vq vc)) val sq = assume (set vq)
        val q_bad = impEs (class_intro z bad_body vq) [sq, exI a (conjs [set va, neg (mem va vc), all t (imps [trans_class vt, mem vq vt] (mem va vt))]) vq
              (andIs [sq, hq, allI t (impI (trans_class vt) (impI (mem vq vt) (assume (mem vq vt))))])]
        val minimal = impE (allE bad (axiom "regularity" none)) (exI (V "u") (mem (Var (V "u")) bad) vq q_bad)
        val absurd = obtain minimal (fn (u, hu) =>
          let
            val u = Var u
            val none = andE2 hu
            (* for a set m not in c: the union of the transitive classes without m *)
            fun without_body m = ex t (conjs [trans_class vt, neg (mem m vt), mem vy vt])
            fun without m = class y (without_body m)
            fun member m z th = impE (class_elim y (without_body m) z) th
            fun enter m z sz t facts = impEs (class_intro y (without_body m) z) [sz, exI (V "t") (conjs [trans_class vt, neg (mem m vt), mem z vt]) t (andIs facts)]
            fun missing m = notI (mem m (without m)) (obtain (member m m (assume (mem m (without m)))) (fn (_, h) => notE (andE1 (andE2 h)) (andE2 (andE2 h))))
            fun closed_down m = (* |- without m is transitive *)
              let val (k, l) = (fresh (), fresh ())
                  val hk = assume (mem (Var k) (without m))
                  val hl = assume (mem (Var l) (Var k))
                  val th = obtain (member m (Var k) hk) (fn (t, h) =>
                    let val [h1, h2, h3] = parts 3 h
                        val lt = allInE (open_def (allInE (open_def h1) h3)) hl
                    in enter m (Var l) (impE (at [Var l, Var k] member_is_set) hl) (Var t) [h1, h2, lt] end)
              in close_def_with [k] (trans_class (without m)) (allInI k (without m)
                   (close_def_with [l] (sub (Var k) (without m)) (allInI l (Var k) th))) end
            fun elements_below m sm hm = fn w => fn hw =>     (* w in u |- w in without m,  for a set m that is not in c *)
              let
                val sw = impE (at [w, u] member_is_set) hw
                val goal = mem w (without m)
                val not_bad = notI (mem w bad) (notE none (exI (V "x") (conj (mem (Var (V "x")) u) (mem (Var (V "x")) bad)) w (andI2 hw (assume (mem w bad)))))
                val tt = V "t"
                val all_t = allI tt (impI (trans_class vt) (impI (mem w vt) (raa_not (mem m vt)
                      (notE (assume (neg goal)) (enter m w sw vt [assume (trans_class vt), assume (neg (mem m vt)), assume (mem w vt)])))))
                val w_bad = impEs (class_intro z bad_body w) [sw, exI a (conjs [set va, neg (mem va vc), all t (imps [trans_class vt, mem w vt] (mem va vt))]) m
                              (andIs [sm, hm, all_t])]
              in raa_not goal (notE not_bad w_bad) end
          in obtain (impE (class_elim z bad_body u) (andE1 hu)) (fn (a0, ha) =>
            let
              val a0 = Var a0
              val [sa, na, ta] = parts 3 ha
              val su = impE (at [u, bad] member_is_set) (andE1 hu)
              (* a0 = u: else {u} with the classes without a0 is transitive, has u and not a0 *)
              val larger_body = disj (eq vy u) (mem vy (without a0))
              val larger = class y larger_body
              fun into_larger z sz th = impEs (class_intro y larger_body z) [sz, th]
              val trans_larger =
                let val (k, l) = (fresh (), fresh ())
                    val hk = assume (mem (Var k) larger) val hl = assume (mem (Var l) (Var k))
                    val sl = impE (at [Var l, Var k] member_is_set) hl
                    val v = fresh ()
                    val case1 = elements_below a0 sa na (Var l) (swap (mem (Var l) (Var v)) v (assume (eq (Var k) u)) hl)
                    val case2 = allInE (open_def (allInE (open_def (closed_down a0)) (assume (mem (Var k) (without a0))))) hl
                    val th = into_larger (Var l) sl (orI2 (eq (Var l) u) (orE2 (impE (class_elim y larger_body (Var k)) hk) case1 case2))
                in close_def_with [k] (trans_class larger) (allInI k larger (close_def_with [l] (sub (Var k) larger) (allInI l (Var k) th))) end
              val a_in = impEs (allE larger ta) [trans_larger, into_larger u su (orI1 (mem u (without a0)) (refl u))]
              val a_is_u = by [impE (class_elim y larger_body a0) a_in, missing a0] (eq a0 u)
              (* the parts of a0 are in c *)
              val premise =
                let
                  val (l, r) = (V "@l", V "@r")
                  val e = assume (eq a0 (oimp (Var l) (Var r)))
                  val sets = [assume (set (Var l)), assume (set (Var r))]
                  val v = fresh ()
                  fun part pick m sm = raa_not (mem m vc)
                    (let val hm = assume (neg (mem m vc))
                         val (h1, h2) = implication_parts (closed_down m) sets (Var l, Var r) (fn w => fn hw =>
                                          elements_below m sm hm w (swap (mem w (Var v)) v a_is_u (swap (mem w (Var v)) v (sym e) hw)))
                     in notE (missing m) (pick (h1, h2)) end)
                in allSetIs [l, r] (impI (concl e) (andI2 (part #1 (Var l) (hd sets)) (part #2 (Var r) (List.nth (sets, 1))))) end
              val st = allSetE hstep sa
              val th = case concl st of
                  Node (_, _, [Node ("AllSet", [a1], [Node ("AllSet", [b1], [_])]), _]) =>
                    impE st (allSetIs [a1, b1] (at_with [] [Var a1, Var b1] premise))
                | _ => raise MKTDS "implication_induction"
            in notE na th end) end)
      in prove [c] [whole_step] (allSetI x (at_with [] [vx] (allSetI q (raa_not (mem vq vc) absurd)))) end

    (* ---- the values ----
       steps: r holds (a, 1) or (a, 0) for each atom a, and with the values of a and b the value of a --> b.
       has i t: (t, i) is in every such r. *)
    val truth_class_exists =
      let
        val (yes, no) = (one zero, zero)
        val r = V "@r" val vr = Var r
        val [p, q] = [V "@p", V "@q"] val (vp, vq) = (Var p, Var q)
        fun atom t = neg (implication t)
        fun is_true t = conj (mem t vw) (neg (eq t code_bot))
        val steps = conjs
          [all_set a (imps [atom va, is_true va] (mem (pair va yes) vr)),
           all_set a (imps [atom va, neg (is_true va)] (mem (pair va no) vr)),
           all_sets [a, b] (imp (mem (pair va no) vr) (mem (pair (oimp va vb) yes) vr)),
           all_sets [a, b] (imp (mem (pair vb yes) vr) (mem (pair (oimp va vb) yes) vr)),
           all_sets [a, b] (imps [mem (pair va yes) vr, mem (pair vb no) vr] (mem (pair (oimp va vb) no) vr))]
        fun always z = all r (imp steps (mem z vr))
        fun has i t = always (pair t i)
        val rules = parts 5 (assume steps)
        fun use th = impE (allE vr th) (assume steps)
        fun intro th = allI r (impI steps th)
        (* the rules for has, for sets u and v *)
        fun rule n sets ts = at_with sets ts (List.nth (rules, n))
        fun value_true sets u h1 h2 = intro (impEs (rule 0 sets [u]) [h1, h2])
        fun value_false sets u h1 h2 = intro (impEs (rule 1 sets [u]) [h1, h2])
        fun by_left sets (u, v) h = intro (impE (rule 2 sets [u, v]) (use h))
        fun by_right sets (u, v) h = intro (impE (rule 3 sets [u, v]) (use h))
        fun by_both sets (u, v) h1 h2 = intro (impEs (rule 4 sets [u, v]) [use h1, use h2])

        fun moved q e th = let val z = fresh () in impE (replace z (q (Var z)) e) th end        (* q s, s = t: q t *)
        (* 0 = 1 or 1 = 0 *)
        fun bits e = notE zero_is_not_one (case concl e of Node (_, _, [Node ("empty_class", _, _), _]) => e | _ => sym e)
        fun differs e = case concl e of Node (_, _, [s, t]) => s <> t | _ => false
        (* H |- not has i t: the pairs that are in every r, without (t, i), are again such an r. If a rule gave (t, i), then
           on_atom or on_implication refutes it. a and b are not free in t. *)
        fun excluded (t, st, i) on_atom on_implication =
          let
            val body = conj (always vz) (neg (eq vz (pair t i)))
            val rest = class z body
            fun out p th = impE (class_elim z body p) th
            val sets = [assume (set va), assume (set vb)]
            val ab = oimp va vb
            fun into su (u, j) th blocked =
              let val e = eq (pair u j) (pair t i)
                  val (e1, e2) = pair_parts [st, su] (assume e)
              in impEs (class_intro z body (pair u j)) [is_set [su] (pair u j),
                   andI2 th (notI e (if differs e2 then bits e2 else blocked e1))] end
            fun atom_rule truth value j =
              let val (h1, h2) = (atom va, truth va)
              in allSetI a (impIs [h1, h2] (into (hd sets) (va, j) (value [hd sets] va (assume h1) (assume h2))
                   (fn e => on_atom (moved atom e (assume h1), moved truth e (assume h2))))) end
            fun implication_rule premises j derive_ =
              let val hs = List.map (fn (u, j) => mem (pair u j) rest) premises
                  val known = ListPair.map (fn ((u, j), h) => andE1 (out (pair u j) (assume h))) (premises, hs)
              in allSetIs [a, b] (impIs hs (into (is_set sets ab) (ab, j) (derive_ known) (fn e => on_implication sets e known))) end
            val five =
              [atom_rule is_true value_true yes, atom_rule (neg o is_true) value_false no,
               implication_rule [(va, no)] yes (fn ks => by_left sets (va, vb) (hd ks)),
               implication_rule [(vb, yes)] yes (fn ks => by_right sets (va, vb) (hd ks)),
               implication_rule [(va, yes), (vb, no)] no (fn ks => by_both sets (va, vb) (hd ks) (List.last ks))]
          in notI (has i t) (notE (andE2 (out (pair t i) (impE (allE rest (assume (has i t))) (andIs five)))) (refl (pair t i))) end

        (* each set has exactly one value *)
        fun one_value t = conj (disj (has yes t) (has no t)) (neg (conj (has yes t) (has no t)))
        val (sp, sq) = (assume (set vp), assume (set vq))
        val atoms =
          let
            val (h, tr, fa) = (assume (atom vp), assume (is_true vp), assume (neg (is_true vp)))
            fun not_atom sets e _ = notE h (moved implication e (implication_intro (va, vb) (hd sets) (List.last sets)))
            val yes_not = excluded (vp, sp, yes) (fn (_, m) => by [m, fa] (bot ())) not_atom
            val no_not = excluded (vp, sp, no) (fn (_, m) => by [m, tr] (bot ())) not_atom
            val if_true = by [value_true [sp] vp h tr, no_not] (one_value vp)
            val if_false = by [value_false [sp] vp h fa, yes_not] (one_value vp)
          in by [impI (is_true vp) if_true, impI (neg (is_true vp)) if_false] (one_value vp) end
        val pq = oimp vp vq
        val implications =       (* one value of p, one value of q |- one value of p --> q *)
          let
            val sets = [sp, sq]
            val spq = is_set sets pq
            fun no_atom (m, _) = notE m (implication_intro (vp, vq) sp sq)
            val (hp, hq) = (assume (one_value vp), assume (one_value vq))
            val both = conj (has yes vp) (has no vq)
            (* a --> b = p --> q: the known values of a and b are values of p and q *)
            fun refuted facts sets' e known =
              let
                val parts = impE (at_with (sets' @ sets) [va, vb, vp, vq] implication_injective) e
                fun move th =
                  case List.find (fn i => concl th = has i va) [yes, no] of
                    SOME i => moved (has i) (andE1 parts) th
                  | NONE => moved (has (if concl th = has yes vb then yes else no)) (andE2 parts) th
              in by (hp :: hq :: facts @ List.map move known) (bot ()) end
            val value_no = by_both sets (vp, vq) (andE1 (assume both)) (andE2 (assume both))
            val if_both = by [value_no, excluded (pq, spq, yes) no_atom (refuted [assume both])] (one_value pq)
            val not_both = assume (neg both)
            val value_yes = by [hp, hq, not_both, impI (has no vp) (by_left sets (vp, vq) (assume (has no vp))),
                                impI (has yes vq) (by_right sets (vp, vq) (assume (has yes vq)))] (has yes pq)
            val if_not = by [value_yes, excluded (pq, spq, no) no_atom (refuted [not_both])] (one_value pq)
          in by [impI both if_both, impI (neg both) if_not] (one_value pq) end
        val all_have_one =       (* all sets x. one_value x, by induction *)
          let
            val good = class z (one_value vz)
            fun enter t st th = impEs (class_intro z (one_value vz) t) [st, th]
            fun leave t th = impE (class_elim z (one_value vz) t) th
            val premise = all_sets [a, b] (imps [eq vx (oimp va vb)] (conj (mem va good) (mem vb good)))
            val (sx, h) = (assume (set vx), assume premise)
            val from_parts = obtain (open_def (assume (implication vx))) (fn (l, th) => obtain th (fn (m, th) =>
              let
                val [sl, sm, e] = parts 3 th
                val both = impE (at_with [sl, sm] [Var l, Var m] h) e
                val inst = at_with [sl, sm] [Var l, Var m] (allSetIs [p, q] (impIs [one_value vp, one_value vq] implications))
              in moved one_value (sym e) (impEs inst [leave (Var l) (andE1 both), leave (Var m) (andE2 both)]) end))
            val from_atom = impE (at_with [sx] [vx] (allSetI p (impI (atom vp) atoms))) (assume (atom vx))
            val th = by [impI (implication vx) from_parts, impI (atom vx) from_atom] (one_value vx)
            val step = allSetI x (impI premise (enter vx sx th))
            val every = impE (allE good implication_induction) step
          in allSetI p (leave vp (allSetE every sp)) end
        val truths = class z (has yes vz)
        fun is_in t st = (impI (has yes t) (impEs (class_intro z (has yes vz) t) [st, assume (has yes t)]), class_elim z (has yes vz) t)
        fun one_at t st = at_with [st] [t] all_have_one
        val (sa, sb) = (assume (set va), assume (set vb))
        val falsity =
          let val sets = [bot_set]
              val (h, fa) = (atom vp, neg (is_true vp))
              val rule = at_with sets [code_bot] (allSetI p (impIs [h, fa] (value_false [sp] vp (assume h) (assume fa))))
              val value = impEs rule [bot_no_implication, by [refl code_bot] (neg (is_true code_bot))]
          in by [value, one_at code_bot bot_set, #2 (is_in code_bot bot_set)] (neg (mem code_bot truths)) end
        val implications_true =
          let
            val sets = [sa, sb]
            val sab = is_set sets (oimp va vb)
            fun moved_to_ab th = at_with sets [va, vb] (allSetIs [p, q] th)
            val (p0, q1, p1, q0) = (has no vp, has yes vq, has yes vp, has no vq)
            val left = moved_to_ab (impI p0 (by_left [sp, sq] (vp, vq) (assume p0)))
            val right = moved_to_ab (impI q1 (by_right [sp, sq] (vp, vq) (assume q1)))
            val both = moved_to_ab (impIs [p1, q0] (by_both [sp, sq] (vp, vq) (assume p1) (assume q0)))
            fun facts t st = let val (i, j) = is_in t st in [i, j, one_at t st] end
          in allSetIs [a, b] (by (left :: right :: both :: facts va sa @ facts vb sb @ facts (oimp va vb) sab)
                                 (iff (mem (oimp va vb) truths) (imp (mem va truths) (mem vb truths)))) end
        val atoms_true =
          let
            fun at_a th = at_with [sa] [va] (allSetI p th)
            val (h, tr, fa) = (atom vp, is_true vp, neg (is_true vp))
            val if_true = at_a (impIs [h, tr] (value_true [sp] vp (assume h) (assume tr)))
            val if_false = at_a (impIs [h, fa] (value_false [sp] vp (assume h) (assume fa)))
            val (i, j) = is_in va sa
          in allSetI a (impI (atom va) (by [assume (atom va), if_true, if_false, i, j, one_at va sa] (iff (mem va truths) (is_true va)))) end
        val th = close_def_with [a, b] (truth truths vw) (andIs [falsity, implications_true, atoms_true])
      in allI w (exI t (truth vt vw) truths th) end

    (* ---- theories made of truth classes ---- *)
    (* What is proved from axioms that are in a truth class t is in t. *)
    val truth_class_is_sound =
      let
        val hs = [truth vt vw, sub vd vt, proves vd va]
        val rule = List.nth (parts 3 (open_def (assume (hd hs))), 1)
        val th = induction vd (x, mem vx vt) (fn _ => fn m => allInE (open_def (assume (List.nth (hs, 1)))) m)
                   (fn (a, b) => fn f => fn h => impE (impE (iffE1 (at_with [impE (at [a, vt] member_is_set) h] [a, b] rule)) f) h)
                   (assume (List.last hs))
      in prove [t, w, d, a] hs th end
    (* facts about membership in a truth class (ht), for by: one for each implication and each Bot in the formulas *)
    fun truth_facts ht sets fs =
      let
        val [no_bot, implications, _] = parts 3 (open_def ht)
        fun facts f = case f of
            Node ("code_imp", _, [a, b]) => at_with [is_set sets a, is_set sets b] [a, b] implications :: facts a @ facts b
          | _ => if f = code_bot then [no_bot] else []
      in List.concat (List.map (facts o plain) fs) end

    (* |- isTheory(t), where member f sets is |- f in t for each axiom f of propositional logic over the sets given *)
    fun is_theory t member =
      let
        val names = List.map (fn _ => fresh ()) [1, 2, 3, 4]
        val def = unfold names propositional
        val (y, p) = case definiens def of Node (_, [y], [p]) => (y, p) | _ => raise MKTDS "is_theory"
        val m = mem vx propositional
        val v = fresh ()
        fun three th k = obtain th (fn (a, h) => obtain h (fn (b, h) => obtain h (fn (c, h) => k (Var a, Var b, Var c, h))))
        val th = three (impE (class_elim y p vx) (swap (mem vx (Var v)) v def (assume m))) (fn (a, b, c, h) =>
          let
            val [sa, sb, sc, cases] = parts 4 h
            fun one_case f = swap (mem (Var v) t) v (sym (assume (eq vx f))) (up_to_plain (mem f t) (member (plain f) [sa, sb, sc]))
          in orE2 cases (one_case (axiom_k a b)) (orE2 (assume (disj (eq vx (axiom_s a b c)) (eq vx (axiom_dn a))))
               (one_case (axiom_s a b c)) (one_case (axiom_dn a))) end)
      in close_def_with [] (theory t) (close_def_with [x] (sub propositional t) (allInI x propositional th)) end

    (* A theory of the formulas that are true in both of the truth classes t0 and t1, and an operator b on it. *)
    local
      val (t0, t1) = (V "@t0", V "@t1")
      val (v0, v1) = (Var t0, Var t1)
      val atom = zero                                   (* ∅ is an atom: no pair, so neither Bot nor an implication *)
      val both = class z (conj (mem vz v0) (mem vz v1))
      val top = oimp code_bot code_bot
      val top_set = is_set [] top
      fun truths w0 w1 = [assume (truth v0 w0), assume (truth v1 w1)]
      fun in_both sets f (h0, h1) = impEs (class_intro z (conj (mem vz v0) (mem vz v1)) f) [is_set sets f, andI2 h0 h1]
      fun from_both th = case concl th of Node (_, _, [f, _]) => impE (class_elim z (conj (mem vz v0) (mem vz v1)) f) th | _ => raise MKTDS "from_both"
      (* Proves(both, f), if by finds f true in t0 and t1 from the facts *)
      fun provable hts sets facts f =
        let
          val g = plain f
          val known = facts @ List.concat (List.map (fn ht => truth_facts ht sets [g]) hts)
          val m = in_both sets g (by known (mem g v0), by known (mem g v1))
        in up_to_plain (proves both f) (impE (at_with [is_set sets g] [both, g] proves_axiom) m) end
      (* |- f in t0 & f in t1  from  |- Proves(both, f) *)
      val closed_both =
        let val h = assume (proves both va)
            fun sound t w = impEs (at [t, w, both, va] truth_class_is_sound) [assume (truth t w), 
                  close_def_with [z] (sub both t) (allInI z both (by [impI (mem vz both) (from_both (assume (mem vz both))), assume (mem vz both)] (mem vz t)))]
        in fn (w0, w1) => fn th => case concl th of
             Node (_, _, [_, f]) =>
               let val g = plain f
                   fun one (t, w) = impE (sound t w) h
                   val th' = allI a (impI (proves both va) (andI2 (one (v0, w0)) (one (v1, w1))))
               in impE (allE g th') (up_to_plain (proves both g) th) end
           | _ => raise MKTDS "closed_both" end
      fun theory_both hts = is_theory both (fn f => fn sets =>
        let val known = List.concat (List.map (fn ht => truth_facts ht sets [f]) hts)
        in in_both sets f (by known (mem f v0), by known (mem f v1)) end)
    in
      (* b: the pairs (a, y) with values a y; facts sets a: isSet a gives what is known about value(b, a) in t0 and t1 *)
      (* e, a formula true in both, is the "proof formula"; e_facts ht: what is known about it if it is an atom.
         more (b, d, e): one more thing that the example satisfies, proved by last_part *)
      fun example (w0, w1) values facts goal_formula (e, e_facts) more last_part =
        let
          val hts = truths w0 w1
          val b = pairs_with (V "@x") (V "@y") (values (Var (V "@x")) (Var (V "@y")))
          val box = value b
          fun box_facts sa f = facts hts (b, f, sa)                 (* (isSet (box f), facts) *)
          (* what is known about value(b, f) for each part of the formulas fs; sets of the variables *)
          fun all_boxes sets [] = (sets, [])
            | all_boxes sets (Node ("value", _, [_, f]) :: rest) =
                let val (sets, k) = all_boxes sets [f]
                    val (s, more) = box_facts (is_set sets f) f
                    val (sets, l) = all_boxes (s :: sets) rest
                in (sets, k @ truth_all hts sets f @ more @ l) end
            | all_boxes sets (Node ("code_imp", _, [f, g]) :: rest) = all_boxes sets (f :: g :: rest)
            | all_boxes sets (_ :: rest) = all_boxes sets rest
          and truth_all hts sets f = List.concat (List.map (fn ht => e_facts ht @ truth_facts ht sets [f]) hts)
          fun shown sets extra f = let val (sets, k) = all_boxes sets [plain f] in provable hts sets (extra @ k) f end
          fun known sets th =       (* the facts that Proves(both, f) gives *)
            case concl th of
              Node (_, _, [_, f]) => let val (sets, k) = all_boxes sets [plain f]
                                     in closed_both (w0, w1) th :: k @ truth_all hts sets (plain f) end
            | _ => raise MKTDS "known"
          val (sa, sc) = (assume (set va), assume (set vc))
          val operator_th = close_def_with [a, c] (sy "isProvabilityOperator" [b, both]) (andIs
            [allSetI a (#1 (box_facts sa va)),
             allSetI a (let val h = proves both va in impI h (shown [sa] (known [sa] (assume h)) (box va)) end),
             allSetIs [a, c] (shown [sa, sc] [] (oimp (box (oimp va vc)) (oimp (box va) (box vc)))),
             allSetI a (shown [sa] [] (oimp (box va) (box (box va))))])
          val g = V "g" val vg = Var g
          (* the fixed point of g <-> (b(g) --> a) is b(a) --> a *)
          val fixed = close_def_with [a, g] (sy "hasFixedPoints" [b, both]) (allSetI a
            (let
               val point = oimp (box va) va
               val (sb, _) = box_facts sa va
               val sets = [sb, sa]
               fun body g = conjs [set g, proves both (oimp g (oimp (box g) va)), proves both (oimp (oimp (box g) va) g)]
             in exI g (body vg) point (andIs [is_set sets point, shown sets [] (oimp point (oimp (box point) va)),
                                              shown sets [] (oimp (oimp (box point) va) point)]) end))
          (* the formula e *)
          val f = goal_formula box
          val c_cases = disj (eq vc code_bot) (eq vc (box code_bot))
          val quantifier =
            let val h = proves both (oimp e vc)
                fun one u = let val same = assume (eq vc u) val z = fresh ()
                                val h' = swap (proves both (oimp e (Var z))) z same (assume h)
                            in swap (proves both (oimp (box f) (Var z))) z (sym same) (shown [] (known [] h') (oimp (box f) u)) end
            in allI c (impIs [c_cases, h] (orE2 (assume c_cases) (one code_bot) (one (box code_bot)))) end
          val formula_th = close_def_with [c] (sy "isProofFormula" [e, f, b, both]) (andIs
            [is_set [] e, shown [] [] (oimp e (box f)), shown [] [] (oimp e (box e)), shown [] [] (oimp (oneg e) (box (oneg e))), quantifier])
          val last_th = last_part {b = b, box = box, box_set = #1 (box_facts bot_set code_bot), known = known [], shown = shown [] [], theory_d = theory_both hts,
                                   box_of = fn (sf, f) => #1 (box_facts sf f)}
          val parts_ = andIs [theory_both hts, operator_th, fixed, formula_th, last_th]
          val (bb, dd, ee) = (V "b", V "d", V "e")
          fun statement (b, d, e) = conjs
            [theory d, sy "isProvabilityOperator" [b, d], sy "hasFixedPoints" [b, d],
             sy "isProofFormula" [e, goal_formula (value b), b, d], more (b, d, e)]
          val (x1, x2, x3) = (Var bb, Var dd, Var ee)
          val th = exI bb (ex dd (ex ee (statement (x1, x2, x3)))) b
                     (exI dd (ex ee (statement (b, x2, x3))) both (exI ee (statement (b, both, x3)) e parts_))
          fun with_truth t w th = obtain (allE w truth_class_exists) (fn (t', h) =>
            impE (allE (Var t') (allI t (impI (truth (Var t) w) th))) h)
        in with_truth t0 w0 (with_truth t1 w1 th) end
      val (example_top, example_atom, example_both) = (top, atom, both)
    end
    (* b(a) = (Bot --> Bot) for each a. So d proves b(Bot): the theory is consistent and "proves its inconsistency". *)
    fun top_values _ y = eq y example_top
    fun top_value (b, f, sf) =      (* |- value(b, f) = example_top *)
      S.value_of_pairs [sf] (V "@x", V "@y", top_values () (Var (V "@y"))) (f, example_top) (refl example_top) (fn _ => fn out => out)
    fun top_facts hts (b, f, sf) =
      let
        val e = top_value (b, f, sf)
        val v = value b f
        val z = fresh ()
        fun move q th = swap (q (Var z)) z (sym e) th
        val k = List.concat (List.map (fn ht => truth_facts ht [] [example_top]) hts)
        fun true_in ht = case concl ht of Node (_, _, [t, _]) => move (fn u => mem u t) (by k (mem example_top t)) | _ => raise MKTDS "facts"
      in (move set (is_set [] example_top), List.map true_in hts) end
    val consistency_example =
      example (zero, zero) top_values top_facts (fn _ => code_bot) (example_top, fn _ => []) (fn (_, d, _) => neg (proves d code_bot))
           (fn {known, ...} => let val h = proves example_both code_bot in notI h (by (known (assume h)) (bot ())) end)
    (* t0 makes the atom ∅ true, t1 does not; b(a) is a formula true in both if a is true in t0, else ∅.
       As in a Kripke model with two worlds: t1 sees t0, and t0 sees nothing. *)
    fun not_falsity_box (b, d) = neg (proves d (value b code_bot))
    (* w0 and w1 are the atoms that t0 and t1 make true: ∅ is in w0 and not in w1 *)
    fun two_worlds (w0, w1) (q_in_w0, q_not_in_w1) e more last_part =
      let
        val q = example_atom
        val spec_in = V "@t0"
        fun values a y = disj (conj (mem a (Var spec_in)) (eq y example_top)) (conj (neg (mem a (Var spec_in))) (eq y q))
        val z = fresh ()
        fun not_a_pair u = case u of Node ("pair", _, [s, t]) => impE (at [s, t] MKTDSSideConditions.pair_is_not_empty) (is_set [] s) | _ => raise MKTDS "not_a_pair"
        val q_no_bot = let val h = eq q code_bot
                           val def = trans (assume h) (trans (unfold [] code_bot) (unfold [] (definiens (unfold [] code_bot))))
                       in notI h (notE (not_a_pair (definiens def)) (sym def)) end
        val q_atom = let val h = implication q
                     in notI h (obtain (open_def (assume h)) (fn (_, h) => obtain h (fn (_, h) =>
                          let val [sa, sb, e] = parts 3 h
                              val (n, f, _) = opened ["code_imp", "code_app"] (concl e)
                              val e = impE f e
                              val u = definiens e
                              val not_empty = case u of Node (_, _, [s, t]) => impE (at [s, t] MKTDSSideConditions.pair_is_not_empty) (is_set [sa, sb] s) | _ => raise MKTDS "q_atom"
                          in notE not_empty (sym e) end))) end
        fun atom_in ht = case parts 3 (open_def ht) of [_, _, r] => impE (allSetE r (is_set [] q)) q_atom | _ => raise MKTDS "atom_in"
        fun facts hts (b, f, sf) =
          let
            val v = value b f
            val c = mem f (Var spec_in)
            fun value_if c t = S.value_of_pairs [sf] (V "@x", V "@y", values (Var (V "@x")) (Var (V "@y"))) (f, t)
                                 (by [assume c, refl t] (values f t)) (fn w => fn out => by [out, assume c] (eq w t))
            fun move q e th = let val z = fresh () in swap (q (Var z)) z (sym e) th end
            val k = List.concat (List.map (fn ht => truth_facts ht [] [example_top]) hts)
            val [h0, h1] = hts
            val (v0, v1) = (Var (V "@t0"), Var (V "@t1"))
            val (yes, no) = (value_if c example_top, value_if (neg c) q)
            fun cases p in_yes in_no = by [impI c (move p yes in_yes), impI (neg c) (move p no in_no)]
            val q0 = by [atom_in h0, q_in_w0, q_no_bot] (mem q v0)
            val q1 = by [atom_in h1, q_not_in_w1] (neg (mem q v1))
            val v_set = cases set (is_set [] example_top) (is_set [] q) (set v)
            val in0 = cases (fn u => mem u v0) (by k (mem example_top v0)) q0 (mem v v0)
            val in1 = by [impI c (move (fn u => mem u v1) yes (by k (mem example_top v1))), impI (neg c) (move (fn u => neg (mem u v1)) no q1)]
                        (iff (mem v v1) c)
          in (v_set, [in0, in1]) end
        fun no_proof {box, known, ...} = let val h = proves example_both (box code_bot) in notI h (by (known (assume h)) (bot ())) end
      in example (w0, w1) values facts (fn box => box code_bot) e more (fn known => last_part (no_proof known) known) end
    val zero_in_one_zero = impE (allE zero S.self_member) (is_set [] zero)
    val zero_not_in_zero =
      let val h = mem zero zero val z = fresh () val def = unfold [V "@w"] zero
      in case definiens def of Node (_, [y], [p]) => notI h (impE (class_elim y p zero) (swap (mem zero (Var z)) z def (assume h))) | _ => raise MKTDS "empty" end
    val inconsistency_example = two_worlds (one zero, zero) (zero_in_one_zero, zero_not_in_zero) (example_top, fn _ => [])
      (fn (b, d, _) => not_falsity_box (b, d)) (fn no => fn _ => no)
    (* propositional logic does not prove falsity *)
    val propositional_logic_consistent =
      let
        val h = proves propositional code_bot
        fun open_all n th k = if n = 0 then k th else obtain th (fn (_, th) => open_all (n - 1) th k)
        val th = open_all 3 consistency_example (fn ex =>
          let
            val consistent_ = List.last (parts 5 ex)
            val included = open_def (andE1 ex)
            val d = case concl included of Node (_, _, [_, d]) => d | _ => raise MKTDS "propositional_logic_consistent"
            val larger = with_proof (assume h) (fn (u, hu) =>
              proves_intro (impEs (at [Var u, code_bot, propositional, d] S.more_axioms) [included, hu]))
          in notE consistent_ larger end)
      in close_def_with [] (consistent propositional) (notI h th) end

    (* ---- a selector proof in a consistent theory ----
       d: the truth class that makes one atom true, v = "all x. x", where x is the open variable. The indices are the
       formulas of d, f(n) = n, s(n) = by_axiom(n), and p is the open variable. A formula n of d names the pair of s(n) and f(n), and Bot
       names the pair of ∅ and Bot. So p(t) is t: a formula of d if it names a proof, else Bot. *)
    (* |- t = {w | p} gives |- z in t --> p[z/w], and from isSet z and p[z/w]: z in t *)
    fun leave_class def th =
      case (concl def, concl th) of
        (Node (_, _, [_, Node (_, [w], [p])]), Node (_, _, [u, _])) =>
          let val v = fresh () in impE (class_elim w p u) (swap (mem u (Var v)) v def th) end
      | _ => raise MKTDS "leave_class"
    fun one_def a = trans (unfold [] (one a)) (unfold [V "@w"] (sy "upair" [a, a]))
    fun in_one th = case concl th of      (* z in {a} gives z = a *)
        Node (_, _, [u, Node (_, _, [a])]) => by [leave_class (one_def a) th] (eq u a) | _ => raise MKTDS "in_one"
    fun not_in_empty th = leave_class (unfold [V "@w"] zero) th                                     (* z in ∅ gives Bot *)
    fun own a sa = impE (allE a S.self_member) sa
    (* a tag is ∅, {∅}, {{∅}} or {{{∅}}}: from an equation of two different tags follows Bot *)
    fun tags_differ e =
      let val v = fresh () in
        case concl e of
          Node (_, _, [Node ("singleton", _, [a]), Node ("singleton", _, [_])]) =>
            tags_differ (in_one (swap (mem a (Var v)) v e (own a (is_set [] a))))
        | Node (_, _, [Node ("singleton", _, [a]), _]) => not_in_empty (swap (mem a (Var v)) v e (own a (is_set [] a)))
        | _ => tags_differ (sym e)
      end
    val code_symbols = ["code_var", "code_const", "code_app", "code_bind", "code_imp", "code_all", "code_bot"]
    fun as_pairs sets e = pair_parts sets (impE (#2 (opened code_symbols (concl e))) e)
    fun codes_differ sets e = tags_differ (#1 (as_pairs sets e))              (* different kinds of codes are not equal *)
    fun differ sets s t = let val e = eq s t in notI e (codes_differ sets (assume e)) end

    (* the open variable is free in itself *)
    val open_variable_is_free =
      let
        val h = sy "NotFreeIn" [zero, open_variable]
        val body = neg (eq vz open_variable)
        val rest = class z body
        fun into sets u no = impEs (class_intro z body u) [is_set sets u, no]
        fun inside u = mem u rest
        fun set_in u = impE (at [u, rest] member_is_set) (assume (inside u))
        val names = [V "@r", y, z]
        val (sy_, sz) = (assume (set vy), assume (set vz))
        val vars = let val u = sy "code_var" [vy] val e = eq u open_variable val h = neg (eq zero vy)
                   in allSetI y (impI h (into [sy_] u (notI e (notE (assume h) (sym (#2 (as_pairs [sy_] (assume e)))))))) end
        fun plain_code sets u = into sets u (differ sets u open_variable)
        val z' = V "z'"
        val consts = allSetI y (plain_code [sy_] (sy "code_const" [vy]))
        val apps = allIs [y, z] (impIs [inside vy, inside vz] (plain_code [set_in vy, set_in vz] (code_app vy vz)))
        val own_binders = allSetI y (plain_code [sy_] (code_bind zero vy))
        val binders = allSetI y (allI z (impI (inside vz) (plain_code [sy_, set_in vz] (code_bind vy vz))))
        val out = impE (allE rest (open_def_with names (assume h))) (andIs [vars, consts, apps, own_binders, binders])
      in notI h (notE (impE (class_elim z body open_variable) out) (refl open_variable)) end
    (* all e t. isInstance(e, open variable, t) --> isSet t --> e = t *)
    val instance_of_open_variable =
      let
        val [p, q, r1, r2, y'] = List.map (fn n => V n) ["a", "b", "c", "e", "y"]
        val (k, l) = (V "@k", V "@l")
        val h = sy "isInstance" [Var k, open_variable, Var l]
        val spec = (V "@x", V "@y", imp (eq (Var (V "@x")) open_variable) (eq (Var (V "@y")) (Var l)))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        val sl = assume (set (Var l))
        fun into sets st th = impE (#1 (in_pairs sets spec st)) th
        fun never sets (u, v) = into sets (u, v) (impI (eq u open_variable) (raa (eq v (Var l)) (codes_differ sets (assume (eq u open_variable)))))
        fun inside u v = mem (pair u v) whole
        val [a, b, c, e, y] = [p, q, r1, r2, y']
        val [va, vb, vc, ve, vy] = List.map Var [a, b, c, e, y]
        val sets = List.map (fn u => assume (set u)) [va, vb, vc, ve, vy]
        val first = into [sl] (open_variable, Var l) (impI (eq open_variable open_variable) (refl (Var l)))
        val second =
          let val n = sy "NotFreeIn" [zero, va] val q = eq va open_variable val v = fresh ()
          in allSetI a (impI n (into sets (va, va) (impI q (raa (eq va (Var l))
               (notE open_variable_is_free (swap (sy "NotFreeIn" [zero, Var v]) v (assume q) (assume n))))))) end
        val third = close_def_with [a, b, c, e] (sy "isApplicationClosed" [whole]) (allSetIs [a, b, c, e] (impIs [inside va vb, inside vc ve] (never sets (code_app va vc, code_app vb ve))))
        val fourth = close_def_with [y, a, b] (sy "isBindingClosed" [whole, zero, Var l]) (allSetIs [y, a, b] (impIs [neg (eq vy zero), sy "NotFreeIn" [vy, Var l], inside va vb]
                                           (never sets (code_bind vy va, code_bind vy vb))))
        val closed_ = close_def_with [a] (sy "isSubstitutionClosed" [whole, zero, Var l]) (andIs [first, second, third, fourth])
        val [se, _, all_r] = parts 3 (S.open_instance (assume h))
        val out = impE (#2 (in_pairs [se] spec (open_variable, Var k))) (impE (allE whole all_r) closed_)
        val th = allIs [k, l] (impIs [h, set (Var l)] (impE out (refl open_variable)))
      in allIs [e, V "t"] (at [ve, Var (V "t")] th) end

    (* An example for both halves of Proposition 3(i): the worlds of inconsistency_example, with the open variable e as an atom
       true in both. The one index is Bot, and Bot names the pair of ∅, which is no proof, and b(Bot). *)
    val inconsistency_scheme_example =
      let
        fun code_is_not_empty c =       (* not c = ∅, for a code c: a pair *)
          let val h = eq c zero val (_, f, _) = opened code_symbols h val same = impE f (assume h)
          in case concl same of
               Node (_, _, [Node ("pair", _, [r, s]), _]) => notI h (notE (impE (at [r, s] MKTDSSideConditions.pair_is_not_empty) (is_set [] r)) same)
             | _ => raise MKTDS "code_is_not_empty" end
        val e = open_variable
        val se = is_set [] e
        val (w0, w1) = (sy "upair" [zero, e], one e)
        fun member u (r, s) =      (* u in {r, s}, where u is r or s *)
          let val def = unfold [V "@w"] (sy "upair" [r, s]) val z = fresh ()
          in case definiens def of
               Node (_, [y], [p]) => swap (mem u (Var z)) z (sym def) (impEs (class_intro y p u) [is_set [] u, by [refl u] (put [] u y p)])
             | _ => raise MKTDS "member" end
        val not_in_w1 = let val h = mem zero w1 in notI h (notE (code_is_not_empty e) (sym (in_one (assume h)))) end
        val e_no_implication = let val h = sy "isImplication" [e] in notI h (obtain (open_def (assume h)) (fn (_, h) => obtain h (fn (_, h) =>
              let val [sa, sb, same] = parts 3 h in codes_differ [sa, sb] same end))) end
        fun e_true ht = case concl ht of
            Node (_, _, [t, w]) =>
              let val in_w = if w = w1 then own e se else member e (zero, e)
              in [by [impE (allSetE (List.last (parts 3 (open_def ht))) se) e_no_implication, in_w, differ [] e code_bot] (mem e t)] end
          | _ => raise MKTDS "e_true"
        val [m, t, u] = List.map V ["m", "t", "u"]
        val (r, vr) = (V "r", Var (V "r"))
        fun names_one bb e m (t, u, r) = conj (mem (pair t (pair u bb)) m) (sy "isInstance" [r, e, t])
        fun named b e m = ex t (ex u (ex r (names_one (value b code_bot) e m (Var t, Var u, vr))))
        fun one_name (b, d, e) m = conj (sy "isProofPredicate" [e, m, d]) (named b e m)
        fun more (b, d, e) = conj (not_falsity_box (b, d)) (ex m (one_name (b, d, e) (Var m)))
        fun last_part no {b, box, box_set, shown, ...} =
          let
            val d = example_both
            val falsity_box = box code_bot
            val (x', y') = (V "@x", V "@y")
            fun names_of t w = conj (eq t code_bot) (eq w (pair zero falsity_box))
            val spec = (x', y', names_of (Var x') (Var y'))
            val names = pairs_with (#1 spec) (#2 spec) (#3 spec)
            val w = pair zero falsity_box
            val here = impE (#1 (in_pairs [box_set] spec (code_bot, w))) (andI2 (refl code_bot) (refl w))
            val itself = S.instance_intro [bot_set] (code_bot, e, code_bot) (fn h => hd (parts 4 (open_def h)))
            fun q (t, u, r) = names_one falsity_box e names (t, u, r)
            val some_name = exI t (ex u (ex r (q (Var t, Var u, vr)))) code_bot (exI u (ex r (q (code_bot, Var u, vr))) zero
                              (exI r (q (code_bot, zero, vr)) code_bot (andI2 here itself)))
            val [a, k] = List.map V ["a", "e"]
            val (vt, vu, va, vk) = (Var t, Var u, Var a, Var k)
            val sets = List.map (fn v => assume (set v)) [vt, vu, va, vk]
            val (h1, h2) = (mem (pair vt (pair vu va)) names, sy "isInstance" [vk, e, vt])
            val predicate =
              let
                val pr = proof vu va d
                val z = fresh ()
                val at_name = impE (#2 (in_pairs (box_set :: sets) spec (vt, pair vu va))) (assume h1)
                val u_is = #1 (pair_parts (box_set :: sets) (andE2 at_name))
                val none = notI pr (notE (at [va, d] S.proof_is_nonempty) (swap (proof (Var z) va d) z u_is (assume pr)))
                val k_is = trans (impEs (at [vk, vt] instance_of_open_variable) [assume h2, hd sets]) (andE1 at_name)      (* k = Bot *)
                val refuted = swap (proves d (oneg (Var z))) z (sym k_is) (shown (oneg code_bot))
              in allSetIs [t, u, a, k] (impIs [h1, h2] (by [none, refuted] (conj (imp pr (proves d vk)) (imp (neg pr) (proves d (oneg vk)))))) end
            val predicate = close_def_with [t, u, a, k] (sy "isProofPredicate" [e, names, d]) predicate
          in andI2 no (exI m (one_name (b, d, e) (Var m)) names (andI2 predicate some_name)) end
      in two_worlds (w0, w1) (member zero (zero, e), not_in_w1) (e, e_true) more last_part end

    val selector_proof_example =
      let
        val v = code_all open_variable
        val sv = is_set [] v
        val dv = V "@d" val d = Var dv
        val ht = assume (truth d (one v))
        val [no_bot, implications, atoms] = parts 3 (open_def ht)
        fun in_d_set h = case concl h of Node (_, _, [u, _]) => impE (at [u, d] member_is_set) h | _ => raise MKTDS "in_d_set"
        val moved = fn q => fn e => fn th => let val z = fresh () in swap (q (Var z)) z e th end
        (* the atoms: all x. c is in d iff it is v *)
        fun no_implication c sc =
          let val h = implication (code_all c)
          in notI h (obtain (open_def (assume h)) (fn (_, h) => obtain h (fn (_, h) =>
               let val [sa, sb, e] = parts 3 h in codes_differ [sc, sa, sb] e end))) end
        fun universal c sc =
          impE (at_with [is_set [sc] (code_all c)] [code_all c] atoms) (no_implication c sc)
        val v_in = by [universal open_variable (is_set [] open_variable), own v sv, differ [] v code_bot] (mem v d)
        (* theory, consistency *)
        val theory_d = is_theory d (fn f => fn sets => by (truth_facts ht sets [f]) (mem f d))
        val reflexive = close_def_with [x] (sub d d) (allInI x d (assume (mem vx d)))
        fun sound th = case concl th of
            Node (_, _, [_, f]) => impEs (at [d, one v, d, f] truth_class_is_sound) [ht, reflexive, th] | _ => raise MKTDS "sound"
        val consistent_d = let val h = proves d code_bot in close_def_with [] (consistent d) (notI h (notE no_bot (sound (assume h)))) end
        fun axiom_proved m = case concl m of
            Node (_, _, [f, _]) => impE (at_with [in_d_set m] [d, f] proves_axiom) m | _ => raise MKTDS "axiom_proved"
        (* instances: d proves (all x. c) --> c(n) for n in d *)
        val (n, vn) = (V "n", Var (V "n"))
        val hn = assume (mem vn d)
        val sn = in_d_set hn
        val (e, ve) = (V "e", Var (V "e"))
        val (sc, se) = (assume (set vc), assume (set ve))
        val instances_d =
          let
            val h = sy "isInstance" [ve, vc, vn]
            val f = oimp (code_all vc) ve
            val m = mem (code_all vc) d
            val is_v = in_one (by [universal vc sc, assume m] (mem (code_all vc) (one v)))
            (* c is the open variable: code_all(c) is the pair of a tag and (∅, (tag, (sign, c))) *)
            fun inner n th = if n = 0 then th else inner (n - 1) (#2 (pair_parts [sc] th))
            val body = up_to code_symbols (eq vc open_variable) (inner 3 (#2 (as_pairs [sc] is_v)))
            val e_is_n = impEs (at [ve, vn] instance_of_open_variable) [moved (fn u => sy "isInstance" [ve, u, vn]) body (assume h), sn]
            val e_in = impI m (moved (fn u => mem u d) (sym e_is_n) hn)
            val sf = is_set [sc, se] f
            val whole = by [e_in, at_with [is_set [sc] (code_all vc), se] [code_all vc, ve] implications] (mem f d)
          in close_def_with [n, c, e] (sy "hasInstances" [d, d]) (allInI n d (allSetIs [c, e] (impI h
               (impE (at_with [sf] [d, f] proves_axiom) whole)))) end
        (* f(n) = n, s(n) = by_axiom(n) *)
        val (x', y') = (V "@x", V "@y")
        fun graph t = pairs_with x' y' (eq (Var y') (t (Var x')))
        fun value_at t = S.value_of_pairs [sn] (x', y', eq (Var y') (t (Var x'))) (vn, t vn) (refl (t vn)) (fn _ => fn out => out)
        val (f_class, s_class) = (graph (fn u => u), graph by_axiom)
        val (f_is, s_is) = (value_at (fn u => u), value_at by_axiom)
        (* the names *)
        fun names_of t w = disj (conj (mem t d) (eq w (pair (by_axiom t) t))) (conj (eq t code_bot) (eq w (pair zero t)))
        val spec = (x', y', names_of (Var x') (Var y'))
        val m_class = pairs_with (#1 spec) (#2 spec) (#3 spec)
        val names_n =    (* (n, (s(n), f(n))) in m *)
          let val w = pair (by_axiom vn) vn
              val here = impE (#1 (in_pairs [sn] spec (vn, w))) (by [hn, refl w] (names_of vn w))
              fun q u v = mem (pair vn (pair u v)) m_class
          in moved (fn u => q u (value f_class vn)) (sym s_is) (moved (fn u => q (by_axiom vn) u) (sym f_is) here) end
        val predicate_d =
          let
            val (t, u, a) = (V "t", V "u", V "a")
            val (vt, vu, va) = (Var t, Var u, Var a)
            val sets = List.map (fn w => assume (set w)) [vt, vu, va, ve]
            val (h, k) = (mem (pair vt (pair vu va)) m_class, sy "isInstance" [ve, open_variable, vt])
            val e_is_t = impEs (at [ve, vt] instance_of_open_variable) [assume k, hd sets]
            val named = impE (#2 (in_pairs sets spec (vt, pair vu va))) (assume h)
            val pr = proof vu va d
            val goal = conj (imp pr (proves d ve)) (imp (neg pr) (proves d (oneg ve)))
            fun at_t q th = moved q (sym e_is_t) th
            val good =
              let
                val c = conj (mem vt d) (eq (pair vu va) (pair (by_axiom vt) vt))
                val (u_is, a_is) = pair_parts sets (andE2 (assume c))
                val own_proof = impE (at_with [hd sets] [d, vt] axiom_lemma) (andE1 (assume c))
                val th = moved (fn w => proof w va d) (sym u_is) (moved (fn w => proof (by_axiom vt) w d) (sym a_is) own_proof)
              in by [th, at_t (proves d) (axiom_proved (andE1 (assume c)))] goal end
            val bad =
              let
                val c = conj (eq vt code_bot) (eq (pair vu va) (pair zero vt))
                val (u_is, _) = pair_parts sets (andE2 (assume c))
                val none = notI pr (notE (at [va, d] S.proof_is_nonempty) (moved (fn w => proof w va d) u_is (assume pr)))
                val refuted = derive [] d (oneg code_bot) (Lam (code_bot, Hyp code_bot))
                val refuted = moved (fn w => proves d (oneg w)) (sym (andE1 (assume c))) refuted
              in by [none, at_t (fn w => proves d (oneg w)) refuted] goal end
          in close_def_with [t, u, a, e] (sy "isProofPredicate" [open_variable, m_class, d])
               (allSetIs [t, u, a, e] (impIs [h, k] (orE2 named good bad))) end
        val verifier_d =
          let
            val (t, vt) = (V "t", Var (V "t"))
            val itself = S.instance_intro [sn] (vn, open_variable, vn) (fn h => hd (parts 4 (open_def h)))
            val pair_n = pair (value s_class vn) (value f_class vn)
            fun each c t e = conjs [set t, mem (pair t pair_n) m_class, sy "isInstance" [e, c, vn], sy "isInstance" [e, open_variable, t]]
            val th = exI t (ex e (each open_variable vt ve)) vn (exI e (each open_variable vn ve) vn (andIs [sn, names_n, itself, itself]))
            fun body c = conjs [set c, eq v (code_all c), all_in n d (ex t (ex e (each c vt ve)))]
          in close_def_with [c, n, t, e] (sy "isVerifier" [v, s_class, f_class, d, open_variable, m_class])
               (exI c (body vc) open_variable (andIs [is_set [] open_variable, refl v, allInI n d th])) end
        val proof_v = by_axiom v
        fun series_of f is = close_def_with [n] (sy "isSeries" [f, d]) (allInI n d (moved set (sym is) (is_set [sn] (definiens is))))
        val vv' = V "v"
        val selector_ = close_def_with [vv'] (sy "isSelectorProof" [s_class, proof_v, f_class, d, open_variable, m_class, d])
          (andIs [series_of s_class s_is, series_of f_class f_is,
             exI vv' (conj (sy "isVerifier" [Var vv', s_class, f_class, d, open_variable, m_class]) (proof proof_v (Var vv') d)) v
               (andI2 verifier_d (impE (at_with [sv] [d, v] axiom_lemma) v_in))])
        val xs = List.map V ["s", "u", "f", "i", "p", "m", "d"]
        fun statement [s, u, f, i, p, m, d] = conjs
              [theory d, consistent d, sy "hasInstances" [d, i], sy "isProofPredicate" [p, m, d], sy "isSelectorProof" [s, u, f, i, p, m, d]]
          | statement _ = raise MKTDS "statement"
        val th = andIs [theory_d, consistent_d, instances_d, impE (impI (theory d) predicate_d) theory_d, selector_]
        fun some done [] th = th
          | some done ((x, t) :: rest) th =
              let val later = List.map #1 rest
              in exI x (List.foldr (fn (y, p) => ex y p) (statement (done @ [Var x] @ List.map Var later)) later) t (some (done @ [t]) rest th) end
        val th = some [] (ListPair.zip (xs, [s_class, proof_v, f_class, d, open_variable, m_class, d])) th
      in obtain (allE (one v) truth_class_exists) (fn (t', h) => impE (allE (Var t') (allI dv (impI (concl ht) th))) h) end
  end
end;
