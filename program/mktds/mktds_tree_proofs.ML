(* program/mktds/mktds_tree_proofs.ML: a tree that PA proves has a proof that is a tree, so that the proof has a number. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The axioms of peano_arithmetic speak of all sets, so a proof of a tree can go through formulas that are no trees. tree_part(c) is c with
   each part that is no tree replaced by one constant. It takes axioms to axioms and keeps modus ponens. *)
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_judgement_rules.ML";
structure MKTDSTreeProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure E = MKTDSArithmeticEquations
    structure T = MKTDSTruthClasses
    structure U = MKTDSSubstitutionValues
    structure R = MKTDSJudgementRules
    structure Model = MKTDSArithmeticModel
    val [e, k, t, w] = List.map V ["e", "k", "t", "w"]
    val [ve, vk, vt, vw] = List.map Var [e, k, t, w]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    val (trees, names, pa) = (M.trees, A.names, A.pa)
    fun tr u = mem u trees
    fun not_free x c = sy "NotFreeIn" [x, c]
    val sub_ = A.substitution
    fun right_of e = case concl e of Node (_, _, [_, u]) => u | _ => raise MKTDS "right_of"
    fun both p yes no = orE2 (by [] (disj p (neg p))) (yes (assume p)) (no (assume (neg p)))
    fun into (u, t) su prove = A.into_class (u, t) su prove
    val out = A.out_of
    (* |- goal, from a proof of its member i *)
    fun choose i prove goal = case goal of
        Node ("Or", _, ps) => MKTDSDeduction.into i ps (prove (List.nth (ps, i - 1))) | _ => raise MKTDS "choose"
    fun some facts ws goal = case (goal, ws) of
        (Node ("Ex", [y], [p]), w :: ws) => exI y p w (some facts ws (put [] w y p))
      | (Node ("And", _, [p as Node (s, _, _), q]), _) =>
          if s = "isApplicationOf" orelse s = "isBinderOf" then andI2 (close_def_with [] p (by facts (definiens (unfold [] p)))) (by facts q) else by facts goal
      | _ => by facts goal
    val set_ = assume o set
  in
    (* ---- the function ---- *)
    val junk = sy "code_const" [zero]
    val junk_is_tree = M.tree [] junk
    fun value_at r a = Model.row2 r a zero
    fun is_app c = ex a (ex b (conjs [set va, set vb, eq c (code_app va vb)]))
    fun is_bind c = ex y (ex a (conjs [tr vy, set va, eq c (code_bind vy va)]))
    val () = define_form ("isOtherSet", ["c"], conjs [neg (tr vc), neg (is_app vc), neg (is_bind vc)])
    fun other c = sy "isOtherSet" [c]
    (* c is no tree, and an application or a binder. [WHY] names for these, since tree_step would have more than 160 symbols *)
    val () = List.app define_form
      [("isApplicationOf", ["c", "a", "b"], conjs [neg (tr vc), set va, set vb, eq vc (code_app va vb)]),
       ("isBinderOf", ["c", "y", "a"], conjs [neg (tr vc), tr vy, set va, eq vc (code_bind vy va)])]
    val () = define_term ("tree_step", ["t", "c", "s"], class z (Node ("Or", [],
      [conj (tr vc) (mem vz vc),
       ex a (ex b (conj (sy "isApplicationOf" [vc, va, vb]) (mem vz (code_app (Model.row2 vt va vs) (Model.row2 vt vb vs))))),
       ex y (ex a (conj (sy "isBinderOf" [vc, vy, va]) (mem vz (code_bind vy (Model.row2 vt va vs))))),
       conj (other vc) (mem vz junk)])))
    fun tree_step (t, c, s) = sy "tree_step" [t, c, s]
    (* the case i of a member: k gets the facts, without the last one, and |- z in ... *)
    fun by_cases goal th f = case concl th of
        Node ("Or", _, ps) => orE goal th (List.map (fn (i, p) =>
          if i = 1 orelse i = 4 then let val h = assume p in f i ([], [andE1 h], andE2 h) end
          else obtain (assume p) (fn (v, h) => obtain h (fn (w, h) => f i ([Var v, Var w], parts 4 (open_def (andE1 h)), andE2 h)))) (numbered ps))
      | _ => raise MKTDS "by_cases"
    val code_names = ["code_app", "code_bind"]
    val (tree_row, tree_equation) = Model.recursion {rows = "tree_rows", value = "tree_value", attempt = "isTreeAttempt"} tree_step
      (Model.both_ways tree_step (fn ({trans = hk, sub, agree, sets} : Model.use) => fn (t', c, s) => fn hz =>
        into (A.element hz, tree_step (t', c, s)) (A.member_set hz) (fn goal => by_cases goal (out hz) (fn i => fn (ws, facts, m) =>
          let
            val z = A.element hz
            val ss = List.last sets
            fun deeper own =
              let
                val e = let val e = List.nth (facts, 3) in impE (#2 (opened code_names (concl e))) e end
                fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "tree_step"
                val whole = split (definiens e)
                val by_sub = fn h => allInE (open_def sub) h
                val (_, h) = T.components hk (own @ sets) whole (fn w => fn h => by_sub (move (mem w) (sym e) h))
              in T.components hk (own @ sets) (split (#2 whole)) (fn _ => fn h' => allInE (open_def (allInE (open_def hk) h)) h') end
          in choose i (case i of
               2 => let val [_, sa, sb, _] = facts val [a, b] = ws
                        val (ha, hb) = deeper [sa, sb]
                        val (ea, eb) = (agree ha ss, agree hb ss)
                        val th = move (fn u => mem z (code_app (Model.row2 t' a s) u)) eb
                                   (move (fn u => mem z (code_app u (case concl eb of Node (_, _, [u, _]) => u | _ => u))) ea m)
                    in some (facts @ [th]) ws end
             | 3 => let val [_, hy, sa, _] = facts val [y0, a] = ws
                        val (_, ha) = deeper [A.member_set hy, sa]
                    in some (facts @ [move (fn u => mem z (code_bind y0 u)) (agree ha ss) m]) ws end
             | _ => by (m :: facts)) goal end))))
    val () = define_term ("tree_part", ["c"], sy "tree_value" [vc, zero])
    fun part c = sy "tree_part" [c]
    val rows = sy "tree_rows" []
    fun part_def c = unfold [] (part c)
    (* |- row2(rows, c, ∅) = tree_part(c) *)
    fun row_is sets c = trans (tree_row [is_set sets c, is_set [] zero] (c, zero)) (sym (part_def c))
    fun part_is sets c = trans (part_def c) (at_with [is_set sets c, is_set [] zero] [c, zero] tree_equation)       (* tree_part(c) = tree_step(...) *)
    fun same_class t u f g =
      let
        val b = V "@e"
        fun way (t, u, f) = let val z = fresh () val h = mem (Var z) t in allI b (allE (Var b) (allI z (impI h (f (assume h))))) end
      in impEs (at [t, u] extensional) [way (t, u, f), way (u, t, g)] end
    (* |- tree_part(c) = u from the case i of the step: forth for a member in this case, back for the member of u; not_case j h: Bot in the case j *)
    fun part_by sets c i u forth back not_case =
      let val step = tree_step (rows, c, zero)
      in trans (part_is sets c) (same_class step u
           (fn hz => let val goal = mem (A.element hz) u in by_cases goal (out hz) (fn j => fn h => if i = j then forth h else raa goal (not_case j h)) end)
           (fn hz => into (A.element hz, step) (A.member_set hz) (choose i (back hz)))) end

    (* ---- its values ---- *)
    val part_of_tree =                 (* all c in trees. tree_part(c) = c *)
      let val hc = assume (tr vc)
          fun no _ (_, facts, _) = notE (case concl (hd facts) of Node ("Not", _, _) => hd facts | _ => andE1 (open_def (hd facts))) hc
      in allInI c trees (part_by [A.member_set hc] vc 1 vc (fn (_, _, m) => m) (fn hz => by [hc, hz]) no) end
    fun is_part ht = allInE part_of_tree ht
    fun parts_of_code sets e = case concl e of Node (_, _, [s, t]) =>
        let val th = #2 (pair_parts sets (trans (sym (unfold [] s)) (trans e (unfold [] t)))) in pair_parts sets th end | _ => raise MKTDS "parts_of_code"
    fun differ sets e = T.codes_differ sets e
    val part_of_application =          (* all sets a b. tree_part(code_app(a, b)) = code_app(tree_part(a), tree_part(b)) *)
      let
        val sets = [set_ va, set_ vb]
        val c = code_app va vb
        val u = code_app (part va) (part vb)
        fun yes ht =
          let val ts = tree_parts sets ht
              val e = trans (cong (fn w => code_app w (part vb)) (is_part (M.tree ts va))) (cong (fn w => code_app va w) (is_part (M.tree ts vb)))
          in trans (is_part ht) (sym e) end
        fun no hn =
          let
            val (ea, eb) = (row_is sets va, row_is sets vb)
            fun q z (f, a) = mem z (code_app f a)
            fun forth ([a', b'], [_, sa, sb, e], m) =
                  let val z = A.element m
                      val (e1, e2) = parts_of_code (sa :: sb :: sets) e
                      val (e1, e2) = (trans (cong (value_at rows) (sym e1)) ea, trans (cong (value_at rows) (sym e2)) eb)
                  in move (fn w => q z (part va, w)) e2 (move (fn w => q z (w, value_at rows b')) e1 m) end
              | forth _ = raise MKTDS "forth"
            fun back hz = let val z = A.element hz
                              val m = move (fn w => q z (value_at rows va, w)) (sym eb) (move (fn w => q z (w, part vb)) (sym ea) hz)
                          in some (hn :: sets @ [refl c, m]) [va, vb] end
            fun not_case 1 (_, facts, _) = notE hn (hd facts)
              | not_case 3 (_, [_, hy, sa, e], _) = differ (A.member_set hy :: sa :: sets) e
              | not_case _ (_, facts, _) = let val [_, n, _] = parts 3 (open_def_with [fresh (), fresh (), fresh ()] (hd facts))
                                           in notE n (some (sets @ [refl c]) [va, vb] (case concl n of Node (_, _, [p]) => p | p => p)) end
          in part_by sets c 2 u forth back not_case end
      in allSetIs [a, b] (both (tr c) yes no) end
    fun part_app sets (a, b) = at_with (List.map (is_set sets) [a, b]) [a, b] part_of_application
    val part_of_binder =               (* all y in trees, sets a. tree_part(code_bind(y, a)) = code_bind(y, tree_part(a)) *)
      let
        val (hy, sa) = (assume (tr vy), set_ va)
        val sets = [A.member_set hy, sa]
        val c = code_bind vy va
        fun yes ht = let val ts = tree_parts sets ht in trans (is_part ht) (sym (cong (code_bind vy) (is_part (M.tree ts va)))) end
        fun no hn =
          let
            val ea = row_is sets va
            fun forth ([y', a'], [_, hy', sa', e], m) =
                  let val z = A.element m
                      val (e1, e2) = parts_of_code (A.member_set hy' :: sa' :: sets) e
                  in move (fn w => mem z (code_bind vy w)) (trans (cong (value_at rows) (sym e2)) ea) (move (fn w => mem z (code_bind w (value_at rows a'))) (sym e1) m) end
              | forth _ = raise MKTDS "forth"
            fun back hz = some [hn, hy, sa, refl c, move (fn w => mem (A.element hz) (code_bind vy w)) (sym ea) hz] [vy, va]
            fun not_case 1 (_, facts, _) = notE hn (hd facts)
              | not_case 2 (_, [_, s1, s2, e], _) = differ (s1 :: s2 :: sets) e
              | not_case _ (_, facts, _) = let val [_, _, n] = parts 3 (open_def_with [fresh (), fresh (), fresh ()] (hd facts))
                                           in notE n (some [hy, sa, refl c] [vy, va] (case concl n of Node (_, _, [p]) => p | p => p)) end
          in part_by sets c 3 (code_bind vy (part va)) forth back not_case end
      in allInI y trees (allSetI a (both (tr c) yes no)) end
    fun part_bind sets hy a = at_with [is_set sets a] [a] (allInE part_of_binder hy)
    val part_of_other =                (* all sets c. isOtherSet(c) --> tree_part(c) = the constant *)
      let
        val (sc, h) = (set_ vc, assume (other vc))
        val [n1, n2, n3] = parts 3 (open_def_with [fresh (), fresh (), fresh ()] h)
        fun inside n = case concl n of Node (_, _, [p]) => p | p => p
        fun not_case 1 (_, facts, _) = notE n1 (hd facts)
          | not_case 2 (ws, [_, s1, s2, e], _) = notE n2 (some [s1, s2, e] ws (inside n2))
          | not_case _ (ws, facts, _) = notE n3 (some (tl facts) ws (inside n3))
      in allSetI c (impI (other vc) (part_by [sc] vc 4 junk (fn (_, _, m) => m) (fn hz => by [h, hz]) not_case)) end
    (* p(c) for a set c: c is a tree; or an application of sets, or a binder of a set with a tree as its name; or another set *)
    fun by_shape sc p on_tree on_app on_bind on_other =
      let val c = case concl sc of Node (_, _, [c]) => c | c => c
      in both (tr c) on_tree (fn n1 => both (is_app c) (fn h => obtain h (fn (a, h) => obtain h (fn (b, h) => on_app (Var a, Var b) (parts 3 h))))
           (fn n2 => both (is_bind c) (fn h => obtain h (fn (y, h) => obtain h (fn (a, h) => on_bind (Var y, Var a) (parts 3 h))))
             (fn n3 => on_other (impE (at_with [sc] [c] part_of_other) (close_def_with [a, b, y] (other c) (andIs [n1, n2, n3])))))) end

    (* ---- rules for codes, as theorems with variables ----
       [WHY] the prover of side conditions knows only variables and codes, and tree_part(a) is neither *)
    fun lemma xs hs prove = let val ths = List.map assume hs val sets = List.map (set_ o Var) xs
      in allSetIs xs (impIs hs (E.given sets (prove (sets, ths)))) end
    fun use sets th ts hs = impEs (at_with (List.map (is_set sets) ts) ts th) hs
    val absent_application = lemma [x, a, b] [not_free vx va, not_free vx vb] (fn (sets, hs) => no_free hs sets vx (code_app va vb))
    val absent_own_binder = lemma [x, a] [] (fn (sets, _) => no_free [] sets vx (code_bind vx va))
    val absent_binder = lemma [x, y, a] [neg (eq vx vy), not_free vx va] (fn (sets, hs) => no_free hs sets vx (code_bind vy va))
    val put_absent = lemma [x, t, a] [not_free vx va] (fn (sets, hs) => put_in hs [] sets (va, vx, vt))
    val put_application = lemma [x, t, a, b, c, e] [sub_ vc va vx vt, sub_ ve vb vx vt] (fn (sets, hs) => put_in [] hs sets (code_app va vb, vx, vt))
    val put_binder = lemma [x, t, y, a, e] [neg (eq vy vx), not_free vy vt, sub_ ve va vx vt] (fn (sets, hs as [no, _, h]) =>
          put_in (turned_ no :: List.take (hs, 2)) [h] sets (code_bind vy va, vx, vt) | _ => raise MKTDS "put_binder")

    (* ---- it gives trees, and keeps "x is not free" ---- *)
    fun keeps x c = imp (not_free x c) (not_free x (part c))
    val part_facts =                   (* all sets c. tree_part(c) in trees, and it keeps "x is not free" for each set x *)
      let
        fun p c = conj (tr (part c)) (all_set x (keeps vx c))
        val whole = class z (p vz)
        fun member sc th = case concl sc of Node (_, _, [c]) => impEs (class_intro z (p vz) c) [sc, th] | _ => raise MKTDS "member"
        val [sx, h1, h2, h3] = List.map assume [set vc, sy "isTransClass" [vw], sub vc vw, sub vw whole]
        val sy_ = set_ vx
        fun known h = impE (class_elim z (p vz) (A.element h)) (allInE (open_def h3) h)
        fun deeper e own =              (* the two parts are in w *)
          let
            val e = impE (#2 (opened code_names (concl e))) e
            fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "part_facts"
            val whole = split (definiens e)
            val (_, h) = T.components h1 own whole (fn w => fn h => allInE (open_def h2) (move (mem w) (sym e) h))
          in T.components h1 own (split (#2 whole)) (fn _ => fn h' => allInE (open_def (allInE (open_def h1) h)) h') end
        fun result e t (tree_, absent) =         (* |- p(c), from c = u, |- tree_part(u) = t and what t needs *)
          let val th = andI2 tree_ (allSetI x (let val h = assume (not_free vx (definiens e)) in impI (concl h) (absent h) end))
              fun q c w = conj (tr w) (all_set x (imp (not_free vx c) (not_free vx w)))
              val u = definiens e
          in move p (sym e) (move (q u) (sym t) th) end
        fun on_tree ht = result (refl vc) (is_part ht) (ht, fn h => h)
        fun on_app (a, b) [sa, sb, e] =
              let val (ha, hb) = deeper e [sa, sb]
                  val ((ta, na), (tb, nb)) = ((andE1 (known ha), andE2 (known ha)), (andE1 (known hb), andE2 (known hb)))
                  val sets = [sa, sb, sy_, A.member_set ta, A.member_set tb]
              in result e (part_app sets (a, b)) (M.tree [ta, tb] (code_app (part a) (part b)), fn h =>
                   let val both = U.absent_part 1 sets [a, b] h
                   in use sets absent_application [vx, part a, part b] [impE (allSetE na sy_) (andE1 both), impE (allSetE nb sy_) (andE2 both)] end) end
          | on_app _ _ = raise MKTDS "on_app"
        fun on_bind (y, a) [hy, sa, e] =
              let val (_, ha) = deeper e [A.member_set hy, sa]
                  val (ta, na) = (andE1 (known ha), andE2 (known ha))
                  val sets = [A.member_set hy, sa, sy_, A.member_set ta]
              in result e (part_bind sets hy a) (M.tree [hy, ta] (code_bind y (part a)), fn h =>
                   both (eq vx y) (fn e => move (fn w => not_free vx (code_bind w (part a))) e (use sets absent_own_binder [vx, part a] []))
                     (fn no => use sets absent_binder [vx, y, part a] [no, impE (allSetE na sy_) (by [U.absent_part 2 sets [y, a] h, no] (not_free vx a))])) end
          | on_bind _ _ = raise MKTDS "on_bind"
        fun on_other e = result (refl vc) e (junk_is_tree, fn _ => no_free [] [sy_] vx junk)
        val step = member sx (by_shape sx (p vc) on_tree on_app on_bind on_other)
        val every = impE (allE whole Model.part_induction) (allSetI x (allSetE (allSetI c (allI w (impIs (List.map concl [h1, h2, h3]) step))) (set_ vx)))
      in allSetI c (impE (class_elim z (p vz) vc) (allSetE every (set_ vc))) end
    fun part_tree sc = andE1 (allSetE part_facts sc)
    fun part_absent sc sx no = impE (allSetE (andE2 (allSetE part_facts sc)) sx) no

    (* ---- it keeps substitutions ---- *)
    val part_of_substitution =         (* all x t in trees, all e c. isSubstitution(e, c, x, t) --> the same for the parts of e and c *)
      let
        val (hx, ht, h) = (assume (tr vx), assume (tr vt), assume (sub_ ve vc vx vt))
        fun p e c = sub_ (part e) (part c) vx vt
        val own = [A.member_set hx, A.member_set ht]
        fun moved (e1, e2) th = move (fn w => sub_ w (definiens e2) vx vt) (sym e1) th
        fun result (e1, e2) th = move (fn w => sub_ (#1 (sides e1)) w vx vt) (sym e2) (moved (e1, e2) th)       (* e1, e2: the parts of e and c *)
        and sides e = case concl e of Node (_, _, [s, t]) => (s, t) | _ => raise MKTDS "sides"
        fun set_part sc = A.member_set (part_tree sc)
        val th = U.substitution_induction p
          (fn _ => result (is_part ht, is_part (M.tree [hx] (A.variable vx))) (put_in [] [] own (A.variable vx, vx, vt)),
           fn sets => fn (u, no) => let val su = is_set sets u val sets = set_part su :: sets @ own
                                    in use sets put_absent [vx, vt, part u] [part_absent su (hd own) no] end,
           fn sets => fn ((a, a', _, i1), (b, b', _, i2)) =>
             let val sets' = List.map (set_part o is_set sets) [a, a', b, b'] @ sets @ own
             in result (part_app sets (a', b'), part_app sets (a, b)) (use sets' put_application [vx, vt, part a, part b, part a', part b'] [i1, i2]) end,
           fn sets => fn (y, differ, no) => fn (a, a', _, i1) =>
             both (tr y)
               (fn hy =>
                  let val sets' = List.map (set_part o is_set sets) [a, a'] @ sets @ own
                  in result (part_bind sets hy a', part_bind sets hy a) (use sets' put_binder [vx, vt, y, part a, part a'] [differ, no, i1]) end)
               (fn n =>
                  let
                    fun is_junk a =
                      let val sc = is_set sets (code_bind y a)
                          val goal = eq (part (code_bind y a)) junk
                      in by_shape sc goal (fn h => raa goal (notE n (M.tree (tree_parts sets h) y)))
                           (fn _ => fn hs => raa goal (differ_ (List.take (hs, 2) @ sets) (List.last hs)))
                           (fn (y', _) => fn hs => raa goal (notE n (move tr (sym (#1 (parts_of_code (A.member_set (hd hs) :: List.nth (hs, 1) :: sets) (List.last hs)))) (hd hs))))
                           (fn e => e) end
                    and differ_ sets e = T.codes_differ sets e
                  in result (is_junk a', is_junk a) (put_in [no_free [] own vx junk] [] own (junk, vx, vt)) end)) h
      in allInI x trees (allInI t trees (allIs [e, c] (impI (concl h) (E.given own th)))) end

    (* ---- it takes axioms to axioms ---- *)
    val part_of_implication =          (* all sets a b. tree_part(a --> b) = tree_part(a) --> tree_part(b) *)
      let
        val sets = [set_ va, set_ vb]
        val sign = sy "implication_sign" []
        val inner = trans (part_app sets (sign, va)) (cong (fn w => code_app w (part va)) (is_part (M.tree [] sign)))
        val th = trans (part_app sets (code_app sign va, vb)) (cong (fn w => code_app w (part vb)) inner)
      in allSetIs [a, b] (up_to ["code_imp"] (eq (part (oimp va vb)) (oimp (part va) (part vb))) th) end
    val part_of_general =              (* all y in trees, sets a. tree_part(for all y, a) = for all y, tree_part(a) *)
      let
        val (hy, sa) = (assume (tr vy), set_ va)
        val sign = sy "universal_sign" []
        val inner = trans (part_app [sa] (sign, va)) (cong (fn w => code_app w (part va)) (is_part (M.tree [] sign)))
        val th = trans (part_bind [A.member_set hy, sa] hy (code_app sign va)) (cong (code_bind vy) inner)
      in allInI y trees (allSetI a (up_to ["code_forall"] (eq (part (A.forall vy va)) (A.forall vy (part va))) th)) end
    (* |- tree_part(u) = u' for a formula u; ts: |- v in trees for the parts of u that are trees, the other parts v become tree_part(v) *)
    fun part_of ts sets_ u =
      let val sets = sets_ @ List.map A.member_set ts
          fun leaf () = refl (part u)
      in case u of
           Node ("code_imp", _, [p, q]) =>
             let val (ep, eq_) = (part_of ts sets p, part_of ts sets q)
             in trans (use sets part_of_implication [p, q] []) (trans (cong (fn w => oimp w (part q)) ep) (cong (oimp (right_of ep)) eq_)) end
         | Node ("code_forall", _, [y, p]) =>
             let val hy = valOf (List.find (fn h => A.element h = y) ts)
             in trans (use sets (allInE part_of_general hy) [p] []) (cong (A.forall y) (part_of ts sets p)) end
         | Node ("code_bot", _, _) => is_part (M.tree [] code_bot)
         | Node ("pa_eq", _, _) => is_part (M.tree ts u)
         | _ => (case List.find (fn h => A.element h = u) ts of SOME h => is_part h | NONE => leaf ()) end
    val part_of_axiom =                (* all a in peano_arithmetic. tree_part(a) in peano_arithmetic *)
      let
        fun p u = mem (part u) pa
        val whole = class z (p vz)
        fun enter su u th = impEs (class_intro z (p vz) u) [su, th]
        fun inside h = impE (class_elim z (p vz) (A.element h)) h
        val axiom_names = ["axiom_k", "axiom_s", "axiom_dn", "code_neg"]
        val part_sets = List.map (fn s => A.member_set (part_tree s))
        fun term_tree h = allInE terms_are_trees h
        fun N hy = M.name_tree hy
        (* |- x in the class s, for the axiom x = q with other parts: |- tree_part(x) in PA from |- q' in PA *)
        fun from (e, q) ts sets th =      (* e: |- x = q', where q opens to the same formula *)
          let val e = up_to axiom_names (eq vx q) e val e' = trans (cong part e) (part_of ts sets q)
          in move (fn w => mem w pa) (sym e') (up_to axiom_names (mem (right_of e') pa) th) end
        fun sub_part ts h = case concl h of         (* the substitution for the parts *)
            Node (_, _, [e, c, x, t]) =>
              impE (allE c (allE e (allInE (allInE part_of_substitution (M.tree ts x)) (M.tree ts t)))) h
          | _ => raise MKTDS "sub_part"
        fun set_parts h = [hd (parts 3 (open_def h)), List.nth (parts 3 (open_def h), 1)]
        fun member name q ts sets us hs = A.axiom_member name q (sets @ sets_of_ ts) us (hs @ sets @ sets_of_ ts @ [refl q])
        and sets_of_ ts = List.map A.member_set ts
        fun in_scheme m name =
          let fun position (s :: ss) = if s = name then 0 else 1 + position ss | position [] = raise MKTDS "position"
          in A.in_least (vx, pa) (A.member_set m) (fn (cs, _) => allInE (open_def (List.nth (cs, position A.scheme_names))) m) end
        fun propositional m = R.opened_form 4 (out m) (fn (us as [a, b, c], [sa, sb, sc, h]) =>
              let
                val sets = [sa, sb, sc]
                val more = part_sets sets
                val (a', b', c') = (part a, part b, part c)
                fun axiom q q' ws h =
                  from (h, plain q) [] sets (member "propositional_axioms" q' [] (is_set [] zero :: more) ws [])
                fun case_ q f = f (assume (eq vx q))
                val rest = Node ("Or", [], [eq vx (sy "axiom_s" us), eq vx (sy "axiom_dn" [a])])
              in orE2 h (case_ (sy "axiom_k" [a, b]) (axiom (sy "axiom_k" [a, b]) (sy "axiom_k" [a', b']) [a', b', zero]))
                   (orE2 (assume rest) (case_ (sy "axiom_s" us) (axiom (sy "axiom_s" us) (sy "axiom_s" [a', b', c']) [a', b', c']))
                     (case_ (sy "axiom_dn" [a]) (axiom (sy "axiom_dn" [a]) (sy "axiom_dn" [a']) [a', zero, zero]))) end
            | _ => raise MKTDS "propositional")
        fun instance m = R.opened_form 4 (out m) (fn ([y, c, t, e'], [hy, ht, hs, e]) =>
              let val ts = [N hy, term_tree ht] val sets = set_parts hs
              in from (e, right_of e) ts (sets @ sets_of_ ts) (A.instantiation_member hy ht (sub_part ts hs)) end
            | _ => raise MKTDS "instance")
        fun distribution m = R.opened_form 4 (out m) (fn ([y, a, b], [hy, sa, sb, e]) =>
              let val ts = [N hy] val sets = [sa, sb] val q = right_of e val q' = right_of (part_of ts sets q)
              in from (e, q) ts sets (member "distribution_axioms" q' ts (part_sets sets) [y, part a, part b] [hy]) end
            | _ => raise MKTDS "distribution")
        fun vacuous m = R.opened_form 4 (out m) (fn ([y, a], [hy, sa, no, e]) =>
              let val ts = [N hy] val sets = [sa] val q = right_of e val q' = right_of (part_of ts sets q)
              in from (e, q) ts sets (member "vacuous_axioms" q' ts (part_sets sets) [y, part a] [hy, part_absent sa (A.member_set hy) no]) end
            | _ => raise MKTDS "vacuous")
        fun replacement m = R.opened_form 6 (out m) (fn ([y, c, s, t, a, b], [hy, h1, h2, ha, hb, e]) =>
              let val ts = [N hy, term_tree h1, term_tree h2] val sets = set_parts ha @ set_parts hb val q = right_of e val q' = right_of (part_of ts sets q)
              in from (e, q) ts sets (member "replacement_axioms" q' ts (part_sets sets) [y, part c, s, t, part a, part b] [hy, h1, h2, sub_part ts ha, sub_part ts hb]) end
            | _ => raise MKTDS "replacement")
        fun induction_ m = R.opened_form 4 (out m) (fn ([y, c, a, e'], [hy, h0, h1, e]) =>
              let val ts = [N hy] val sets = set_parts h0 @ set_parts h1 val q = right_of e val q' = right_of (part_of ts sets q)
              in from (e, q) ts sets (member "induction_axioms" q' ts (part_sets sets) [y, part c, part a, part e'] [hy, sub_part ts h0, sub_part ts h1]) end
            | _ => raise MKTDS "induction")
        (* an axiom without unknown formulas is a tree *)
        fun plain name m =
          let fun same ts e = let val hx = move tr (sym e) (M.tree ts (right_of e)) in move (fn w => mem w pa) (sym (is_part hx)) (in_scheme m name) end
          in if name = "reflexivity_axioms" then R.opened_form 2 (out m) (fn (_, [ht, e]) => same [term_tree ht] e | _ => raise MKTDS "plain")
             else R.opened_form 3 (out m) (fn (_, [h1, h2, h]) => R.alternatives (p vx) h [same [term_tree h1, term_tree h2], same [term_tree h1, term_tree h2]]
                                             | _ => raise MKTDS "plain") end
        fun scheme name =
          let val t = sy name [] val m = assume (mem vx t)
              val th = (case name of
                  "propositional_axioms" => propositional | "instantiation_axioms" => instance | "distribution_axioms" => distribution
                | "vacuous_axioms" => vacuous | "replacement_axioms" => replacement | "induction_axioms" => induction_ | _ => plain name) m
          in close_def_with [x] (sub t whole) (allInI x t (enter (A.member_set m) vx th)) end
        val (y', a') = (fresh (), fresh ())
        val general =
          let
            val (hy, ha) = (assume (mem (Var y') names), assume (mem (Var a') whole))
            val sa = A.member_set ha
            val u = A.forall (Var y') (part (Var a'))
            val in_pa = A.in_least (u, pa) (is_set (A.member_set hy :: part_sets [sa]) u) (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift (inside ha)))
            val e = use [sa] (allInE part_of_general (N hy)) [Var a'] []
          in allInI y' names (allInI a' whole (enter (is_set [A.member_set hy, sa] (A.forall (Var y') (Var a'))) (A.forall (Var y') (Var a')) (move (fn w => mem w pa) (sym e) in_pa))) end
        val closed_ = close_def_with [y', a'] (sy "isArithmeticClosed" [whole]) (andIs (List.map scheme A.scheme_names @ [general]))
      in allInI x pa (inside (A.least_in (assume (mem vx pa)) closed_)) end

    (* ---- proofs ---- *)
    val () = define_term ("tree_arithmetic", [], class x (conj (mem vx pa) (tr vx)))
    val tree_pa = sy "tree_arithmetic" []
    val tree_theory_proves_parts =     (* all a. if PA proves a, tree_arithmetic proves tree_part(a) *)
      let
        val h = assume (proves pa va)
        fun base a m =
          let val sa = A.member_set m val ht = part_tree sa
              val inside = into (part a, tree_pa) (A.member_set ht) (fn _ => andI2 (allInE part_of_axiom m) ht)
          in impE (at_with [A.member_set ht] [tree_pa, part a] proves_axiom) inside end
        fun step (a, b) pab pa_ =
          let val sets = [set_ a, set_ b]
              val sets' = List.map (fn s => A.member_set (part_tree s)) sets
          in impEs (at_with sets' [tree_pa, part a, part b] proves_mp) [move (proves tree_pa) (use sets part_of_implication [a, b] []) pab, pa_] end
      in allI a (impI (concl h) (induction pa (x, proves tree_pa (part vx)) base step h)) end
    val tree_proof_facts =             (* all u a. a proof in tree_arithmetic is a tree, and a proof in PA *)
      let
        val h = assume (proof vu va tree_pa)
        val (u', a') = (fresh (), fresh ())
        val spec = (u', a', conjs [tr (Var u'), tr (Var a'), proof (Var u') (Var a') pa])
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun enter sets st = impE (#1 (in_pairs sets spec st))
        fun leave sets st th = parts 3 (impE (#2 (in_pairs sets spec st)) th)
        val closed_ = prove_closed whole tree_pa
          (fn a => fn m => let val th = out m val ht = andE2 th val sa = A.member_set ht
             in enter [sa] (by_axiom a, a) (andIs [M.tree [ht] (by_axiom a), ht, impE (at_with [sa] [pa, a] axiom_lemma) (andE1 th)]) end)
          (fn (u, v, a, b) => fn hp => fn hq =>
             let val sets = List.map set_ [u, v, a, b]
                 val [tu, tab, p1] = leave sets (u, oimp a b) hp
                 val [tv, _, p2] = leave sets (v, a) hq
             in enter sets (by_mp u v, b) (andIs [M.tree [tu, tv] (by_mp u v), M.tree (tree_parts sets tab) b, impEs (at_with sets [pa, u, v, a, b] mp_lemma) [p1, p2]]) end)
        val (su, sa) = proof_sets h
      in allIs [u, a] (impI (concl h) (impE (#2 (in_pairs [su, sa] spec (vu, va))) (proof_member h closed_))) end
    val trees_have_tree_proofs =       (* all a in trees. if PA proves a, then some u in trees is a proof of a in PA *)
      let
        val (ha, h) = (assume (tr va), assume (proves pa va))
        val th = move (proves tree_pa) (is_part ha) (impE (allE va tree_theory_proves_parts) h)
      in allInI a trees (impI (concl h) (with_proof th (fn (w, h) =>
           let val [tu, _, p] = parts 3 (impE (at_with [] [Var w, va] tree_proof_facts) h) in exInI u (proof vu va pa) tu p end))) end
  end
end;
