(* program/mktds/mktds_extension_values.ML: codes with values put for their variables. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   An assignment s gives to a name y the code row(s, y), or ∅ if y keeps its variable. with_values(c, s) is the code c with these values for its
   free variables. It is defined by recursion on c for all of them at once, so that a formula with several values needs one theorem and not one
   for each substitution. *)
use "mktds/mktds_complete_extensions.ML";
structure MKTDSExtensionValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure S = MKTDSArithmeticSearch
    structure SP = MKTDSSelectorProofs
    structure T = MKTDSTruthClasses
    structure TP = MKTDSTreeProofs
    structure V' = MKTDSMetalemmaVerifier
    structure Fr = MKTDSFreshNames
    structure Model = MKTDSArithmeticModel
    val [e, k, n, p, q, t, w] = List.map V ["e", "k", "n", "p", "q", "t", "w"]
    val [ve, vk, vn, vp, vq, vt, vw] = List.map Var [e, k, n, p, q, t, w]
    val (names, codes, element) = (A.names, V'.codes, A.element)
    val (variable, sub_, forall) = (A.variable, A.substitution, A.forall)
    val set_of = A.member_set
    val out = A.out_of
    val (row, row2, update) = (Model.row, Model.row2, Model.update)
    fun into (u, t) su prove = A.into_class (u, t) su prove
  in
    (* ---- the value of a name ---- *)
    val () = define_term ("value_or_variable", ["y", "t"], class z (disj (conj (eq vt zero) (mem vz (variable vy))) (conj (neg (eq vt zero)) (mem vz vt))))
    fun value_or y t = sy "value_or_variable" [y, t]
    val value_of_none =                                                      (* all y. value_or_variable(y, ∅) = code_var(y) *)
      let val u = value_or vy zero
      in allI y (same_class u (variable vy) (fn h => by [out h, refl zero] (mem (element h) (variable vy)))
           (fn h => into (element h, u) (set_of h) (fn goal => by [h, refl zero] goal))) end
    val value_of_some =                                                      (* all y t. if not t = ∅, value_or_variable(y, t) = t *)
      let val u = value_or vy vt val no = assume (neg (eq vt zero))
      in allIs [y, t] (impI (concl no) (same_class u vt (fn h => by [out h, no] (mem (element h) vt))
           (fn h => into (element h, u) (set_of h) (fn goal => by [h, no] goal)))) end

    (* ---- the recursion ---- *)
    fun kept s y = update s y zero
    fun some_sets xs ps = List.foldr (fn (x, p) => ex x p) (conjs (List.map (set o Var) xs @ ps)) xs
    val () = define_term ("values_step", ["t", "c", "s"], class z (Node ("Or", [],
      [some_sets [y] [eq vc (variable vy), mem vz (value_or vy (row vs vy))],
       some_sets [y] [eq vc (code_const vy), mem vz vc],
       some_sets [a, b] [eq vc (code_app va vb), mem vz (code_app (row2 vt va vs) (row2 vt vb vs))],
       some_sets [y, a] [eq vc (code_bind vy va), mem vz (code_bind vy (row2 vt va (kept vs vy)))]])))
    fun values_step (t, c, s) = sy "values_step" [t, c, s]
    (* the case i of a member: k gets the sets of the witnesses, c = ... and |- z in ... *)
    fun by_cases goal th f = case concl th of
        Node ("Or", _, ps) => orE goal th (List.map (fn (i, p) =>
          if i <= 2 then obtain (assume p) (fn (_, h) => let val [s1, e, m] = parts 3 h in f i ([s1], e, m) end)
          else obtain (assume p) (fn (_, h) => obtain h (fn (_, h) => let val [s1, s2, e, m] = parts 4 h in f i ([s1, s2], e, m) end))) (numbered ps))
      | _ => raise MKTDS "by_cases"
    val code_names = ["code_var", "code_const", "code_app", "code_bind"]
    val zero_set = is_set [] zero
    fun kept_set ss sy_ = at_with [ss, sy_, zero_set] [set_name ss, set_name sy_, zero] Model.update_is_set
    val (values_row, values_equation) = Model.recursion {rows = "values_rows", value = "with_values", attempt = "isValuesAttempt"} values_step
      (Model.both_ways values_step (fn ({trans = hk, sub, agree, sets} : Model.use) => fn (t', c, s) => fn hz =>
        into (element hz, values_step (t', c, s)) (set_of hz) (fn goal => by_cases goal (out hz) (fn i => fn (ws, e, m) =>
          let
            val z = element hz
            val ss = List.last sets
            fun deeper () =
              let
                val e = impE (#2 (opened code_names (concl e))) e
                fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "values_step"
                val whole = split (definiens e)
                fun by_sub h = allInE (open_def sub) h
                val (_, h) = T.components hk (ws @ sets) whole (fn w => fn h => by_sub (move (mem w) (sym e) h))
              in T.components hk (ws @ sets) (split (#2 whole)) (fn _ => fn h' => allInE (open_def (allInE (open_def hk) h)) h') end
            val us = List.map set_name ws
            fun right e = case concl e of Node (_, _, [_, u]) => u | _ => raise MKTDS "right"
          in choose i (case i of
               3 => let val (ha, hb) = deeper ()
                        val (ea, eb) = (agree ha ss, agree hb ss)
                        val [a, b] = us
                        val m = move (fn u => mem z (code_app (right ea) u)) eb (move (fn u => mem z (code_app u (row2 (case concl ea of Node (_, _, [Node (_, _, [Node (_, _, [r, _]), _]), _]) => r | _ => raise MKTDS "rows") b s))) ea m)
                    in give (ws @ [e, m]) us end
             | 4 => let val (_, ha) = deeper ()
                        val [y0, _] = us
                    in give (ws @ [e, move (fn u => mem z (code_bind y0 u)) (agree ha (kept_set ss (hd ws))) m]) us end
             | _ => give (ws @ [e, m]) us) goal end))))
    fun with_values c s = sy "with_values" [c, s]
    val rows = sy "values_rows" []

    (* ---- the equations ---- *)
    fun differ sets goal e = raa goal (T.codes_differ sets e)
    (* |- with_values(c, s) = u, where c is of the kind i *)
    fun value_is sets (c, s) i u forth back =
      let val step = values_step (rows, c, s)
      in trans (at_with (List.map (is_set sets) [c, s]) [c, s] values_equation) (same_class step u
           (fn hz => let val goal = mem (element hz) u in by_cases goal (out hz) (fn j => fn (ws, e, m) =>
              if i = j then forth (ws, e, m) else differ (ws @ sets) goal e) end)
           (fn hz => into (element hz, step) (set_of hz) (choose i (back hz)))) end
    fun leaf_parts sets e = #2 (T.as_pairs sets e)
    fun two_parts sets e = pair_parts sets (#2 (T.as_pairs sets e))
    val [sa, sb, sc, ss, st, sy_] = List.map set_ [va, vb, vc, vs, vt, vy]
    val values_of_variable =                               (* all sets y s. with_values(code_var(y), s) = value_or_variable(y, row(s, y)) *)
      let val u = value_or vy (row vs vy) val sets = [sy_, ss]
      in allSetIs [y, s] (value_is sets (variable vy, vs) 1 u
           (fn (ws, e, m) => move (fn w => mem (element m) (value_or w (row vs w))) (sym (leaf_parts (ws @ sets) e)) m)
           (fn hz => give [sy_, refl (variable vy), hz] [vy])) end
    val values_of_constant =                                                  (* all sets y s. with_values(code_const(y), s) = code_const(y) *)
      let val c = code_const vy
      in allSetIs [y, s] (value_is [sy_, ss] (c, vs) 2 c (fn (_, _, m) => m) (fn hz => give [sy_, refl c, hz] [vy])) end
    val values_of_application =
      let
        val c = code_app va vb
        val sets = [sa, sb, ss]
        val (r1, r2) = (values_row sets (va, vs), values_row sets (vb, vs))
        fun whole u v = code_app u v
        val u = whole (with_values va vs) (with_values vb vs)
        val same = trans (cong (fn w => whole w (row2 rows vb vs)) r1) (cong (fn w => whole (with_values va vs) w) r2)
        fun forth (ws, e, m) =
          let val [a', b'] = List.map set_name ws
              val (e1, e2) = two_parts (ws @ sets) e
              val m = move (fn w => mem (element m) (whole (row2 rows w vs) (row2 rows b' vs))) (sym e1) m
              val m = move (fn w => mem (element m) (whole (row2 rows va vs) (row2 rows w vs))) (sym e2) m
          in move (mem (element m)) same m end
        fun back hz = give [sa, sb, refl c, move (mem (element hz)) (sym same) hz] [va, vb]
      in allSetIs [a, b, s] (value_is sets (c, vs) 3 u forth back) end
    val values_of_binder =              (* all sets y a s. with_values(code_bind(y, a), s) = code_bind(y, with_values(a, update(s, y, ∅))) *)
      let
        val c = code_bind vy va
        val sets = [sy_, sa, ss]
        val r1 = values_row (kept_set ss sy_ :: sets) (va, kept vs vy)
        val u = code_bind vy (with_values va (kept vs vy))
        val same = cong (code_bind vy) r1
        fun forth (ws, e, m) =
          let val [y', a'] = List.map set_name ws
              val (e1, e2) = two_parts (ws @ sets) e
              val m = move (fn w => mem (element m) (code_bind w (row2 rows a' (kept vs w)))) (sym e1) m
              val m = move (fn w => mem (element m) (code_bind vy (row2 rows w (kept vs vy)))) (sym e2) m
          in move (mem (element m)) same m end
        fun back hz = give [sy_, sa, refl c, move (mem (element hz)) (sym same) hz] [vy, va]
      in allSetIs [y, a, s] (value_is sets (c, vs) 4 u forth back) end

    (* ---- the same for the symbols of PA: one lemma for each ---- *)
    (* |- with_values(u, s) = u', for a code u of these constructors; variables that stand for codes keep with_values *)
    fun raw_values sets s u =
      let fun use th ts = at_with (List.map (is_set sets) ts) ts th
      in case u of
          Node ("code_var", _, [y]) => use values_of_variable [y, s]
        | Node ("code_const", _, [y]) => use values_of_constant [y, s]
        | Node ("code_app", _, [a, b]) =>
            let val (e1, e2) = (raw_values sets s a, raw_values sets s b)
                val a' = case concl e1 of Node (_, _, [_, a']) => a' | _ => raise MKTDS "raw_values"
            in trans (use values_of_application [a, b, s]) (trans (cong (fn w => code_app w (with_values b s)) e1) (cong (code_app a') e2)) end
        | Node ("code_bind", _, [y, a]) =>
            let val su = use Model.update_is_set [s, y, zero]
            in trans (use values_of_binder [y, a, s]) (cong (code_bind y) (raw_values (su :: sets) (kept s y) a)) end
        | _ => refl (with_values u s) end
    val symbols = [("code_bot", 0), ("pa_zero", 0), ("pa_succ", 1), ("pa_plus", 2), ("pa_times", 2), ("pa_eq", 2), ("code_imp", 2), ("code_neg", 1)]
    val symbol_names = "code_neg" :: A.language
    fun raw u = case #1 (opened symbol_names (eq u u)) of Node (_, _, [v, _]) => v | _ => raise MKTDS "raw"
    val symbol_lemmas = List.map (fn (f, n) =>
      let
        val us = List.take ([va, vb], n)
        val u = sy f us
        val v = sy f (List.map (fn u => with_values u vs) us)
        val th = E.given (ss :: List.take ([sa, sb], n)) (raw_values (ss :: List.take ([sa, sb], n)) vs (raw u))
      in (f, allSetIs (List.take ([a, b], n) @ [s]) (up_to symbol_names (eq (with_values u vs) v) th)) end) symbols
    val values_of_forall =
      let val u = forall vy va
      in allSetIs [y, a, s] (up_to symbol_names (eq (with_values u vs) (forall vy (with_values va (kept vs vy))))
           (E.given [sy_, sa, ss] (raw_values [sy_, sa, ss] vs (raw u)))) end
    (* |- with_values(u, s) = u', where the known symbols are gone through; stop: the terms that are left *)
    fun values_of stop sets s u =
      let fun use th ts = at_with (List.map (is_set sets) ts) ts th
      in if List.exists (fn v => v = u) stop then refl (with_values u s) else case u of
          Node ("code_forall", _, [y, a]) =>
            let val su = use Model.update_is_set [s, y, zero]
            in trans (use values_of_forall [y, a, s]) (cong (forall y) (values_of stop (su :: sets) (kept s y) a)) end
        | Node ("code_var", _, [y]) => use values_of_variable [y, s]
        | Node (f, [], us) => (case List.find (fn (g, _) => g = f) symbol_lemmas of
              NONE => refl (with_values u s)
            | SOME (_, th) =>
                let
                  val first = use th (us @ [s])
                  fun go done [] th = th
                    | go done (u :: more) th =
                        let val e = values_of stop sets s u
                            val u' = case concl e of Node (_, _, [_, u']) => u' | _ => raise MKTDS "values_of"
                        in go (done @ [u']) more (trans th (cong (fn w => Node (f, [], done @ w :: List.map (fn u => with_values u s) more)) e)) end
                in go [] us first end)
        | _ => refl (with_values u s) end

    (* ---- assignments ----
       isAssignmentInto(k, s): what s gives to a name is ∅ or in the class k. Here k = codes; with k = points(h) s gives numbers of h. *)
    val vk' = Var (V "k'")
    val () = List.app define_form
      [("isValue", ["k'", "n"], disj (eq vn zero) (mem vn vk')),
       ("isAssignmentInto", ["k'", "s"], conj (set vs) (all_set y (sy "isValue" [vk', row vs vy])))]
    fun is_value k n = sy "isValue" [k, n]
    fun assignment_into k s = sy "isAssignmentInto" [k, s]
    fun parts_of_assignment h = let val th = open_def h in (andE1 th, andE2 th) end
    fun none_is_value k = close_def_with [] (is_value k zero) (orI1 (mem zero k) (refl zero))
    fun member_is_value hm = case concl hm of Node (_, _, [m, k]) => close_def_with [] (is_value k m) (orI2 (eq m zero) hm) | _ => raise MKTDS "member_is_value"
    fun value_cases h = open_def_with [] h
    (* update(s, y, n) at z *)
    fun row_cases sets (s, y, n) z yes no =
      let val e = eq z y
          val at_y = at_with sets [s, y, n] Model.update_same
          val other = at_with sets [s, y, n, z] Model.update_other
      in two_cases e (fn e => yes (trans (cong (row (update s y n)) e) at_y)) (fn no' => no (no', impE other no')) end
    val update_is_assignment =            (* all k s y n. from an assignment s into k, y a set and n a value: update(s, y, n) is an assignment into k *)
      let
        val [s, y, n] = List.map V ["@s", "@y", "@n"]                              (* [WHY] what is put for s and k may have the usual names free *)
        val [vs, vy, vn] = List.map Var [s, y, n]
        val sy_ = set_ vy
        val (h, hn) = (assume (assignment_into vk' vs), assume (is_value vk' vn))
        val sn = orE2 (value_cases hn) (move set (sym (assume (eq vn zero))) zero_set) (set_of (assume (mem vn vk')))
        val (ss, rows_) = parts_of_assignment h
        val sz = set_ vz
        val sets = [ss, sy_, sn, sz]
        val th = row_cases sets (vs, vy, vn) vz (fn e => move (is_value vk') (sym e) hn) (fn (_, e) => move (is_value vk') (sym e) (allSetE rows_ sz))
      in allIs [V "k'", s] (allSetI y (allI n (impIs [concl h, concl hn] (close_def_with [z] (assignment_into vk' (update vs vy vn))
           (andI2 (at_with sets [vs, vy, vn] Model.update_is_set) (allSetI z th)))))) end
    fun updated hs sy_ hv = case (concl hs, concl hv) of
        (Node (_, _, [k, s]), Node (_, _, [_, n])) => impEs (allE n (allSetE (alls [k, s] update_is_assignment) sy_)) [hs, hv] | _ => raise MKTDS "updated"
    fun row_value hs sy_ = allSetE (#2 (parts_of_assignment hs)) sy_

    (* ---- the values are codes ---- *)
    fun assignment s = assignment_into codes s
    val h_s = assume (assignment vs)
    fun value_or_code hy hv =                              (* y a name, |- isValue(t): value_or_variable(y, t) is a code *)
      let val (y, t) = (element hy, case concl hv of Node (_, _, [_, t]) => t | _ => raise MKTDS "value_or_code")
          fun at u = mem (value_or y u) codes
      in two_cases (eq t zero) (fn e => move at (sym e) (move (fn w => mem w codes) (sym (allE y value_of_none)) (S.code [hy] (variable y))))
           (fn no => move (fn w => mem w codes) (sym (impE (allE t (allE y value_of_some)) no)) (by [value_cases hv, no] (mem t codes))) end
    val values_are_codes =                                          (* all c in codes. for each assignment s: with_values(c, s) in codes *)
      let
        fun claim c = all s (imp (assignment vs) (mem (with_values c vs) codes))
        val ss = #1 (parts_of_assignment h_s)
        fun enter e th = allI s (impI (concl h_s) (move (fn w => mem w codes) (sym e) th))
        fun use i h = case concl h of Node (_, _, [_, s]) => impE (allE s i) h | _ => raise MKTDS "values_are_codes"
      in K.code_induction claim
        [Fr.leaf (fn hy => enter (at_with [set_of hy, ss] [element hy, vs] values_of_variable) (value_or_code hy (row_value h_s (set_of hy)))),
         Fr.leaf (fn hy => enter (at_with [set_of hy, ss] [element hy, vs] values_of_constant) (S.code [hy] (code_const (element hy)))),
         K.binary (fn (ha, i1) => fn (hb, i2) =>
           let val (h1, h2) = (use i1 h_s, use i2 h_s)
           in enter (at_with [set_of ha, set_of hb, ss] [element ha, element hb, vs] values_of_application) (S.code [h1, h2] (code_app (element h1) (element h2))) end),
         K.binder (fn hy => fn (ha, i) =>
           let val h1 = use i (updated h_s (set_of hy) (none_is_value codes))
           in enter (at_with [set_of hy, set_of ha, ss] [element hy, element ha, vs] values_of_binder) (S.code [hy, h1] (code_bind (element hy) (element h1))) end)] end
    val codes_without_values =       (* all c in codes. for each set s that gives a value only to names not free in c: with_values(c, s) = c *)
      let
        fun needs s c = all_set z (disj (eq (row s vz) zero) (not_free vz c))
        fun claim c = all s (imps [set vs, needs vs c] (eq (with_values c vs) c))
        val ss = assume (set vs)
        fun enter c th = allI s (impIs [set vs, needs vs c] th)
        fun given_ c = assume (needs vs c)
        fun use i (hs, h) = impEs (allE (set_name hs) i) [hs, h]
        val sz = assume (set vz)
        fun parts_ i built sets vs h = V'.part_of V'.not_free_parts [vz] i built sets vs h
        fun part (c, sets) (f, goal) = allSetI z (orE2 (allSetE (given_ c) sz) (orI1 goal (assume (eq (row vs vz) zero)))
              (orI2 (eq (row vs vz) zero) (f (assume (not_free vz c)))))
      in K.code_induction claim
        [Fr.leaf (fn hy =>
           let val yy = element hy val c = A.variable yy val sy_ = set_of hy
               val e = trans (at_with [sy_, ss] [yy, vs] values_of_variable)
               val none = orE2 (allSetE (given_ c) sy_) (assume (eq (row vs yy) zero))
                     (raa (eq (row vs yy) zero) (notE (V'.part_of V'.not_free_parts [yy] 0 V'.built_var [sy_] [yy] (assume (not_free yy c))) (refl yy)))
           in enter c (e (trans (cong (value_or yy) none) (allE yy value_of_none))) end),
         Fr.leaf (fn hy => enter (code_const (element hy)) (at_with [set_of hy, ss] [element hy, vs] values_of_constant)),
         K.binary (fn (ha, i1) => fn (hb, i2) =>
           let val (a, b) = (element ha, element hb) val c = code_app a b val sets = [set_of ha, set_of hb]
               fun both h = parts_ 1 V'.built_app (sz :: sets) [a, b] h
               val e1 = use i1 (ss, part (c, sets) (andE1 o both, not_free vz a))
               val e2 = use i2 (ss, part (c, sets) (andE2 o both, not_free vz b))
           in enter c (trans (at_with (sets @ [ss]) [a, b, vs] values_of_application)
                (trans (cong (fn w => code_app w (with_values b vs)) e1) (cong (code_app a) e2))) end),
         K.binder (fn hy => fn (ha, i) =>
           let val (yy, a) = (element hy, element ha) val c = code_bind yy a val sets = [set_of hy, set_of ha]
               val old = allSetE (given_ c) sz
               val s' = kept vs yy
               val sets3 = [zero_set, ss, set_of hy]
               val p = disj (eq (row s' vz) zero) (not_free vz a)
               val th = two_cases (eq vz yy)
                 (fn e => orI1 (not_free vz a) (trans (cong (row s') e) (at_with sets3 [vs, yy, zero] Model.update_same)))
                 (fn no => let val e = impE (at_with (sz :: sets3) [vs, yy, zero, vz] Model.update_other) no
                   in orE2 old (orI1 (not_free vz a) (trans e (assume (eq (row vs vz) zero))))
                        (let val h = parts_ 2 V'.built_bind (sz :: sets) [yy, a] (assume (not_free vz c)) in by [h, no] p end) end)
               val e = use i (kept_set ss (set_of hy), allSetI z th)
           in enter c (trans (at_with (sets @ [ss]) [yy, a, vs] values_of_binder) (cong (code_bind yy) e)) end)] end
    fun no_values s = all_set y (eq (row s vy) zero)
    val codes_keep = allInI c codes (allI s (impIs [set vs, no_values vs] (            (* a set s that gives no variable a value: with_values(c, s) = c *)
      let val needs = allSetI z (orI1 (not_free vz vc) (allSetE (assume (no_values vs)) (set_ vz)))
      in impEs (allE vs (allInE codes_without_values (assume (mem vc codes)))) [ss, needs] end)))
    val closed_terms_keep = allInI t E.closed_terms (allSetI s (                              (* for each set s: with_values(t, s) = t *)
      let val ht = assume (mem vt E.closed_terms)
          val needs = allSetI z (orI2 (eq (row vs vz) zero) (allSetE (allInE E.closed_terms_have_no_variables ht) (set_ vz)))
      in impEs (allE vs (allInE codes_without_values (allInE S.closed_terms_are_codes ht))) [ss, needs] end))

    (* ---- substitution ----
       with_values(c, s) for two values t0 and t1 of y, where t1 is t0 with the code r put for y. No name of c but y is free in r, and y is free
       in no other value. *)
    val [r', t0, t1, u'] = List.map V ["r'", "t0", "t1", "u'"]
    val [vr', vt0, vt1, vu'] = List.map Var [r', t0, t1, u']
    val () = List.app define_form
      [("isAbsentElsewhere", ["y", "s"], all_set z (disj (eq vz vy) (disj (eq (row vs vz) zero) (not_free vy (row vs vz))))),
       ("usesNoOther", ["n", "y", "t"], all_in w vn (disj (eq vw vy) (not_free vw vt)))]
    fun absent_elsewhere y s = sy "isAbsentElsewhere" [y, s]
    fun uses_no_other n y t = sy "usesNoOther" [n, y, t]
    val value_substitution =
      let
        val given_ = [sub vn names, sub_ (value_or vy vt1) (value_or vy vt0) vy vr', uses_no_other vn vy vr']
        val [h_n, h_t, h_r] = List.map assume given_
        val sr = set_ vr'
        val [st0, st1] = List.map set_ [vt0, vt1]
        val base = [sy_, sr, st0, st1]
        val hs = [assignment vs, absent_elsewhere vy vs]
        val [h_a, h_s] = List.map assume hs
        val ss = #1 (parts_of_assignment h_a)
        fun at_ s t c = with_values c (update s vy t)
        fun claim c = all s (imps hs (sub_ (at_ vs vt1 c) (at_ vs vt0 c) vy vr'))
        fun use i (h_a, h_s) = impEs (allE (set_name (#1 (parts_of_assignment h_a))) i) [h_a, h_s]
        fun enter th = allI s (impIs hs th)
        fun put facts subs sets c = E.given (base @ sets) (SP.substitution_theorem_with (facts, subs) (base @ sets) vy vr' c)
        (* below its own binder y is not free, so nothing is put there *)
        fun own_binder sc c = TP.use (sc :: base) TP.put_absent [vy, vr', code_bind vy c] [TP.use (sc :: base) TP.absent_own_binder [vy, c] []]
        fun sets_of h = List.take (parts 3 (open_def h), 2)
        fun code_ h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "code_"
        fun left_ h = case concl h of Node (_, _, [_, c, _, _]) => c | _ => raise MKTDS "left_"
        val s' = fn t => update vs vy t
        val ss' = List.map (fn (t, st) => at_with [ss, sy_, st] [vs, vy, t] Model.update_is_set) [(vt1, st1), (vt0, st0)]
        fun by_name hu yes no = two_cases (eq (element hu) vy) yes no
        fun turned no u = notI (eq vy u) (notE no (sym (assume (eq vy u))))
        fun moved (e1, e0) th = case concl th of Node (_, _, [_, c, y, r]) =>         (* from sub(e, c) with |- u1 = e, |- u0 = c *)
              (case (concl e1, concl e0) of (Node (_, _, [_, e]), _) => move (fn w => sub_ w (left e0) y r) (sym e1) (move (fn w => sub_ e w y r) (sym e0) th) | _ => raise MKTDS "moved")
            | _ => raise MKTDS "moved"
        and left e = case concl e of Node (_, _, [u, _]) => u | _ => raise MKTDS "left"
        val on_variable = Fr.leaf (fn hu =>
          let
            val u = element hu
            val su = set_of hu
            val sets = [su, ss, sy_, st0, st1]
            fun at_u t = trans (at_with (su :: ss') [u, s' t] values_of_variable)
              (refl (value_or u (row (s' t) u)))
            fun same t =      (* u is y *)
              fn e => trans (move (fn w => eq (value_or u (row (s' t) u)) (value_or w (row (s' t) w))) e (refl (value_or u (row (s' t) u))))
                        (cong (value_or vy) (at_with sets [vs, vy, t] Model.update_same))
            fun other t no = cong (value_or u) (impE (at_with sets [vs, vy, t, u] Model.update_other) no)
          in enter (by_name hu
               (fn e => moved (trans (at_u vt1) (same vt1 e), trans (at_u vt0) (same vt0 e)) h_t)
               (fn no =>
                 let
                   val value = row vs u
                   val kept_ = two_cases (eq value zero)
                     (fn e => let val e' = trans (cong (value_or u) e) (allE u value_of_none)
                              in moved (e', e') (put [no, turned no u] [] [su] (variable u)) end)
                     (fn some =>
                       let val absent = by [allSetE (open_def h_s) su, no, some] (not_free vy value)
                           val e' = impE (allE value (allE u value_of_some)) some
                           val sv = set_of (by [value_cases (row_value h_a su), some] (mem value codes))
                       in moved (e', e') (impE (at_with (sv :: base) [vy, vr', value] TP.put_absent) absent) end)
                 in moved (trans (at_u vt1) (other vt1 no), trans (at_u vt0) (other vt0 no)) kept_ end)) end)
        val on_constant = Fr.leaf (fn hu =>
          let val c = code_const (element hu)
              fun e_ t s1 = at_with [set_of hu, s1] [element hu, s' t] values_of_constant
          in enter (moved (e_ vt1 (hd ss'), e_ vt0 (List.last ss')) (put [] [] [set_of hu] c)) end)
        val on_application = K.binary (fn (ha, i1) => fn (hb, i2) =>
          let
            val (h1, h2) = (use i1 (h_a, h_s), use i2 (h_a, h_s))
            val (u, v) = (element ha, element hb)
            fun e_ t s1 = at_with [set_of ha, set_of hb, s1] [u, v, s' t] values_of_application
          in enter (moved (e_ vt1 (hd ss'), e_ vt0 (List.last ss')) (TP.use (sets_of h1 @ sets_of h2 @ base) TP.put_application [vy, vr', left_ h1, left_ h2, code_ h1, code_ h2] [h1, h2])) end)
        val on_binder = K.binder (fn hu => fn (ha, i) =>
          let
            val (u, c) = (element hu, element ha)
            val (su, sc) = (set_of hu, set_of ha)
            fun e_ t s1 = at_with [su, sc, s1] [u, c, s' t] values_of_binder
            val sets = [ss, su, sc, zero_set] @ base
            val h_a1 = updated h_a su (none_is_value codes)
            val s1 = kept vs u
            val ss1 = #1 (parts_of_assignment h_a1)
          in enter (by_name hu
               (fn e =>
                 let
                   fun same t = trans (move (fn w => eq (code_bind u (with_values c (kept (s' t) u))) (code_bind w (with_values c (kept (s' t) w)))) e
                                         (refl (code_bind u (with_values c (kept (s' t) u)))))
                                  (cong (fn w => code_bind vy (with_values c w)) (at_with sets [vs, vy, t, zero] Model.update_twice))
                   val c_code = allInE (impE (allE vn Fr.codes_over_are_codes) h_n) ha
                   val sx = set_of (impE (allE (kept vs vy) (allInE values_are_codes c_code)) (updated h_a sy_ (none_is_value codes)))
                 in moved (trans (e_ vt1 (hd ss')) (same vt1), trans (e_ vt0 (List.last ss')) (same vt0)) (own_binder sx (with_values c (kept vs vy))) end)
               (fn no =>
                 let
                   val sz = set_ vz
                   val each = allSetI z (row_cases (sz :: sets) (vs, u, zero) vz
                     (fn e => by [e] (disj (eq vz vy) (disj (eq (row s1 vz) zero) (not_free vy (row s1 vz)))))
                     (fn (_, e) => move (fn w => disj (eq vz vy) (disj (eq w zero) (not_free vy w))) (sym e) (allSetE (open_def h_s) sz)))
                   val h1 = use i (h_a1, close_def_with [z] (absent_elsewhere vy s1) each)
                   fun other t = cong (fn w => code_bind u (with_values c w)) (impE (at_with sets [vs, vy, t, u, zero] Model.updates_commute) no)
                   val u_absent = by [allInE (open_def h_r) hu, no] (not_free u vr')
                 in moved (trans (e_ vt1 (hd ss')) (other vt1), trans (e_ vt0 (List.last ss')) (other vt0))
                      (TP.use (su :: sets_of h1 @ base) TP.put_binder [vy, vr', u, left_ h1, code_ h1] [no, u_absent, h1]) end)) end)
        val th = Fr.induction_over vn claim [on_variable, on_constant, on_application, on_binder]
      in allIs [n] (allSetIs [y, r', t0, t1] (impIs given_ th)) end
  end
end;
