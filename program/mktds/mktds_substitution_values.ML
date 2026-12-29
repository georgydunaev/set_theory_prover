(* program/mktds/mktds_substitution_values.ML: a substitution has one result.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   isSubstitution(e, c, x, t) is a least class, so it says how a result is reached. substitution_parts says what the result is for each kind
   of code c, and substitution_is_unique that there is only one. *)
use "mktds/mktds_metalemma_verifier.ML";
structure MKTDSSubstitutionValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure S = MKTDSSelectorProofs
    structure T = MKTDSTruthClasses
    structure V = MKTDSMetalemmaVerifier
    val [e, p, q, t, w] = List.map V ["e", "p", "q", "t", "w"]
    val [ve, vp, vq, vt, vw] = List.map Var [e, p, q, t, w]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun sub_ e c = A.substitution e c vx vt
    val variable = A.variable
    val (sx, st) = (assume (set vx), assume (set vt))
    fun sets_of th = let val [se, sc, _] = parts 3 (open_def th) in [se, sc] end
    (* removes the hypotheses that sets proves, and adds none for the others *)
    fun given sets th = List.foldl (fn (s, th) => if List.exists (fn h => h = concl s) (hyps th) then impE (impI (concl s) th) s else th) th sets
  in
    (* |- p(e, c) from hm: |- isSubstitution(e, c, x, t). cases, for the four clauses:
       the variable itself; a, not_free x a; (a, a', h, ih) and (b, b', k, ih') of an application; y, not y = x, not_free y t and (a, a', h, ih)
       of a binder. h: |- isSubstitution(a', a, x, t), ih: |- p(a', a). *)
    fun substitution_induction p (on_variable, on_absent, on_app, on_bind) hm =
      let
        val (c', e') = (fresh (), fresh ())
        val spec = (c', e', conj (sub_ (Var e') (Var c')) (p (Var e') (Var c')))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun into sets (c, e) th1 th2 = impE (#1 (in_pairs sets spec (c, e))) (andI2 th1 th2)
        fun out sets (c, e) = let val th = impE (#2 (in_pairs sets spec (c, e))) (assume (mem (pair c e) whole)) in (andE1 th, andE2 th) end
        val names = List.map (fn _ => fresh ()) [1, 2, 3, 4]
        val [h1, h2, h3, h4] = names
        val [a, a', b, b'] = List.map Var names
        val some = List.map (assume o set) [a, a', b, b']
        val sets = sx :: st :: some
        fun result facts subs c = given sets (S.substitution_theorem_with (facts, subs) sets vx vt c)
        val c1 = into sets (variable vx, vt) (result [] [] (variable vx)) (on_variable sets)
        val c2 = allSetI h1 (impI (not_free vx a) (let val no = assume (not_free vx a) in into sets (a, a) (result [no] [] a) (on_absent sets (a, no)) end))
        val c3 =
          let
            val ((k1, i1), (k2, i2)) = (out sets (a, a'), out sets (b, b'))
          in close_def_with [h1, h2, h3, h4] (sy "isApplicationClosed" [whole]) (allSetIs [h1, h2, h3, h4]
               (impIs [mem (pair a a') whole, mem (pair b b') whole]
                 (into sets (code_app a b, code_app a' b') (result [] [k1, k2] (code_app a b)) (on_app sets ((a, a', k1, i1), (b, b', k2, i2)))))) end
        val c4 =         (* b is the name of the binder *)
          let
            val (k1, i1) = out sets (a, a')
            val (differ, no) = (assume (neg (eq b vx)), assume (not_free b vt))
            val differ' = notI (eq vx b) (notE differ (sym (assume (eq vx b))))
            val th = result [differ, differ', no] [k1] (code_bind b a)
          in close_def_with [h3, h1, h2] (sy "isBindingClosed" [whole, vx, vt]) (allSetIs [h3, h1, h2]
               (impIs [concl differ, concl no, mem (pair a a') whole]
                 (into sets (code_bind b a, code_bind b a') th (on_bind sets (b, differ, no) (a, a', k1, i1))))) end
        val closed_ = close_def_with [h1] (sy "isSubstitutionClosed" [whole, vx, vt]) (andIs [c1, c2, c3, c4])
        val (e, c) = case concl hm of Node (_, _, [e, c, _, _]) => (e, c) | _ => raise MKTDS "substitution_induction"
        val [se, sc, each] = parts 3 (open_def hm)
      in andE2 (impE (#2 (in_pairs [sc, se] spec (c, e))) (impE (allE whole each) closed_)) end

    (* a variable that is not free in t is not free in c with t put for that variable *)
    val substituted_variable_is_absent =
      let
        val (h, no_t) = (assume (sub_ ve vc), assume (not_free vx vt))
        fun absent facts sets c = given sets (#not_free (MKTDSSideConditions.prover (facts @ sets)) vx c)
        val th = substitution_induction (fn e => fn _ => not_free vx e)
          (fn _ => no_t, fn _ => #2, fn sets => fn ((_, u', _, i1), (_, v', _, i2)) => absent [i1, i2] sets (code_app u' v'),
           fn sets => fn (y, _, _) => fn (_, u', _, i) => absent [i] sets (code_bind y u')) h
      in allSetIs [x, t] (allIs [e, c] (impIs [concl no_t, concl h] th)) end

    (* ---- what the result is ---- *)
    (* the parts of a code in which x is not free, by not_free_parts. [WHY] First for new variables, since not_free_parts binds a, b and y. *)
    fun part_lemma i built n =
      let val ws = List.tabulate (n, fn _ => fresh ())
          val us = List.map Var ws
          val h = assume (not_free vx (built us))
      in allSetIs (x :: ws) (impI (concl h) (V.part_of V.not_free_parts [vx] i built (sx :: List.map (assume o set) us) us h)) end
    val part_lemmas = [part_lemma 0 V.built_var 1, part_lemma 1 V.built_app 2, part_lemma 2 V.built_bind 2]
    fun absent_part i sets vs h = impE (at_with sets (vx :: vs) (List.nth (part_lemmas, i))) h
    fun not_in_itself goal sets h = raa goal (notE (absent_part 0 sets [vx] h) (refl vx))      (* not_free x (code_var x) *)
    fun app_shape e c = all_sets [a, b] (imp (eq c (code_app va vb))
      (ex p (ex q (conjs [eq e (code_app vp vq), sub_ vp va, sub_ vq vb]))))
    fun bind_shape e c = all_sets [y, a] (imps [eq c (code_bind vy va), neg (eq vy vx)] (ex p (conj (eq e (code_bind vy vp)) (sub_ vp va))))
    fun shapes e c = conjs [imp (not_free vx c) (eq e c), imp (eq c (variable vx)) (eq e vt), app_shape e c, bind_shape e c]
    val result_shapes =
      let
        val pieces = List.map (assume o set) [va, vb, vy]
        fun other sets goal h = raa goal (T.codes_differ (pieces @ sets) (assume h))       (* c is a code of another kind *)
        fun no_app sets e c = allSetIs [a, b] (impI (eq c (code_app va vb)) (other sets (ex p (ex q (conjs [eq e (code_app vp vq), sub_ vp va, sub_ vq vb]))) (eq c (code_app va vb))))
        fun no_bind sets e c = allSetIs [y, a] (impIs [eq c (code_bind vy va), neg (eq vy vx)]
          (other sets (ex p (conj (eq e (code_bind vy vp)) (sub_ vp va))) (eq c (code_bind vy va))))
        fun no_variable sets e c = impI (eq c (variable vx)) (other sets (eq e vt) (eq c (variable vx)))
        fun some_app e (a', b') th = exI p (ex q (conjs [eq e (code_app vp vq), sub_ vp va, sub_ vq vb])) a'
          (exI q (conjs [eq e (code_app a' vq), sub_ a' va, sub_ vq vb]) b' th)
        fun some_bind e a' th = exI p (conj (eq e (code_bind vy vp)) (sub_ vp va)) a' th
        fun itself sets no = given sets (S.substitution_theorem_with ([no], []) sets vx vt (case concl no of Node (_, _, [_, u]) => u | _ => raise MKTDS "itself"))
        fun components sets e = pair_parts sets (#2 (T.as_pairs sets e))
        fun on_variable sets =
          let val h = not_free vx (variable vx)
          in andIs [impI h (not_in_itself (eq vt (variable vx)) sets (assume h)), impI (eq (variable vx) (variable vx)) (refl vt),
               no_app sets vt (variable vx), no_bind sets vt (variable vx)] end
        fun on_absent sets (u, no) =
          let
            val is_x = eq u (variable vx)
            val sets' = pieces @ sets
            val (is_app, is_bind) = (eq u (code_app va vb), eq u (code_bind vy va))
            fun as_ h = move (fn w => not_free vx w) (assume h) no
            val both = absent_part 1 sets' [va, vb] (as_ is_app)
            val inner = by [absent_part 2 sets' [vy, va] (as_ is_bind), notI (eq vx vy) (notE (assume (neg (eq vy vx))) (sym (assume (eq vx vy))))] (not_free vx va)
          in andIs [impI (not_free vx u) (refl u), impI is_x (not_in_itself (eq u vt) sets (as_ is_x)),
               allSetIs [a, b] (impI is_app (some_app u (va, vb) (andIs [assume is_app, itself sets' (andE1 both), itself sets' (andE2 both)]))),
               allSetIs [y, a] (impIs [is_bind, neg (eq vy vx)] (some_bind u va (andI2 (assume is_bind) (itself sets' inner))))] end
        fun on_app sets ((u, u', k1, i1), (v, v', k2, i2)) =
          let
            val (c, e) = (code_app u v, code_app u' v')
            val both = absent_part 1 sets [u, v] (assume (not_free vx c))
            val (e1, e2) = (impE (andE1 i1) (andE1 both), impE (andE1 i2) (andE2 both))
            val same = move (fn w => eq e (code_app u w)) e2 (move (fn w => eq e (code_app w v')) e1 (refl e))
            val h = eq c (code_app va vb)
            val (q1, q2) = components (pieces @ sets) (assume h)
          in andIs [impI (not_free vx c) same, no_variable sets e c,
               allSetIs [a, b] (impI h (some_app e (u', v') (andIs [refl e, move (sub_ u') q1 k1, move (sub_ v') q2 k2]))), no_bind sets e c] end
        fun on_bind sets (y', differ, _) (u, u', k, i) =
          let
            val (c, e) = (code_bind y' u, code_bind y' u')
            val inner = by [absent_part 2 sets [y', u] (assume (not_free vx c)), notI (eq vx y') (notE differ (sym (assume (eq vx y'))))] (not_free vx u)
            val h = eq c (code_bind vy va)
            val (q1, q2) = components (pieces @ sets) (assume h)
          in andIs [impI (not_free vx c) (move (fn w => eq e (code_bind y' w)) (impE (andE1 i) inner) (refl e)), no_variable sets e c, no_app sets e c,
               allSetIs [y, a] (impIs [h, neg (eq vy vx)] (some_bind e u' (andI2 (move (fn w => eq e (code_bind w u')) q1 (refl e)) (move (sub_ u') q2 k))))] end
        val h = assume (sub_ ve vc)
      in allSetIs [x, t] (allIs [e, c] (impI (concl h) (substitution_induction shapes (on_variable, on_absent, on_app, on_bind) h))) end
    fun parts_of h = let val (e, c) = case concl h of Node (_, _, [e, c, _, _]) => (e, c) | _ => raise MKTDS "parts_of"
                     in parts 4 (impE (at_with [sx, st] [vx, vt, e, c] result_shapes) h) end
    (* the same theorem with names for the shapes *)
    val () = List.app define_form
      [("isApplicationResult", ["e", "c", "x", "t"], app_shape ve vc), ("isBinderResult", ["e", "c", "x", "t"], bind_shape ve vc)]
    val substitution_parts =
      let
        val h = assume (sub_ ve vc)
        val [absent, itself, on_app, on_bind] = parts_of h
        fun named s ys th = close_def_with ys (sy s [ve, vc, vx, vt]) th
      in allSetIs [x, t] (allIs [e, c] (impI (concl h)
           (andIs [absent, itself, named "isApplicationResult" [a, b, p, q] on_app, named "isBinderResult" [y, a, p] on_bind]))) end

    (* ---- one result ---- *)
    val substitution_is_unique =
      let
        val r = V "r"
        val vr' = Var r
        fun p e c = all r (imp (sub_ vr' c) (eq vr' e))
        fun each c prove = let val h = assume (sub_ vr' c) in allI r (impI (concl h) (prove h (parts_of h))) end
        fun on_variable _ = each (variable vx) (fn _ => fn ps => impE (List.nth (ps, 1)) (refl (variable vx)))
        fun on_absent _ (u, no) = each u (fn _ => fn ps => impE (hd ps) no)
        fun on_app sets ((u, u', _, i1), (v, v', _, i2)) = each (code_app u v) (fn _ => fn ps =>
          obtain (impE (at_with sets [u, v] (List.nth (ps, 2))) (refl (code_app u v))) (fn (p', th) => obtain th (fn (q', th) =>
            let val [e, k1, k2] = parts 3 th
                val (e1, e2) = (impE (allE (Var p') i1) k1, impE (allE (Var q') i2) k2)
            in move (fn w => eq vr' (code_app u' w)) e2 (move (fn w => eq vr' (code_app w (Var q'))) e1 e) end)))
        fun on_bind sets (y', differ, _) (u, u', _, i) = each (code_bind y' u) (fn _ => fn ps =>
          obtain (impEs (at_with sets [y', u] (List.nth (ps, 3))) [refl (code_bind y' u), differ]) (fn (p', th) =>
            move (fn w => eq vr' (code_bind y' w)) (impE (allE (Var p') i) (andE2 th)) (andE1 th)))
        val h = assume (sub_ ve vc)
        val th = substitution_induction p (on_variable, on_absent, on_app, on_bind) h
        val h' = assume (sub_ vr' vc)
      in allSetIs [x, t] (allIs [e, c, r] (impIs [concl h, concl h'] (impE (allE vr' th) h'))) end
  end
end;
