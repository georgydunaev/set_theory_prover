(* program/mktds/mktds_arithmetic_values.ML: codes under values for their variables. Load after mktds_proof_rules.ML.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   An environment is a list ((x, n), s) of names with numerals, and the empty set is the empty list. closings holds ((c, s), e) if e is c with
   the numerals of s put for the names, the numerals at the end of the list first. *)
structure MKTDSArithmeticValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSArithmeticSets
    structure V = MKTDSMetalemmaVerifier
    structure U = MKTDSSubstitutionValues
    structure C = MKTDSArithmeticSearch
    val [e, n, p, q, t, w, k] = List.map V ["e", "n", "p", "q", "t", "w", "k"]
    val [ve, vn, vp, vq, vt, vw, vk] = List.map Var [e, n, p, q, t, w, k]
    val (numerals, names, shows) = (A.numerals, A.names, E.shows)
    val sub_ = A.substitution
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun not_free x c = sy "NotFreeIn" [x, c]
  in
    (* ---- environments ----
       environments(y): those in which y has no value *)
    fun entry x n s = pair (pair x n) s
    fun environments y = sy "environments" [y]
    val () = define_form ("isEnvironmentClosed", ["r", "y"], conj (mem zero vr)
      (all_in x names (all_in n numerals (all_in s vr (imp (neg (eq vx vy)) (mem (entry vx vn vs) vr))))))
    val () = define_term ("environments", ["y"], class x (all r (imp (sy "isEnvironmentClosed" [vr, vy]) (mem vx vr))))
    val empty_environment = A.in_least (zero, environments vy) (is_set [] zero) (fn (cs, _) => hd cs)
    fun longer y (hx, hn, hs) differ =       (* |- entry x n s in environments(y) *)
      let val u = entry (A.element hx) (A.element hn) (A.element hs)
      in A.in_least (u, environments y) (is_set (List.map A.member_set [hx, hn, hs]) u)
           (fn (cs, lift) => impE (allInE (allInE (allInE (List.last cs) hx) hn) (lift hs)) differ) end
    (* |- all s in environments(y). p(s): next gets x in names, n in numerals, s in environments(y) with p(s), and not x = y *)
    fun environment_induction y p at0 next =
      let
        val (s', x', n') = (fresh (), fresh (), fresh ())
        val body = conj (mem (Var s') (environments y)) (p (Var s'))
        val whole = class s' body
        val (hx, hn, hs) = (assume (mem (Var x') names), assume (mem (Var n') numerals), assume (mem (Var s') whole))
        val differ = assume (neg (eq (Var x') y))
        val both = impE (class_elim s' body (Var s')) hs
        val (m, ih) = (andE1 both, andE2 both)
        val new = longer y (hx, hn, m) differ
        fun enter h th = impEs (class_intro s' body (A.element h)) [A.member_set h, andI2 h th]
        val empty_ = E.given [] (allE y (allI (V "y") empty_environment))
        val closed_ = close_def_with [x', n', s'] (sy "isEnvironmentClosed" [whole, y])
          (andI2 (enter empty_ at0) (allInI x' names (allInI n' numerals (allInI s' whole (impI (concl differ) (enter new (next (hx, hn, m, ih, differ))))))))
        val h = assume (mem vs (environments y))
      in allInI s (environments y) (andE2 (impE (class_elim s' body vs) (A.least_in h closed_))) end

    (* ---- closing a code by an environment ---- *)
    val closings = sy "closings" []
    fun closes e c s = mem (pair (pair c s) e) closings
    fun inr t = mem t vr
    val () = define_form ("isClosingStep", ["r"], all_sets [c, s, d, e, x, n]
      (imps [inr (pair (pair vc vs) vd), mem vx names, mem vn numerals, sub_ ve vd vx vn] (inr (pair (pair vc (entry vx vn vs)) ve))))
    val () = define_form ("isClosingClosed", ["r"], conj (all_set c (inr (pair (pair vc zero) vc))) (sy "isClosingStep" [vr]))
    val () = define_term ("closings", [], class x (all r (imp (sy "isClosingClosed" [vr]) (mem vx vr))))
    fun clause i z sets vs ths = V.clause closings i z sets vs ths
    fun closes_nothing sc = let val c = (case concl sc of Node (_, _, [c]) => c | _ => raise MKTDS "closes_nothing")
                            in clause 0 (pair (pair c zero) c) [sc] [c] [] end
    fun ends h = case A.element h of Node (_, _, [Node (_, _, [c, s]), e]) => (c, s, e) | _ => raise MKTDS "ends"
    fun is_set_of th = case concl th of Node ("isSet", _, [u]) => u | _ => raise MKTDS "is_set_of"
    fun result_sets h = let val [se, sd, _] = parts 3 (open_def h) in [se, sd] end          (* of a substitution *)
    (* h: d is c closed by s; hs: e is d with n put for x *)
    fun closes_more sets (h, hx, hn, hs) =
      let val (c, s, d) = ends h
          val e = case concl hs of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "closes_more"
          val (x, n) = (A.element hx, A.element hn)
          val sets = List.map A.member_set [hx, hn] @ result_sets hs @ sets
      in clause 1 (pair (pair c (entry x n s)) e) sets [c, s, d, e, x, n] [h, hx, hn, hs] end
    (* what a closing by the empty environment, and by a longer one, is *)
    val vv = Var (V "v")
    fun some_step (c, e, x, n, s) = ex (V "v") (conj (closes vv c s) (sub_ e vv x n))
    val closing_parts =
      let
        (* [WHY] names of their own for the inner quantifiers: they would catch the variables of the codes put for u and e *)
        val [c, x, n, s] = List.map V ["c'", "x'", "n'", "s'"]
        val [vc, vx, vn, vs] = List.map Var [c, x, n, s]
        fun says u e = conj (all_set c (imp (eq u (pair vc zero)) (eq e vc)))
          (all_sets [c, x, n, s] (imp (eq u (pair vc (entry vx vn vs))) (some_step (vc, e, vx, vn, vs))))
        val (u', e') = (u, e)
        val h = assume (mem (pair (Var u') (Var e')) closings)
        val own = List.map (assume o set) [vc, vx, vn, vs]
        fun first ([c1], sets, _) =
              andI2 (allSetI c (impI (eq (pair c1 zero) (pair vc zero)) (#1 (pair_parts (own @ sets) (assume (eq (pair c1 zero) (pair vc zero)))))))
                (allSetIs [c, x, n, s] (let val e = eq (pair c1 zero) (pair vc (entry vx vn vs))
                    in impI e (raa (some_step (vc, c1, vx, vn, vs)) (notE (impE (at_with own [pair vx vn, vs] MKTDSSideConditions.pair_is_not_empty) (is_set own (pair vx vn)))
                         (sym (#2 (pair_parts (own @ sets) (assume e)))))) end))
          | first _ = raise MKTDS "closing_parts"
        fun second ([c1, s1, d1, e1, x1, n1], sets, [(m, _), _, _, (hs, _)]) =
              let
                val u = pair c1 (entry x1 n1 s1)
                val sets' = own @ sets
                val (no, yes) = (eq u (pair vc zero), eq u (pair vc (entry vx vn vs)))
                val (q1, q2) = pair_parts sets' (assume yes)
                val (q3, q4) = pair_parts sets' q2
                val (q5, q6) = pair_parts sets' q3
                val h1 = move (fn w => closes d1 vc w) q4 (move (fn w => closes d1 w s1) q1 m)
                val h2 = move (fn w => sub_ e1 d1 vx w) q6 (move (fn w => sub_ e1 d1 w n1) q5 hs)
              in andI2 (allSetI c (impI no (raa (eq e1 vc) (notE (impE (at_with sets' [pair x1 n1, s1] MKTDSSideConditions.pair_is_not_empty) (is_set sets' (pair x1 n1)))
                          (#2 (pair_parts sets' (assume no)))))))
                   (allSetIs [c, x, n, s] (impI yes (exI (V "v") (conj (closes vv vc vs) (sub_ e1 vv vx vn)) d1 (andI2 h1 h2)))) end
          | second _ = raise MKTDS "closing_parts"
        val th = V.pair_induction ("isClosingClosed", closings) (u', e', says (Var u') (Var e')) [first, second] h
      in allSetIs [u', e'] (impI (concl h) th) end
    fun part_of_parts u th = impE (at_with [is_set [assume (set vc), assume (set vx), assume (set vn), assume (set vs)] u, assume (set ve)] [u, ve] closing_parts) th
    val closing_nothing = allSetIs [c, e] (impI (closes ve vc zero)
      (impE (at_with [assume (set vc)] [vc] (andE1 (part_of_parts (pair vc zero) (assume (closes ve vc zero))))) (refl (pair vc zero))))
    val closing_longer =
      let val u = pair vc (entry vx vn vs)
      in allSetIs [c, x, n, s, e] (impI (closes ve vc (entry vx vn vs))
           (impE (at_with (List.map (assume o set) [vc, vx, vn, vs]) [vc, vx, vn, vs] (andE2 (part_of_parts u (assume (closes ve vc (entry vx vn vs)))))) (refl u))) end
    val someone = List.map (assume o set)
    fun closed_by_nothing h = let val (c, _, e) = ends h in impE (at_with (someone [c, e]) [c, e] closing_nothing) h end      (* |- e = c *)
    (* k gets d with |- closes d c s and |- e is d with n put for x *)
    fun closed_by_more sets h k = case ends h of
        (c, Node (_, _, [Node (_, _, [x, n]), s]), e) => obtain (impE (at_with sets [c, x, n, s, e] closing_longer) h) (fn (_, th) => k (andE1 th, andE2 th))
      | _ => raise MKTDS "closed_by_more"
    fun set_of_result h = let val (_, _, e) = ends h in e end
    fun put_in facts subs sets c x n = E.given sets (MKTDSSelectorProofs.substitution_theorem_with (facts, subs) sets x n c)

    (* all s in environments(y). p(s), for a statement p about codes: the longer list is handled by next, which gets what the induction gives *)
    fun over_environments p at0 next = environment_induction vy p at0 next

    val closing_is_unique =
      let
        val own = someone [vc, ve, vw]
        fun p s = all_sets [c, e, w] (imps [closes ve vc s, closes vw vc s] (eq ve vw))
        val at0 = allSetIs [c, e, w] (impIs [closes ve vc zero, closes vw vc zero]
          (trans (closed_by_nothing (assume (closes ve vc zero))) (sym (closed_by_nothing (assume (closes vw vc zero))))))
        fun next (hx, hn, hs, ih, _) =
          let
            val (x, n, s) = (A.element hx, A.element hn, A.element hs)
            val sets = List.map A.member_set [hx, hn, hs] @ own
            val (h1, h2) = (closes ve vc (entry x n s), closes vw vc (entry x n s))
          in allSetIs [c, e, w] (impIs [h1, h2] (closed_by_more sets (assume h1) (fn (m1, s1) => closed_by_more sets (assume h2) (fn (m2, s2) =>
               let
                 val (d1, d2) = (set_of_result m1, set_of_result m2)
                 val more = result_sets s1 @ result_sets s2 @ sets
                 val same = impEs (at_with more [vc, d1, d2] ih) [m1, m2]
                 val s2' = move (fn w => sub_ vw w x n) (sym same) s2
               in sym (impEs (at_with sets [x, n, ve, d1, vw] U.substitution_is_unique) [s1, s2']) end)))) end
      in allSetI y (over_environments p at0 next) end

    (* ---- closing the parts of a code ---- *)
    val closing_application =
      let
        val own = someone [va, vb, vp, vq]
        fun p s = all_sets [a, b, V "p", V "q"] (imps [closes vp va s, closes vq vb s] (closes (code_app vp vq) (code_app va vb) s))
        fun wrap s th = allSetIs [a, b, V "p", V "q"] (impIs [closes vp va s, closes vq vb s] th)
        val at0 =
          let val (e1, e2) = (closed_by_nothing (assume (closes vp va zero)), closed_by_nothing (assume (closes vq vb zero)))
              val whole = closes_nothing (is_set own (code_app va vb))
          in wrap zero (move (fn w => closes (code_app vp w) (code_app va vb) zero) (sym e2) (move (fn w => closes (code_app w vb) (code_app va vb) zero) (sym e1) whole)) end
        fun next (hx, hn, hs, ih, _) =
          let
            val (x, n, s) = (A.element hx, A.element hn, A.element hs)
            val sets = List.map A.member_set [hx, hn, hs] @ own
            val s' = entry x n s
          in wrap s' (closed_by_more sets (assume (closes vp va s')) (fn (m1, s1) => closed_by_more sets (assume (closes vq vb s')) (fn (m2, s2) =>
               let
                 val (d1, d2) = (set_of_result m1, set_of_result m2)
                 val more = result_sets s1 @ result_sets s2 @ sets
                 val inner = impEs (at_with more [va, vb, d1, d2] ih) [m1, m2]
               in closes_more (is_set more (code_app va vb) :: more) (inner, hx, hn, put_in [] [s1, s2] more (code_app d1 d2) x n) end))) end
      in allSetI y (over_environments p at0 next) end
    val closing_binder =
      let
        val own = someone [vy, va, vp]
        fun p s = all_sets [a, V "p"] (imp (closes vp va s) (closes (code_bind vy vp) (code_bind vy va) s))
        fun wrap s th = allSetIs [a, V "p"] (impI (closes vp va s) th)
        val at0 = wrap zero (move (fn w => closes (code_bind vy w) (code_bind vy va) zero) (sym (closed_by_nothing (assume (closes vp va zero)))) (closes_nothing (is_set own (code_bind vy va))))
        fun next (hx, hn, hs, ih, differ) =
          let
            val (x, n, s) = (A.element hx, A.element hn, A.element hs)
            val sets = List.map A.member_set [hx, hn, hs] @ own
            val s' = entry x n s
            val absent = E.not_free_in (assume (set vy)) (E.closed_numeral hn)
          in wrap s' (closed_by_more sets (assume (closes vp va s')) (fn (m1, s1) =>
               let
                 val d1 = set_of_result m1
                 val more = result_sets s1 @ sets
               in closes_more (is_set more (code_bind vy va) :: more) (impE (at_with more [va, d1] ih) m1, hx, hn, put_in [differ, absent] [s1] more (code_bind vy d1) x n) end)) end
      in allSetI y (over_environments p at0 next) end
    (* what has no variables, and a variable without a value *)
    val closing_constant =
      let
        val own = someone [vc]
        val none = all_set w (not_free vw vc)
        fun p s = closes vc vc s
        fun next (hx, hn, hs, ih, _) =
          let val sets = List.map A.member_set [hx, hn, hs] @ own
          in closes_more sets (ih, hx, hn, put_in [allSetE (assume none) (A.member_set hx)] [] sets vc (A.element hx) (A.element hn)) end
      in allSetIs [y, c] (impI none (over_environments p (closes_nothing (hd own)) next)) end
    val closing_unknown =
      let
        val own = someone [vy]
        val u = A.variable vy
        fun next (hx, hn, hs, ih, differ) =
          let val sets = List.map A.member_set [hx, hn, hs] @ own
          in closes_more (is_set sets u :: sets) (ih, hx, hn, put_in [differ] [] sets u (A.element hx) (A.element hn)) end
      in allSetI y (over_environments (fn s => closes u u s) (closes_nothing (is_set own u)) next) end

    (* ---- closed terms, codes and absent variables ---- *)
    (* the value of the variable y under the environment that begins with y *)
    val closing_variable =
      let
        val hx = assume (mem vy names)
        val hn = assume (mem vn numerals)
        val hs = assume (mem vs (environments vy))
        val sets = List.map A.member_set [hx, hn, hs]
        val u = A.variable vy
        val th = closes_more (is_set sets u :: sets) (allInE (at_with sets [vy] closing_unknown) hs, hx, hn, put_in [] [] sets u vy vn)
      in allInI y names (allInI n numerals (allInI s (environments vy) th)) end
    (* a closed value stays as it is under a longer environment *)
    val closing_stays =
      let
        val h = assume (closes ve vc vs)
        val [hc, he, hx, hn, hs] = List.map assume [set vc, mem ve E.closed_terms, mem vx names, mem vn numerals, set vs]
        val sets = [hc, A.member_set he, A.member_set hx, A.member_set hn, hs]
        val th = closes_more sets (h, hx, hn, put_in [E.not_free_in (A.member_set hx) he] [] sets ve vx vn)
      in allSetIs [c, s] (allIs [e, x, n] (impIs (List.map concl [he, hx, hn, h]) th)) end
    val closed_terms_are_codes =
      let val code = C.code
      in E.closed_term_induction (t, fn u => mem u V.codes) (code [] A.pa_zero) (fn (_, p) => code [p] (A.succ (A.element p)))
           (fn ((_, p), (_, q)) => code [p, q] (A.plus (A.element p) (A.element q))) (fn ((_, p), (_, q)) => code [p, q] (A.times (A.element p) (A.element q))) end
    fun numeral_code h = allInE closed_terms_are_codes (E.closed_numeral h)
    val closing_keeps_absence =
      let
        val hz = assume (set vz)
        fun p s = all_sets [c, e] (imps [not_free vz vc, closes ve vc s] (not_free vz ve))
        val own = hz :: someone [vc, ve]
        val no = assume (not_free vz vc)
        val at0 = let val h = assume (closes ve vc zero)
                  in allSetIs [c, e] (impIs [concl no, concl h] (move (fn w => not_free vz w) (sym (closed_by_nothing h)) no)) end
        fun next (hx, hn, hs, ih, _) =
          let
            val (x, n, s) = (A.element hx, A.element hn, A.element hs)
            val sets = List.map A.member_set [hx, hn, hs] @ own
            val h = assume (closes ve vc (entry x n s))
          in allSetIs [c, e] (impIs [concl no, concl h] (closed_by_more sets h (fn (m1, s1) =>
               let val d = set_of_result m1
                   val more = result_sets s1 @ sets
                   val no_d = impEs (at_with more [vc, d] ih) [no, m1]
               in impEs (at_with more [x, vz, n, ve, d] K.substitution_keeps_absence) [E.not_free_in hz (E.closed_numeral hn), s1, no_d] end))) end
      in allSetIs [y, z] (over_environments p at0 next) end
    (* a code with a closed term put for a variable is a code *)
    val codes_with_closed_terms =
      let
        val (sy_, ht) = (assume (set vy), assume (mem vt E.closed_terms))
        fun q c = conj (mem ve V.codes) (sub_ ve c vy vt)
        val body = fn c => ex e (q c)
        fun var_case facts =
          let val h = K.first (hd facts) val u = A.element h val sets = [sy_, A.member_set ht, A.member_set h]
              val c = A.variable u
              fun is e he sc = exI e (q c) (A.element he) (andI2 he sc)
          in K.by_cases vy u (fn eq_ => move (body o A.variable) eq_ (exI e (q (A.variable vy)) vt (andI2 (allInE closed_terms_are_codes ht) (put_in [] [] sets (A.variable vy) vy vt))))
               (fn no => is e (C.code [h] c) (put_in [no] [] sets c vy vt)) end
        fun const_case facts =
          let val h = K.first (hd facts) val c = sy "code_const" [A.element h]
          in exI e (q c) c (andI2 (C.code [h] c) (put_in [] [] [sy_, A.member_set ht, A.member_set h] c vy vt)) end
        val app_case = K.binary (fn (h1, p1) => fn (h2, p2) => obtain p1 (fn (d1, k1) => obtain p2 (fn (d2, k2) =>
          let val c = code_app (A.element h1) (A.element h2)
              val sets = List.map A.member_set [ht, h1, h2, andE1 k1, andE1 k2] @ [sy_]
              val d = code_app (Var d1) (Var d2)
          in exI e (q c) d (andI2 (C.code [andE1 k1, andE1 k2] d) (put_in [] [andE2 k1, andE2 k2] sets c vy vt)) end)))
        val bind_case = K.binder (fn h => fn (ha, p1) =>
          let val (u, a) = (A.element h, A.element ha)
              val sets = [sy_] @ List.map A.member_set [ht, h, ha]
          in K.by_cases vy u (fn eq_ => move (fn w => body (code_bind w a)) eq_ (exI e (q (code_bind vy a)) (code_bind vy a)
                  (andI2 (move (fn w => mem (code_bind w a) V.codes) (sym eq_) (C.code [h, ha] (code_bind u a))) (put_in [] [] sets (code_bind vy a) vy vt))))
               (fn no => obtain p1 (fn (d1, k1) => let val d = code_bind u (Var d1) in exI e (q (code_bind u a)) d
                  (andI2 (C.code [h, andE1 k1] d) (put_in [no, E.not_free_in (A.member_set h) ht] [andE2 k1] (A.member_set (andE1 k1) :: sets) (code_bind u a) vy vt)) end)) end)
      in allSetI y (allInI t E.closed_terms (K.code_induction body [var_case, const_case, app_case, bind_case])) end
    val codes_are_closed =
      let
        val hc = assume (mem vc V.codes)
        fun q s = conj (mem ve V.codes) (closes ve vc s)
        fun p s = ex e (q s)
        fun next (hx, hn, hs, ih, _) = obtain ih (fn (d, k) => obtain (allInE (allInE (at_with [A.member_set hx] [A.element hx] codes_with_closed_terms) (E.closed_numeral hn)) (andE1 k)) (fn (e', k') =>
          let val sets = List.map A.member_set [hx, hn, hs, hc]
          in exI e (q (entry (A.element hx) (A.element hn) (A.element hs))) (Var e') (andI2 (andE1 k') (closes_more sets (andE2 k, hx, hn, andE2 k'))) end))
      in allSetI y (allInI c V.codes (over_environments p (exI e (q zero) vc (andI2 hc (closes_nothing (A.member_set hc)))) next)) end

    (* ---- closing a composed code ----
       closing_of envs sets parts u: |- closes u' u s, where the parts of u are closed by the theorems parts, a variable with no such theorem
       has no value, and envs are theorems |- s in environments(y), one for each y bound in u. *)
    val function_lemmas = ref [] : (string * thm) list ref
    fun find_env envs y = case List.find (fn h => case concl h of Node (_, _, [_, Node ("environments", _, [y'])]) => y' = y | _ => false) envs of
        SOME h => h | NONE => raise MKTDS "closing_of: no environment"
    fun any_env envs = case concl (hd envs) of Node (_, _, [_, Node ("environments", _, [y])]) => (y, hd envs) | _ => raise MKTDS "any_env"
    fun closing_of envs sets parts u =
      let
        fun at_sets ts = at_with (List.map (is_set sets) ts) ts
        fun value h = #3 (ends h)
        fun leaf th = let val (y, h) = any_env envs in allInE (th y) h end
        fun binary th (h1, h2) = let val (y, h) = any_env envs val (a, _, p) = ends h1 val (b, _, q) = ends h2
          in impEs (at_sets [a, b, p, q] (allInE (at_sets [y] th) h)) [h1, h2] end
        (* [WHY] a table: a symbol is closed itself and in its definition, so nested quantifiers would take exponential time *)
        val table = ref parts
        fun go u = case List.find (fn h => #1 (ends h) = u) (!table) of
            SOME h => h
          | NONE => let val h = closed_part u in (table := h :: !table; h) end
        and closed_part u = (case u of
              Node ("code_app", _, [a, b]) => binary closing_application (go a, go b)
            | Node ("code_bind", _, [y, a]) =>
                let val h = go a val (_, _, p) = ends h
                in impE (at_sets [a, p] (allInE (at_sets [y] closing_binder) (find_env envs y))) h end
            | Node ("code_var", _, [y]) => allInE (at_sets [y] closing_unknown) (find_env envs y)
            | Node ("code_const", _, _) => leaf (fn y =>
                let val w' = assume (set vw)
                in impE (at_sets [y, u] closing_constant) (allSetI w (E.given sets (#not_free (MKTDSSideConditions.prover (w' :: sets)) vw u))) end)
            | Node (s, [], us) =>
                (case (List.find (fn (r, _) => r = s) (!function_lemmas), us) of
                   (SOME (_, th), []) => leaf (fn y => at_sets [y] th)
                 | (SOME (_, th), us) =>
                     let val (y, h) = any_env envs val hs = List.map go us
                     in impEs (at_sets (us @ List.map value hs) (allInE (at_sets [y] th) h)) hs end
                 | (_, us) =>
                     let
                       (* one step of the definition, for u and for the result *)
                       fun step t = unfold (body_variables t) t
                       val def = step u
                       val inner = go (definiens def)
                       fun result u = if names_ u then u else value (go u)
                       val def' = step (Node (s, [], List.map result us))
                       val (_, s', _) = ends inner
                     in move (fn w => closes w u s') (sym def') (move (fn w => closes (value inner) w s') (sym def) inner) end)
            | _ => raise MKTDS "closing_of")
        (* [WHY] A name, such as the first argument of code_forall, is no code to close; names are variables or sets built by zero and the bits. *)
        and names_ u = List.exists (fn h => case concl h of Node (_, _, [_, Node ("environments", _, [y])]) => y = u | _ => false) envs
      in go u end
    fun add_function (s, n) =
      let
        val (xs, ys) = (List.take ([a, b, c, d], n), List.take (List.map V ["p", "q", "p'", "q'"], n))
        val (us, ts) = (List.map Var xs, List.map Var ys)
        val h = assume (mem vs (environments vy))
        val hs = List.map (fn (u, t) => assume (closes t u vs)) (ListPair.zip (us, ts))
        val th = closing_of [h] (assume (set vy) :: someone (us @ ts)) hs (sy s us)
      in function_lemmas := (s, allSetI y (allInI MKTDSProofCodes.s (environments vy) (allSetIs (xs @ ys) (impIs (List.map concl hs) th)))) :: !function_lemmas end
    val () = List.app add_function
      [("implication_sign", 0), ("universal_sign", 0), ("succ_sign", 0), ("plus_sign", 0), ("times_sign", 0), ("equality_sign", 0),
       ("code_bot", 0), ("pa_zero", 0), ("code_imp", 2), ("code_neg", 1), ("pa_succ", 1), ("pa_plus", 2), ("pa_times", 2), ("pa_eq", 2)]
  end
end;
