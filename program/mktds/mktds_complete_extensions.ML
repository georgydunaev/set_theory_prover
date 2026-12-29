(* program/mktds/mktds_complete_extensions.ML: what is in each complete extension of PA is a theorem of PA.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   A complete extension is a class of codes with the theorems of PA, closed under modus ponens, that has each code or its negation, not both,
   and that refutes for each refuted "for all y, d" an instance d(p), where p is a parameter. If PA does not prove a, the extension is made in
   stages: stage n + 1 is a code that decides the code with the number n (Lindenbaum, Henkin). *)
use "mktds/mktds_fresh_names.ML";
structure MKTDSCompleteExtensions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticSets
    structure S = MKTDSArithmeticSearch
    structure T = MKTDSTruthClasses
    structure U = MKTDSSubstitutionValues
    structure V' = MKTDSMetalemmaVerifier
    structure Fr = MKTDSFreshNames
    structure Model = MKTDSArithmeticModel
    val [e, g, h, k, m, n, p, q, t, w] = List.map V ["e", "g", "h", "k", "m", "n", "p", "q", "t", "w"]
    val [ve, vg, vh, vk, vm, vn, vp, vq, vt, vw] = List.map Var [e, g, h, k, m, n, p, q, t, w]
    val (names, codes, trees, numerals, has, element, shows, pa) = (A.names, V'.codes, M.trees, A.numerals, M.has, A.element, E.shows, A.pa)
    val (variable, sub_, forall) = (A.variable, A.substitution, A.forall)
    val parameters = Fr.parameters
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    val set_ = assume o set
    val set_of = A.member_set
    fun code_of h = element h
    fun both a b = oneg (oimp a (oneg b))
    fun result h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "result"
    fun two_cases p yes no = orE2 (by [] (disj p (neg p))) (yes (assume p)) (no (assume (neg p)))
  in
    (* ---- derivations in PA ---- *)
    (* from a and b: a and b, and back *)
    fun pair_of (a, b) (x, y) = let val h = oimp a (oneg b) in Lam (h, App (App (Hyp h, x), y)) end
    fun left_of (a, b) x = App (Classical a, Lam (oneg a, App (x, Lam (a, Lam (b, App (Hyp (oneg a), Hyp a))))))
    fun right_of (a, b) x = App (Classical b, Lam (oneg b, App (x, Lam (a, Hyp (oneg b)))))
    (* from |- PA proves a --> b, where y is not free in a: a --> for all y, b *)
    fun for_all sets hy no (a, b) th =
      let
        val y = element hy
        val vacuous = A.axiom_proved "vacuous_axioms" (oimp a (forall y a)) (set_of hy :: sets) [y, a] [hy, is_set sets a, no]
        val spread = A.distribution sets hy (a, b)
      in A.in_pa (set_of hy :: sets) (oimp a (forall y b))
           (Lam (a, App (App (Known spread, Known (A.generalised hy th)), App (Known vacuous, Hyp a)))) end

    (* ---- the definitions ---- *)
    val () = List.app define_form
      [("isPossible", ["g"], neg (shows (oneg vg))),
       ("hasCounterexample", ["g", "y", "d"], ex_in p parameters (ex e (conj (sub_ ve vd vy (variable vp)) (shows (oimp vg (oneg ve)))))),
       ("isDecidedBy", ["c", "g"], disj (shows (oimp vg vc)) (conj (shows (oimp vg (oneg vc)))
          (all_in y names (all_in d codes (imp (eq vc (forall vy vd)) (sy "hasCounterexample" [vg, vy, vd])))))),
       ("isNextStage", ["h", "n", "g"], conjs [mem vh codes, sy "isPossible" [vh], shows (oimp vh vg),
          all_in c codes (imp (has vc vn) (sy "isDecidedBy" [vc, vh]))])]
    fun possible g = sy "isPossible" [g]
    fun example g y d = sy "hasCounterexample" [g, y, d]
    fun decided c g = sy "isDecidedBy" [c, g]
    fun next_stage h n g = sy "isNextStage" [h, n, g]

    (* ---- a counterexample for "for all y, d" ---- *)
    val name_is_in_its_variable =                      (* all sets x. x is free in code_var(x) *)
      let val h = assume (not_free vx (variable vx)) in allSetI x (notI (concl h) (U.not_in_itself (bot ()) [set_ vx] h)) end
    val counterexample_is_possible = Fr.given_consistency
      let
        val (hg, hy, hd, h1, h2) = (assume (mem vg codes), assume (mem vy names), assume (mem vd codes), assume (possible vg), assume (shows (oimp vg (oneg (forall vy vd)))))
        val hy_code = S.code [hy] (variable vy)
      in allInI g codes (allInI y names (allInI d codes (impIs [concl h1, concl h2]
           (Fr.with_fresh [hg, hd, hy_code] (fn (hq, [w1, w2, w3]) =>
              let
                val q = element hq
                val q_name = allInE Fr.parameters_are_names hq
                val sq = set_of q_name
                fun absent h = allInE (at_with [sq] [q] Fr.unused_is_absent) h
                val apart =          (* not y = q *)
                  let val same = eq vy q in notI same (notE (at_with [sq] [q] name_is_in_its_variable) (move (fn w => not_free q (variable w)) (assume same) (absent w3))) end
              in obtain (allInE (allInE (at_with [set_of hy] [vy] Fr.unused_names_can_be_put) q_name) w2) (fn (ve', th) =>
                   let
                     val e = Var ve'
                     val (put_, back) = (andE1 th, andE2 th)
                     val he = impE (allE e (allInE (allInE (at_with [set_of hy] [vy] S.results_are_codes) (S.code [q_name] (variable q))) hd)) put_
                     val sets = [set_of hg, set_of hy, set_of hd, sq, set_of he]
                     val g' = both vg (oneg e)
                     val hg' = S.code [hg, he] g'
                     val refuted = assume (shows (oneg g'))
                     val g_e = A.in_pa sets (oimp vg e) (Lam (vg, App (Classical e, Lam (oneg e, App (Known refuted, pair_of (vg, oneg e) (Hyp vg, Hyp (oneg e)))))))
                     val all_e = for_all sets q_name (absent w1) (vg, e) g_e
                     val instance_ = A.proved (A.instantiation_member q_name (A.variable_term hy) back)
                     val y_no = E.given sets (#not_free (MKTDSSideConditions.prover (apart :: sets)) vy (variable q))
                     val y_absent = impEs (at_with (is_set sets (variable q) :: sets) [vy, variable q, e, vd] U.substituted_variable_is_absent) [y_no, put_]
                     val y_absent = #not_free (MKTDSSideConditions.prover (apart :: y_absent :: sets)) vy (A.raw_term (forall q e))
                     val y_absent = E.given sets (up_to A.language (not_free vy (forall q e)) y_absent)
                     val all_d = for_all sets hy y_absent (forall q e, vd) instance_
                     val no_g = A.in_pa sets (oneg vg) (Lam (vg, App (App (Known h2, Hyp vg), App (Known all_d, App (Known all_e, Hyp vg)))))
                     val possible' = close_def_with [] (possible g') (notI (concl refuted) (notE (open_def h1) no_g))
                     val more = A.in_pa sets (oimp g' vg) (Lam (g', left_of (vg, oneg e) (Hyp g')))
                     val shown = close_def_with [V "p'", V "e'"] (example g' vy vd) (exInI (V "p'") (ex (V "e'") (conj (sub_ (Var (V "e'")) vd vy (variable (Var (V "p'")))) (shows (oimp g' (oneg (Var (V "e'"))))))) hq
                       (exI (V "e'") (conj (sub_ (Var (V "e'")) vd vy (variable q)) (shows (oimp g' (oneg (Var (V "e'")))))) e
                         (andI2 put_ (A.in_pa sets (oimp g' (oneg e)) (Lam (g', right_of (vg, oneg e) (Hyp g')))))))
                   in exInI h (conjs [possible vh, shows (oimp vh vg), example vh vy vd]) hg' (andIs [possible', more, shown]) end) end
            | _ => raise MKTDS "counterexample_is_possible"))))) end

    (* ---- each stage has a next one ---- *)
    fun equal_foralls sets e =                 (* from |- forall y d = forall y' d': |- y = y', |- d = d' *)
      let
        fun raw u = case u of Node (_, _, [y, d]) => code_bind y (code_app (sy "universal_sign" []) d) | _ => raise MKTDS "equal_foralls"
        val e = case concl e of Node (_, _, [u, v]) => up_to ["code_forall"] (eq (raw u) (raw v)) e | _ => raise MKTDS "equal_foralls"
        fun split e = pair_parts sets (#2 (T.as_pairs sets e))
        val (e1, e2) = split e
      in (e1, #2 (split e2)) end
    fun same_trees sn (h1, t1) (h2, t2) =         (* two trees with one number are equal *)
      let val (s, n) = M.ends h1 val (t, _) = M.ends h2
          val sets = [set_of t1, set_of t2, sn]
          val one_ = impE (at_with sets [s, n] (impE M.number_is_unique N.hc)) h1
      in impE (iffE2 (impE (at_with sets [t, n] one_) h2)) (refl n) end
    fun itself sets a = A.in_pa sets (oimp a a) (Lam (a, Hyp a))
    val next_stage_exists = Fr.given_consistency
      let
        val (hg, hp, hn) = (assume (mem vg codes), assume (possible vg), assume (mem vn numerals))
        val goal = ex h (next_stage vh vn vg)
        fun stage h facts = exI (V "h") (next_stage vh vn vg) h (close_def_with [c] (next_stage h vn vg) (andIs facts))
        fun tree h = allInE M.codes_are_trees h
        val some = ex_in c codes (has vc vn)
        val hc = assume (mem vc codes)
        val no_code = two_cases some
          (fn th => members (th, fn (hc, k) =>
            let
              val c' = element hc
              val sets = [set_of hg, set_of hc]
              (* the next stage h, from |- h in codes, isPossible(h), h --> g and isDecidedBy(c', h) *)
              fun make hh (h1, h2, h3) = stage (element hh) [hh, h1, h2,
                let val hc2 = assume (mem vc codes) val k2 = assume (has vc vn)
                in allInI c codes (impI (concl k2) (move (fn w => decided w (element hh)) (sym (same_trees (set_of hn) (k2, tree hc2) (k, tree hc))) h3)) end]
              fun decides h p = close_def_with [y, d] (decided c' h) p
              val g_c = both vg c'
            in two_cases (shows (oneg g_c))
                 (fn refuted =>
                   let
                     val no_c = A.in_pa sets (oimp vg (oneg c')) (Lam (vg, Lam (c', App (Known refuted, pair_of (vg, c') (Hyp vg, Hyp c')))))
                     fun denied h th ex_ = decides h (orI2 (shows (oimp h c')) (andI2 th ex_))
                     val shape = ex_in y names (ex_in d codes (eq c' (forall vy vd)))
                   in two_cases shape
                        (fn th => members (th, fn (hy, th) => members (th, fn (hd, e) =>
                          let val (y0, d0) = (element hy, element hd)
                              val no_c' = move (fn w => shows (oimp vg (oneg w))) e no_c
                          in members (impEs (allInE (allInE (allInE counterexample_is_possible hg) hy) hd) [hp, no_c'], fn (hh, th) =>
                               let
                                 val [h1, h2, h3] = parts 3 th
                                 val h = element hh
                                 val sets = set_of hh :: sets
                                 val (hy', hd') = (assume (mem vy names), assume (mem vd codes))
                                 val e' = assume (eq c' (forall vy vd))
                                 val (e1, e2) = equal_foralls (List.map set_of [hy, hd, hy', hd']) (trans (sym e) e')
                                 val each = allInI y names (allInI d codes (impI (concl e') (move (fn w => example h vy w) e2 (move (fn w => example h w d0) e1 h3))))
                                 val th = A.in_pa sets (oimp h (oneg c')) (Lam (h, App (Known no_c, App (Known h2, Hyp h))))
                               in make hh (h1, h2, denied h th each) end) end)))
                        (fn no =>
                          let val (hy', hd') = (assume (mem vy names), assume (mem vd codes))
                              val e' = assume (eq c' (forall vy vd))
                              val absurd = raa (example vg vy vd) (notE no (exInI y (ex_in d codes (eq c' (forall vy vd))) hy' (exInI d (eq c' (forall vy vd)) hd' e')))
                          in make hg (hp, itself sets vg, denied vg no_c (allInI y names (allInI d codes (impI (concl e') absurd)))) end) end)
                 (fn not_refuted =>
                   make (S.code [hg, hc] g_c)
                     (close_def_with [] (possible g_c) not_refuted, A.in_pa sets (oimp g_c vg) (Lam (g_c, left_of (vg, c') (Hyp g_c))),
                      decides g_c (orI1 (conj (shows (oimp g_c (oneg c'))) (all_in y names (all_in d codes (imp (eq c' (forall vy vd)) (example g_c vy vd)))))
                        (A.in_pa sets (oimp g_c c') (Lam (g_c, right_of (vg, c') (Hyp g_c))))))) end))
          (fn none => stage vg [hg, hp, itself [set_of hg] vg, allInI c codes (let val k = assume (has vc vn)
             in impI (concl k) (raa (decided vc vg) (notE none (exInI c (has vc vn) hc k))) end)])
      in allInI n numerals (allInI g codes (impI (concl hp) no_code)) end

    (* ---- the codes are a set, so that global choice picks a next stage ---- *)
    val codes_are_a_set = Model.with_universe (is_set [] (one zero)) (fn (su, ha, us) =>
      let
        val universe = case concl su of Node (_, _, [u]) => u | _ => raise MKTDS "codes_are_a_set"
        val zero_in = up_to ["singleton"] (mem zero (one zero)) (A.into_class (zero, sy "upair" [zero, zero]) (is_set [] zero) (fn goal => by [refl zero] goal))
        val h0 = allInE (open_def (allInE (open_def (List.nth (us, 1))) ha)) zero_in
        val inside = K.least_induction ("isTreeClosed", trees) (fn u => mem u universe)
          [fn _ => h0, fn _ => ha, K.binary (fn (_, h1) => fn (_, h2) => Model.pair_in_universe us h1 h2)]
        val below = close_def_with [x] (sub codes universe) (allInI x codes (allInE inside (allInE M.codes_are_trees (assume (mem vx codes)))))
      in Model.included_in su below end)
    fun choices n g = class x (conj (mem vx codes) (next_stage vx n g))
    val () = define_term ("next_code", ["n", "g"], choice (choices vn vg))
    fun next_code n g = sy "next_code" [n, g]
    val next_code_is_next =                    (* n in numerals, g in codes and possible: next_code(n, g) is a next stage *)
      let
        val (hg, hp, hn) = (assume (mem vg codes), assume (possible vg), assume (mem vn numerals))
        val cs = choices vn vg
        val set_cs = Model.included_in codes_are_a_set (close_def_with [y] (sub cs codes) (allInI y cs (andE1 (impE (class_elim x (conj (mem vx codes) (next_stage vx vn vg)) vy) (assume (mem vy cs))))))
        val chosen = allSetE (axiom "global_choice" none) set_cs
        val y' = case concl chosen of Node (_, _, [Node (_, [y'], _), _]) => y' | _ => raise MKTDS "next_code"
        val some = obtain (impE (allInE (allInE next_stage_exists hn) hg) hp) (fn (h, th) =>
          exI y' (mem (Var y') cs) (Var h)
            (let val hh = hd (parts 4 (open_def th)) in impEs (class_intro x (conj (mem vx codes) (next_stage vx vn vg)) (Var h)) [set_of hh, andI2 hh th] end))
        val inside = impE chosen some
        val th = andE2 (impE (class_elim x (conj (mem vx codes) (next_stage vx vn vg)) (choice cs)) inside)
      in allInI n numerals (allInI g codes (impI (concl hp) (move (fn w => next_stage w vn vg) (sym (unfold [x] (next_code vn vg))) th))) end

    (* ---- the stages ---- *)
    val () = define_term ("stage_step", ["t", "c", "s"], class z (disj (conj (eq vc A.pa_zero) (mem vz vs))
      (ex n (conjs [set vn, eq vc (A.succ vn), mem vz (next_code vn (Model.row2 vt vn vs))]))))
    fun stage_step (t, c, s) = sy "stage_step" [t, c, s]
    fun by_step goal th on_zero on_next = case concl th of
        Node (_, _, [p, q]) => orE2 th (on_zero (assume p)) (obtain (assume q) (fn (_, h) => on_next (parts 3 h))) | _ => raise MKTDS "by_step"
    fun next_part goal n facts = case goal of
        Node (_, _, [p, q as Node (_, [n'], [r])]) => orI2 p (exI n' r n (andIs facts)) | _ => raise MKTDS "next_part"
    val (stage_row, stage_equation) = Model.recursion {rows = "stage_rows", value = "stage_value", attempt = "isStageAttempt"} stage_step
      (Model.both_ways stage_step (fn ({trans = hk, sub, agree, sets} : Model.use) => fn (t', c, s) => fn hz =>
        A.into_class (element hz, stage_step (t', c, s)) (set_of hz) (fn goal => by_step goal (A.out_of hz)
          (fn h => orI1 (case goal of Node (_, _, [_, q]) => q | _ => goal) h)
          (fn [sn, e, m] =>
            let
              val n = case concl sn of Node (_, _, [n]) => n | _ => raise MKTDS "stage_step"
              val e' = impE (#2 (opened ["pa_succ", "code_app"] (concl e))) e
              fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "stage_step"
              val whole = split (definiens e')
              fun by_sub h = allInE (open_def sub) h
              val (_, h) = T.components hk (sn :: sets) whole (fn w => fn h => by_sub (move (mem w) (sym e') h))
              val (_, hn) = T.components hk (sn :: sets) (split (#2 whole)) (fn _ => fn h' => allInE (open_def (allInE (open_def hk) h)) h')
            in next_part goal n [sn, e, move (fn w => mem (element hz) (next_code n w)) (agree hn (List.last sets)) m] end
            | _ => raise MKTDS "stage_step"))))
    fun stage n g = sy "stage_value" [n, g]
    val rows = sy "stage_rows" []
    fun same_class t u f g =
      let
        val b = V "@e"
        fun way (t, u, f) = let val z = fresh () val h = mem (Var z) t in allI b (allE (Var b) (allI z (impI h (f (assume h))))) end
      in impEs (at [t, u] extensional) [way (t, u, f), way (u, t, g)] end
    val numeral_symbols = ["pa_zero", "pa_succ"]
    fun plain_numerals e = impE (#2 (opened numeral_symbols (concl e))) e
    fun numerals_differ sets goal e = raa goal (T.codes_differ sets (plain_numerals e))                (* 0 = S(n), S(n) = 0 *)
    fun same_successors sets e = #2 (pair_parts sets (#2 (T.as_pairs sets (plain_numerals e))))         (* S(m) = S(n): m = n *)
    val [sg, sn] = [set_ vg, set_ vn]
    fun step_is n = at_with [is_set [sn] n, sg] [n, vg] stage_equation
    val first_stage =                                                     (* stage(0, g) = g *)
      let val step = stage_step (rows, A.pa_zero, vg)
      in allSetI g (trans (step_is A.pa_zero) (same_class step vg
           (fn hz => by_step (mem (element hz) vg) (A.out_of hz) andE2 (fn sn :: e :: _ => numerals_differ [sn] (mem (element hz) vg) e | _ => raise MKTDS "first_stage"))
           (fn hz => A.into_class (element hz, step) (set_of hz) (fn goal => case goal of
              Node (_, _, [_, q]) => orI1 q (andI2 (refl A.pa_zero) hz) | _ => raise MKTDS "first_stage")))) end
    val later_stage =                                                  (* stage(S(n), g) = next_code(n, stage(n, g)) *)
      let
        val n' = A.succ vn
        val (step, value) = (stage_step (rows, n', vg), next_code vn (stage vn vg))
        val row = stage_row [sn, sg] (vn, vg)
      in allSetIs [n, g] (trans (step_is n') (same_class step value
           (fn hz => let val goal = mem (element hz) value in by_step goal (A.out_of hz)
              (fn h => numerals_differ [sn] goal (andE1 h))
              (fn [sm, e, m] => move (fn w => mem (element hz) (next_code vn w)) row
                 (move (fn w => mem (element hz) (next_code w (Model.row2 rows w vg))) (sym (same_successors [sn, sm] e)) m)
                | _ => raise MKTDS "later_stage") end)
           (fn hz => A.into_class (element hz, step) (set_of hz) (fn goal =>
              next_part goal vn [sn, refl n', move (fn w => mem (element hz) (next_code vn w)) (sym row) hz])))) end
    val start = [mem vg codes, possible vg]
    val [hg, hp] = List.map assume start
    fun is_start th = allI g (impIs start th)
    fun stage_facts n = conj (mem (stage n vg) codes) (possible (stage n vg))
    val stages_are_possible = is_start (E.numeral_induction (n, stage_facts)
      (move (fn w => conj (mem w codes) (possible w)) (sym (allSetE first_stage (set_of hg))) (andI2 hg hp))
      (fn (hn, ih) =>
         let val th = open_def (impE (allInE (allInE next_code_is_next hn) (andE1 ih)) (andE2 ih))
             val [h1, h2, _, _] = parts 4 th
         in move (fn w => conj (mem w codes) (possible w)) (sym (at_with [set_of hn, set_of hg] [element hn, vg] later_stage)) (andI2 h1 h2) end))
    fun facts_at hn = let val th = allInE (impEs (allE vg stages_are_possible) [hg, hp]) hn in (andE1 th, andE2 th) end
    val stage_is_next =                         (* all n in numerals. isNextStage(stage(S(n), g), n, stage(n, g)) *)
      let val hn = assume (mem vn numerals)
          val (h1, h2) = facts_at hn
      in is_start (allInI n numerals (move (fn w => next_stage w vn (stage vn vg)) (sym (at_with [set_of hn, set_of hg] [vn, vg] later_stage))
           (impE (allInE (allInE next_code_is_next hn) h1) h2))) end
    fun next_at hn = allInE (impEs (allE vg stage_is_next) [hg, hp]) hn

    (* ---- of two stages one follows from the other ---- *)
    val () = List.app define_form [("isClosedFrom", ["r", "n"], conj (mem vn vr) (all_in a vr (mem (A.succ va) vr)))]
    val () = define_term ("numerals_from", ["n"], class x (all r (imp (sy "isClosedFrom" [vr, vn]) (mem vx vr))))
    fun from n = sy "numerals_from" [n]
    fun first_from sn n = A.in_least (n, from n) sn (fn (cs, _) => hd cs)
    fun next_from h = case concl h of
        Node (_, _, [m, t]) => A.in_least (A.succ m, t) (is_set [set_of h] (A.succ m)) (fn (cs, lift) => allInE (List.last cs) (lift h)) | _ => raise MKTDS "next_from"
    (* |- all m in numerals_from(n). p(m), from p(n) and the step *)
    fun from_induction (sn, n) p at_n step =
      let
        val m = fresh ()
        val body = p (Var m)
        val whole = class m body
        fun enter u su th = impEs (class_intro m body u) [su, th]
        fun out h = impE (class_elim m body (element h)) h
        val ha = let val a' = fresh () in assume (mem (Var a') whole) end
        val a' = case element ha of Var a' => a' | _ => raise MKTDS "from_induction"
        val closed_ = close_def_with [a'] (sy "isClosedFrom" [whole, n]) (andI2 (enter n sn at_n)
          (allInI a' whole (enter (A.succ (Var a')) (is_set [set_of ha] (A.succ (Var a'))) (step (set_of ha, Var a') (out ha)))))
        val k' = fresh ()
      in allInI k' (from n) (out (A.least_in (assume (mem (Var k') (from n))) closed_)) end
    val (hm, hn) = (assume (mem vm numerals), assume (mem vn numerals))
    fun from_zero () = E.numeral_induction (k, fn u => mem u (from A.pa_zero)) (first_from (is_set [] A.pa_zero) A.pa_zero) (next_from o #2)
    val numerals_are_linear =                         (* m, n in numerals: n in numerals_from(m) or m in numerals_from(n) *)
      let
        val sm = set_of hm
        (* from n on: n itself, or from S(n) on *)
        val split = from_induction (set_of hn, vn) (fn u => disj (eq u vn) (mem u (from (A.succ vn)))) (orI1 (mem vn (from (A.succ vn))) (refl vn))
          (fn (su, u) => fn h => orI2 (eq (A.succ u) vn) (orE2 h
             (move (fn w => mem (A.succ w) (from (A.succ vn))) (sym (assume (eq u vn))) (first_from (is_set [set_of hn] (A.succ vn)) (A.succ vn)))
             (next_from (assume (mem u (from (A.succ vn)))))))
        fun p u = disj (mem u (from vm)) (mem vm (from u))
        val base = from_zero ()
        val th = E.numeral_induction (n, p) (orI2 (mem A.pa_zero (from vm)) (allInE base hm)) (fn (hn', ih) =>
          let
            val u = element hn'
            val split = allInE (impE (allE u (allI n (impI (concl hn) split))) hn')
            fun left h = orI1 (mem vm (from (A.succ u))) (next_from h)
          in orE2 ih (left (assume (mem u (from vm))))
               (orE2 (split (assume (mem vm (from u))))
                  (left (move (fn w => mem w (from vm)) (assume (eq vm u)) (first_from sm vm)))
                  (orI2 (mem (A.succ u) (from vm)) (assume (mem vm (from (A.succ u)))))) end)
      in allInI m numerals th end
    val later_stages_imply =                         (* n in numerals, m in numerals_from(n): PA proves stage(m) --> stage(n) *)
      let
        val (g_n, _) = facts_at hn
        fun claim u = conj (mem u numerals) (shows (oimp (stage u vg) (stage vn vg)))
        val th = from_induction (set_of hn, vn) claim (andI2 hn (itself [set_of g_n] (stage vn vg)))
          (fn (_, u) => fn ih =>
             let val (hu, i) = (andE1 ih, andE2 ih)
                 val hu' = E.succ_numeral hu
                 val (gu, gu') = (#1 (facts_at hu), #1 (facts_at hu'))
                 val e = List.nth (parts 4 (open_def (next_at hu)), 2)
                 val s = stage (A.succ u) vg
             in andI2 hu' (A.in_pa [set_of gu, set_of gu', set_of g_n] (oimp s (stage vn vg)) (Lam (s, App (Known i, App (Known e, Hyp s))))) end)
      in is_start (allInI n numerals th) end

    (* ---- complete extensions ---- *)
    val () = List.app define_form
      [("refutesAnInstance", ["h", "y", "d"], ex_in p parameters (ex e (conj (sub_ ve vd vy (variable vp)) (mem (oneg ve) vh)))),
       ("isCompleteExtension", ["h"], conjs
          [sub vh codes, all_in c codes (imp (shows vc) (mem vc vh)),
           all_in a codes (all_in b codes (imps [mem (oimp va vb) vh, mem va vh] (mem vb vh))), neg (mem code_bot vh),
           all_in c codes (disj (mem vc vh) (mem (oneg vc) vh)),
           all_in y names (all_in d codes (disj (mem (forall vy vd) vh) (sy "refutesAnInstance" [vh, vy, vd])))])]
    fun complete h = sy "isCompleteExtension" [h]
    fun implied g c = ex_in n numerals (shows (oimp (stage vn g) c))
    val () = define_term ("limit_of_stages", ["g"], class c (conj (mem vc codes) (implied vg vc)))
    fun limit g = sy "limit_of_stages" [g]
    val limit_is_complete =                    (* g a code and possible: limit_of_stages(g) is a complete extension with the member g *)
      let
        val h = limit vg
        fun enter hc (hn, th) = A.into_class (element hc, h) (set_of hc) (fn goal => case goal of
            Node (_, _, [_, Node (_, [n'], [_, p])]) => andI2 hc (exInI n' p hn th) | _ => raise MKTDS "limit_is_complete")
        fun use hc' k = members (andE2 (A.out_of hc'), fn (hn, th) => k (andE1 (A.out_of hc'), hn, th))
        fun later (_, hn) h' = andE2 (allInE (allInE (impEs (allE vg later_stages_imply) [hg, hp]) hn) h')
        (* two members follow from one stage *)
        fun together goal (a, hm, th1) (b, hn, th2) k =
          let
            val (m, n) = (element hm, element hn)
            val sets = List.map set_of [a, b, #1 (facts_at hm), #1 (facts_at hn)]
            fun up (hn, hm) later_ (c, th) = let val (s, t) = (stage (element hm) vg, stage (element hn) vg)
                                             in A.in_pa sets (oimp s c) (Lam (s, App (Known th, App (Known later_, Hyp s)))) end
            val cases = allInE (allInE numerals_are_linear hm) hn
            val first = let val h' = assume (mem n (from m)) in k (hn, up (hm, hn) (later (hn, hm) h') (element a, th1), th2) end
            val second = let val h' = assume (mem m (from n)) in k (hm, th1, up (hn, hm) (later (hm, hn) h') (element b, th2)) end
          in orE goal cases [first, second] end
        val [ha, hb, hc] = List.map (fn v => assume (mem v codes)) [va, vb, vc]
        val inside = close_def_with [x] (sub h codes) (allInI x h (andE1 (A.out_of (assume (mem vx h)))))
        val s0 = stage A.pa_zero vg
        val theorems = allInI c codes (impI (shows vc) (enter hc (E.zero_numeral,
          A.in_pa [set_of hc, set_of (#1 (facts_at E.zero_numeral))] (oimp s0 vc) (Lam (s0, Known (assume (shows vc)))))))
        val detached =
          let val (h1, h2) = (assume (mem (oimp va vb) h), assume (mem va h))
          in allInI a codes (allInI b codes (impIs (List.map concl [h1, h2])
               (use h1 (fn p1 => use h2 (fn p2 => together (mem vb h) p1 p2 (fn (hk, t1, t2) =>
                  let val s = stage (element hk) vg
                  in enter hb (hk, A.in_pa [set_of ha, set_of hb, set_of (#1 (facts_at hk))] (oimp s vb) (Lam (s, App (App (Known t1, Hyp s), App (Known t2, Hyp s))))) end)))))) end
        val no_bot = notI (mem code_bot h) (use (assume (mem code_bot h)) (fn (_, hn, th) =>
          let val (gn, pn) = facts_at hn val s = stage (element hn) vg
          in notE (open_def pn) (A.in_pa [set_of gn] (oneg s) (Lam (s, App (Known th, Hyp s)))) end))
        (* the stage that decides the code c *)
        fun deciding hc k = members (allInE M.trees_have_numbers (allInE M.codes_are_trees hc), fn (hn, number) =>
          let val cs = List.nth (parts 4 (open_def (next_at hn)), 3)
          in k (E.succ_numeral hn, open_def (impE (allInE cs hc) number)) end)
        val decided_ = allInI c codes (deciding hc (fn (hm, th) =>
          let val s = stage (element hm) vg
              val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "limit_is_complete"
          in orE2 th (orI1 (mem (oneg vc) h) (enter hc (hm, assume p))) (orI2 (mem vc h) (enter (S.code [hc] (oneg vc)) (hm, andE1 (assume q)))) end))
        val instances =
          let
            val (hy, hd) = (assume (mem vy names), assume (mem vd codes))
            val hq = S.code [hy, hd] (forall vy vd)
            val example_ = sy "refutesAnInstance" [h, vy, vd]
          in allInI y names (allInI d codes (deciding hq (fn (hm, th) =>
               let val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "limit_is_complete"
               in orE2 th (orI1 example_ (enter hq (hm, assume p)))
                    (orI2 (mem (forall vy vd) h) (members (open_def (impE (allInE (allInE (andE2 (assume q)) hy) hd) (refl (forall vy vd))), fn (hp', th) => obtain th (fn (e', th) =>
                       let
                         val he = impE (allE (Var e') (allInE (allInE (at_with [set_of hy] [vy] S.results_are_codes) (S.code [allInE Fr.parameters_are_names hp'] (variable (element hp')))) hd)) (andE1 th)
                         val m = enter (S.code [he] (oneg (Var e'))) (hm, andE2 th)
                         fun body p e = conj (sub_ e vd vy (variable p)) (mem (oneg e) h)
                       in close_def_with [V "p'", V "e'"] example_ (exInI (V "p'") (ex (V "e'") (body (Var (V "p'")) (Var (V "e'")))) hp'
                            (exI (V "e'") (body (element hp') (Var (V "e'"))) (Var e') (andI2 (andE1 th) m))) end)))) end))) end
      in is_start (andI2 (close_def_with [c, a, b, y, d] (complete h) (andIs [inside, theorems, detached, no_bot, decided_, instances]))
           (enter hg (E.zero_numeral, move (fn w => shows (oimp s0 w)) (allSetE first_stage (set_of hg)) (itself [set_of (#1 (facts_at E.zero_numeral))] s0)))) end

    (* ---- the completeness theorem ---- *)
    val in_complete_extensions_is_provable =
      let
        val ha = assume (mem va codes)
        val every = assume (all h (imp (complete vh) (mem va vh)))
        val no = assume (neg (shows va))
        val sa = set_of ha
        val g0 = oneg va
        val hg0 = S.code [ha] g0
        val possible0 = close_def_with [] (possible g0) (notI (shows (oneg g0)) (notE no (A.in_pa [sa] va (App (Classical va, Known (assume (shows (oneg g0))))))))
        val both_ = impEs (allE g0 limit_is_complete) [hg0, possible0]
        val [_, _, detach, no_bot, _, _] = parts 6 (open_def (andE1 both_))
        val refuted = up_to ["code_neg"] (mem (oimp va code_bot) (limit g0)) (andE2 both_)
        val absurd = notE no_bot (impEs (allInE (allInE detach ha) (S.code [] code_bot)) [refuted, impE (allE (limit g0) every) (andE1 both_)])
      in allInI a codes (impI (concl every) (raa_not (shows va) absurd)) end
  end
end;
