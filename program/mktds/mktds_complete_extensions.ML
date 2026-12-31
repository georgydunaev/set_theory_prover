(* program/mktds/mktds_complete_extensions.ML: what is in each complete extension of PA is a theorem of PA.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   A complete extension is a class of codes with the theorems of PA, closed under modus ponens, that has each code or its negation, not both,
   and that refutes for each refuted "for all y, d" an instance d(p), where p is a parameter. If PA does not prove a, the extension is made in
   stages: stage n + 1 is a code that decides the code with the number n (Lindenbaum, Henkin). *)
use "mktds/mktds_fresh_names.ML";
structure MKTDSCompleteExtensions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSArithmeticLaws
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
    val set_of = A.member_set
    fun code_of h = element h
    fun both a b = oneg (oimp a (oneg b))
    fun result h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "result"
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
    val counterexample_is_possible =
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
          val one_ = impE (at_with sets [s, n] M.number_is_unique) h1
      in impE (iffE2 (impE (at_with sets [t, n] one_) h2)) (refl n) end
    fun itself sets a = A.in_pa sets (oimp a a) (Lam (a, Hyp a))
    (* a code c is decided by some possible h that implies g: by "g and c" if that is possible. Else g refutes c, and h is g; but if c is
       "for all y, d", h is the code with a counterexample. *)
    val codes_can_be_decided =
      let
        val (hc, hg, hp) = (assume (mem vc codes), assume (mem vg codes), assume (possible vg))
        val sets = [set_of hg, set_of hc]
        fun result hh facts = exInI h (conjs [possible vh, shows (oimp vh vg), decided vc vh]) hh (andIs facts)
        fun by_forall h = all_in y names (all_in d codes (imp (eq vc (forall vy vd)) (example h vy vd)))
        fun denied h no_c examples = close_def_with [y, d] (decided vc h) (orI2 (shows (oimp h vc)) (andI2 no_c examples))
        val g_c = both vg vc
        fun when_possible h = result (S.code [hg, hc] g_c) [close_def_with [] (possible g_c) h,
              A.in_pa sets (oimp g_c vg) (Lam (g_c, left_of (vg, vc) (Hyp g_c))),
              close_def_with [y, d] (decided vc g_c) (orI1 (conj (shows (oimp g_c (oneg vc))) (by_forall g_c)) (A.in_pa sets (oimp g_c vc) (Lam (g_c, right_of (vg, vc) (Hyp g_c)))))]
        fun with_forall no_c (hy, hd, e) =
          let val (y0, d0) = (element hy, element hd)
          in members (impEs (allInE (allInE (allInE counterexample_is_possible hg) hy) hd) [hp, move (fn w => shows (oimp vg (oneg w))) e no_c], fn (hh, th) =>
               let
                 val [h1, h2, h3] = parts 3 th
                 val h = element hh
                 val (hy', hd') = (assume (mem vy names), assume (mem vd codes))
                 val e' = assume (eq vc (forall vy vd))
                 val (e1, e2) = equal_foralls (List.map set_of [hy, hd, hy', hd']) (trans (sym e) e')
                 val examples = allInI y names (allInI d codes (impI (concl e') (move (fn w => example h vy w) e2 (move (fn w => example h w d0) e1 h3))))
                 val no_c' = A.in_pa (set_of hh :: sets) (oimp h (oneg vc)) (Lam (h, App (Known no_c, App (Known h2, Hyp h))))
               in result hh [h1, h2, denied h no_c' examples] end) end
        fun when_refuted refuted =
          let
            val no_c = A.in_pa sets (oimp vg (oneg vc)) (Lam (vg, Lam (vc, App (Known refuted, pair_of (vg, vc) (Hyp vg, Hyp vc)))))
            fun shape y = ex_in d codes (eq vc (forall y vd))
          in two_cases (ex_in y names (shape vy))
               (fn th => members (th, fn (hy, th) => members (th, fn (hd, e) => with_forall no_c (hy, hd, e))))
               (fn no =>
                 let val e = assume (eq vc (forall vy vd))
                     val absurd = notE no (exInI y (shape vy) (assume (mem vy names)) (exInI d (concl e) (assume (mem vd codes)) e))
                 in result hg [hp, itself sets vg, denied vg no_c (allInI y names (allInI d codes (impI (concl e) (raa (example vg vy vd) absurd))))] end) end
      in allInI c codes (allInI g codes (impI (concl hp) (two_cases (shows (oneg g_c)) when_refuted when_possible))) end
    val next_stage_exists =                             (* the stage after g decides the code with the number n, if there is one *)
      let
        val (hg, hp, hn) = (assume (mem vg codes), assume (possible vg), assume (mem vn numerals))
        fun stage hh facts = exI (V "h") (next_stage vh vn vg) (element hh) (close_def_with [c] (next_stage (element hh) vn vg) (andIs (hh :: facts)))
        val (hc, k) = (assume (mem vc codes), assume (has vc vn))
        fun with_code (hc', k') = members (impE (allInE (allInE codes_can_be_decided hc') hg) hp, fn (hh, th) =>
          let val [h1, h2, h3] = parts 3 th
              val same = same_trees (set_of hn) (k, M.code_tree hc) (k', M.code_tree hc')
          in stage hh [h1, h2, allInI c codes (impI (concl k) (move (fn w => decided w (element hh)) (sym same) h3))] end)
        val th = two_cases (ex_in c codes (has vc vn)) (fn th => members (th, with_code))
          (fn none => stage hg [hp, itself [set_of hg] vg, allInI c codes (impI (concl k) (raa (decided vc vg) (notE none (exInI c (has vc vn) hc k))))])
      in allInI n numerals (allInI g codes (impI (concl hp) th)) end

    (* ---- the codes are a set, so that global choice picks a next stage ---- *)
    val codes_are_a_set = Model.with_universe (is_set [] (one zero)) (fn (su, ha, us) =>
      let
        val universe = case concl su of Node (_, _, [u]) => u | _ => raise MKTDS "codes_are_a_set"
        val zero_in = up_to ["singleton"] (mem zero (one zero)) (A.into_class (zero, sy "upair" [zero, zero]) (is_set [] zero) (fn goal => by [refl zero] goal))
        val h0 = allInE (open_def (allInE (open_def (List.nth (us, 1))) ha)) zero_in
        val inside = K.least_induction ("isTreeClosed", trees) (fn u => mem u universe)
          [fn _ => h0, fn _ => ha, K.binary (fn (_, h1) => fn (_, h2) => Model.pair_in_universe us h1 h2)]
        val below = close_def_with [x] (sub codes universe) (allInI x codes (allInE inside (M.code_tree (assume (mem vx codes)))))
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
    val later_stages_imply =                         (* k, m, n in numerals: if PA proves n + k = m, it proves stage(m) --> stage(n). By induction on k *)
      let
        val (hk, hm, hn) = (assume (mem vk numerals), assume (mem vm numerals), assume (mem vn numerals))
        fun code_at hn = #1 (facts_at hn)
        fun follows m = oimp (stage m vg) (stage vn vg)
        fun claim k = all_in m numerals (all_in n numerals (imp (E.shows (A.equal (A.plus vn k) vm)) (shows (follows vm))))
        val closed_ = List.map E.closed_numeral
        fun by_sum k prove = allInI m numerals (allInI n numerals (let val e = assume (E.shows (A.equal (A.plus vn k) vm)) in impI (concl e) (prove e) end))
        val same = by_sum A.pa_zero (fn e =>
          let val hs = closed_ [hn, hm]
          in move (fn w => shows (follows w)) (M.same_numeral (hn, hm) (L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vn] []), e]))
               (itself [set_of (code_at hn)] (stage vn vg)) end)
        fun next (hk, ih) = by_sum (A.succ (element hk)) (fn e => obtain (E.sum_value hn hk) (fn (_, th) =>              (* n + k = j and m = S(j) *)
          let
            val (hj, e_j) = (andE1 th, andE2 th)
            val (k, j) = (element hk, element hj)
            val hj' = E.succ_numeral hj
            val hs = closed_ [hn, hk, hj, hm]
            val e' = L.chain hs [L.symmetric hs (L.rewritten hs [e_j] (A.succ (A.plus vn k))), L.symmetric hs (L.law_at L.plus_succ hs [vn, k] []), e]
            val i = impE (allInE (allInE ih hj) hn) e_j
            val one_step = List.nth (parts 4 (open_def (next_at hj)), 2)
            val s = stage (A.succ j) vg
            val sets = List.map (set_of o code_at) [hj, hj', hn]
          in move (fn w => shows (follows w)) (M.same_numeral (hj', hm) e') (A.in_pa sets (follows (A.succ j)) (Lam (s, App (Known i, App (Known one_step, Hyp s))))) end))
      in is_start (E.numeral_induction (k, claim) same next) end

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
    val limit_ = limit vg
    fun enter hc (hn, th) = A.into_class (element hc, limit_) (set_of hc) (fn goal => case goal of
        Node (_, _, [_, Node (_, [n'], [_, p])]) => andI2 hc (exInI n' p hn th) | _ => raise MKTDS "limit_of_stages")
    fun use_member h k = members (andE2 (A.out_of h), fn (hn, th) => k (hn, th))          (* k gets |- n in numerals and |- PA proves stage(n) --> c *)
    fun stage_set hn = set_of (#1 (facts_at hn))
    (* PA proves c from the stage n, by the derivation that prove makes from the hypothesis stage(n); sets: for the variables in c *)
    fun from_stage sets hn c prove = let val s = stage (element hn) vg in A.in_pa (stage_set hn :: sets) (oimp s c) (Lam (s, prove (Hyp s))) end
    (* two members follow from one stage, the later one *)
    fun together (a, hm, th1) (b, hn, th2) k =
      let
        fun up (hn, hm) e (c, th) =                 (* n + k = m: what follows from stage(n) follows from stage(m) *)
          let val later_ = impE (allInE (allInE (allInE (impEs (allE vg later_stages_imply) [hg, hp]) (#1 e)) hm) hn) (#2 e)
          in from_stage [stage_set hn, set_of a, set_of b] hm (element c) (fn s => App (Known th, App (Known later_, s))) end
        val cases = allInE (allInE MKTDSArithmeticDivisibility.numerals_compare hn) hm
        val (p, q) = case concl cases of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "together"
      in orE2 cases (members (open_def (assume p), fn (hk, e) => k (hn, up (hm, hn) (hk, e) (a, th1), th2)))
           (members (assume q, fn (hk, e) => k (hm, th1, up (hn, hm) (E.succ_numeral hk, e) (b, th2)))) end
    val [ha, hb, hc] = List.map (fn v => assume (mem v codes)) [va, vb, vc]
    val limit_has_codes = close_def_with [x] (sub limit_ codes) (allInI x limit_ (andE1 (A.out_of (assume (mem vx limit_)))))
    val limit_has_theorems =
      let val h = assume (shows vc) in allInI c codes (impI (concl h) (enter hc (E.zero_numeral, from_stage [set_of hc] E.zero_numeral vc (fn _ => Known h)))) end
    val limit_has_conclusions =
      let val (h1, h2) = (assume (mem (oimp va vb) limit_), assume (mem va limit_))
      in allInI a codes (allInI b codes (impIs (List.map concl [h1, h2]) (use_member h1 (fn (hm, th1) => use_member h2 (fn (hn, th2) =>
           together (S.code [ha, hb] (oimp va vb), hm, th1) (ha, hn, th2) (fn (hk, t1, t2) =>
             enter hb (hk, from_stage (List.map set_of [ha, hb]) hk vb (fn s => App (App (Known t1, s), App (Known t2, s)))))))))) end
    val limit_has_no_falsity = notI (mem code_bot limit_) (use_member (assume (mem code_bot limit_)) (fn (hn, th) =>
          let val s = stage (element hn) vg in notE (open_def (#2 (facts_at hn))) (A.in_pa [stage_set hn] (oneg s) (Lam (s, App (Known th, Hyp s)))) end))
    (* the stage after the number of c decides c: it has the member c, or proves not c and has the counterexamples for c *)
    fun by_decision hc yes no = members (allInE M.trees_have_numbers (M.code_tree hc), fn (hn, number) =>
      let val th = open_def (impE (allInE (List.nth (parts 4 (open_def (next_at hn)), 3)) hc) number)
          val hm = E.succ_numeral hn
          val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "by_decision"
      in orE2 th (yes (enter hc (hm, assume p))) (no (hm, andE1 (assume q), andE2 (assume q))) end)
    val limit_decides = allInI c codes (by_decision hc (orI1 (mem (oneg vc) limit_)) (fn (hm, th, _) => orI2 (mem vc limit_) (enter (S.code [hc] (oneg vc)) (hm, th))))
    val limit_has_instances =
      let
        val (hy, hd) = (assume (mem vy names), assume (mem vd codes))
        val all_ = forall vy vd
        val refuted = sy "refutesAnInstance" [limit_, vy, vd]
        fun with_example (hm, _, examples) = orI2 (mem all_ limit_)
          (members (open_def (impE (allInE (allInE examples hy) hd) (refl all_)), fn (hp', th) => obtain th (fn (e', th) =>
             let
               val hq = S.code [allInE Fr.parameters_are_names hp'] (variable (element hp'))
               val he = impE (allE (Var e') (allInE (allInE (at_with [set_of hy] [vy] S.results_are_codes) hq) hd)) (andE1 th)
               val m = enter (S.code [he] (oneg (Var e'))) (hm, andE2 th)
               val (p', e') = (V "p'", V "e'")
               fun body p e = conj (sub_ e vd vy (variable p)) (mem (oneg e) limit_)
             in close_def_with [p', e'] refuted (exInI p' (ex e' (body (Var p') (Var e'))) hp' (exI e' (body (element hp') (Var e')) (element he) (andI2 (andE1 th) m))) end)))
      in allInI y names (allInI d codes (by_decision (S.code [hy, hd] all_) (orI1 refuted) with_example)) end
    val limit_is_complete =                    (* g a code and possible: limit_of_stages(g) is a complete extension with the member g *)
      let val g_in = move (fn w => shows (oimp (stage A.pa_zero vg) w)) (allSetE first_stage (set_of hg)) (itself [stage_set E.zero_numeral] (stage A.pa_zero vg))
      in is_start (andI2 (close_def_with [c, a, b, y, d] (complete limit_)
           (andIs [limit_has_codes, limit_has_theorems, limit_has_conclusions, limit_has_no_falsity, limit_decides, limit_has_instances]))
           (enter hg (E.zero_numeral, g_in))) end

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
