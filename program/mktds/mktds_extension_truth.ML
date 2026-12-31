(* program/mktds/mktds_extension_truth.ML: what a formula of PA says about the points of a complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   holdsIn(h, c, s): the formula c is in h, if its free variables have the points of the assignment s. The function reading goes through a formula
   and gives |- holdsIn(h, c, s) <-> p, where p speaks of points only. *)
use "mktds/mktds_extension_points.ML";
structure MKTDSExtensionTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure K = MKTDSArithmeticBounds
    structure S = MKTDSArithmeticSearch
    structure U = MKTDSSubstitutionValues
    structure F = MKTDSArithmeticFormulas
    structure V' = MKTDSMetalemmaVerifier
    structure Fr = MKTDSFreshNames
    structure W = MKTDSExtensionValues
    structure P = MKTDSExtensionPoints
    structure Model = MKTDSArithmeticModel
    val [e, h, k, l, m, n, p, q, t, w] = List.map V ["e", "h", "k", "l", "m", "n", "p", "q", "t", "w"]
    val [ve, vh, vk, vl, vm, vn, vp, vq, vt, vw] = List.map Var [e, h, k, l, m, n, p, q, t, w]
    val (names, codes, terms, element, pa) = (A.names, V'.codes, A.terms, A.element, A.pa)
    val (variable, sub_, forall, equal, succ, plus, times) = (A.variable, A.substitution, A.forall, A.equal, A.succ, A.plus, A.times)
    val parameters = Fr.parameters
    val set_of = A.member_set
    val (row, update, with_values) = (Model.row, Model.update, W.with_values)
    fun turned no x y = notI (eq x y) (notE no (sym (assume (eq x y))))        (* from |- not y = x *)
    val opened_names = ["code_neg", "code_and", "code_or", F.bounded_all, F.bounded_ex] @ A.language
    val points = P.points
  in
    (* ---- names that are no parameters, and the codes over them ---- *)
    val () = define_term ("plain_names", [], class x (conj (mem vx names) (neg (mem vx parameters))))
    val plain = sy "plain_names" []
    val plain_codes = Fr.codes_over plain
    fun plain_name h = let val th = A.out_of h in (andE1 th, andE2 th) end
    val parameters_are_apart =            (* all q in parameters. q is none of the names of the formulas *)
      let fun differs facts u v = #different (MKTDSSideConditions.prover facts) u v
          fun p u = conjs (List.map (fn v => neg (eq u v)) F.all_names)
          fun next h ih =
            let val nos = parts (length F.all_names) ih
            in andIs (List.map (fn v => E_given (set_of h) (differs (set_of h :: nos) (sy "bit0" [element h]) v)) F.all_names) end
          and E_given s th = impE (impI (concl s) th) s
      in K.least_induction ("isParameterClosed", parameters) p
           [fn _ => andIs (List.map (differs [] Fr.first_parameter) F.all_names), fn [(h, SOME ih)] => next h ih | _ => raise MKTDS "parameters_are_apart"] end
    val plain_theorems =
      List.map (fn x =>
        let val h = assume (mem x parameters)
            fun pick (y :: ys) (th :: ths) = if y = x then th else pick ys ths | pick _ _ = raise MKTDS "plain_theorems"
            val no = notI (concl h) (notE (pick F.all_names (parts (length F.all_names) (allInE parameters_are_apart h))) (refl x))
            val hx = F.name_of x
        in (x, A.into_class (x, plain) (set_of hx) (fn goal => by [hx, no] goal)) end) F.all_names
    fun is_plain x = #2 (valOf (List.find (fn (y, _) => y = x) plain_theorems)) handle Option => raise MKTDS "is_plain"
    val plain_are_names = close_def_with [x] (sub plain names) (allInI x plain (#1 (plain_name (assume (mem vx plain)))))
    val plain_are_codes = impE (allE plain Fr.codes_over_are_codes) plain_are_names
    fun plain_is_code hc = allInE plain_are_codes hc

    (* |- u in plain_codes, for a closed code u: a theorem for each symbol, where the arguments that are codes are variables *)
    fun is_name_code (Node (f, _, [u])) = (f = "bit0" orelse f = "bit1") andalso is_name_code u
      | is_name_code (Node ("empty_class", _, _)) = true | is_name_code _ = false
    val closed_over_plain = ref Fr.codes_over_are_codes             (* the theorem closed_are_plain, which needs over for its proof *)
    val over_lemmas = ref [] : (expr * thm) list ref
    (* These variables stand for closed terms of PA, in formulas about the numbers of given trees. *)
    val closed_variables = List.map (fn x => assume (mem (Var (V x)) MKTDSArithmeticEquations.closed_terms)) ["r", "r'", "r''", "r'''"]
    val closed_variable = hd closed_variables
    fun closed_variable_for u = List.find (fn h => element h = u) closed_variables
    fun over hs u =
      case List.find (fn h => element h = u) (case closed_variable_for u of SOME h => [allInE (!closed_over_plain) h] | NONE => hs) of
        SOME h => h
      | NONE => (case u of
          Node ("code_var", _, [y]) => Fr.over_clause plain 0 u [is_plain y]
        | Node ("code_const", _, [y]) => Fr.over_clause plain 1 u [case y of Node ("empty_class", _, _) => A.empty_name | _ => S.name [] y]
        | Node ("code_app", _, [a, b]) => Fr.over_clause plain 2 u [over hs a, over hs b]
        | Node ("code_bind", _, [y, a]) => Fr.over_clause plain 3 u [case List.find (fn h => element h = y) hs of SOME h => h | NONE => is_plain y, over hs a]
        | Node (f, _, us) =>
            let
              fun is_code u = not (is_name_code u) andalso not (List.exists (fn h => element h = u andalso concl h = mem u plain) hs)
              val vars = List.map (fn (i, u) => if is_code u then Var (V ("p_" ^ Int.toString i)) else u) (numbered us)
              val key = Node (f, [], vars)
              val inner = List.mapPartial (fn (u, v) => if is_code u then SOME v else NONE) (ListPair.zip (us, vars))
              fun name (Var x) = x | name _ = raise MKTDS "over"
              val th = case List.find (fn (k, _) => k = key) (!over_lemmas) of
                  SOME (_, th) => th
                | NONE =>
                    let
                      val e = unfold (body_variables key) key
                      val h = over (List.map (fn v => assume (mem v plain_codes)) inner @ List.filter (fn h => case concl h of Node (_, _, [_, t]) => t = plain | _ => false) hs) (definiens e)
                      val th = List.foldr (fn (v, th) => allInI (name v) plain_codes th) (move (fn w => mem w plain_codes) (sym e) h) inner
                    in (if null (hyps th) then over_lemmas := (key, th) :: !over_lemmas else (); th) end
            in List.foldl (fn (u, th) => allInE th (over hs u)) (MKTDSArithmeticLaws.renamed th) (List.filter is_code us) end
        | Var _ => assume (mem u plain_codes)       (* [WHY] a hypothesis, as is_point has it: a formula may have a variable for a formula *)
        | _ => raise MKTDS "over: no code")

    val closed_are_plain =
      let val E_ = MKTDSArithmeticEquations.closed_term_induction
          fun p u = mem u plain_codes
          val t = V "t'"
      in E_ (t, p) (over [] A.pa_zero) (fn (_, h) => over [h] (succ (element h))) (fn ((_, h), (_, k)) => over [h, k] (plus (element h) (element k)))
           (fn ((_, h), (_, k)) => over [h, k] (times (element h) (element k))) end
    val () = closed_over_plain := closed_are_plain

    (* ---- assignments of points ---- *)
    val () = List.app define_form
      [("holdsIn", ["h", "c", "s"], mem (with_values vc vs) vh),
       ("hasValue", ["h", "t", "s", "m"], conj (mem (with_values vt vs) terms) (eq (P.point (with_values vt vs)) vm))]
    fun assignment s = W.assignment_into points s                                    (* s gives numbers of h *)
    fun holds c s = sy "holdsIn" [vh, c, s]
    fun has_value t s m = sy "hasValue" [vh, t, s, m]
    val hs = assume (assignment vs)
    fun set_of_assignment h = #1 (W.parts_of_assignment h)
    fun assignment_name h = case concl h of Node (_, _, [_, s]) => s | _ => raise MKTDS "assignment_name"
    fun point_code h = P.term_code (P.term_of h)
    val points_are_codes_too =
      let val v = row vs vy val h = W.row_value hs (set_ vy)
      in allI s (impI (assignment vs) (close_def_with [y] (W.assignment vs) (andI2 (set_of_assignment hs) (allSetI y
           (orE2 (W.value_cases h) (move (W.is_value codes) (sym (assume (eq v zero))) (W.none_is_value codes)) (W.member_is_value (point_code (assume (mem v points)))))))))  end
    fun code_assignment h = impE (allE (assignment_name h) points_are_codes_too) h
    fun updated h sy_ hm = W.updated h sy_ (W.member_is_value hm)
    fun kept h sy_ = W.updated h sy_ (W.none_is_value points)
    fun value_code hc h = impE (allE (assignment_name h) (allInE W.values_are_codes hc)) (code_assignment h)

    (* ---- terms ---- *)
    fun is_folded p th = close_def_with [] p th
    val terms_are_not_empty = K.least_induction ("isTermClosed", terms) (fn u => neg (eq u zero))
      let
        fun no hs u =
          let
            val sets = List.map set_of hs
            val e0 = eq u zero
            val symbols = "code_var" :: "code_app" :: "code_const" :: A.language
            val e1 = assume e0
            val raw = up_to symbols (eq (case #1 (opened symbols e0) of Node (_, _, [v, _]) => v | _ => raise MKTDS "raw") zero) e1
            val (a', b') = case concl raw of Node (_, _, [Node ("pair", _, [a, b]), _]) => (a, b) | _ => raise MKTDS "terms_are_not_empty"
          in notI e0 (notE (impE (at_with [is_set sets a', is_set sets b'] [a', b'] MKTDSSetFacts.pair_is_not_empty) (is_set sets a')) raw) end
        fun one_ f [(h, _)] = no [h] (f (element h)) | one_ _ _ = raise MKTDS "terms_are_not_empty"
        fun two f [(h, _), (h', _)] = no [h, h'] (f (element h) (element h')) | two _ _ = raise MKTDS "terms_are_not_empty"
      in [one_ variable, fn _ => no [] A.pa_zero, one_ succ, two plus, two times] end
    fun point_is_not_empty hm = allInE terms_are_not_empty (P.term_of hm)
    val value_of_variable =                     (* s an assignment, y a set, row(s, y) = m in points: the value of the variable y is m *)
      let val sy_ = set_ vy val hm = assume (mem vm points)
          val e = assume (eq (row vs vy) vm)
          val some = impE (allE vm (allE vy W.value_of_some)) (point_is_not_empty hm)
          val e1 = trans (at_with [sy_, set_of_assignment hs] [vy, vs] W.values_of_variable) (trans (cong (W.value_or vy) e) some)
      in allIs [s] (allSetI y (allInI m points (impIs [assignment vs, concl e] (is_folded (has_value (variable vy) vs vm)
           (andI2 (move (fn w => mem w terms) (sym e1) (P.term_of hm)) (trans (cong P.point e1) (P.own_point hm))))))) end
    fun opened_value h = let val th = open_def h in (andE1 th, andE2 th) end
    (* the values of S(t), t + u, t * u from those of t and u: for all s sets, t, u sets *)
    local
      val (sa, sb, ss) = (set_ va, set_ vb, set_ vs)
      fun symbol f = #2 (valOf (List.find (fn (g, _) => g = f) W.symbol_lemmas))
    in
      val value_of_zero =
        let val e = at_with [ss] [vs] (symbol "pa_zero")
        in allSetI s (is_folded (has_value A.pa_zero vs P.zero_) (andI2 (move (fn w => mem w terms) (sym e) A.zero_term) (trans (cong P.point e) (sym (P.is_def P.zero_))))) end
      val value_of_successor =
        let val h1 = assume (has_value va vs vm)
            val (t1, e1) = opened_value h1
            val e = at_with [sa, ss] [va, vs] (symbol "pa_succ")
        in allSetIs [a, s] (allI m (impI (concl h1) (is_folded (has_value (succ va) vs (P.next vm))
             (andI2 (move (fn w => mem w terms) (sym e) (A.succ_term t1)) (trans (cong P.point e) (trans (allInE P.point_of_succ t1) (cong P.next e1))))))) end
      fun value_of_two (f, make, f', law) =
        let val (h1, h2) = (assume (has_value va vs vm), assume (has_value vb vs vn))
            val ((t1, e1), (t2, e2)) = (opened_value h1, opened_value h2)
            val u = sy f [va, vb]
            val e = at_with [sa, sb, ss] [va, vb, vs] (symbol f)
            val e' = trans (allInE (allInE law t1) t2) (trans (cong (fn w => f' w (P.point (with_values vb vs))) e1) (cong (f' vm) e2))
        in allSetIs [a, b, s] (allIs [m, n] (impIs [concl h1, concl h2] (is_folded (has_value u vs (f' vm vn))
             (andI2 (move (fn w => mem w terms) (sym e) (make t1 t2)) (trans (cong P.point e) e'))))) end
      val value_of_sum = value_of_two ("pa_plus", A.plus_term, P.sum, P.point_of_sum)
      val value_of_product = value_of_two ("pa_times", A.times_term, P.product, P.point_of_product)
    end

    (* ---- formulas ---- *)
    val holds_equation =          (* hasValue(a, s, m), hasValue(b, s, n): a = b holds iff m = n *)
      let val [sa, sb, ss] = List.map set_ [va, vb, vs]
          val (h1, h2) = (assume (has_value va vs vm), assume (has_value vb vs vn))
          val ((t1, e1), (t2, e2)) = (opened_value h1, opened_value h2)
          val e = at_with [sa, sb, ss] [va, vb, vs] (#2 (valOf (List.find (fn (g, _) => g = "pa_eq") W.symbol_lemmas)))
          val u = holds (equal va vb) vs
          val i = allInE (allInE P.equal_terms_have_one_point t1) t2
          val out = trans (sym e1) (trans (impE (iffE1 i) (move (fn w => mem w vh) e (open_def (assume u)))) e2)
          val back = move (fn w => mem w vh) (sym e) (impE (iffE2 i) (trans e1 (trans (assume (eq vm vn)) (sym e2))))
      in allSetIs [a, b, s] (allIs [m, n] (impIs [concl h1, concl h2] (iffI (impI u out) (impI (eq vm vn) (is_folded u back))))) end
    fun symbol f = #2 (valOf (List.find (fn (g, _) => g = f) W.symbol_lemmas))
    val (hca, hcb) = (assume (mem va codes), assume (mem vb codes))
    val (wa, wb) = (value_code hca hs, value_code hcb hs)
    val s_set = set_of_assignment hs
    val given_ = fn th => allInI a codes (allInI b codes (allI s (impI (assignment vs) th)))
    fun in_h c = mem c vh
    val members_imply = allInI a codes (allInI b codes (                     (* a --> b is in h <-> if a is in h, b is *)
      let val whole = S.code [hca, hcb] (oimp va vb)
          val sets = [set_of hca, set_of hcb]
          val (m, i) = (assume (in_h (oimp va vb)), assume (imp (in_h va) (in_h vb)))
          val yes = P.follows [hca, hcb] (A.in_pa sets (oimp vb (oimp va vb)) (Lam (vb, Lam (va, Hyp vb)))) [impE i (assume (in_h va))]
          val no = P.follows [hca, hcb] (A.in_pa sets (oimp (oneg va) (oimp va vb)) (Lam (oneg va, Lam (va, App (Classical vb, Lam (oimp vb code_bot, App (Hyp (oneg va), Hyp va)))))))
                     [assume (in_h (oneg va))]
      in iffI (impI (concl m) (impI (in_h va) (P.detach hcb m (assume (in_h va))))) (impI (concl i) (orE2 (allInE P.h_decides hca) yes no)) end))
    val holds_implication =
      let val u = holds (oimp va vb) vs
          val e = at_with [set_of hca, set_of hcb, s_set] [va, vb, vs] (symbol "code_imp")
          fun meaning c = let val p = holds c vs in iffI (unfold [] p) (fold [] p) end                (* c holds <-> its value is in h *)
          val i = allInE (allInE members_imply wa) wb
      in given_ (by [move (fn w => iff u (in_h w)) e (meaning (oimp va vb)), meaning va, meaning vb, i] (iff u (imp (holds va vs) (holds vb vs)))) end
    val holds_falsity =
      let val u = holds code_bot vs
          val e = at_with [s_set] [vs] (symbol "code_bot")
      in allI s (impI (assignment vs) (notI u (notE P.h_no_bot (move (fn w => mem w vh) e (open_def (assume u)))))) end
    fun member_name h = case concl h of Node (_, _, [_, t]) => t | _ => raise MKTDS "member_name"
    val absent_in_points =                      (* no variable of a formula is free in a point *)
      let val (hy, hm) = (assume (mem vy plain), assume (mem vm points))
          val sy_ = set_of hy
      in allInI y plain (allInI m points (members (andE1 (A.out_of hm), fn (hp, e) =>
           let val p = element hp
               val no = notI (eq vy p) (notE (#2 (plain_name hy)) (move (fn w => mem w parameters) (sym (assume (eq vy p))) hp))
           in move (not_free vy) (sym e) (MKTDSArithmeticEquations.given [sy_, set_of hp] (#not_free (MKTDSSideConditions.prover [no, sy_, set_of hp]) vy (variable p))) end))) end
    val points_have_no_variables =          (* y of plain_names, s an assignment of points: y is not free in the value of another variable *)
      let val hy = assume (mem vy plain) val sz = set_ vz val value = row vs vz
      in allInI y plain (allI s (impI (assignment vs) (close_def_with [z] (W.absent_elsewhere vy vs) (allSetI z (orI2 (eq vz vy) (orE2 (W.value_cases (W.row_value hs sz))
           (orI1 (not_free vy value) (assume (eq value zero))) (orI2 (eq value zero) (allInE (allInE absent_in_points hy) (assume (mem value points)))))))))) end
    fun other_values hy = impE (allE vs (allInE points_have_no_variables hy)) hs
    (* what may be put for y: a term t in which no variable of a formula but y is free *)
    fun fits t = conj (mem t terms) (W.uses_no_other plain vy t)
    fun value_with t = with_values vc (update vs vy t)
    fun fits_by ht prove =                                       (* prove gets |- w in plain_names, and proves: w = y, or w is not free in t *)
      andIs [ht, close_def_with [w] (W.uses_no_other plain vy (element ht)) (allInI w plain (prove (assume (mem vw plain))))]
    fun point_fits hm = fits_by (P.term_of hm) (fn hw => orI2 (eq vw vy) (allInE (allInE absent_in_points hw) hm))
    (* y of plain_names, c over them, t fits: with t for y, the value of c is a substitution in the value of c with y kept *)
    val terms_are_put =
      let
        val (hy, hc, hf) = (assume (mem vy plain), assume (mem vc plain_codes), assume (fits vt))
        val (ht, others) = (andE1 hf, andE2 hf)
        val (sy_, st) = (set_of hy, set_of ht)
        val own = K.put_with [] [] [sy_, st] (vt, variable vy, vy, vt)
        val t' = move (fn w => sub_ w (W.value_or vy zero) vy vt) (sym (impE (allE vt (allE vy W.value_of_some)) (allInE terms_are_not_empty ht)))
                   (move (fn w => sub_ vt w vy vt) (sym (allE vy W.value_of_none)) own)
        val th = allInE (impEs (at_with [sy_, st, is_set [] zero] [plain, vy, vt, zero, vt] W.value_substitution) [plain_are_names, t', others]) hc
      in allInI y plain (allInI c plain_codes (allIs [t, s] (impIs [fits vt, assignment vs] (impEs (allE vs th) [code_assignment hs, other_values hy])))) end
    fun put_term (hy, hc) h = impEs (allE vs (allE (element (andE1 h)) (allInE (allInE terms_are_put hy) hc))) [h, hs]              (* h: |- t fits *)
    fun value_with_code (hy, hc) h = impE (allE (update vs vy (element (andE1 h))) (allInE W.values_are_codes (plain_is_code hc)))
          (W.updated (code_assignment hs) (set_of hy) (W.member_is_value (P.term_code (andE1 h))))
    val holds_universal =
      let
        val (hy, hc) = (assume (mem vy plain), assume (mem vc plain_codes))
        val (sy_, hc') = (set_of hy, plain_is_code hc)
        val hn = #1 (plain_name hy)
        val u = holds (forall vy vc) vs
        val e = at_with [sy_, set_of hc, s_set] [vy, vc, vs] W.values_of_forall
        val d = with_values vc (update vs vy zero)
        val hd_ = value_code hc' (kept hs sy_)
        val hm = assume (mem vm points)
        fun at_m hm = with_values vc (update vs vy (element hm))
        fun code_at hm = value_code hc' (updated hs sy_ hm)
        fun put_at hm = put_term (hy, hc) (point_fits hm)
        val h1 = move (fn w => mem w vh) e (open_def (assume u))
        val th = P.follows [hd_, hn, code_at hm] (A.proved (A.instantiation_member hn (P.term_of hm) (put_at hm))) [h1]
        val all_ = all_in m points (holds vc (update vs vy vm))
        val out = impI u (allInI m points (is_folded (holds vc (update vs vy vm)) th))
        val goal = mem (forall vy d) vh
        val example_ = sy "refutesAnInstance" [vh, vy, d]
        val refuted = members (open_def (assume example_), fn (hp, th) => obtain th (fn (_, th) =>
          let
            val (h_e, no) = (andE1 th, andE2 th)
            val hp' = allInE Fr.parameters_are_names hp
            val hv = A.variable_term hp'
            val v = variable (element hp)
            val m = P.point v
            val hm = allInE P.point_in hv
            val same = P.turned (hv, P.term_of hm) (allInE P.point_is_equal hv)
            val e = case concl h_e of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "refuted"
            val held = open_def (allInE (assume all_) hm)
            (* [WHY] m is point(h, var(p)); the axiom has it as a term *)
            val law = A.replacement hn (P.term_of hm) hv (put_at hm) h_e
            val he = impE (allE e (allInE (allInE (at_with [sy_] [vy] S.results_are_codes) (P.term_code hv)) hd_)) h_e
            val m' = P.follows [he, code_at hm, P.term_code (P.term_of hm), P.term_code hv] law [same, held]
          in P.contradiction goal m' no end))
        val back = impI all_ (is_folded u (move (fn w => mem w vh) (sym e) (orE2 (allInE (allInE P.h_instances hn) hd_) (assume goal) refuted)))
      in allInI y plain (allInI c plain_codes (allI s (impI (assignment vs) (iffI out back)))) end

    (* ---- induction ---- *)
    val equal_terms_can_be_put =         (* t = u in h: if the value of c with t for y is in h, so is the value with u *)
      let
        val (hy, hc, h1, h2) = (assume (mem vy plain), assume (mem vc plain_codes), assume (fits vt), assume (fits vu))
        val e = assume (in_h (equal vt vu))
        val held = assume (in_h (value_with vt))
        val law = A.replacement (#1 (plain_name hy)) (andE1 h1) (andE1 h2) (put_term (hy, hc) h1) (put_term (hy, hc) h2)
        val th = P.follows [value_with_code (hy, hc) h1, value_with_code (hy, hc) h2, P.term_code (andE1 h1), P.term_code (andE1 h2)] law [e, held]
      in allInI y plain (allInI c plain_codes (allIs [t, u, s] (impIs (List.map concl [h1, h2, hs, e, held]) th))) end
    (* [WHY] with variables: K.put_with would open the symbols inside values such as with_values(c, s) *)
    val implications_are_put =
      let val [e1, e2, c1, c2, r] = List.map V ["e1", "e2", "c1", "c2", "r'"]
          val [ve1, ve2, vc1, vc2, vr'] = List.map Var [e1, e2, c1, c2, r]
          val (h1, h2) = (assume (sub_ ve1 vc1 vy vr'), assume (sub_ ve2 vc2 vy vr'))
      in allSetIs [y, r, c1, c2, e1, e2] (impIs [concl h1, concl h2]
           (K.put_with [] [h1, h2] (List.map set_ [vy, vr', vc1, vc2, ve1, ve2]) (oimp ve1 ve2, oimp vc1 vc2, vy, vr'))) end
    (* From c(0) and c(m) --> c(S(m)) for each point m: c(m) for each m. By an induction axiom of PA for the value of c with y kept. h has its
       premise "for all y, c(y) --> c(S(y))", because else h refutes this for some parameter p, and p is equal to a point. *)
    local
      val hyc as (hy, hc) = (assume (mem vy plain), assume (mem vc plain_codes))
      val hc' = plain_is_code hc
      val (hn, sy_) = (#1 (plain_name hy), set_of hy)
      val hw = assume (mem vw plain)
      val sw = set_of hw
      (* |- w is not free in the term u, from facts on the variables in u *)
      fun absent facts sets u =
        let val raw = case #1 (opened A.language (not_free vw u)) of Node (_, _, [_, r]) => r | _ => raise MKTDS "raw"
        in up_to A.language (not_free vw u) (MKTDSArithmeticEquations.given (sw :: sets) (#not_free (MKTDSSideConditions.prover (facts @ sw :: sets)) vw raw)) end
      val zero_fits = fits_by A.zero_term (fn _ => orI2 (eq vw vy) (absent [] [] A.pa_zero))
      val next_y = succ (variable vy)
      val next_y_fits = fits_by (A.succ_term (A.variable_term hn)) (fn _ => two_cases (eq vw vy) (orI1 (not_free vw next_y))
            (fn no => orI2 (eq vw vy) (absent [no] [sy_] next_y)))
      fun change (h1, h2) e held = impEs (alls [element (andE1 h1), element (andE1 h2), vs] (allInE (allInE equal_terms_can_be_put hy) hc)) [h1, h2, hs, e, held]
      fun held m = holds vc (update vs vy m)
      val base = assume (held P.zero_)
      val step = assume (all_in m points (imp (held vm) (held (P.next vm))))
      val (d, e) = (with_values vc (update vs vy zero), value_with next_y)
      val hd_ = value_code hc' (kept hs sy_)
      val he = value_with_code hyc next_y_fits
      (* a parameter p: the instance of "c(y) --> c(S(y))" for p is c(p) --> c(S(p)), and h has it *)
      val hp = assume (mem vp parameters)
      val hp' = allInE Fr.parameters_are_names hp
      val sp = set_of hp'
      val (v, next_p) = (variable vp, succ (variable vp))
      val hv = A.variable_term hp'
      val no_p = let val e = eq vw vp in notI e (notE (#2 (plain_name hw)) (move (fn w => mem w parameters) (sym (assume e)) hp)) end
      val p_fits = fits_by hv (fn _ => orI2 (eq vw vy) (absent [no_p] [sp] v))
      val next_p_fits = fits_by (A.succ_term hv) (fn _ => orI2 (eq vw vy) (absent [no_p] [sp] next_p))
      val instance_ = oimp (value_with v) (value_with next_p)
      val (hc1, hc2) = (value_with_code hyc p_fits, value_with_code hyc next_p_fits)
      val sets = [set_of hc1, set_of hc2, set_of hd_, set_of he, sy_, sp]
    in
      val step_at_parameter =
        let
          fun some h = impE (allE (element (andE1 h)) (allE vy W.value_of_some)) (allInE terms_are_not_empty (andE1 h))
          val t = K.put_with [] [] [sy_, sp] (next_p, next_y, vy, v)
          val t' = move (fn w => sub_ w (W.value_or vy next_y) vy v) (sym (some next_p_fits)) (move (fn w => sub_ next_p w vy v) (sym (some next_y_fits)) t)
          val put2 = impEs (allE vs (allInE (impEs (at_with [sy_, sp, is_set [sp] v, is_set [sy_] next_y, is_set [sp] next_p] [plain, vy, v, next_y, next_p] W.value_substitution)
                       [plain_are_names, t', andE2 p_fits]) hc)) [code_assignment hs, other_values hy]
        in impEs (at_with (is_set sets v :: sets) [vy, v, d, e, value_with v, value_with next_p] implications_are_put) [put_term hyc p_fits, put2] end
      val parameters_have_steps =
        let
          val m = P.point v
          val hm = allInE P.point_in hv
          val same = allInE P.point_is_equal hv
          val next_same =                  (* next(m) = S(p) in h *)
            let val h1 = P.term_of hm
                val a1 = P.follows [P.term_code hv, P.term_code h1] (allInE (allInE P.succ_law hv) h1) [same]
                val t2 = A.succ_term h1
                val b1 = P.joined (A.succ_term hv, t2, allInE P.point_is_term t2) a1 (allInE P.point_is_equal t2)
                val b2 = P.turned (A.succ_term hv, allInE P.point_is_term t2) b1
            in move (fn w => in_h (equal w next_p)) (sym (P.is_def (P.next m))) b2 end
          val held_p = assume (in_h (value_with v))
          val held_m = is_folded (held m) (change (p_fits, point_fits hm) same held_p)
          val held_next = change (point_fits (allInE P.next_point hm), next_p_fits) next_same (open_def (impE (allInE step hm) held_m))
        in impE (iffE2 (allInE (allInE members_imply hc1) hc2)) (impI (concl held_p) held_next) end
      val instances_are_members =
        let val i = Var (V "i") val h = assume (sub_ i (oimp d e) vy v)
            val same = impEs (at_with (List.map (is_set sets) [v, instance_, oimp d e] @ sets) [vy, v, instance_, oimp d e, i] U.substitution_is_unique) [step_at_parameter, h]
        in allInI p parameters (allI (V "i") (impI (concl h) (move in_h (sym same) parameters_have_steps))) end
      val point_induction =
        let
          (* the premise for 0 *)
          val zero_equal = move (fn w => in_h (equal w A.pa_zero)) (sym (P.is_def P.zero_)) (P.turned (A.zero_term, allInE P.point_is_term A.zero_term) (allInE P.point_is_equal A.zero_term))
          val at_zero = change (point_fits P.zero_point, zero_fits) zero_equal (open_def base)
          (* the premise for S(y) *)
          val steps = forall vy (oimp d e)
          val steps_code = S.code [hd_, he] (oimp d e)
          val refuted = members (open_def (assume (sy "refutesAnInstance" [vh, vy, oimp d e])), fn (hq, th) => obtain th (fn (e', th) =>
            P.contradiction (in_h steps) (impE (allE (Var e') (allInE instances_are_members hq)) (andE1 th)) (andE2 th)))
          val at_steps = orE2 (allInE (allInE P.h_instances hn) steps_code) (assume (in_h steps)) refuted
          val whole = oimp (value_with A.pa_zero) (oimp steps (forall vy d))
          val h0 = value_with_code hyc zero_fits
          val ax = A.axiom_proved "induction_axioms" whole [sy_, set_of hd_, set_of h0, set_of he] [vy, d, value_with A.pa_zero, e]
                (hn :: List.map (put_term hyc) [zero_fits, next_y_fits])
          val all_ = P.follows [hd_, hn, h0, he] ax [at_zero, at_steps]
          val e_all = at_with [sy_, set_of hc, s_set] [vy, vc, vs] W.values_of_forall
          val th = impE (iffE1 (impE (allE vs (allInE (allInE holds_universal hy) hc)) hs)) (is_folded (holds (forall vy vc) vs) (move in_h (sym e_all) all_))
        in allInI y plain (allInI c plain_codes (allI s (impIs (List.map concl [hs, base, step]) th))) end
    end

    (* ---- the other connectives ---- *)
    fun iff_moved p e th = move p (sym e) th                                    (* |- p(u) from |- p(u') and |- u = u' *)
    fun definition u = unfold (body_variables u) u
    fun by_definition u prove = let val e = definition u in iff_moved (fn w => holds w vs) e (prove (definiens e)) end
    val at_s = fn th => impE (allE vs th) hs
    val (hva, hvb) = (assume (mem va codes), assume (mem vb codes))
    fun implies (h1, h2) = at_s (allInE (allInE holds_implication h1) h2)
    val holds_negation =
      let val u = oneg va
          val e = definition u
          val th = move (fn w => iff (holds w vs) (imp (holds va vs) (holds code_bot vs))) (sym e) (implies (hva, S.code [] code_bot))
      in allInI a codes (allI s (impI (assignment vs) (by [th, at_s holds_falsity] (iff (holds u vs) (neg (holds va vs)))))) end
    fun negated h = at_s (allInE holds_negation h)
    fun connective f says =
      let val u = sy f [va, vb]
          val e = definition u
          fun facts u = case u of
              Node ("code_imp", _, [a', b']) => implies (S.code [hva, hvb] a', S.code [hva, hvb] b') :: facts a' @ facts b'
            | Node ("code_neg", _, [a']) => negated (S.code [hva, hvb] a') :: facts a'
            | _ => []
          val p = says (holds va vs, holds vb vs)
          val th = by (facts (definiens e)) (iff (holds (definiens e) vs) p)
      in allInI a codes (allInI b codes (allI s (impI (assignment vs) (move (fn w => iff (holds w vs) p) (sym e) th)))) end
    val holds_conjunction = connective "code_and" (fn (p, q) => conj p q)
    val holds_disjunction = connective "code_or" (fn (p, q) => disj p q)

    (* ---- pairs of numbers, and "at most" ---- *)
    val () = define_form ("isAtMostIn", ["h", "m", "n"], ex_in k points (eq (P.sum vm vk) vn))
    fun at_most m n = sy "isAtMostIn" [vh, m, n]

    val () = define_term ("code_exists", ["y", "c"], oneg (forall vy (oneg vc)))          (* for some y, c *)
    val () = constructors := !constructors @ ["code_exists"]
    fun exists y c = sy "code_exists" [y, c]

    (* ---- reading ----
       values: for the names x with a value, |- row(s, x) = m and |- m in points. depth: the number of quantifiers above; the variables that
       reading binds are x1, x2, ..., so that two readings with the same values are the same formula. *)
    type environment = {hs : thm, values : (expr * (thm * thm)) list, depth : int}
    fun number i = V ("x" ^ Int.toString i)
    fun value_in ({values, ...} : environment) y = case List.find (fn (x, _) => x = y) values of SOME (_, p) => p | NONE => raise MKTDS "reading: a variable without a value"
    fun value_name h = case concl h of Node (_, _, [_, _, _, m]) => m | _ => raise MKTDS "value_name"
    val given = MKTDSArithmeticEquations.given
    (* For the symbols pa_pair and number_f of terms there are symbols point_pair and point_f of points, each with two theorems: from the values m, n, ...
       of its arguments the term has the value point_f(h, m, n, ...), and this is a point. [WHY] A rule written with S, + and * only has thousands of
       symbols. *)
    val value_lemmas = ref [("pa_zero", value_of_zero), ("pa_succ", value_of_successor), ("pa_plus", value_of_sum), ("pa_times", value_of_product)]
    val point_lemmas = ref [("point_next", P.next_point), ("point_sum", P.sum_point), ("point_product", P.product_point)]
    val renamed_law = MKTDSArithmeticLaws.renamed
    fun entry table f = Option.map #2 (List.find (fn (g, _) => g = f) (!table))
    fun point_symbol f = if f = F.pa_pair_name then SOME "point_pair" else if String.isPrefix "number_" f then SOME ("point_" ^ String.extract (f, 7, NONE)) else NONE
    (* |- hasValue(u, s, m); leaf: for the parts u that are known; sets: |- isSet for the variables in u, ss: |- isSet(s) *)
    fun value_from (leaf, sets, ss) u =
      let val s = case concl ss of Node (_, _, [s]) => s | _ => raise MKTDS "value_from"
      in case leaf u of
          SOME h => h
        | NONE => (case u of
            Node (f, _, us) =>
              (case (entry value_lemmas f, point_symbol f) of
                 (SOME th, _) => let val vs' = List.map (value_from (leaf, sets, ss)) us
                                 in impEs (at_with (List.map (is_set sets) us @ [ss]) (us @ [s] @ List.map value_name vs') th) vs' end
               | (NONE, SOME g) => (add_point_symbol (f, g) (length us); value_from (leaf, sets, ss) u)
               | (NONE, NONE) => let val e = definition u val th = value_from (leaf, sets, ss) (definiens e) in move (fn w => has_value w s (value_name th)) (sym e) th end)
          | _ => raise MKTDS "value_from")
      end
    and add_point_symbol (f, g) n =
      let
        fun first xs = List.take (xs, n)
        val (us, ms) = (first [va, vb, vc, vd], List.map V (first ["m", "n", "p", "q"]))
        val sets = List.map set_ us
        val hs' = List.map (fn (u, m) => assume (has_value u vs (Var m))) (ListPair.zip (us, ms))
        val u = sy f us
        val e = definition u
        val th = value_from (fn u => List.find (fn h => (case concl h of Node (_, _, [_, u', _, _]) => u' = u | _ => false)) hs', sets, set_ vs) (definiens e)
        val body = value_name th
        val () = define_term (g, "h" :: first ["m", "n", "p", "q"], body)
        val v = sy g (vh :: List.map Var ms)
        val e' = sym (unfold (body_variables v) v)
        val value_theorem = given (sets @ [set_ vs]) (move (has_value u vs) e' (move (fn w => has_value w vs body) (sym e) th))
        val hs_ = List.map (fn m => assume (mem (Var m) points)) ms
        val point_theorem = move (fn w => mem w points) e' (is_point hs_ body)
        fun names_of us = List.map (fn Var x => x | _ => raise MKTDS "add_point_symbol") us
      in value_lemmas := (f, allSetIs (names_of us @ [s]) (allIs ms (impIs (List.map concl hs') value_theorem))) :: !value_lemmas;
         point_lemmas := (g, List.foldr (fn (m, th) => allInI m points th) point_theorem ms) :: !point_lemmas end
    (* |- u in points; hs: for the parts without a known symbol *)
    and is_point hs u =
      case List.find (fn h => element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("point_zero", _, _) => P.zero_point
        | Node (f, _, _ :: us) => (case entry point_lemmas f of
              SOME th => List.foldl (fn (u, th) => allInE th (is_point hs u)) (renamed_law th) us | NONE => raise MKTDS ("is_point: " ^ f))
        | Var _ => assume (mem u points)
        | _ => raise MKTDS "is_point")
    fun closed_value hs h =        (* h: |- r in closed_terms. |- r has the value point_of(h, r) *)
      let val (u, s) = (element h, assignment_name hs)
          val keep = given [set_of h] (at_with [set_of_assignment hs] [s] (allInE W.closed_terms_keep h))
          val ht = allInE MKTDSArithmeticEquations.closed_terms_are_terms h
      in is_folded (has_value u s (P.point u)) (andI2 (move (fn w => mem w terms) (sym keep) ht) (cong P.point keep)) end
    fun value (env as {hs, ...} : environment) u =
      let val s = assignment_name hs
          fun leaf (Node ("code_var", _, [y])) =
                let val (e, hm) = value_in env y in SOME (impEs (allInE (allSetE (allE s value_of_variable) (is_set [] y)) hm) [hs, e]) end
            | leaf u = Option.map (closed_value hs) (closed_variable_for u)
      in value_from (leaf, [], set_of_assignment hs) u end
    (* the environment with the point of hm for the name y *)
    fun extended ({hs, values, depth} : environment) (y, hm) =
      let
        val sy_ = is_set [] y
        val (s, m) = (assignment_name hs, element hm)
        val sets = [set_of_assignment hs, sy_, set_of hm]
        fun stays (x, (e, hx)) = if x = y then NONE else
          SOME (x, (trans (impE (at_with (is_set [] x :: sets) [s, y, m, x] Model.update_other) (F.apart x y)) e, hx))
      in {hs = updated hs sy_ hm, values = (y, (at_with sets [s, y, m] Model.update_same, hm)) :: List.mapPartial stays values, depth = depth + 1} end
    fun all_iff (x, i) = case concl i of               (* |- p <-> q gives |- (all x in points. p) <-> (all x in points. q) *)
        Node (_, _, [p, q]) =>
          let fun way (p, q, f) = let val h = assume (all_in x points p) in impI (concl h) (allInI x points (impE f (allInE h (assume (mem (Var x) points))))) end
          in iffI (way (p, q, iffE1 i)) (way (q, p, iffE2 i)) end
      | _ => raise MKTDS "all_iff"
    fun code_theorem c = plain_is_code (over [] c)
    (* atoms: symbols of formulas that have a reading of their own *)
    val atoms = ref [] : (string * (environment -> expr list -> thm)) list ref
    fun reading (env as {hs, depth, ...} : environment) c =
      let
        val s = assignment_name hs
        fun use th hs' = impE (allE s (List.foldl (fn (h, th) => allInE th h) th hs')) hs
        fun two th iff_ (a, b) = F.iff_trans (use th [code_theorem a, code_theorem b]) (iff_ (reading env a, reading env b))
      in case c of
          Node ("code_bot", _, _) => let val no = impE (allE s holds_falsity) hs in iffI (impI (holds c s) (notE no (assume (holds c s)))) (impI (bot ()) (raa (holds c s) (assume (bot ())))) end
        | Node ("code_imp", _, [a, b]) => two holds_implication iff_imp (a, b)
        | Node ("code_and", _, [a, b]) => two holds_conjunction F.iff_and (a, b)
        | Node ("code_or", _, [a, b]) => two holds_disjunction F.iff_or (a, b)
        | Node ("code_neg", _, [a]) => F.iff_trans (use holds_negation [code_theorem a]) (F.iff_not (reading env a))
        | Node ("pa_eq", _, [u, v]) =>
            let val (h1, h2) = (value env u, value env v)
            in impEs (at_with [is_set [] u, is_set [] v, set_of_assignment hs] [u, v, s, value_name h1, value_name h2] holds_equation) [h1, h2] end
        | Node ("code_forall", _, [y, a]) =>
            let val x = number (depth + 1)
                val env' = extended env (y, assume (mem (Var x) points))
                val inner = all_iff (x, reading env' a)
            in F.iff_trans (renamed_all x (use holds_universal [is_plain y, over [] a])) inner end
        | Node ("bounded_all", _, [y, z, t, a]) =>
            let
              val x = number (depth + 1)
              val k' = number (depth + 2)
              val hx = assume (mem (Var x) points)
              val env1 = extended env (y, hx)
              val env2 = extended env1 (z, assume (mem (Var k') points))
              val i = reading {hs = #hs env2, values = #values env2, depth = depth + 2} a
              val bound = value_name (value env t)
              val whole = reading_with [(a, i)] env (definiens (definition c))         (* all x k. sum(x, k) = bound --> p *)
              val p = #2 (F.sides i)
              val less = at_most (Var x) bound
              val out = let val h = assume (#2 (F.sides whole)) val g = assume less
                in impI (concl h) (allInI x points (impI less (members (open_def_with [k'] g, fn (hk, e) => impE (allInE (allInE h hx) hk) e)))) end
              val goal = all_in x points (imp less p)
              val back = let val h = assume goal val hk = assume (mem (Var k') points) val e = assume (eq (P.sum (Var x) (Var k')) bound)
                in impI goal (allInI x points (allInI k' points (impI (concl e) (impE (allInE h hx)
                     (close_def_with [k'] less (exInI k' (concl e) hk e)))))) end
            in F.iff_trans (move (fn w => iff (holds w s) (#2 (F.sides whole))) (sym (definition c)) whole) (iffI out back) end
        | Node ("bounded_ex", _, [y, z, t, a]) =>
            let
              val e = definition c
              val i = reading env (definiens e)                                        (* not (all x. x at most t --> not p) *)
              val (x, less, p) = case #2 (F.sides i) of Node (_, _, [Node (_, [x], [_, Node (_, _, [less, Node (_, _, [p])])])]) => (x, less, p) | _ => raise MKTDS "reading"
              val all_ = all_in x points (imp less (neg p))
              val some = ex_in x points (conj less p)
              val out = impI (neg all_) (raa_not some (notE (assume (neg all_)) (allInI x points (impI less (notI p
                          (notE (assume (neg some)) (exInI x (conj less p) (assume (mem (Var x) points)) (andI2 (assume less) (assume p)))))))))
              val back = impI some (notI all_ (members (assume some, fn (hx, th) => notE (impE (allInE (assume all_) hx) (andE1 th)) (andE2 th))))
            in F.iff_trans (move (fn w => iff (holds w s) (neg all_)) (sym e) i) (iffI out back) end
        | Node ("code_exists", _, [y, a]) =>
            let
              val e = definition c
              val i = reading env (definiens e)                                        (* not (all x. not p) *)
              val (x, p) = case #2 (F.sides i) of Node (_, _, [Node (_, [x], [_, Node (_, _, [p])])]) => (x, p) | _ => raise MKTDS "reading"
              val all_ = all_in x points (neg p)
              val some = ex_in x points p
              val out = impI (neg all_) (raa_not some (notE (assume (neg all_)) (allInI x points (notI p
                          (notE (assume (neg some)) (exInI x p (assume (mem (Var x) points)) (assume p)))))))
              val back = impI some (notI all_ (members (assume some, fn (hx, th) => notE (allInE (assume all_) hx) th)))
            in F.iff_trans (move (fn w => iff (holds w s) (neg all_)) (sym e) i) (iffI out back) end
        | Node (f, _, us) =>
            (case List.find (fn (g, _) => g = f) (!atoms) of
               SOME (_, prove) => prove env us
             | NONE => let val e = definition c val th = reading env (definiens e)
                       in move (fn w => iff (holds w s) (#2 (F.sides th))) (sym e) th end)
        | _ => raise MKTDS "reading: no formula"
      end
    (* the reading of a formula with a part whose reading is known *)
    and reading_with known env c =
      case List.find (fn (a, _) => a = c) known of
        SOME (_, th) => th
      | NONE =>
          let val {hs, depth, ...} : environment = env
              val s = assignment_name hs
          in case c of
              Node ("code_forall", _, [y, a]) =>
                let val x = number (depth + 1)
                    val env' = extended env (y, assume (mem (Var x) points))
                in F.iff_trans (renamed_all x (impE (allE s (allInE (allInE holds_universal (is_plain y)) (over [] a))) hs)) (all_iff (x, reading_with known env' a)) end
            | Node ("code_imp", _, [a, b]) =>
                F.iff_trans (impE (allE s (allInE (allInE holds_implication (code_theorem a)) (code_theorem b))) hs) (iff_imp (reading_with known env a, reading_with known env b))
            | _ => reading env c end
    and iff_imp (th1, th2) =
      let val ((p, p'), (q, q')) = (F.sides th1, F.sides th2)
          fun way (p, q, p', q') (f, g) = impI (imp p q) (impI p' (impE g (impE (assume (imp p q)) (impE f (assume p')))))
      in iffI (way (p, q, p', q') (iffE2 th1, iffE1 th2)) (way (p', q', p, q) (iffE1 th1, iffE2 th2)) end
    and renamed_all x th =          (* |- p <-> (all m in points. q(m)), with x for m *)
      let val (p, q) = F.sides th
          val hx = assume (mem (Var x) points)
          val (m, body) = case q of Node (_, [m], [_, body]) => (m, body) | _ => raise MKTDS "renamed_all"
          val q' = all_in x points (put [] (Var x) m body)
          val out = impI q (allInI x points (allInE (assume q) hx))
          val back = impI q' (allInI m points (allInE (assume q') (assume (mem (Var m) points))))
      in F.iff_trans th (iffI out back) end

    val () = add_point_symbol (F.pa_pair_name, "point_pair") 2
    fun point_pair m n = sy "point_pair" [vh, m, n]

    (* ---- induction for a given formula ----
       says env y c t is what c says with t for y. from |- says 0, and for each point m, from |- says m, |- says (next m): |- all m. says m *)
    val no_rows =                                                      (* all sets y. ∅ gives no value to y *)
      let val sy_ = set_ vy
          val u = row zero vy
          val z' = V "@e"
          val empty = allI z' (impI (mem (Var z') u) (raa (mem (Var z') zero) (MKTDSTruthClasses.not_in_empty (A.out_of (assume (mem (Var z') u))))))
          val back = allI z' (impI (mem (Var z') zero) (raa (mem (Var z') u) (MKTDSTruthClasses.not_in_empty (assume (mem (Var z') zero)))))
      in allSetI y (impEs (at [u, zero] extensional) [empty, back]) end
    val none_for_all = close_def_with [y] (assignment zero) (andI2 (is_set [] zero) (allSetI y (move (W.is_value points) (sym (allSetE no_rows (set_ vy))) (W.none_is_value points))))
    (* |- c holds without values <-> c in h, for |- c in codes *)
    fun holds_is_member hc =
      let val e = impEs (allE zero (allInE W.codes_keep hc)) [is_set [] zero, no_rows]
          val u = holds (element hc) zero
          val def = iffI (unfold [] u) (fold [] u)                  (* c holds <-> with_values(c, ∅) in h *)
      in move (fn w => iff u (mem w vh)) e def end
    fun environment_of vs' : environment = List.foldl (fn (p, env) => extended env p) {hs = none_for_all, values = [], depth = 0} vs'
    fun at_depth_0 ({hs, values, ...} : environment) : environment = {hs = hs, values = values, depth = 0}
    fun reading_at env y c hm = reading (at_depth_0 (extended env (y, hm))) c
    fun says env y c hm = #2 (F.sides (reading_at env y c hm))
    fun induction env (y, c) base step =
      let
        val s = assignment_name (#hs env)
        val m = fresh ()
        val hm = assume (mem (Var m) points)
        val at_m = reading_at env y c hm
        val hn = allInE P.next_point hm
        val at_n = reading_at env y c hn
        val base' = impE (iffE2 (reading_at env y c P.zero_point)) base
        val ih = assume (holds c (update s y (Var m)))
        val step' = allInI m points (impI (concl ih) (impE (iffE2 at_n) (step (hm, impE (iffE1 at_m) ih))))
        val th = impE (impE (allE s (allInE (allInE point_induction (is_plain y)) (over [] c))) (#hs env)) base'
        (* the bound variable of the theorem has another name *)
        val premise = case concl th of Node (_, _, [p, _]) => p | _ => raise MKTDS "induction"
        val m' = case premise of Node (_, [m'], _) => m' | _ => raise MKTDS "induction"
        val hm' = assume (mem (Var m') points)
      in allInI m points (impE (iffE1 at_m) (allInE (impE th (allInI m' points (allInE step' hm'))) hm)) end
  end
end;
