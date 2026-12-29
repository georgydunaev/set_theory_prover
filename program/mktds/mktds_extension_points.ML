(* program/mktds/mktds_extension_points.ML: the numbers of a complete extension of PA. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   In a complete extension h each term is equal to a parameter. point(h, t) is one such parameter, the same for terms that h makes equal, by
   global choice. So the class points(h) with point_zero, point_next, point_sum and point_product is a model of PA, whose equality is "=". *)
use "mktds/mktds_extension_values.ML";
structure MKTDSExtensionPoints =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure S = MKTDSArithmeticSearch
    structure T = MKTDSTruthClasses
    structure U = MKTDSSubstitutionValues
    structure V' = MKTDSMetalemmaVerifier
    structure Fr = MKTDSFreshNames
    structure X = MKTDSCompleteExtensions
    structure Model = MKTDSArithmeticModel
    val [e, h, m, n, p, q, t, w] = List.map V ["e", "h", "m", "n", "p", "q", "t", "w"]
    val [ve, vh, vm, vn, vp, vq, vt, vw] = List.map Var [e, h, m, n, p, q, t, w]
    val (names, codes, terms, element, shows, pa) = (A.names, V'.codes, A.terms, A.element, E.shows, A.pa)
    val (variable, sub_, forall, equal, succ, plus, times) = (A.variable, A.substitution, A.forall, A.equal, A.succ, A.plus, A.times)
    val parameters = Fr.parameters
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    val set_ = assume o set
    val set_of = A.member_set
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun same_class t u f g =
      let
        val b = V "@e"
        fun way (t, u, f) = let val z = fresh () val h = mem (Var z) t in allI b (allE (Var b) (allI z (impI h (f (assume h))))) end
      in impEs (at [t, u] extensional) [way (t, u, f), way (u, t, g)] end
  in
    (* ---- terms ---- *)
    val terms_are_codes = K.least_induction ("isTermClosed", terms) (fn u => mem u codes)
      let fun one_ f [(_, SOME h)] = S.code [h] (f (element h)) | one_ _ _ = raise MKTDS "terms_are_codes"
          fun two f [(_, SOME h), (_, SOME h')] = S.code [h, h'] (f (element h) (element h')) | two _ _ = raise MKTDS "terms_are_codes"
      in [fn [(h, _)] => S.code [h] (variable (element h)) | _ => raise MKTDS "terms_are_codes", fn _ => S.code [] A.pa_zero, one_ succ, two plus, two times] end
    fun term_code h = allInE terms_are_codes h
    val [ha, hb, hc, hd_] = List.map (fn v => assume (mem v terms)) [va, vb, vc, vd]
    (* |- PA proves s = t --> (context(s) --> context(t)), for terms s and t; hs: |- u in pa_terms for the variables in the context *)
    fun replaced hs (h_s, h_t) context =
      Fr.with_fresh (List.map term_code hs) (fn (hq, ws) =>
        let
          val hq = allInE Fr.parameters_are_names hq
          val q = element hq
          val sets = set_of hq :: List.map set_of hs
          val facts = List.map (fn w => allInE (at_with [set_of hq] [q] Fr.unused_is_absent) w) ws
          fun put u = K.put_with facts [] sets (context u, context (variable q), q, u)
        in E.given sets (A.replacement hq h_s h_t (put (element h_s)) (put (element h_t))) end)
    fun pa_law hs q t = A.in_pa (List.map set_of hs) q t
    val shown = Fr.given_consistency
    (* [WHY] the laws have bound variables of their own, so that terms with a, b and c can be put into them *)
    local
      val [a, b, c] = List.map V ["a_1", "b_1", "c_1"]
      val [va, vb, vc] = List.map Var [a, b, c]
      val [ha, hb, hc] = List.map (fn v => assume (mem v terms)) [va, vb, vc]
    in
    val symmetric_law = shown
      let val q = oimp (equal va vb) (equal vb va)
      in allInI a terms (allInI b terms (pa_law [ha, hb] q (Lam (equal va vb, App (App (Known (replaced [ha, hb] (ha, hb) (fn u => equal u va)), Hyp (equal va vb)),
           Known (A.reflexivity ha)))))) end
    val transitive_law = shown
      let val (p, q) = (equal va vb, equal vb vc)
      in allInI a terms (allInI b terms (allInI c terms (pa_law [ha, hb, hc] (oimp p (oimp q (equal va vc)))
           (Lam (p, Lam (q, App (App (Known (replaced [ha, hb, hc] (hb, hc) (equal va)), Hyp q), Hyp p))))))) end
    fun congruence_law hs (h_s, h_t) f h_f =         (* PA proves s = t --> f(s) = f(t) *)
      let val p = equal (element h_s) (element h_t)
      in pa_law hs (oimp p (equal (f (element h_s)) (f (element h_t))))
           (Lam (p, App (App (Known (replaced hs (h_s, h_t) (fn u => equal (f (element h_s)) (f u))), Hyp p), Known (A.reflexivity h_f)))) end
    val succ_law = shown (allInI a terms (allInI b terms (congruence_law [ha, hb] (ha, hb) succ (A.succ_term ha))))
    fun two_law (f, make) = shown (List.foldr (fn (x, th) => allInI x terms th) (andI2
      (congruence_law [ha, hb, hc] (ha, hb) (fn u => f u vc) (make ha hc)) (congruence_law [ha, hb, hc] (ha, hb) (fn u => f vc u) (make hc ha))) [a, b, c])
    val (plus_law, times_law) = (two_law (plus, A.plus_term), two_law (times, A.times_term))
    end

    (* ---- a complete extension h ---- *)
    val hh = assume (X.complete vh)
    val [h_codes, h_theorems, h_detach, h_no_bot, h_decides, h_instances] = parts 6 (open_def hh)
    fun member c = mem c vh
    fun code_in m = allInE (open_def h_codes) m                                     (* |- c in codes, from |- c in h *)
    fun theorem_in hc th = impE (allInE h_theorems hc) th
    (* |- b in h from |- a --> b in h, |- a in h and |- b in codes *)
    fun detach hb m1 m2 = impEs (allInE (allInE h_detach (code_in m2)) hb) [m1, m2]
    (* |- b in h, from members a1, ..., an of h and |- PA proves a1 --> ... --> an --> b; cs: |- c in codes for the variables *)
    fun follows cs th ms =
      let
        val q = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "follows"
        fun go m [] = m
          | go m (m' :: more) = go (case concl m of
                Node (_, _, [Node ("code_imp", _, [_, b]), _]) => detach (S.code cs b) m m'
              | Node (_, _, [Node ("code_neg", _, [a]), _]) => detach (S.code [] code_bot) (up_to ["code_neg"] (member (oimp a code_bot)) m) m'
              | _ => raise MKTDS "follows") more
      in go (theorem_in (S.code cs q) th) ms end
    fun given_h th = impI (X.complete vh) th
    fun derived cs sets q t ms = follows cs (A.in_pa sets (List.foldr (fn (m, q) => oimp (element m) q) q ms)
      (List.foldr (fn (m, t) => Lam (element m, t)) (t (List.map (Hyp o element) ms)) ms)) ms
    fun contradiction goal m no = raa goal (notE h_no_bot (detach (S.code [] code_bot) (up_to ["code_neg"] (member (oimp (element m) code_bot)) no) m))

    (* ---- each term is equal to a parameter ---- *)
    fun has_point u = ex_in p parameters (member (equal u (variable vp)))
    val terms_have_parameters =
      let
        val c = term_code ha
      in allInI a terms (Fr.with_fresh [c] (fn (hq, ws) =>
        let
          val hq = allInE Fr.parameters_are_names hq
          val q = element hq
          val sets = [set_of hq, set_of ha]
          val facts = [allInE (at_with [set_of hq] [q] Fr.unused_is_absent) (hd ws)]
          fun d u = oimp (equal va u) code_bot
          fun put sets u = E.given sets (K.put_with facts [] sets (d u, d (variable q), q, u))
          val whole = forall q (d (variable q))
          val refuted = A.in_pa sets (oneg whole) (Lam (whole, App (App (Known (A.proved (A.instantiation_member hq ha (put sets va))), Hyp whole), Known (A.reflexivity ha))))
          val cs = [c, hq]
          val hw = S.code cs whole
          val hd' = S.code cs (d (variable q))
          val cases = allInE (allInE h_instances hq) hd'
          val inside = theorem_in (S.code cs (oneg whole)) refuted
          val goal = has_point va
          fun instance_ th = members (open_def th, fn (hp, th) => obtain th (fn (e', th) =>
            let
              val p' = element hp
              val hp_ = allInE Fr.parameters_are_names hp
              val sets = set_of hp_ :: sets
              val own = d (variable p')
              val same = impEs (at_with (List.map (is_set sets) [q, variable p'] @ sets) [q, variable p', own, d (variable q), Var e'] U.substitution_is_unique) [put sets (variable p'), andE1 th]
              val m = move (fn w => member (oneg w)) same (andE2 th)
              val hc = S.code [c, hp_] (equal va (variable p'))
              val th = follows [c, hp_] (A.in_pa sets (oimp (oneg own) (equal va (variable p'))) (Classical (equal va (variable p')))) [m]
            in exInI p (member (equal va (variable vp))) hp th end))
        in orE2 cases (contradiction goal (assume (member whole)) inside) (instance_ (assume (sy "refutesAnInstance" [vh, q, d (variable q)]))) end)) end

    (* ---- points ---- *)
    (* |- goal, where the bound variable of "for some" has another name *)
    fun renamed_ex goal th = case goal of Node (_, [x], [_, q]) => members (th, fn (h1, h2) => exInI x q h1 h2) | _ => raise MKTDS "renamed_ex"
    val () = List.app define_term
      [("point_candidates", ["h", "t"], class u (conj (mem vu codes) (ex_in p parameters (conj (eq vu (variable vp)) (member (equal vt vu)))))),
       ("point_of", ["h", "t"], choice (sy "point_candidates" [vh, vt]))]
    fun candidates t = sy "point_candidates" [vh, t]
    fun point t = sy "point_of" [vh, t]
    fun parameter_term hp = A.variable_term (allInE Fr.parameters_are_names hp)
    fun is_point u t = ex_in p parameters (conj (eq u (variable vp)) (member (equal t u)))
    (* symmetric and transitive equality in h; hs: |- s, t, ... in pa_terms *)
    fun turned (h_s, h_t) m = follows (List.map term_code [h_s, h_t]) (allInE (allInE symmetric_law h_s) h_t) [m]
    fun joined (h_s, h_t, h_u) m1 m2 = follows (List.map term_code [h_s, h_t, h_u]) (allInE (allInE (allInE transitive_law h_s) h_t) h_u) [m1, m2]
    val points_are_candidates =                      (* all t in terms. the point of t is a parameter that h makes equal to t *)
      let
        val ht = assume (mem vt terms)
        val w_ = candidates vt
        fun out h' = A.out_of h'
        val set_w = Model.included_in X.codes_are_a_set (close_def_with [y] (sub w_ codes) (allInI y w_ (andE1 (out (assume (mem vy w_))))))
        val chosen = allSetE (axiom "global_choice" none) set_w
        val y' = case concl chosen of Node (_, _, [Node (_, [y'], _), _]) => y' | _ => raise MKTDS "points"
        val some = members (allInE terms_have_parameters ht, fn (hp, m) =>
          let val v = variable (element hp)
              val hv = S.code [allInE Fr.parameters_are_names hp] v
          in exI y' (mem (Var y') w_) v (A.into_class (v, w_) (set_of hv) (fn goal => case goal of
               Node (_, _, [_, Node (_, [p'], [_, q])]) => andI2 hv (exInI p' q hp (andI2 (refl v) m)) | _ => raise MKTDS "points")) end)
        val th = move (fn w => is_point w vt) (sym (unfold [] (point vt))) (renamed_ex (is_point (choice w_) vt) (andE2 (out (impE chosen some))))
      in allInI t terms th end
    fun with_point ht k = members (allInE points_are_candidates ht, fn (hp, th) => k (hp, andE1 th, andE2 th))
    val point_is_term = allInI t terms (with_point (assume (mem vt terms)) (fn (hp, e, _) => move (fn w => mem w terms) (sym e) (parameter_term hp)))
    val point_is_equal = allInI t terms (with_point (assume (mem vt terms)) (fn (_, _, m) => m))              (* t = point(t) in h *)
    val equal_terms_have_one_point =                          (* t, u terms: t = u in h iff point(t) = point(u) *)
      let
        val (ht, hu) = (assume (mem vt terms), assume (mem vu terms))
        val m = assume (member (equal vt vu))
        fun way (h_s, h_t) m hz = A.into_class (element hz, candidates (element h_t)) (set_of hz) (fn goal => case goal of
            Node (_, _, [_, Node (_, [p'], [_, q])]) => let val th = A.out_of hz in members (andE2 th, fn (hp, th') =>
              let val hv = move (fn w => mem w terms) (sym (andE1 th')) (parameter_term hp)
              in andI2 (andE1 th) (exInI p' q hp (andI2 (andE1 th') (joined (h_t, h_s, hv) (turned (h_s, h_t) m) (andE2 th')))) end) end
          | _ => raise MKTDS "equal_terms")
        val same = same_class (candidates vt) (candidates vu) (way (ht, hu) m) (way (hu, ht) (turned (ht, hu) m))
        val forth = trans (unfold [] (point vt)) (trans (cong choice same) (sym (unfold [] (point vu))))
        val e = assume (eq (point vt) (point vu))
        val (h1, h2) = (allInE point_is_term ht, allInE point_is_term hu)
        val m2 = move (fn w => member (equal vu w)) (sym e) (allInE point_is_equal hu)
        val back = joined (ht, h1, hu) (allInE point_is_equal ht) (turned (hu, h1) m2)
      in allInI t terms (allInI u terms (iffI (impI (concl m) forth) (impI (concl e) back))) end
    fun points_equal (h_s, h_t) m = impE (iffE1 (allInE (allInE equal_terms_have_one_point h_s) h_t)) m
    fun equal_in_h (h_s, h_t) e = impE (iffE2 (allInE (allInE equal_terms_have_one_point h_s) h_t)) e
    val point_of_point = allInI t terms (let val ht = assume (mem vt terms) val h1 = allInE point_is_term ht
      in sym (points_equal (ht, h1) (allInE point_is_equal ht)) end)

    val () = define_term ("points", ["h"], class x (conj (ex_in p parameters (eq vx (variable vp))) (eq (point vx) vx)))
    val points = sy "points" [vh]
    val point_in = allInI t terms (let val ht = assume (mem vt terms) val u = point vt
      in A.into_class (u, points) (set_of (allInE point_is_term ht)) (fn goal => case goal of
           Node (_, _, [Node (_, [p'], [_, q]), _]) => andI2 (with_point ht (fn (hp, e, _) => exInI p' q hp e)) (allInE point_of_point ht)
         | _ => raise MKTDS "point_in") end)
    val points_are_terms = allInI x points (members (andE1 (A.out_of (assume (mem vx points))), fn (hp, e) => move (fn w => mem w terms) (sym e) (parameter_term hp)))
    fun term_of hm = allInE points_are_terms hm
    fun own_point hm = andE2 (A.out_of hm)                                              (* |- point(m) = m, for m in points *)

    (* ---- 0, S, + and * on points ---- *)
    val () = List.app define_term
      [("point_zero", ["h"], point A.pa_zero), ("point_next", ["h", "m"], point (succ vm)),
       ("point_sum", ["h", "m", "n"], point (plus vm vn)), ("point_product", ["h", "m", "n"], point (times vm vn))]
    val zero_ = sy "point_zero" [vh]
    fun next m = sy "point_next" [vh, m]
    fun sum m n = sy "point_sum" [vh, m, n]
    fun product m n = sy "point_product" [vh, m, n]
    fun is_def u = unfold [] u                    (* |- next(m) = point(S(m)), and so for the others *)
    fun folded u th = move (fn w => mem w points) (sym (is_def u)) th
    val [hm, hn] = List.map (fn v => assume (mem v points)) [vm, vn]
    val [tm, tn] = List.map term_of [hm, hn]
    val zero_point = folded zero_ (allInE point_in A.zero_term)
    val next_point = allInI m points (folded (next vm) (allInE point_in (A.succ_term tm)))
    val sum_point = allInI m points (allInI n points (folded (sum vm vn) (allInE point_in (A.plus_term tm tn))))
    val product_point = allInI m points (allInI n points (folded (product vm vn) (allInE point_in (A.times_term tm tn))))
    (* the point of S(t), t + u and t * u, from the points of t and u *)
    val point_of_succ =
      let val h1 = allInE point_is_term ha
      in allInI a terms (trans (points_equal (A.succ_term ha, A.succ_term h1)
           (follows [term_code ha, term_code h1] (allInE (allInE succ_law ha) h1) [allInE point_is_equal ha])) (sym (is_def (next (point va))))) end
    fun point_of_two (f, make, law, f') =
      let
        val (h1, h2) = (allInE point_is_term ha, allInE point_is_term hb)
        val cs = List.map term_code [ha, hb, h1, h2]
        val e1 = follows cs (andE1 (allInE (allInE (allInE law ha) h1) hb)) [allInE point_is_equal ha]
        val e2 = follows cs (andE2 (allInE (allInE (allInE law hb) h2) h1)) [allInE point_is_equal hb]
        val m = joined (make ha hb, make h1 hb, make h1 h2) e1 e2
      in allInI a terms (allInI b terms (trans (points_equal (make ha hb, make h1 h2) m) (sym (is_def (f' (point va) (point vb)))))) end
    val point_of_sum = point_of_two (plus, A.plus_term, plus_law, sum)
    val point_of_product = point_of_two (times, A.times_term, times_law, product)
    (* |- the point of the term u, in point_zero, next, sum and product of the points of its parts; known: |- point(t) = t' for parts t *)
    fun point_value known hs u =
      case List.find (fn e => case concl e of Node (_, _, [Node (_, _, [_, t]), _]) => t = u | _ => false) known of
        SOME e => e
      | NONE =>
          let
            fun term u = case List.find (fn h => element h = u) hs of SOME h => h | NONE => (case u of
                Node ("pa_zero", _, _) => A.zero_term | Node ("pa_succ", _, [s]) => A.succ_term (term s)
              | Node ("pa_plus", _, [s, t]) => A.plus_term (term s) (term t) | Node ("pa_times", _, [s, t]) => A.times_term (term s) (term t)
              | _ => raise MKTDS "point_value: no term")
            fun right e = case concl e of Node (_, _, [_, t]) => t | _ => raise MKTDS "right"
            fun two law f (s, t) = let val (e1, e2) = (point_value known hs s, point_value known hs t)
              in trans (allInE (allInE law (term s)) (term t)) (trans (cong (fn w => f w (point t)) e1) (cong (f (right e1)) e2)) end
          in case u of
              Node ("pa_zero", _, _) => sym (is_def zero_)
            | Node ("pa_succ", _, [s]) => trans (allInE point_of_succ (term s)) (cong next (point_value known hs s))
            | Node ("pa_plus", _, [s, t]) => two point_of_sum sum (s, t)
            | Node ("pa_times", _, [s, t]) => two point_of_product product (s, t)
            | _ => refl (point u) end

    (* ---- the axioms for 0, S, + and * ---- *)
    val known = List.map own_point [hm, hn]
    fun value_ u = point_value known [tm, tn] u
    fun axiom_in s = follows [term_code tm, term_code tn] (A.arithmetic s tm tn) []
    fun axiom_zero s = follows [term_code tm] (A.arithmetic s tm A.zero_term) []              (* the axioms that speak of one term only *)
    fun sides m = case concl m of Node (_, _, [Node ("pa_eq", _, [s, t]), _]) => (s, t) | _ => raise MKTDS "sides"
    fun term_ u = case u of
        Node ("pa_zero", _, _) => A.zero_term | Node ("pa_succ", _, [s]) => A.succ_term (term_ s)
      | Node ("pa_plus", _, [s, t]) => A.plus_term (term_ s) (term_ t) | Node ("pa_times", _, [s, t]) => A.times_term (term_ s) (term_ t)
      | _ => if u = vm then tm else if u = vn then tn else raise MKTDS "term_"
    fun equation_of m =
      let val (u, v) = sides m
      in trans (sym (value_ u)) (trans (points_equal (term_ u, term_ v) m) (value_ v)) end
    val sum_zero = allInI m points (equation_of (axiom_zero ("addition_axioms", 0)))
    val sum_next = allInI m points (allInI n points (equation_of (axiom_in ("addition_axioms", 1))))
    val product_zero = allInI m points (equation_of (axiom_zero ("multiplication_axioms", 0)))
    val product_next = allInI m points (allInI n points (equation_of (axiom_in ("multiplication_axioms", 1))))
    val next_not_zero =
      let val e = assume (eq (next vm) zero_)
          val m0 = equal_in_h (A.succ_term tm, A.zero_term) (trans (value_ (succ vm)) (trans e (sym (value_ A.pa_zero))))
      in allInI m points (notI (concl e) (contradiction (bot ()) m0 (axiom_zero ("successor_axioms", 0)))) end
    val next_injective =
      let val e = assume (eq (next vm) (next vn))
          val m0 = equal_in_h (A.succ_term tm, A.succ_term tn) (trans (value_ (succ vm)) (trans e (sym (value_ (succ vn)))))
          val th = follows [term_code tm, term_code tn] (A.arithmetic ("successor_axioms", 1) tm tn) [m0]
      in allInI m points (allInI n points (impI (concl e) (trans (sym (value_ vm)) (trans (points_equal (tm, tn) th) (value_ vn))))) end
  end
end;
