(* program/mktds/mktds_invariant_terms.ML: terms of a complete extension, nonstandard ones included: each has one value, which does not depend on absent
   variables, and a term put for a variable counts as its value. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_invariant_statements.ML.dev.md.

   All theorems follow by induction along the rules for the judgement "s is a term" (by_terms). *)
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_term_values.ML";
use "mktds/mktds_invariant_assignments.ML";
structure MKTDSInvariantTerms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure TV = MKTDSExtensionTermValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionSubstitution
         MKTDSExtensionNumerals MKTDSExtensionSets MKTDSExtensionAssignments MKTDSInvariantAssignments
    val names_ as [e, f, y, m, w, v, s, t, r, a, b, p, q] = List.map V ["e'", "f'", "y'", "m'", "w'", "v'", "s'", "t'", "r'", "a'", "b'", "p'", "q'"]
    val [ve, vf, vy, vm, vw, vv, vs, vt, vr, va, vb, vp, vq] = List.map Var names_
    val [he, hf, hy, hm, hw, hv, hs_, ht, hr, ha, hb, hp, hq] = List.map (point_of o Var) names_
    val variable = A.variable
    val place = fn i => variable (List.nth (F.places, i))
    val [x1, x2, x3, x4] = [F.x_, F.y_, F.z_, F.v5]          (* bound variables of the formulas of the inductions *)
    fun all_points_ xs q = List.foldr (fn (x, q) => all_in x points q) q xs
    fun first_and_rest n th = let val ths = parts n th in (hd ths, tl ths) end
  in
    (* ---- "s has the value v at e", as a formula where e is an argument ----
       [WHY] code_evaluates takes the assignment from the variable t_, and the inductions need two assignments. No argument may have t_, a_, b_ or c_. *)
    fun evaluates e s v = sy "evaluatesTo" [vh_, e, s, v]
    fun code_value_at (e, s, v) = sy "code_value_at" [e, s, v]
    val () = define_term ("code_value_at", ["e", "s", "t"],
          A.forall TV.assignment_name (oimp (A.equal (variable TV.assignment_name) (Var (V "e"))) (TV.code_evaluates (Var (V "s")) (Var (V "t")))))
    val () = constructors := !constructors @ ["code_value_at"]
    val () = MKTDSExtensionOpenFormulas.atom "code_value_at" (fn env => fn us => fn th =>
      let
        val (all_, goal) = (#2 (F.sides th), sy "evaluatesTo" (vh_ :: List.map (value_at env) us))
        val u = value_at env (hd us)
        val (h, h') = (assume all_, assume goal)
        val out = impE (allInE h (MKTDSExtensionOpenFormulas.point_of_value env (hd us))) (refl u)
        val hz = new_point ()
        val z = element hz
        val e_ = assume (eq z u)
        val at_z = case goal of Node (g, xs, h0 :: _ :: us) => move (fn x => Node (g, xs, h0 :: x :: us)) (sym e_) h' | _ => raise MKTDS "code_value_at"
      in F.iff_trans th (iffI (impI all_ out) (impI goal (renamed_to all_ (allInI (name_of hz) points (impI (concl e_) at_z))))) end)
    val () = List.app read_once ["code_value_at"]
    fun is_term s = judgement ("says_term", [s])
    fun value_is (e, s, w) = all_in v points (iff (evaluates e s vv) (eq vv w))                  (* s has exactly the value w at e *)
    fun same_values (e, s) (f, t) = all_in v points (iff (evaluates e s vv) (evaluates f t vv))

    (* ---- judgements taken apart ---- *)
    val different_are_apart =
      let
        val c = oneg (A.equal (place 0) (place 1))
        val th = rule_induction ("says_different", List.take (F.places, 2), c) (fn (hxs as [ha, hb], h, ih) =>
              let val e = assume (eq (element ha) (element hb))
              in notI (concl e) (by_rules hxs (bot ()) h (fn {points = ps, premises, equations, ...} =>
                   let val hs = hxs @ ps
                       val e = trans (sym (equation_of equations (element ha))) (trans e (equation_of equations (element hb)))
                       val es = solve hs e                               (* Clash for the rules with 0 and 1 *)
                       fun apart (less_, true_) = case concl true_ of
                           Node (_, _, [_, Node ("point_says_different", _, [_, u, v])]) => SOME (ih (List.map (point hs) [u, v], less_, true_)) | _ => NONE
                   in by (List.mapPartial apart premises @ es) (bot ()) end)) end
            | _ => raise MKTDS "different_are_apart")
      in all_points [a, b] (at_points th [ha, hb]) end
    fun true_ones premises = List.map #2 premises
    fun app a b = symbol "code_app" [a, b]
    (* also: the parts are trees *)
    val absent_parts =
      let val h = assume (absent vy (app va vb))
          val goal = conjs [absent vy va, absent vy vb, tree va, tree vb]
      in all_points [y, a, b] (impI (concl h) (by_rules [hy, ha, hb] goal h (fn {premises, ...} => by (true_ones premises) goal))) end
    val absent_in_application =
      let val h = assume (absent vy (app va vb)) val th = impE (at_points absent_parts [hy, ha, hb]) h
      in all_points [y, a, b] (impI (concl h) (by [th] (conj (absent vy va) (absent vy vb)))) end
    val put_in_application =
      let
        val h = assume (puts (vt, app va vb, vy, vr))
        val body = conjs [eq vt (app vp vq), puts (vp, va, vy, vr), puts (vq, vb, vy, vr)]
        val goal = somes_ [p, q] body
        val hs = [ht, ha, hb, hy, hr]
        fun found hp hq ths = intro_ goal [hp, hq] (fn g => by ths g)
        val th = by_rules hs goal h (fn {rule, points = ps, premises, equations} =>
          let val ths = true_ones premises in case rule of
              "put_absent" =>
                let val th = impE (at_points absent_parts [hy, ha, hb]) (valOf (known ths (absent vy (app va vb))))
                    val ths = parts 4 th @ ths
                in found ha hb (equation_of equations vt :: List.map (fn u => use_rule "put_absent" hs ths (puts (u, u, vy, vr))) [va, vb]) end
            | _ => case definiens (equation_of equations vt) of
                Node (_, _, [_, u1, u2]) => found (point (hs @ ps) u1) (point (hs @ ps) u2) (equation_of equations vt :: ths) | _ => raise MKTDS "put_in_application" end)
      in all_points [t, a, b, y, r] (impI (concl h) th) end
    val put_in_constant =
      let val c = symbol "code_const" [va]
          val h = assume (puts (vt, c, vy, vr))
          val th = by_rules [ht, ha, hy, hr] (eq vt c) h (fn {equations, ...} => equation_of equations vt)
      in all_points [t, a, y, r] (impI (concl h) th) end
    val put_in_variable =                  (* the variable is y, or y is absent *)
      let val c = symbol "code_var" [va]
          val h = assume (puts (vt, c, vy, vr))
          val goal = disj (conj (eq va vy) (eq vt vr)) (conj (absent vy c) (eq vt c))
          val th = by_rules [ht, ha, hy, hr] goal h (fn {equations, premises, ...} => by (equations @ List.map sym equations @ true_ones premises) goal)
      in all_points [t, a, y, r] (impI (concl h) th) end
    (* the same for a symbol f of n places that is made by applications of signs: pa_succ, pa_eq, code_imp, ... *)
    fun absent_leaves hs th = case arguments_of th of       (* |- y is absent from each variable of the term *)
        [_, Var _] => [th]
      | [y, Node ("point_code_app", _, [_, u1, u2])] =>
          let val both = impE (at_points absent_in_application (List.map (point hs) [y, u1, u2])) th in absent_leaves hs (andE1 both) @ absent_leaves hs (andE2 both) end
      | [_, Node ("point_code_const", _, _)] => []
      | [y, u] => absent_leaves hs (move (absent y) (R.definition u) th)
      | _ => raise MKTDS "absent_leaves"
    fun arguments n = List.take (List.map (fn i => V ("a" ^ Int.toString i)) (List.tabulate (6, fn i => i + 1)), n)
    fun absent_in_symbol f n =             (* all y a1 ... y is absent from f(a1, ...) --> y is absent from a1 and ... *)
      let val xs = arguments n val us = List.map Var xs
          val h = assume (absent vy (symbol f us))
          val ths = absent_leaves (hy :: List.map (point_of o Var) xs) h
      in all_points (y :: xs) (impI (concl h) (by ths (conjs (List.map (absent vy) us)))) end
    (* use gets |- t = the term with the parts substituted, and |- the substitutions for its variables, from left to right *)
    fun put_leaves hs th use = case arguments_of th of
        [t, Var _, _, _] => use hs (refl t) [th]
      | [t, Node ("point_code_app", _, [_, u1, u2]), y, r] =>
          with_points_ 2 (impE (at_points put_in_application (List.map (point hs) [t, u1, u2, y, r])) th) (fn hs' => fn th =>
            let val hs = hs' @ hs val (e, h1, h2) = (andE1 th, andE1 (andE2 th), andE2 (andE2 th))
            in put_leaves hs h1 (fn hs => fn e1 => fn ths1 => put_leaves hs h2 (fn hs => fn e2 => fn ths2 =>
                 use hs (trans e (trans (cong (fn x => app x (left_side e2)) e1) (cong (app (right_side e1)) e2))) (ths1 @ ths2))) end)
      | [t, Node ("point_code_const", _, [_, c]), y, r] => use hs (impE (at_points put_in_constant (List.map (point hs) [t, c, y, r])) th) []
      | [t, u, y, r] =>
          let val d = R.definition u
          in put_leaves hs (move (fn x => puts (t, x, y, r)) d th) (fn hs => fn e => fn ths =>
               case u of
                 Node (f, xs, h0 :: _) =>
                   let val d' = R.definition (Node (f, xs, h0 :: List.map (fn th => hd (arguments_of th)) ths)) in use hs (trans e (sym d')) ths end
               | _ => raise MKTDS "put_leaves") end
      | _ => raise MKTDS "put_leaves"
    fun put_in_symbol f n =                (* all t y r a1 ... t is f(a1, ...) with r for y --> some b1 ... t = f(b1, ...), and each b is a with r for y *)
      let val xs = arguments n val us = List.map Var xs
          val ys = List.take (List.map (fn i => V ("b" ^ Int.toString i)) (List.tabulate (6, fn i => i + 1)), n)
          val h = assume (puts (vt, symbol f us, vy, vr))
          val goal = somes_ ys (conjs (eq vt (symbol f (List.map Var ys)) :: ListPair.map (fn (b, a) => puts (Var b, a, vy, vr)) (ys, us)))
          val hs = ht :: hy :: hr :: List.map (point_of o Var) xs
          val th = put_leaves hs h (fn hs => fn e => fn ths =>
                intro_ goal (List.map (fn th => point hs (hd (arguments_of th))) ths) (fn g => renamed_to g (andIs (e :: ths))))
      in all_points (t :: y :: r :: xs) (impI (concl h) th) end

    (* ---- the values of f(a1, ...) come from those of its parts ----
       The names of symbols and rules, the number of places, the symbol for the values, and the theorems of MKTDSExtensionTermValues. *)
    type symbol_of_terms = {f : string, rule : string, n : int, value : expr list -> expr, has : thm, of_ : thm, put : thm, absent : thm}
    val symbols_of_terms : symbol_of_terms list =
      let fun entry (f, rule, n, value, has, of_) = {f = f, rule = rule, n = n, value = value, has = has, of_ = of_, put = put_in_symbol f n, absent = absent_in_symbol f n}
          fun two g = fn [x, y] => g x y | _ => raise MKTDS "symbols_of_terms"
      in [entry ("pa_succ", "term_successor", 1, next o hd, TV.next_has_value, TV.value_of_next),
          entry ("pa_plus", "term_sum", 2, two sum, TV.sum_has_value, TV.value_of_sum),
          entry ("pa_times", "term_product", 2, two product, TV.product_has_value, TV.value_of_product)] end
    (* |- f(a1, ...) has the same values at e as f(b1, ...) at f, from |- this of the parts; hs: the points a1, ..., b1, ... *)
    fun same_values_at ({f = g, n, has, of_, ...} : symbol_of_terms) (he, has_) (hf, hbs) sames =
      let
        fun way (he, has_) (hf, hbs) flip =
          let val h = assume (evaluates (element he) (symbol g (List.map element has_)) vv)
          in impI (concl h) (with_points_ n (impE (at_points of_ (he :: has_ @ [hv])) h) (fn hms => fn th =>
               let val (e_, ths) = first_and_rest (n + 1) th
                   val ths = ListPair.map (fn (same, (hm, th)) => impE (flip (allInE same hm)) th) (sames, ListPair.zip (hms, ths))
                   val args = List.concat (ListPair.map (fn (h, h') => [h, h']) (hbs, hms))
               in move (evaluates (element hf) (symbol g (List.map element hbs))) (sym e_) (impEs (at_points has (hf :: args)) ths) end)) end
      in allInI v points (iffI (way (he, has_) (hf, hbs) iffE1) (way (hf, hbs) (he, has_) iffE2)) end
    (* |- f(a1, ...) has exactly the value g(m1, ...) at e, from |- a1 has exactly the value m1 *)
    fun one_value_at ({f = g, n, value, has, of_, ...} : symbol_of_terms) (he, has_) hms ones =
      let
        val m = value (List.map element hms)
        val s = symbol g (List.map element has_)
        val h = assume (evaluates (element he) s vv)
        val out = with_points_ n (impE (at_points of_ (he :: has_ @ [hv])) h) (fn hms' => fn th =>
              let val (e_, ths) = first_and_rest (n + 1) th
                  val es = ListPair.map (fn (one, (hm, th)) => impE (iffE1 (allInE one hm)) th) (ones, ListPair.zip (hms', ths))
                  fun go _ [] th = th
                    | go done (e :: more) th = go (done @ [right_side e]) more (move (fn x => eq vv (value (done @ x :: List.map left_side more))) e th)
              in go [] es e_ end)
        val args = List.concat (ListPair.map (fn (h, h') => [h, h']) (has_, hms))
        val own = impEs (at_points has (he :: args)) (ListPair.map (fn (one, hm) => impE (iffE2 (allInE one hm)) (refl (element hm))) (ones, hms))
        val e_ = assume (eq vv m)
      in allInI v points (iffI (impI (concl h) out) (impI (concl e_) (move (evaluates (element he) s) (sym e_) own))) end
    val variable_values =                  (* the values of a variable are what e gives to it *)
      let val u = symbol "code_var" [va]
          val h = assume (evaluates ve u vv) val h' = assume (assigns ve va vv)
          val out = with_points_ 1 (impE (at_points TV.value_of_variable [he, ha, hv]) h) (fn _ => fn th => move (assigns ve va) (sym (andE1 th)) (andE2 th))
      in all_points [e, a, v] (iffI (impI (concl h) out) (impI (concl h') (impE (at_points TV.variable_has_value [he, ha, hv]) h'))) end
    val zero_is_value =
      let val h = assume (evaluates ve zero_code vv) val e_ = assume (eq vv zero_)
      in all_points [e, v] (iffI (impI (concl h) (impE (at_points TV.value_of_zero [he, hv]) h))
           (impI (concl e_) (move (evaluates ve zero_code) (sym e_) (at_points TV.zero_has_value [he])))) end

    (* ---- induction along the terms ----
       |- all s. s is a term --> says s, where the formula c says this of its variable v0. variable_, zero_, others prove it for the terms of each form;
       they get the points of the parts, |- the term is a term, and |- says of each part. *)
    fun by_terms c says {variable_, zero_, others} =
      let val th = rule_induction ("says_term", List.take (F.places, 1), c) (fn ([hs], h, ih) =>
            by_rules [hs] (says (element hs)) h (fn {rule, points = ps, premises, equations} =>
              let
                val e_ = equation_of equations (element hs)
                val u = right_side e_
                val h = move is_term e_ h
                val args = case u of Node (_, _, _ :: us) => List.map (point (hs :: ps)) us | _ => raise MKTDS "by_terms"
                fun part ha = case List.find (fn (_, t) => concl t = is_term (element ha)) premises of
                    SOME (less_, t) => renamed_to (says (element ha)) (ih ([ha], less_, t)) | NONE => raise MKTDS "by_terms: no premise"
                val th = case List.find (fn d : symbol_of_terms => #rule d = rule) symbols_of_terms of
                    SOME d => others d args h (List.map part args)
                  | NONE => if rule = "term_variable" then variable_ (hd args) h else zero_ h
              in move says (sym e_) th end)
            | _ => raise MKTDS "by_terms")
      in all_points [s] (renamed_to (imp (is_term vs) (says vs)) (at_points th [hs_])) end
    fun code_values (e, s) (f, t) = A.forall x4 (code_iff (code_value_at (e, s, variable x4)) (code_value_at (f, t, variable x4)))
    val [c1, c2, c3, c4] = List.map variable [x1, x2, x3, x4]
    val terms_have_values =
      let
        val h = assume (functional ve)
        fun one u = ex_in w points (value_is (ve, u, vw))
        fun says u = all_points_ [e] (imp (concl h) (one u))
        fun shut u th = all_points [e] (impI (concl h) th)
        val c = A.forall x1 (oimp (code_functional c1) (R.exists x3 (A.forall x4 (code_iff (code_value_at (c1, place 0, c4)) (A.equal c4 c3)))))
        fun variable_ hy _ =
          let val u = symbol "code_var" [element hy]
          in shut u (cut_members (impE (at_points functional_gives [he, hy]) h, fn (hm, th) =>
               some_member (one u) hm (allInI v points (F.iff_trans (at_points variable_values [he, hy, hv]) (allInE th hv))))) end
        fun others (d : symbol_of_terms) args _ ths =
          let val u = symbol (#f d) (List.map element args)
              fun go [] hms ones = some_member (one u) (point hms (#value d (List.map element hms))) (one_value_at d (he, args) hms ones)
                | go (th :: more) hms ones = cut_members (impE (at_points th [he]) h, fn (hm, th) => go more (hms @ [hm]) (ones @ [th]))
          in shut u (go ths [] []) end
        val th = by_terms c says {variable_ = variable_, zero_ = fn _ => shut zero_code (some_member (one zero_code) zero_point (allInI v points (at_points zero_is_value [he, hv]))), others = others}
        val ht = assume (is_term vs)
      in all_points [e, s] (impIs [concl h, concl ht] (impE (at_points (impE (at_points th [hs_]) ht) [he]) h)) end
    val value_is_one =                     (* a value of a term is its only one *)
      let val hs = [assume (functional ve), assume (is_term vs)]
          val h = assume (evaluates ve vs vw)
          val th = cut_members (impEs (at_points terms_have_values [he, hs_]) hs, fn (hm, all_) =>
                let val e_ = impE (iffE1 (allInE all_ hw)) h
                in renamed_to (value_is (ve, vs, vw)) (move (fn x => value_is (ve, vs, x)) (sym e_) all_) end)
      in all_points [e, s, w] (impIs (List.map concl (hs @ [h])) th) end

    (* e and f give the same to the variables of the term s, so s has the same values at both. given_ s says why, for all xs, and c is this as a formula;
       at_variable proves it for a variable, and below gives given_ for the parts of s. *)
    fun terms_with_same_values xs (c, given_) at_variable below =
      let
        val hxs = List.map (point_of o Var) xs
        fun says u = all_points_ xs (imps (given_ u) (same_values (ve, u) (vf, u)))
        fun shut u prove = all_points xs (impIs (given_ u) (prove (List.map assume (given_ u))))
        fun variable_ hy _ =
          let val u = symbol "code_var" [element hy]
          in shut u (fn hs => allInI v points (F.iff_trans (at_points variable_values [he, hy, hv]) (F.iff_trans (at_variable hy hs) (symmetric_iff (at_points variable_values [hf, hy, hv]))))) end
        fun zero_ _ = shut zero_code (fn _ => allInI v points (F.iff_trans (at_points zero_is_value [he, hv]) (symmetric_iff (at_points zero_is_value [hf, hv]))))
        fun others (d : symbol_of_terms) args _ ths = shut (symbol (#f d) (List.map element args)) (fn hs =>
              same_values_at d (he, args) (hf, args) (ListPair.map (fn (th, hs) => impEs (at_points th hxs) hs) (ths, below d args hs)))
        val th = by_terms c says {variable_ = variable_, zero_ = zero_, others = others}
        val ht = assume (is_term vs)
      in (hxs, impE (at_points th [hs_]) ht) end
    val h_agree = assume (agree_outside (ve, vf, vy))
    val h_same = assume (same_assignment (ve, vf))
    val ht_ = assume (is_term vs)
    val terms_agree =
      let
        val c = A.forall x1 (A.forall x2 (A.forall x3 (oimp (code_agree_outside (c1, c2, c3)) (oimp (code_truth (number "says_absent" [c3, place 0]))
                  (code_values (c1, place 0) (c2, place 0))))))
        fun given_ u = [concl h_agree, absent vy u]
        fun at_variable hz [agree, h] =
              let val u = symbol "code_var" [element hz]
                  val no = by_rules [hy, hz] (neg (eq vy (element hz))) h (fn {premises, ...} =>
                        impE (at_points different_are_apart [hy, hz]) (valOf (known (true_ones premises) (judgement ("says_different", [vy, element hz])))))
                  val no' = let val e_ = eq (element hz) vy in notI e_ (notE no (sym (assume e_))) end
              in impEs (at_points agree_outside_at [he, hf, hy, hz, hv]) [agree, no'] end
          | at_variable _ _ = raise MKTDS "terms_agree"
        fun below (d : symbol_of_terms) args [agree, h] = List.map (fn th => [agree, th]) (parts (#n d) (impE (at_points (#absent d) (hy :: args)) h))
          | below _ _ _ = raise MKTDS "terms_agree"
        val (hxs, th) = terms_with_same_values [e, f, y] (c, given_) at_variable below
        val h = assume (absent vy vs)
      in all_points [e, f, y, s, v] (impIs [concl h_agree, concl ht_, concl h] (allInE (impEs (at_points th hxs) [h_agree, h]) hv)) end
    val terms_same =
      let
        val c = A.forall x1 (A.forall x2 (oimp (code_same_assignment (c1, c2)) (code_values (c1, place 0) (c2, place 0))))
        val (hxs, th) = terms_with_same_values [e, f] (c, fn _ => [concl h_same])
              (fn hz => fn hs => impE (at_points same_assignment_at [he, hf, hz, hv]) (hd hs)) (fn _ => fn args => fn hs => List.map (fn _ => hs) args)
      in all_points [e, f, s, v] (impIs [concl h_same, concl ht_] (allInE (impE (at_points th hxs) h_same) hv)) end

    (* ---- a term r put for the variable y ----
       t is s with r for y; f gives to y the values of r at e. *)
    val h_put = assume (puts (vt, vs, vy, vr))
    fun gives_values_of (e, r) (f, y) = all_in v points (iff (evaluates e r vv) (assigns f y vv))
    val put_term_same_values =
      let
        val xs = [t, y, r, e, f]
        val hxs = List.map (point_of o Var) xs
        val h_gives = assume (gives_values_of (ve, vr) (vf, vy))
        fun given_ u = [puts (vt, u, vy, vr), concl h_agree, concl h_gives]
        fun says u = all_points_ xs (imps (given_ u) (same_values (ve, vt) (vf, u)))
        fun shut u prove = all_points xs (impIs (given_ u) (prove (assume (hd (given_ u)))))
        val [p1, p2, p3] = List.map place [1, 2, 3]
        val c = A.forall (List.nth (F.places, 1)) (A.forall (List.nth (F.places, 2)) (A.forall (List.nth (F.places, 3)) (A.forall x1 (A.forall x2
                  (oimp (code_truth (number "says_substitution" [p1, place 0, p2, p3])) (oimp (code_agree_outside (c1, c2, p2))
                    (oimp (A.forall x4 (code_iff (code_value_at (c1, p3, c4)) (code_assigns c2 p2 c4))) (code_values (c1, p1) (c2, place 0)))))))))
        fun variable_ hz h_term =
          let val u = symbol "code_var" [element hz]
          in shut u (fn h => orE2 (impE (at_points put_in_variable [ht, hz, hy, hr]) h)
               (let val both = assume (conj (eq (element hz) vy) (eq vt vr))
                    val i = F.iff_trans (allInE h_gives hv) (symmetric_iff (at_points variable_values [hf, hy, hv]))
                    val i = move (fn x => iff (evaluates ve x vv) (evaluates vf (symbol "code_var" [vy]) vv)) (sym (andE2 both)) i
                in allInI v points (move (fn x => iff (evaluates ve vt vv) (evaluates vf (symbol "code_var" [x]) vv)) (sym (andE1 both)) i) end)
               (let val both = assume (conj (absent vy u) (eq vt u))
                    val i = impEs (at_points terms_agree [he, hf, hy, point [hz] u, hv]) [h_agree, h_term, andE1 both]
                in allInI v points (move (fn x => iff (evaluates ve x vv) (evaluates vf u vv)) (sym (andE2 both)) i) end)) end
        fun zero_ _ = shut zero_code (fn h =>
              let val e_ = put_leaves hxs h (fn _ => fn e_ => fn _ => e_)
                  val i = F.iff_trans (at_points zero_is_value [he, hv]) (symmetric_iff (at_points zero_is_value [hf, hv]))
              in allInI v points (move (fn x => iff (evaluates ve x vv) (evaluates vf zero_code vv)) (sym e_) i) end)
        fun others (d : symbol_of_terms) args _ ths =
          let val u = symbol (#f d) (List.map element args) val n = #n d
          in shut u (fn h => with_points_ n (impE (at_points (#put d) (ht :: hy :: hr :: args)) h) (fn hbs => fn th =>
               let val (e_, puts_) = first_and_rest (n + 1) th
                   val sames = ListPair.map (fn (th, (hb, h)) => impEs (at_points th [hb, hy, hr, he, hf]) [h, h_agree, h_gives]) (ths, ListPair.zip (hbs, puts_))
               in move (fn x => same_values (ve, x) (vf, u)) (sym e_) (same_values_at d (he, hbs) (hf, args) sames) end)) end
        val th = by_terms c says {variable_ = variable_, zero_ = zero_, others = others}
        val th = impEs (at_points (impE (at_points th [hs_]) ht_) hxs) [h_put, h_agree, h_gives]
      in all_points [t, s, y, r, e, f, v] (impIs (List.map concl [h_put, ht_, h_agree, h_gives]) (allInE th hv)) end
    val put_term_values =                  (* the same, where f gives to y exactly the only value w of r *)
      let
        val hs = List.map assume [value_is (ve, vr, vw), gives (vf, vy, vw)]
        val i = renamed_to (gives_values_of (ve, vr) (vf, vy)) (allInI v points (F.iff_trans (allInE (hd hs) hv) (symmetric_iff (allInE (List.last hs) hv))))
      in all_points [t, s, y, r, e, f, w, v] (impIs (List.map concl [h_put, ht_, hd hs, h_agree, List.last hs])
           (impEs (at_points put_term_same_values [ht, hs_, hy, hr, he, hf, hv]) [h_put, ht_, h_agree, i])) end
    val put_term_at_value =                (* the same, where e gives one value to each name, r is a term and w is a value of r *)
      let
        val hs = List.map assume [is_term vr, functional ve, evaluates ve vr vw]
        val h_gives = assume (gives (vf, vy, vw))
        val one = impEs (at_points value_is_one [he, hr, hw]) [List.nth (hs, 1), hd hs, List.last hs]
      in all_points [t, s, y, r, e, f, w, v] (impIs (List.map concl ([h_put, ht_] @ hs @ [h_agree, h_gives]))
           (impEs (at_points put_term_values [ht, hs_, hy, hr, he, hf, hw, hv]) [h_put, ht_, one, h_agree, h_gives])) end
    val put_term_is_term =
      let
        val xs = [t, y, r]
        val hxs = [ht, hy, hr]
        val hr_term = assume (is_term vr)
        fun given_ u = [puts (vt, u, vy, vr), concl hr_term]
        fun says u = all_points_ xs (imps (given_ u) (is_term vt))
        fun shut u prove = all_points xs (impIs (given_ u) (prove (assume (hd (given_ u)))))
        val [p1, p2, p3] = List.map place [1, 2, 3]
        fun code_term u = code_truth (number "says_term" [u])
        val c = A.forall (List.nth (F.places, 1)) (A.forall (List.nth (F.places, 2)) (A.forall (List.nth (F.places, 3))
                  (oimp (code_truth (number "says_substitution" [p1, place 0, p2, p3])) (oimp (code_term p3) (code_term p1)))))
        fun variable_ hz h_term = shut (symbol "code_var" [element hz]) (fn h => orE2 (impE (at_points put_in_variable [ht, hz, hy, hr]) h)
              (move is_term (sym (andE2 (assume (conj (eq (element hz) vy) (eq vt vr))))) hr_term)
              (move is_term (sym (andE2 (assume (conj (absent vy (symbol "code_var" [element hz])) (eq vt (symbol "code_var" [element hz])))))) h_term))
        fun zero_ h_term = shut zero_code (fn h => move is_term (sym (put_leaves hxs h (fn _ => fn e_ => fn _ => e_))) h_term)
        fun others (d : symbol_of_terms) args _ ths = shut (symbol (#f d) (List.map element args)) (fn h =>
              with_points_ (#n d) (impE (at_points (#put d) (ht :: hy :: hr :: args)) h) (fn hbs => fn th =>
                let val (e_, puts_) = first_and_rest (#n d + 1) th
                    val terms_ = ListPair.map (fn (th, (hb, h)) => impEs (at_points th [hb, hy, hr]) [h, hr_term]) (ths, ListPair.zip (hbs, puts_))
                    val trees_ = List.map (fn h => hd (trees_of_put (hbs @ hxs @ args) h)) puts_
                in move is_term (sym e_) (use_rule (#rule d) hbs (terms_ @ trees_) (is_term (symbol (#f d) (List.map element hbs)))) end))
        val th = by_terms c says {variable_ = variable_, zero_ = zero_, others = others}
      in all_points [t, s, y, r] (impIs [concl h_put, concl ht_, concl hr_term] (impEs (at_points (impE (at_points th [hs_]) ht_) hxs) [h_put, hr_term])) end
  end
end;
