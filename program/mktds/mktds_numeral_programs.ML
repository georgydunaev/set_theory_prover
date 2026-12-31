(* program/mktds/mktds_numeral_programs.ML: programs that calculate with numerals and prove what they calculate. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_decision_programs.ML";
use "mktds/mktds_extension_numeral_sums.ML";
structure MKTDSNumeralPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
  in
    (* ---- closed theorems of PA about numbers ----
       names: for the variables that a theorem binds; no term below uses them *)
    val sentence_names = [F.w_, F.t_, F.u_, F.y_, F.x_, F.c_]
    val [xw, xt, xu, xy, xx, xc] = List.map A.variable sentence_names
    fun first_names n = List.take (sentence_names, n)
    fun forall_all ys c = List.foldr (fn (y, c) => A.forall y c) c ys
    (* |- the sentence is a tree, |- PA proves it; prove as for by_points *)
    fun sentence n c prove =
      let val c = forall_all (first_names n) c
          val (hc, th) = Y.by_points c (fn q => Y.walk n q (fn hs => fn p => Y.given_premises p (fn eqs => fn q => prove (hs, eqs) q)))
      in (MKTDSExtensionReflection.plain_tree hc, th) end
    (* the conclusion is an equation, and the difference of its sides is the sum of the differences of the premises *)
    fun equation n c = sentence n c (fn (hs, eqs) => fn q => Y.ring_goal hs eqs q)
    fun refuted n c absurd_ = sentence n c (fn (hs, eqs) => fn q => Y.not_ q (fn e => absurd_ (hs, eqs @ [e])))
    val sum_zero = equation 1 (equal (plus xw zero_) xw)
    val sum_next = equation 3 (oimp (equal (plus xw xt) xu) (equal (plus xw (succ xt)) (succ xu)))
    val product_zero = equation 1 (equal (times xw zero_) zero_)
    val product_next = equation 4 (oimp (equal (times xw xt) xu) (oimp (equal (plus xu xw) xy) (equal (times xw (succ xt)) xy)))

    (* ---- instances of such a theorem ----
       an argument is a term t of PA: |- t in pa_terms, |- the names above are not free in t, |- the parts of t are sets *)
    type argument = {term : thm, absent : thm list, sets : thm list}
    fun numeral_argument hn : argument = let val cn = E.closed_numeral hn
      in {term = E.term_of cn, absent = List.map (fn y => E.not_free_in (is_set [] y) cn) sentence_names, sets = [member_set hn]} end
    val formula_names = ["code_neg", "code_and", "code_or"] @ A.language
    (* Substitutions and side conditions for formulas with the symbols names: these are opened first, and all other symbols stay as they are.
       opened_by: the opened formula. absent_by: |- x is not free in u, from facts of this kind. put_by: |- e is c with t put for y *)
    fun opened_by names u = case #1 (opened names (eq u u)) of Node (_, _, [_, v]) => v | _ => raise MKTDS "opened_by"
    fun absent_by names facts sets x u =
      E.given sets (up_to names (not_free x u) (#not_free (MKTDSSideConditions.prover (facts @ sets)) x (opened_by names u)))
    fun put_by names facts sets (e, c, y, t) =
      E.given sets (up_to names (A.substitution e c y t) (MKTDSSelectorProofs.substitution_theorem_with (facts, []) sets y (opened_by names t) (opened_by names c)))
    fun put_code y t c = if c = A.variable y then t else case c of Node (f, [], us) => Node (f, [], List.map (put_code y t) us) | _ => c
    (* the derivation of c with the arguments for its outer quantifiers, from a derivation of "for all y1 ... yn, c" *)
    fun instantiated_with put (s, c) (args : argument list) =
      let
        fun go s c [] = s
          | go s (Node ("code_forall", _, [y, body])) ({term, ...} :: more) =
              let val t = element term val e = put_code y t body
              in go (Mp (Ax (A.instantiation_member (F.name_of y) term (put (e, body, y, t))), s)) e more end
          | go _ _ _ = raise MKTDS "instantiated"
      in go s c args end
    fun instantiated_by names sentence_ (args : argument list) =
      instantiated_with (put_by names (List.concat (List.map #absent args)) (List.concat (List.map #sets args))) sentence_ args
    val instantiated = instantiated_by formula_names
    fun detached s js = List.foldl (fn (j, s) => Mp (s, j)) s js

    (* ---- values ----
       a value of the term t is (n, u), where u proves t = n for the numeral n *)
    val [m, n, k, w, t'] = List.map V ["m", "n", "k", "w", "t'"]
    val [vm, vn, vk, vw, vt'] = List.map Var [m, n, k, w, t']
    val [hn, hk] = List.map (fn v => assume (mem v numerals)) [vn, vk]
    val hx = assume (is_tree vx)
    (* w = (n, u), where u proves f(n) for the numeral n; n and u are the names to bind. numeral_result: such a w from the runs of n and u, with
       |- n in numerals and |- u is a proof. with_numeral: use gets these two pairs back from the run of w *)
    fun numeral_and_proof (n, u) (m, x, f) w = ex_in n numerals (ex_in u trees (conj (eq w (pair (Var n) (Var u))) (under m x (f (Var n)) (Var u))))
    fun numeral_result hi names (m, x, f) (rn : run, hn) (r : run, holds) =
      let val rw = both hi rn r val w = result_of rw val (n, u) = names
          fun inner n' u' = conj (eq w (pair n' u')) (under m x (f n') u')
      in (rw, exInI n (ex_in u trees (inner (Var n) (Var u))) hn (exInI u (inner (element hn) (Var u)) (#result r) (andI2 (refl w) holds))) end
    fun with_numeral hi (r : run) h use = members (h, fn (hn, h) => members (h, fn (hu, h) =>
      let val r' = renamed_result (andE1 h) r val two = (tree_of hn, hu)
      in use ((left hi r' two, hn), (right hi r' two, andE2 h)) end))
    val () = List.app define_form
      [("isValueUnder", ["m", "x", "t'", "w"], numeral_and_proof (n, u) (vm, vx, equal vt') vw),
       ("isEvaluable", ["m", "d", "t'"], ex_in k programs (all_in x vd (gives_w vk vx (fn w => sy "isValueUnder" [vm, vx, vt', w]))))]
    fun value_under m x t w = sy "isValueUnder" [m, x, t, w]
    fun evaluable m d t = sy "isEvaluable" [m, d, t]
    fun value_result hi (m, x, t) numeral_ proof_ =
      let val names as (n, u) = (fresh (), fresh ())          (* [WHY] the term t may have the variables n and u *)
          val (rw, th) = numeral_result hi names (m, x, equal t) numeral_ proof_
      in (rw, close_def_with [n, u] (value_under m x t (result_of rw)) th) end
    fun with_value hi r h use = with_numeral hi r (open_def h) use

    (* ---- sums and products ---- *)
    fun with_sentence opened ((tc, th) : thm * thm) use = with_prover opened (tc, th) (fn prover => use (Th prover, element tc))
    fun wrong _ = raise MKTDS "numeral_programs"
    val hm' = assume (mem (Var (V "m'")) numerals) val hv' = assume (is_tree (Var (V "v'")))
    val vm' = element hm' val vv' = element hv'
    fun succ_run hi (rn, hn) = let val h = E.succ_numeral hn in (run_for hi [rn] [] (succ (element hn)), h) end
    (* |- some p in programs. for all x in trees and n, k in numerals, p gives for ((x, n), k) a value of f(n, k) in the context m.
       at_zero: the numeral f(n, 0), from the run of n. next hi place (n, s, m') (js, js'): from the value s of f(n, m'), with the judgement j, the numeral f(n, S(m')) and its proof *)
    val any_context = assume (context vm)
    fun operation f sentences at_zero next =
      let val phi = fn k => value_under vm vx (f vn k)
          fun with_all opened [] use = use [] | with_all opened (s :: ss) use = with_sentence opened s (fn p => with_all opened ss (fn ps => use (p :: ps)))
      in open_context any_context (fn opened => with_all opened sentences (fn provers =>
           let
             fun place hi rs = place_of hi (hd rs) (tl rs) [] opened
             val base = exists_program [hx, hn] [] (tuple [vx, vn]) (phi zero_) (fn (hi, rs as [_, rn]) => (fn done =>
                   derive_in (place hi rs) (instantiated (hd provers) [numeral_argument hn]) (fn j =>
                     done (value_result hi (vm, vx, f vn zero_) (at_zero hi (rn, hn)) (#proof j, #holds j)))) | _ => wrong)
             val ih = assume (phi vm' vv')
             val step = exists_program [hx, hn, hm', hv'] [concl ih] (step_input [hx, hn]) (phi (succ vm')) (fn (hi, [rx, rn, rm, rv]) => (fn done =>
                   with_value hi rv ih (fn ((rs, hs), (ru, h)) =>
                     next opened (tl provers) (place hi [rx, rn, rm, rs]) ((rn, hn), (rm, hm'), (rs, hs))
                       (J (judgement_of [rn, rm, rs] (equal (f vn vm') (element hs)) (ru, h))) (fn (value_, j) =>
                       done (value_result hi (vm, vx, f vn (succ vm')) value_ (#proof j, #holds j))))) | _ => wrong)
           in loop [hx, hn] [] phi base step end)) end
    and judgement_of rs c (r : run, h) = {tree = M.tree (List.map #result rs) c, proof = r, holds = h}
    fun for_contexts th = allI m (impI (concl any_context) th)
    val sum_program = for_contexts (operation plus [sum_zero, sum_next] (fn _ => fn n => n)
      (fn _ => fn [next_] => (fn p => fn (n, m, s) => fn j => fn use =>
          derive_in p (detached (instantiated next_ (List.map (numeral_argument o #2) [n, m, s])) [j]) (fn j => use (succ_run (#hx p) s, j))) | _ => wrong))
    fun given_context h th = impE (allE (set_name h) th) h             (* h: |- isContext(m) *)
    (* the value of f(n, k) from such a program, for the runs of the numerals n and k in the place p; use as for with_value *)
    fun operate p (program_ : thm * thm) (n as (rn, hn), k as (rk, hk)) use =
      let val hi = #hx p
      in run_program hi program_ (both hi (both hi (#x p) rn) rk) [#result (#x p), hn, hk] [] (fn (r, h) => with_value hi r h use) end
    (* a judgement in the place p for a formula made of the results of the runs rs and of the terms of ts *)
    fun knowing rs ({hx, x, known, constants, context} : place) : place = {hx = hx, x = x, known = rs @ known, constants = constants, context = context}
    fun judged (p : place) ts rs c (r, h) = J {tree = M.tree (List.map #result (#x p :: rs) @ ts) c, proof = r, holds = h}
    val product_program = for_contexts (members (given_context any_context sum_program, fn sums =>
      operation times [product_zero, product_next] (fn hi => fn _ => (constant hi (M.tree [] zero_), E.zero_numeral))
        (fn _ => fn [next_] => (fn p => fn (n, m, s) => fn j => fn use =>
            operate p sums (s, n) (fn (d, u) =>
              derive_in (knowing [#1 d] p) (detached (instantiated next_ (List.map (numeral_argument o #2) [n, m, s, d]))
                             [j, judged p [] (List.map #1 [s, n, d]) (equal (plus (element (#2 s)) (element (#2 n))) (element (#2 d))) u]) (fn j => use (d, j)))) | _ => wrong)))

    (* ---- the values of terms ----
       isInnerTerm(t): t is a term of PA without the names of the theorems above, and without z_, which the quantifiers with a bound use *)
    val term_names = sentence_names @ [F.z_]
    val () = define_form ("isInnerTerm", ["t'"], conjs (mem vt' A.terms :: List.map (fn y => sy "NotFreeIn" [y, vt']) term_names))
    fun inner_term t = sy "isInnerTerm" [t]
    fun term_argument h : argument = let val th = parts (1 + length term_names) (open_def h) in {term = hd th, absent = tl th, sets = [member_set (hd th)]} end
    fun term_tree h = allInE MKTDSJudgements.terms_are_trees (#term (term_argument h))
    fun some_evaluator t body = close_def_with [k, x, w] (evaluable vm vd t) (exists_program [hxd] [] vx (value_under vm vx t) body)
    val [s1, s2] = List.map V ["s1", "s2"]
    val [vs1, vs2] = List.map Var [s1, s2]
    val [h1, h2] = List.map (assume o inner_term) [vs1, vs2]
    val [e1, e2] = List.map (assume o evaluable vm vd) [vs1, vs2]
    (* the value of an evaluable term, for h: |- k in programs and for all x in d ... *)
    fun evaluate hi rx program_ use = run_program hi program_ rx [hxd] [] (fn (r, h) => with_value hi r h use)
    val sum_values = equation 5 (oimp (equal xw xu) (oimp (equal xt xy) (oimp (equal (plus xu xy) xx) (equal (plus xw xt) xx))))
    val product_values = sentence 5 (oimp (equal xw xu) (oimp (equal xt xy) (oimp (equal (times xu xy) xx) (equal (times xw xt) xx))))
          (fn (hs as [_, ht, hu, _, _], eqs) => (fn q => case q of
              Node (_, _, [s, t]) => X.combine hs (ListPair.zip ([element ht, element hu, X.one_], eqs)) (s, t) | _ => wrong ()) | _ => wrong)
    val succ_values = equation 2 (oimp (equal xw xt) (equal (succ xw) (succ xt)))
    (* two evaluable terms s1, s2 give the evaluable term f(s1, s2) *)
    fun binary_values f program_ values =
      let val th = open_context h_context (fn opened => with_sentence opened values (fn law => members (given_context h_context program_, fn operation_ =>
            members (open_def e1, fn e1 => members (open_def e2, fn e2 => some_evaluator (f vs1 vs2) (fn (hi, _) => fn done =>
              let val ts = [term_tree h1, term_tree h2]
                  val rx = input hi
                  val p = place_of hi rx [] ts opened
              in evaluate hi rx e1 (fn (n1, u1) => evaluate hi rx e2 (fn (n2, u2) => operate p operation_ (n1, n2) (fn (s, u) =>
                   let val [v1, v2, v] = List.map (element o #2) [n1, n2, s] val rs = List.map #1 [n1, n2, s]
                   in derive_in (knowing rs p) (detached (instantiated law ([term_argument h1, term_argument h2] @ List.map (numeral_argument o #2) [n1, n2, s]))
                        [judged p ts rs (equal vs1 v1) u1, judged p ts rs (equal vs2 v2) u2, judged p ts rs (equal (f v1 v2) v) u])
                        (fn j => done (value_result hi (vm, vx, f vs1 vs2) s (#proof j, #holds j))) end))) end))))))
      in for_settings [s1, s2] [h1, h2, e1, e2] th end
    val sum_is_evaluable = binary_values plus sum_program sum_values
    val product_is_evaluable = binary_values times product_program product_values
    val succ_is_evaluable =
      let val th = open_context h_context (fn opened => with_sentence opened succ_values (fn law => 
            members (open_def e1, fn e1 => some_evaluator (succ vs1) (fn (hi, _) => fn done =>
              let val ts = [term_tree h1] val rx = input hi val p = place_of hi rx [] ts opened
              in evaluate hi rx e1 (fn (n1, u1) =>
                   derive_in (knowing [#1 n1] p) (detached (instantiated law [term_argument h1, numeral_argument (#2 n1)]) [judged p ts [#1 n1] (equal vs1 (element (#2 n1))) u1])
                     (fn j => done (value_result hi (vm, vx, succ vs1) (succ_run hi n1) (#proof j, #holds j)))) end))))
      in for_settings [s1] [h1, e1] th end
    val zero_is_evaluable =
      let val same = equation 0 (equal zero_ zero_)
      in for_settings [] [] (open_context h_context (fn opened => with_sentence opened same (fn (law, _) => some_evaluator zero_ (fn (hi, _) => fn done =>
           derive_in (place_of hi (input hi) [] [] opened) law (fn j =>
             done (value_result hi (vm, vx, zero_) (constant hi (M.tree [] zero_), E.zero_numeral) (#proof j, #holds j))))))) end
  end
end;
