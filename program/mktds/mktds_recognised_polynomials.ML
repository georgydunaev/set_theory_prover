(* program/mktds/mktds_recognised_polynomials.ML: the formula "x is the number of a polynomial" holds for no other term: if PA proves it for the number of a
   term, the term is a polynomial. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_inner_polynomials.ML.dev.md. *)
use "mktds/mktds_evaluation_levels.ML";
use "mktds/mktds_polynomial_forms.ML";
use "mktds/mktds_inner_product_selector.ML";
structure MKTDSRecognisedPolynomials =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure PF = MKTDSPolynomialForms
    structure Q = MKTDSPolynomials
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionReflection
         MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionOpenFormulas MKTDSExtensionMatching MKTDSExtensionAssignments MKTDSOpenProvability
         MKTDSInnerPolynomials MKTDSInnerPolynomialLaws MKTDSInnerPolynomialSums MKTDSInnerProducts MKTDSInnerProductSelector
    val [n, p1, p2, t1, t2, wn, wp, bn, mn, w0, b0, f] = List.map V ["n3", "p3", "p4", "t3", "t4", "w3", "w5", "b3", "m3", "w4", "b4", "f3"]
    val [vn, vw, vp, vb, vm, vw0, vb0, vf] = List.map Var [n, wn, wp, bn, mn, w0, b0, f]
    val [hn, hw, hp, hb, hm] = List.map point_of [vn, vw, vp, vb, vm]
    val x_ = Q.variable_
    fun wrong s = raise MKTDS ("recognised polynomials: " ^ s)
  in
    (* ---- what is shown for each term t, where n is its point ----
       [WHY] n and the points of the parts of t are variables here: so equations between points can be solved. *)
    fun is_numeral t = mem t A.numerals
    fun is_power t = mem t Q.powers
    fun numeral_claim n t = all_in mn points (imp (numeral n vm) (is_numeral t))
    fun power_claim n t = imp (power n) (is_power t)
    fun some_product t = ex_in b0 A.numerals (ex_in w0 Q.powers (conj (eq t (A.times vb0 vw0)) (eq vw (tree_point vw0))))
    fun product_claim n t =
      all_in wn points (all_in bn points (all_in mn points (imps [power vw, numeral vb vm, eq n (times_ (vb, vw))] (some_product t))))
    (* [WHY] vp, not vw: n is replaced by a term with this variable, also inside product_claim, which binds the name of vw *)
    fun some_part t = ex_in w0 Q.powers (conj (eq vp (tree_point vw0)) (mem (pair vw0 t) Q.higher))
    fun part_claim n t = all_in wp points (imp (part_of vp n) (some_part t))
    fun polynomial_claim n t = imp (polynomial n) (mem t Q.polynomials)
    fun claims n t = conjs [eq n (tree_point t), numeral_claim n t, power_claim n t, product_claim n t, part_claim n t, polynomial_claim n t]

    (* ---- the claims for a term made by 0, S, +, * or from a variable ----
       made: the point n of the term t, from the points ps of its parts; given_: |- the claims for the parts, or only the first for a name *)
    fun claims_for (kind, made, t, hts, ps, given_) =
      let
        val hs = hn :: List.map (point_of o Var) ps
        val e = assume (eq vn made)
        val link = assume (eq vn (tree_point t))
        val ht = M.tree hts t
        fun given_at i k = List.nth (parts 6 (List.nth (given_, i)), k)
        (* use gets the equations between variables and terms that follow from |- u = made *)
        fun solved hs goal e use = use (solve hs e) handle Clash no => raa goal no
        (* |- p = u, for the variable p, from such equations *)
        fun value_of p es = case List.find (fn e => case concl e of Node (_, _, [s, t]) => s = Var p orelse t = Var p | _ => false) es of
            SOME e => (case concl e of Node (_, _, [s, _]) => if s = Var p then e else sym e | _ => wrong "value_of") | NONE => wrong "value_of"
        fun is_kind k = if kind = k then () else wrong ("a case for " ^ k)
        fun part_tree i = List.nth (hts, i)
        fun tree_link i = hd (parts 6 (List.nth (given_, i)))                        (* |- p_i = the point of the tree t_i *)
        fun is_x hs h (i, p) e = same_tree (part_tree i, x_tree) (trans (trans (sym (tree_link i)) e) (sym x_point))
        val numeral_ =
          let val goal = is_numeral t val h = assume (numeral vn vm)
          in all_points [mn] (impI (concl h) (by_numeral (hm :: hs) h goal
               (fn (e0, _) => solved hs goal (trans (sym e0) e) (fn _ => (is_kind "zero"; E.zero_numeral)))
               (fn (h1, h2) => fn (e1, _, k) => solved (h1 :: hs) goal (trans (sym e1) e) (fn es => (is_kind "succ";
                  E.succ_numeral (impE (allInE (given_at 0 1) h2) (move (fn w => numeral w (element h2)) (sym (value_of p1 es)) k))))))) end
        (* the claim for n, from |- h about n: the rule use gets has the equations for n in the goal, so that they hold for what the rule makes *)
        fun by_rule premises_ target hs h use =
          let val goal = imps (List.map concl premises_) target
          in impEs (by_cases hs goal h (fn i => fn hs => fn _ => fn facts => fn q => given_premises q (fn given_ => fn _ =>
               use (i, hs, facts, given_)))) premises_ end
        val power_ =
          let val goal = is_power t val h = assume (power vn)
          in impI (concl h) (by_rule [e, link] goal hs h (fn (i, hs, facts, [e, link]) =>
               if i = 0 then move is_power (sym (same_tree (ht, x_tree) (trans (sym link) (sym x_point)))) Q.first_power
               else solved hs goal e (fn es => let val () = is_kind "times"
                      val w = impE (given_at 0 2) (move power (sym (value_of p1 es)) (hd facts))
                    in move (fn u => is_power (A.times (element (part_tree 0)) u)) (sym (is_x hs h (1, p2) (value_of p2 es))) (Q.next_power w) end)
             | _ => wrong "power_")) end
        val product_ =
          let val goal = some_product t val given3 = List.map assume [power vw, numeral vb vm, eq vn (times_ (vb, vw))]
              val hs = [hw, hb, hm] @ hs
          in all_points [wn, bn, mn] (impIs (List.map concl given3) (solved hs goal (trans (sym (List.nth (given3, 2))) e) (fn es =>
               let val () = is_kind "times"
                   val (e1, e2) = (value_of p1 es, value_of p2 es)
                   val b = impE (allInE (given_at 0 1) hm) (move (fn u => numeral u vm) (sym e1) (List.nth (given3, 1)))
                   val w = impE (given_at 1 2) (move power (sym e2) (hd given3))
                   val inner = ex_in w0 Q.powers (conj (eq t (A.times (element b) vw0)) (eq vw (tree_point vw0)))
               in exInI b0 (ex_in w0 Q.powers (conj (eq t (A.times vb0 vw0)) (eq vw (tree_point vw0)))) b
                    (exInI w0 (conj (eq t (A.times (element b) vw0)) (eq vw (tree_point vw0))) w (andI2 (refl t) (trans (sym e2) (tree_link 1)))) end))) end
        fun some_product_of claim (hw, hb, hm) ths use = members (impEs (allInE (allInE (allInE claim hw) hb) hm) ths, fn (b, th) => members (th, fn (w, th) =>
              use (b, w, andE1 th, andE2 th)))
        fun part_intro w e h = exInI w0 (conj (eq vp (tree_point vw0)) (mem (pair vw0 t) Q.higher)) w (andI2 e h)
        val part_ =
          let val goal = some_part t val h = assume (part_of vp vn)
          in all_points [wp] (impI (concl h) (by_rule [e, product_] goal (hp :: hs) h (fn (i, hs, facts, [e, product_]) =>
               let val k = List.last facts val (b, m) = numeral_sides k
                   val (hb, hm) = (point hs b, point hs m)
               in if i = 2 then some_product_of product_ (hp, hb, hm) [hd facts, k, refl (times_ (b, vp))] (fn (b, w, et, ew) =>
                       part_intro w ew (move (fn u => mem (pair (element w) u) Q.higher) (sym et) (PF.part_base w b)))
                  else solved hs goal e (fn es =>
                       let val () = is_kind "plus"
                           val p' = move (part_of (next_in in_points vp)) (sym (value_of p1 es)) (List.nth (facts, 1))
                       in some_product_of (given_at 1 3) (hp, hb, hm) [hd facts, k, value_of p2 es] (fn (b, w, et, ew) =>
                            members (impE (allInE (given_at 0 4) (point hs (next_in in_points vp))) p', fn (w', th) =>
                              let val u = A.times (element w) x_
                                  val tw = andE1 (allInE powers_have_points w)
                                  val wx = Q.next_power w
                                  val e' = trans (point_of_tree_term [tw, x_tree] u) (trans (cong (fn v => times_ (tree_point (element w), v)) x_there)
                                             (cong (fn v => times_ (v, X)) (sym ew)))
                                  val same = same_tree (andE1 (allInE powers_have_points w'),
                                       andE1 (allInE powers_have_points wx)) (trans (sym (andE1 th)) (sym e'))
                                  val h1 = move (fn v => mem (pair v (element (part_tree 0))) Q.higher) same (andE2 th)
                                  val h2 = PF.part_next [A.member_set wx, A.member_set (part_tree 0)] w h1 b
                              in part_intro w ew (move (fn v => mem (pair (element w) (A.plus (element (part_tree 0)) v)) Q.higher) (sym et) h2) end)) end) end
             | _ => wrong "part_"))) end
        val polynomial_ =
          let val target = mem t Q.polynomials val h = assume (polynomial vn)
              val goal = imps [concl e, concl numeral_] target
          in impI (concl h) (impEs (by_polynomial goal h
               (fn hs' => fn k => fn q => given_premises q (fn [_, claim] => (fn _ => PF.numeral_polynomial (impE (allInE claim (hd hs')) k)) | _ =>
                    wrong "polynomial_"))
               (fn hs' => fn p => fn k => fn q => given_premises q (fn e :: _ => (fn _ => solved (hs' @ hs) target e (fn es =>
                  let val () = is_kind "plus"
                      val (_, m) = numeral_sides k
                      val b = impE (allInE (given_at 1 1) (point hs' m)) (move (fn u => numeral u m) (sym (value_of p2 es)) k)
                      val p = move (part_of X) (sym (value_of p1 es)) p
                  in members (impE (allInE (given_at 0 4) (point [] X)) p, fn (w', th) =>
                       let val same = same_tree (andE1 (allInE powers_have_points w'), x_tree) (trans (sym (andE1 th)) (sym x_point))
                       in PF.sum_polynomial [A.member_set (part_tree 0), A.member_set x_tree]
                            (move (fn v => mem (pair v (element (part_tree 0))) Q.higher) same (andE2 th)) b end) end))
                               | _ => wrong "polynomial_"))) [e, numeral_]) end
        val th = andIs [link, numeral_, power_, product_, part_, polynomial_]
        val th = all_points (n :: ps) (impIs (List.map concl (given_ @ [e, link])) th)
      in List.foldr (fn (h, th) => case concl h of Node (_, _, [Var x, k]) => allInI x k th | _ => wrong "claims_for") th hts end
    val terms_have_claims =             (* all t in the terms of PA. t is a tree, and the claims hold for its point *)
      let
        fun p t = conj (mem t M.trees) (claims (tree_point t) t)
        val vs = [Var t1, Var t2]
        val ps = [p1, p2]
        fun tree_of t = assume (mem t M.trees)
        val given_ = ListPair.map (fn (q, t) => assume (claims (Var q) t)) (ps, vs)
        fun law k (kind, made, make) =
          let val vs = List.take (vs, k) val ps = List.take (ps, k)
          in claims_for (kind, symbol made (List.map Var ps), make vs, List.map tree_of vs, ps, List.take (given_, k)) end
        (* the law at trees, with |- the claims for their points *)
        fun at law make hts ths =
          let val t = make (List.map element hts) val tt = M.tree hts t
              val th = List.foldl (fn (h, th) => allInE th h) law hts
              val th = at_points th (tree_point_in tt :: List.map tree_point_in hts)
          in andI2 tt (impEs th (ths @ [point_of_tree_term hts t, refl (tree_point t)])) end
        fun step k (kind, made, make) =
          let val law = law k (kind, made, make) in fn hs =>
               let val hs = List.map (valOf o #2) hs in at law make (List.map andE1 hs) (List.map andE2 hs) end end
        fun one f [t] = f t | one _ _ = wrong "one"
        fun two f [t, u] = f t u | two _ _ = wrong "two"
        val name_law = claims_for ("variable", symbol "code_var" [Var p1], A.variable (Var t1), [tree_of (Var t1)], [p1], [])
        fun named hy = at name_law (one A.variable) [M.name_tree hy] []
      in K.least_induction ("isTermClosed", A.terms) p
           [fn hs => named (#1 (hd hs)), step 0 ("zero", "pa_zero", fn _ => A.pa_zero), step 1 ("succ", "pa_succ", one A.succ),
            step 2 ("plus", "pa_plus", two A.plus), step 2 ("times", "pa_times", two A.times)] end
    (* all terms f of PA. f is a polynomial <-> PA proves that the quotation of f is the number of a polynomial *)
    val recognised_terms_are_polynomials =
      let
        val hf = assume (mem vf A.terms)
        val both = allInE terms_have_claims hf
        val tf = allInE MKTDSJudgements.terms_are_trees hf
        val hr = hd R.closed_variables
        val r = element hr
        val h = assume (E.shows (code_polynomial r))
        val inside = move polynomial (point_of_quotation (r, tf)) (says_of_point (code_polynomial r) h zero_point)
        val inside = at_quotations (for_closed [hr] (impI (own (r, vf)) (impI (concl h) inside))) [tf]
        val shows_ = E.shows (code_polynomial (MKTDSProvability.quotation vf))
        val goal = mem vf Q.polynomials
        val h = assume shows_
        val no = assume (neg goal)
        (* a term that is no polynomial would make each complete extension contradictory *)
        val absurd = notE no (impE (List.last (parts 6 (andE2 both))) (impE inside h))
        val all_ = by_completeness (R.plain_is_code (R.over [] code_bot)) (raa (mem code_bot vh_) absurd)
        val th = raa_not goal (notE MKTDSArithmeticModel.arithmetic_is_consistent all_ handle MKTDS _ =>
                   notE (open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent) all_)
        val back = let val h = assume goal in impI goal (allInE polynomials_recognised_in_arithmetic h) end
      in MKTDSFreshNames.given_consistency (allInI f A.terms (iffI back (impI shows_ th))) end
  end
end;
