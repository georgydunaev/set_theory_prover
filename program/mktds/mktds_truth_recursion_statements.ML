(* program/mktds/mktds_truth_recursion_statements.ML: the recursion along a formula that proves in Peano arithmetic what the truth formulas say of it: what the
   parts of the recursion must do. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_program.ML.dev.md.

   For each term and formula c in a formula there is a record (t, (b, (T, parts))). Under the assumption g, "the list e gives each variable its value":
   t proves "c has at e the value c", if c is a term; b proves that the values 1 and 0 of c say c and not c, if c is a bounded formula; T is the table of
   the proofs that the truth formulas of the levels 0, ..., n say c of c; parts is what the recursion got for the parts of c.
   [WHY] A table for all levels, since a formula of level n + 1 asks the same formula at the level n, and its parts at the level n + 1.
   The statements are values here and theorems in other files. *)
use "mktds/mktds_truth_program_statements.ML";
structure MKTDSTruthRecursionStatements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthProgramStatements
    structure A = MKTDSArithmetic
    structure Ev = MKTDSEvaluationFormulas
    structure Fr = MKTDSFreshNames
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure S = MKTDSSigmaTruth
    structure W = MKTDSTheoryTowers
    val (trees, variable, numerals) = (M.trees, A.variable, A.numerals)
    val names_ = List.map (V o str) (String.explode "abcdefgiklmnpqrstuvwxyz")
    val [a, b, c, d, e, f, g, i, k, l, m, n, p, q, r, s, t, u, v, w, x, y, z] = names_
    val [va, vb, vc, vd, ve, vf, vg, vi, vk, vl, vm, vn, vp, vq, vr, vs, vt, vu, vv, vw, vx, vy, vz] = List.map Var names_
    fun tuple us = MKTDSProgramSteps.tuple us
    val next = MKTDSArithmeticModel.next
    fun bounded_all_ (y, z, t, c) = sy MKTDSArithmeticFormulas.bounded_all [y, z, t, c]
  in
    (* ---- what the proofs prove, under the assumption g ---- *)
    val () = List.app define_form
      [("isValueProof", ["g", "c", "w"], proves_ (oimp vg (value_of (quotation vc, list_, vc))) vw),
       ("isDecisionProof", ["g", "c", "w"], proves_ (oimp vg (decides (quotation vc, list_) vc)) vw),
       ("isTruthEquivalence", ["g", "f", "c", "w"], proves_ (oimp vg (iff_ (truth_at vf (quotation vc, list_), vc))) vw),
       ("isNumberedEntry", ["k", "e"], ex_in m numerals (ex_in a trees (ex_in b trees (conj (stands vm vk) (eq ve (pair vm (pair va vb))))))),
       ("isLevelEntry", ["g", "c", "k", "e"], ex_in m numerals (ex_in a trees (ex_in b trees (conjs [stands vm vk, eq ve (pair vm (pair va vb)),
          imp (mem vc (L.sigma vk)) (sy "isTruthEquivalence" [vg, S.sigma_truth vk, vc, va]),
          imp (mem vc (L.pi vk)) (sy "isTruthEquivalence" [vg, S.pi_truth vk, vc, vb])]))))]
    fun value_proof g c w = sy "isValueProof" [g, c, w]
    fun decision g c w = sy "isDecisionProof" [g, c, w]
    fun equivalence g f c w = sy "isTruthEquivalence" [g, f, c, w]
    fun if_bounded g c w = imp (mem c L.bounded) (decision g c w)

    (* ---- tables: (((∅, entry 0), entry 1), ..., entry n). r: the pairs (k, e) such that e can be the entry k ---- *)
    val () = define_form ("isTableClosed", ["t", "r"], conj
          (all_in e trees (imp (mem (pair zero ve) vr) (mem (pair zero (pair zero ve)) vt)))
          (all_in k W.omega (all_in s trees (all_in e trees (imps [mem (pair vk vs) vt, mem (pair (next vk) ve) vr]
             (mem (pair (next vk) (pair vs ve)) vt))))))
    val () = List.app define_term
      [("entry_tables", ["r"], class x (all t (imp (sy "isTableClosed" [vt, vr]) (mem vx vt)))),
       ("numbered_entries", [], class x (ex k (ex e (conj (eq vx (pair vk ve)) (conjs [mem vk W.omega, mem ve trees, sy "isNumberedEntry" [vk, ve]]))))),
       ("level_entries", ["g", "c"], class x (ex k (ex e (conj (eq vx (pair vk ve)) (conjs [mem vk W.omega, mem ve trees,
          sy "isLevelEntry" [vg, vc, vk, ve]])))))]
    fun table n t r = mem (pair n t) (sy "entry_tables" [r])
    val numbered = sy "numbered_entries" []
    fun levels_of g c = sy "level_entries" [g, c]

    (* ---- the inputs ---- *)
    (* [WHY] the name s for the input w: "the program gives a result w with q(w)" is "some w in trees. ...", which would catch an input w *)
    val (w, vw) = (s, vs)
    val [tb, td, tg, tu, tv, tw, tx, ty', tz, tt] = List.map (fn x => in_ x trees) [b, d, g, u, v, w, x, y, z, t]
    val [ea, eb, ec, ed, eu] = List.map (fn x => in_ x expressions) [a, b, c, d, u]
    val (hl, ny, nz, hm, hn) = (in_ l name_lists, in_ y object_names, in_ z object_names, in_ m numerals, in_ n W.omega)
    fun quoted c = pair c (quotation c)
    (* x is a code of the list l, which g is about *)
    val context = pair vx vg
    val in_context = [decodes vx vl, knows list_ (vl, vg)]
    (* i is a code of the name y; r one of z *)
    val (ti, tr) = (in_ i trees, in_ r trees)

    (* ---- 1: one step for each symbol (part "steps") ---- *)
    val value_of_variable = some_program [tx, hl, tg, ti, ny] (in_context @ [decodes vi vy, mem vy (names_in vl)]) (pair context (reading (vi, vy)))
          (value_proof vg (variable vy))
    val value_of_zero = some_program [tg] [] vg (value_proof vg zero_)
    val value_of_next = some_program [tg, ea, tv] [mem va A.terms, value_proof vg va vv] (tuple [vg, quoted va, vv]) (value_proof vg (A.succ va))
    fun of_two premise goal = some_program [tg, ea, eb, tv, tw] (premise va vv @ premise vb vw) (tuple [vg, quoted va, quoted vb, vv, vw]) goal
    fun of_term c w = [mem c A.terms, value_proof vg c w]
    val value_of_sum = of_two of_term (value_proof vg (A.plus va vb))
    val value_of_product = of_two of_term (value_proof vg (A.times va vb))
    val decision_of_equation = of_two of_term (decision vg (A.equal va vb))
    val decision_of_falsity = some_program [tg] [] vg (decision vg code_bot)
    val decision_of_implication = of_two (fn c => fn w => [decision vg c w]) (decision vg (oimp va vb))
    (* u: the bound, with the proof v; a: the formula, with the proof w *)
    val decision_of_bounded_all = some_program [tx, hl, tg, ti, ny, tr, nz, eu, ea, tv, tw]
          (in_context @ [decodes vi vy, decodes vr vz, mem vu (L.bounds_for vy vz), value_proof vg vu vv, decision vg va vw])
          (tuple [context, reading (vi, vy), reading (vr, vz), quoted vu, quoted va, vv, vw]) (decision vg (bounded_all_ (vy, vz, vu, va)))
    (* the truth formulas: w is the proof for the level before, or for the formula after the quantifier; v: that c does not begin with it *)
    fun at_zero f = some_program [tg, ec, tw] [decision vg vc vw] (tuple [vg, quoted vc, vw]) (equivalence vg (f zero) vc)
    val (sigma_at_zero, pi_at_zero) = (at_zero S.sigma_truth, at_zero S.pi_truth)
    fun does_not_begin s c v = proves_ (oneg (Ev.code_begins s (quotation c))) v
    fun without (f, f', s) = some_program [tg, hm, hn, ec, tv, tw] [stands vm vn, does_not_begin s vc vv, equivalence vg (f' vn) vc vw]
          (tuple [vg, vm, quoted vc, vv, vw]) (equivalence vg (f (next vn)) vc)
    val (sigma_without_some, pi_without_all) = (without (S.sigma_truth, S.pi_truth, "some"), without (S.pi_truth, S.sigma_truth, "all"))
    fun with_quantifier (f, bind) = some_program [tx, hl, tg, hm, hn, ti, ny, ed, tw]
          (in_context @ [stands vm vn, decodes vi vy, equivalence vg (f (next vn)) vd vw])
          (tuple [context, vm, reading (vi, vy), quoted vd, vw]) (equivalence vg (f (next vn)) (bind vy vd))
    val (sigma_of_some, pi_of_all) = (with_quantifier (S.sigma_truth, R.exists), with_quantifier (S.pi_truth, A.forall))

    (* ---- 2: the tables (part "tables") ---- *)
    val first_table = some_program [hm, hn] [stands vm vn] vm (fn t => table vn t numbered)
    val level_entries_are_numbered = all_in n W.omega (all_in t trees (all g (all c (imp (table vn vt (levels_of vg vc)) (table vn vt numbered)))))
    (* b: the proof for the level 0; t: a table for other entries, of the right length *)
    val table_without_quantifier = some_program [tg, hn, ec, tu, tv, tb, tt] [neg (L.some_formula vc), neg (L.all_formula vc), does_not_begin "some" vc vu,
          does_not_begin "all" vc vv, if_bounded vg vc vb, table vn vt numbered] (tuple [vg, quoted vc, vu, vv, vb, vt]) (fn w => table vn w (levels_of vg vc))
    (* t: the table for d; v: the formula does not begin with the other kind of quantifier *)
    fun table_with (bind, other) = let val c = bind vy vd in some_program [tx, hl, tg, hn, ti, ny, ed, tv, tb, tt]
          (in_context @ [decodes vi vy, mem c expressions, does_not_begin other c vv, if_bounded vg c vb, table vn vt (levels_of vg vd)])
          (tuple [context, reading (vi, vy), quoted vd, vv, vb, vt]) (fn w => table vn w (levels_of vg c)) end
    val (table_of_some, table_of_all) = (table_with (R.exists, "all"), table_with (A.forall, "some"))

    (* ---- 3: facts about the parts of terms and formulas (part "parts") ---- *)
    fun parts_of_two class_ f = all_sets [a, b] (imp (mem (f va vb) class_) (conj (mem va class_) (mem vb class_)))
    val parts_of_next = all_set a (imp (mem (A.succ va) A.terms) (mem va A.terms))
    val parts_of_sum = parts_of_two A.terms A.plus
    val parts_of_product = parts_of_two A.terms A.times
    val sides_of_bounded = all_sets [a, b] (imp (mem (A.equal va vb) L.bounded) (conj (mem va L.plain_terms) (mem vb L.plain_terms)))
    val parts_of_bounded = parts_of_two L.bounded oimp
    val bounded_after_all = all_sets [y, d] (imp (mem (A.forall vy vd) L.bounded) (ex_in z R.plain (ex_in u (L.bounds_for vy vz) (ex_in a L.bounded
          (eq (A.forall vy vd) (bounded_all_ (vy, vz, vu, va)))))))
    fun after_quantifier (level, bind) = all_in n W.omega (all_sets [y, d] (imp (mem (bind vy vd) (level (next vn))) (mem vd (level (next vn)))))
    val (sigma_after_some, pi_after_all) = (after_quantifier (L.sigma, R.exists), after_quantifier (L.pi, A.forall))
    fun lower (level, other, form) = all_in n W.omega (all_in c (level (next vn)) (imp (neg (form vc)) (mem vc (other vn))))
    val (sigma_is_pi, pi_is_sigma) = (lower (L.sigma, L.pi, L.some_formula), lower (L.pi, L.sigma, L.all_formula))
    fun parts_over f = all n (all_sets [a, b] (imp (mem (f va vb) (Fr.codes_over vn)) (conj (mem va (Fr.codes_over vn)) (mem vb (Fr.codes_over vn)))))
    val parts_of_code = parts_over (fn a => fn b => code_app a b)
    val parts_of_binder = all n (all_sets [y, a] (imp (mem (code_bind vy va) (Fr.codes_over vn)) (conj (mem vy vn) (mem va (Fr.codes_over vn)))))
    val name_of_variable = all n (all_set y (imp (mem (variable vy) (Fr.codes_over vn)) (mem vy vn)))
    (* a code for a symbol, from codes of its parts; f: a term with the variables xs *)
    fun code_maker xs f =
      let val codes = List.map (fn V s => V (s ^ "'") | x => x) xs
      in some_program (List.map (fn x => in_ x trees) (xs @ codes)) (ListPair.map (fn (x, x') => decodes (Var x') (Var x)) (xs, codes))
           (if null xs then zero else tuple (List.map Var codes)) (fn w => decodes w f) end
    val code_makers = [code_maker [y] (variable vy), code_maker [] zero_, code_maker [a] (A.succ va), code_maker [a, b] (A.plus va vb),
          code_maker [a, b] (A.times va vb), code_maker [a, b] (A.equal va vb), code_maker [] code_bot, code_maker [a, b] (oimp va vb),
          code_maker [y, a] (A.forall vy va)]
  end
end;
