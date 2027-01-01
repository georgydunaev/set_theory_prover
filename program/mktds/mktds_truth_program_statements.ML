(* program/mktds/mktds_truth_program_statements.ML: what the parts of one program must do that computes, from n and a Sigma_n formula c, a proof in Peano
   arithmetic that the truth formula for Sigma_n says of c what c says. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_truth_program_statements.ML.dev.md.

   The statements are values here and theorems in other files. gives p x q: the program p has for x a result w with q(w). *)
use "mktds/mktds_sigma_truth_in_arithmetic.ML";
use "mktds/mktds_natural_numerals.ML";
use "mktds/mktds_tree_encodings.ML";
use "mktds/mktds_decision_programs.ML";
structure MKTDSTruthProgramStatements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure As = MKTDSExtensionAssignments
    structure D = MKTDSDecisionPrograms
    structure E = MKTDSArithmeticEquations
    structure Ev = MKTDSEvaluationFormulas
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure PC = MKTDSProofContexts
    structure Q = MKTDSExtensionProofs
    structure R = MKTDSExtensionTruth
    structure S = MKTDSSigmaTruth
    structure VL = MKTDSVariableLists
    structure W = MKTDSTheoryTowers
    val (trees, programs, pa, variable, numerals) = (M.trees, MKTDSTreePrograms.programs, A.pa, A.variable, A.numerals)
    val [a, b, c, e, f, g, h, j, k, l, m, n, p, q, r, s, t, u, v, x, y, z] = List.map (V o str) (String.explode "abcefghjklmnpqrstuvxyz")
    val [va, vb, vc, ve, vf, vg, vh, vj, vk, vl, vm, vn, vp, vq, vr, vs, vt, vu, vv, vx, vy, vz] =
      List.map Var [a, b, c, e, f, g, h, j, k, l, m, n, p, q, r, s, t, u, v, x, y, z]
    val pair_ = F.pa_pair
    val number = Q.number
    val computes = MKTDSTreePrograms.computes
    fun tuple us = MKTDSProgramSteps.tuple us
  in
    (* ---- terms and formulas of PA ----
       code_has_entry says of n_: it is an entry of some evaluation. value_at(x, e, s, v) says: x has at the list e, with the moves s, the value v. *)
    val () = define_term ("code_has_entry", [], As.some_ [F.a_, F.b_, F.c_] (As.code_and_ [sy "code_evaluation" [], Ev.code_entry_below (variable F.n_)]))
    val () = define_term ("code_value_is", ["x", "e", "s", "v"], sy "code_for_term" [sy "code_has_entry" [], pair_ (pair_ vx ve) (pair_ vs vv)])
    fun value_at (x, e, s, v) = sy "code_value_is" [x, e, s, v]
    val (zero_, one_) = (A.pa_zero, A.succ A.pa_zero)
    fun value_of (x, e, v) = value_at (x, e, zero_, v)
    fun truth_at f (x, e) = sy "code_for_term" [f, pair_ x e]                        (* the truth formula f of the formula with the number x, at the list e *)
    val quotation = MKTDSProvability.quotation
    fun longer (q, v, e) = pair_ (pair_ q v) e                                       (* the list e with the value v for the name that q quotes *)

    (* ---- names ----
       [WHY] The variable for a list of values, and the variables of theorems for all lists, are parameters: no formula c has them. *)
    val list_name = Fr.first_parameter
    val list_ = variable list_name
    val own_names = List.tabulate (8, fn i => let fun go 0 = list_name | go i = bit0 (go (i - 1)) in go (i + 1) end)
    val own_variables = List.map variable own_names
    val object_names = VL.listed_names                                                (* the plain names without n_ *)
    val () = define_term ("truth_terms", [], class t (conjs [mem vt A.terms, not_free F.n_ vt,
          all_in p Fr.parameters (disj (eq vp list_name) (not_free vp vt))]))
    val terms_ = sy "truth_terms" []                                                  (* terms that can be put for a variable of the truth formula *)
    val closed_terms = E.closed_terms

    (* ---- lists of names ----
       name_lists: ∅ and (y, l). name_occurrences: the pairs (y, l) of a name and a list that has it. listed_terms: the pairs (l, t) of a list and its
       term, a member of variable_lists. known_values(s): the pairs (l, g) of a list and the formula g, "the list s gives each variable of l its value". *)
    val () = List.app define_form
      [("isNameListClosed", ["r"], conj (inr zero) (all_in y object_names (all_in l vr (inr (pair vy vl)))))]
    val () = define_term ("name_lists", [], least "isNameListClosed")
    val () = List.app define_form
      [("isListedTermClosed", ["r"], conj (inr (pair zero zero_)) (all_in y object_names (all_sets [l, t] (imp (inr (pair vl vt))
            (inr (pair (pair vy vl) (VL.longer_list vy vt))))))),
       ("isKnownValueClosed", ["r", "s"], conj (inr (pair zero (oimp code_bot code_bot))) (all_in y object_names (all_sets [l, g] (imp (inr (pair vl vg))
            (inr (pair (pair vy vl) (sy "code_and" [value_of (quotation (variable vy), vs, variable vy), vg]))))))),
       ("isOccurrenceClosed", ["r"], conj
            (all_in y object_names (all_in l (sy "name_lists" []) (inr (pair vy (pair vy vl)))))
            (all_in z object_names (all_sets [y, l] (imp (inr (pair vy vl)) (inr (pair vy (pair vz vl)))))))]
    val () = List.app define_term
      [("listed_terms", [], least "isListedTermClosed"),
       ("known_values", ["s"], class x (all r (imp (sy "isKnownValueClosed" [vr, vs]) (mem vx vr)))),
       ("name_occurrences", [], least "isOccurrenceClosed"),
       ("names_in_list", ["l"], class y (mem (pair vy vl) (sy "name_occurrences" [])))]
    val name_lists = sy "name_lists" []
    fun is_term_of (l, t) = mem (pair l t) (sy "listed_terms" [])
    fun knows s (l, g) = mem (pair l g) (sy "known_values" [s])
    fun names_in l = sy "names_in_list" [l]
    fun uses_only (c, l) = mem c (Fr.codes_over (names_in l))                         (* the names of all variables of c, free or bound, are in l *)

    (* ---- statements about programs ---- *)
    fun decodes x c = MKTDSTreeEncodings.decodes x c
    fun proves_ c w = proof w c pa
    (* some k in programs. for all hs, if premises, k gives for the input a w with q w: as exists_program of MKTDSDecisionPrograms *)
    fun some_program hs premises input_ q = ex_in k programs (D.typed_all hs (imps premises (PC.gives_w vk input_ q)))
    fun in_ x t = assume (mem (Var x) t)
    fun from_terms ts premises c = some_program ts premises (tuple (List.map A.element ts)) (proves_ c)
    fun iff_ (c, d) = MKTDSExtensionArithmetic.code_iff c d
    fun and_ (c, d) = sy "code_and" [c, d]
    fun or_ (c, d) = sy "code_or" [c, d]

    (* ---- 1: how the evaluations treat each symbol ---- *)
    val [tx, ty, te, tm, tp, tq, tu, tv] = List.map (fn x => in_ x terms_) [x, y, e, m, p, q, u, v]
    fun val0 (x, v) = value_of (x, ve, v)
    val entry_of_zero = from_terms [te] [] (val0 (number "pa_zero" [], zero_))
    val entry_of_next = from_terms [tx, te, tm] [] (oimp (val0 (vx, vm)) (val0 (number "pa_succ" [vx], A.succ vm)))
    fun entry_of_two (f, op_) = from_terms [tx, ty, te, tm, tp] [] (oimp (val0 (vx, vm)) (oimp (val0 (vy, vp)) (val0 (number f [vx, vy], op_ vm vp))))
    val entry_of_sum = entry_of_two ("pa_plus", A.plus)
    val entry_of_product = entry_of_two ("pa_times", A.times)
    (* the values 1 and 0 of a formula: the one says a, the other "not a" *)
    fun decides (x, e) c = and_ (iff_ (value_of (x, e, one_), c), iff_ (value_of (x, e, zero_), oneg c))
    val decided_equation = from_terms [tx, ty, te, tm, tp] []
          (oimp (val0 (vx, vm)) (oimp (val0 (vy, vp)) (decides (number "pa_eq" [vx, vy], ve) (A.equal vm vp))))
    val decided_falsity = from_terms [te] [] (decides (number "code_bot" [], ve) code_bot)
    val entries_of_implication = from_terms [tx, ty, te] []
          (and_ (iff_ (val0 (number "code_imp" [vx, vy], one_), or_ (val0 (vx, zero_), val0 (vy, one_))),
                 iff_ (val0 (number "code_imp" [vx, vy], zero_), and_ (val0 (vx, one_), val0 (vy, zero_)))))
    (* names y and z, m the value of the bound u; the list e is the variable list_ *)
    val [ny, nz] = List.map (fn x => in_ x object_names) [y, z]
    val [cx, cu, cq, cr] = List.map (fn x => in_ x closed_terms) [x, u, q, r]
    (* q and r: terms for the quotations of the names y and z. [WHY] No program can make the quotation of y from the tree y, since none tells ∅ from {∅} *)
    val two_longer = longer (vr, variable vz, longer (vq, variable vy, list_))
    val two_entries_of_bounded_all =
      let val x_ = number F.bounded_all [vq, vr, vu, vx]
          fun all_ c = A.forall vy (A.forall vz (oimp (A.equal (A.plus (variable vy) (variable vz)) vm) c))
          fun one c = from_terms [ny, nz, cq, cr, cu, cx, tm] [neg (eq vy vz), not_free vy vm, not_free vz vm] (oimp (value_of (vu, list_, vm)) c)
      in (one (iff_ (value_of (x_, list_, one_), all_ (value_of (vx, two_longer, one_)))),
          one (iff_ (value_of (x_, list_, zero_), oneg (all_ (oneg (value_of (vx, two_longer, zero_))))))) end
    val (true_bounded_all, false_bounded_all) = two_entries_of_bounded_all
    (* the variable with the quoted name q, or x, in a list *)
    fun variable_number q = number "code_var" [q]
    val entry_of_first = from_terms [tq, te, tm] [] (value_of (variable_number vq, longer (vq, vm, ve), vm))
    val entry_of_other = from_terms [tq, tp, te, tm, tv] []
          (oimp (oneg (A.equal vq vp)) (oimp (value_of (variable_number vq, ve, vm)) (value_of (variable_number vq, longer (vp, vv, ve), vm))))

    (* ---- 2: how the truth formulas treat quantifiers, for each n; the input has the numeral m of n ---- *)
    val stands = MKTDSNaturalNumerals.stands
    val (hm, hn) = (in_ m numerals, in_ n W.omega)
    val next = MKTDSArithmeticModel.next
    fun at_level ts c = ex_in k programs (all_in m numerals (all_in n W.omega (imp (stands vm vn)
          (D.typed_all ts (PC.gives_w vk (tuple (vm :: List.map A.element ts)) (proves_ c))))))
    val no_level = from_terms [cx] [] (iff_ (truth_at (S.sigma_truth zero) (vx, list_), value_of (vx, list_, one_)))
    val no_level_of_pi = from_terms [cx] [] (iff_ (truth_at (S.pi_truth zero) (vx, list_), value_of (vx, list_, one_)))
    fun quantified (f, quote_, bind) = at_level [ny, cq, cx] (iff_ (truth_at (f (next vn)) (number quote_ [vq, vx], list_),
          bind vy (truth_at (f (next vn)) (vx, longer (vq, variable vy, list_)))))
    val some_at_level = quantified (S.sigma_truth, "code_exists", R.exists)
    val all_at_level = quantified (S.pi_truth, "code_forall", A.forall)
    fun passed (f, g, begins) = at_level [cx] (oimp (oneg (Ev.code_begins begins vx)) (iff_ (truth_at (f (next vn)) (vx, list_), truth_at (g vn) (vx, list_))))
    val sigma_passes = passed (S.sigma_truth, S.pi_truth, "some")
    val pi_passes = passed (S.pi_truth, S.sigma_truth, "all")

    (* ---- 3: programs on codes (mktds_tree_encodings.ML) ----
       reading(x, c): the code x, the tree c and its quotation, which a step of a recursion gets for each part. A recursion along the codes of terms and
       formulas has nine programs, one for each symbol; its result for the parameter u and a code x is p(u, x). *)
    fun reading (x, c) = pair x (pair c (quotation c))
    val () = List.app define_form
      [("isRecursionAtConstant", ["j", "p", "c"], all_in u trees (all_in x trees (imp (decodes vx vc)
          (all_in v trees (imp (computes vj vu vv) (computes vp (pair vu vx) vv)))))),
       ("isRecursionAtVariable", ["j", "p"], all_in u trees (all_in x trees (all_in y trees (imp (decodes vx (variable vy))
          (ex_in z trees (conj (decodes vz vy) (all_in v trees (imp (computes vj (pair vu (reading (vz, vy))) vv) (computes vp (pair vu vx) vv))))))))),
       ("isRecursionAtNext", ["j", "p"], all_in u trees (all_in x trees (all_in a trees (imp (decodes vx (A.succ va))
          (ex_in y trees (conj (decodes vy va) (all_in r trees (all_in v trees (imps [computes vp (pair vu vy) vr,
             computes vj (pair vu (pair (reading (vy, va)) vr)) vv] (computes vp (pair vu vx) vv))))))))))]
    (* what p gives for (u, x), if j gives v for u, the readings of the parts a and b and the results r and s for them; y and z: the codes of a and b *)
    val two_parts = all_in r trees (all_in s trees (all_in v trees (imps [computes vp (pair vu vy) vr, computes vp (pair vu vz) vs,
          computes vj (pair vu (pair (pair (reading (vy, va)) vr) (pair (reading (vz, vb)) vs))) vv] (computes vp (pair vu vx) vv))))
    val () = define_form ("isRecursionByParts", ["j", "p", "u", "x", "a", "b"], ex_in y trees (ex_in z trees (conjs [decodes vy va, decodes vz vb, two_parts])))
    fun at_two f = all_in u trees (all_in x trees (all_in a trees (all_in b trees (imp (decodes vx (sy f [va, vb]))
          (sy "isRecursionByParts" [vj, vp, vu, vx, va, vb])))))
    val two_symbols = [("Sum", "pa_plus"), ("Product", "pa_times"), ("Equation", "pa_eq"), ("Implication", "code_imp")]
    val () = List.app (fn (s, f) => define_form ("isRecursionAt" ^ s, ["j", "p"], at_two f)) two_symbols
    val () = define_form ("isRecursionAtForAll", ["j", "p"], all_in u trees (all_in x trees (all_in b trees (all_in a trees (imp (decodes vx (A.forall vb va))
          (ex_in z trees (ex_in y trees (conjs [decodes vz vb, decodes vy va, all_in r trees (all_in v trees (imps [computes vp (pair vu vy) vr,
             computes vj (pair vu (pair (reading (vz, vb)) (pair (reading (vy, va)) vr))) vv] (computes vp (pair vu vx) vv)))]))))))))
    (* the nine programs, in this order: variable, 0, S, +, *, =, falsity, implication, for all *)
    fun step_name i = "j" ^ Int.toString i
    val steps_ = List.tabulate (9, V o step_name)
    fun recursion_facts js p = (case js of
          [j0, j1, j2, j3, j4, j5, j6, j7, j8] => conjs [sy "isRecursionAtVariable" [j0, p], sy "isRecursionAtConstant" [j1, p, zero_],
            sy "isRecursionAtNext" [j2, p],
            sy "isRecursionAtSum" [j3, p], sy "isRecursionAtProduct" [j4, p], sy "isRecursionAtEquation" [j5, p], sy "isRecursionAtConstant" [j6, p, code_bot],
            sy "isRecursionAtImplication" [j7, p], sy "isRecursionAtForAll" [j8, p]]
        | _ => raise MKTDS "recursion_facts")
    val () = define_form ("isFormulaRecursion", "p" :: List.tabulate (9, step_name), recursion_facts (List.map Var steps_) vp)
    fun is_recursion p js = sy "isFormulaRecursion" (p :: js)
    val formula_recursion = List.foldr (fn (j, q) => all_in j programs q) (ex_in p programs (is_recursion vp (List.map Var steps_))) steps_
    (* the tree and the quotation of a code: for (∅, x) the reading *)
    val [ux, uy, ua, ub, uc, ul, us_] = List.map (fn x => in_ x trees) [x, y, a, b, c, l, s]
    val program_of_reading = some_program [ux, uc] [decodes vx vc] vx (eq (reading (vx, vc)))
    (* A question has the answer ∅ for yes, and ((∅, ∅), u) with a proof u of the negation in PA for no *)
    fun answer w yes_ no_ c = disj (conj yes_ (eq w zero)) (conj no_ (ex_in u trees (conj (eq w (pair (pair zero zero) vu)) (proves_ c vu))))
    val names_are_compared = some_program [ux, uy, ua, ub] [decodes vx va, decodes vy vb] (pair vx vy)
          (fn w => answer w (eq va vb) (neg (eq va vb)) (oneg (A.equal (quotation va) (quotation vb))))
    fun beginning (form, begins) = some_program [ux, uc] [decodes vx vc] vx
          (fn w => answer w (form vc) (neg (form vc)) (oneg (Ev.code_begins begins (quotation vc))))
    val some_is_recognised = beginning (L.some_formula, "some")
    val all_is_recognised = beginning (L.all_formula, "all")
    (* object_codes: the codes whose variables, free or bound, are object names. object_expressions: the terms and formulas among them.
       [WHY] Another code may have constants, about which the recursion says nothing. *)
    val object_codes = Fr.codes_over object_names
    val () = define_form ("isObjectExpressionClosed", ["r"], conjs
      ([all_in y object_names (inr (variable vy)), inr zero_, inr code_bot, all_in a vr (inr (A.succ va))] @
       List.map (fn (_, f) => all_in a vr (all_in b vr (inr (sy f [va, vb])))) two_symbols @
       [all_in y object_names (all_in a vr (inr (A.forall vy va)))]))
    val () = define_term ("object_expressions", [], least "isObjectExpressionClosed")
    val expressions = sy "object_expressions" []
    val formulas_are_expressions = all_in n W.omega (all_in c object_codes (imp (disj (mem vc (L.sigma vn)) (mem vc (L.pi vn))) (mem vc expressions)))
    (* a list with all names of c, as a code *)
    val hc = in_ c expressions
    val () = define_form ("isNameListOf", ["w", "c"], ex_in l name_lists (conj (decodes (Var (V "w")) vl) (uses_only (vc, vl))))
    val names_are_listed = some_program [ux, hc] [decodes vx vc] vx (fn w => sy "isNameListOf" [w, vc])

    (* ---- 4: what a list knows of the variables; x is a code of the list l, z one of the name y ---- *)
    val hl = in_ l name_lists
    val (hs, hz) = (in_ s terms_, in_ z trees)
    fun one_longer y = longer (quotation y, variable y, list_)
    val term_is_given = some_program [ux, hl] [decodes vx vl] vx (fn w => is_term_of (vl, w))
    val known_values_are_given = some_program [ux, hl, hs] [decodes vx vl] (pair vx vs) (fn w => knows vs (vl, w))
    val [hf, hg, ht] = List.map (fn x => in_ x trees) [f, g, t]
    val binding_keeps_values = some_program [ux, hl, hz, ny, hg, hf] [decodes vx vl, decodes vz vy, knows list_ (vl, vg), knows (one_longer vy) (vl, vf)]
          (pair vx vz) (proves_ (oimp vg (A.forall vy vf)))
    val listed_value_is_known = some_program [ux, hl, hz, in_ y (names_in vl), hg] [decodes vx vl, decodes vz vy, knows list_ (vl, vg)]
          (pair vx vz) (proves_ (oimp vg (value_of (quotation (variable vy), list_, variable vy))))
    val list_knows_its_values = some_program [ux, hl, ht, hg] [decodes vx vl, is_term_of (vl, vt), knows vt (vl, vg)] vx (proves_ vg)
    (* without programs *)
    val terms_of_lists = all_in l name_lists (all_set t (imp (is_term_of (vl, vt)) (conj (mem vt VL.lists) (mem vt terms_))))
    val terms_have_the_names = all_in l name_lists (all_sets [t, c] (imps [is_term_of (vl, vt), uses_only (vc, vl)] (VL.covers vt vc)))
    val known_values_by_substitution = all_in l name_lists (all_in s terms_ (all_sets [g, f] (imps [knows list_ (vl, vg), knows vs (vl, vf)]
          (A.substitution vf vg list_name vs))))

    (* ---- 5: the program ----
       truth_program p: from the numeral of n and a code of a Sigma_n formula c, p computes a list t of the variables of c and a proof in PA of "the truth
       formula for Sigma_n says c of c and t <-> c". *)
    fun computes_truth (f, level) p = all_in m numerals (all_in n W.omega (imp (stands vm vn) (all_in x trees (all_in c level (imps
          [decodes vx vc, mem vc object_codes] (PC.gives p (pair vm vx) (fn w => sy "isTruthProof" [f, vc, w])))))))
    val () = define_form ("isTruthProof", ["f", "c", "w"], ex_in t VL.lists (ex_in u trees (conjs [VL.covers vt vc, eq (Var (V "w")) (pair vt vu),
          proof vu (iff_ (truth_at vf (quotation vc, vt), vc)) pa])))
    val program_for_sigma = ex_in p programs (computes_truth (S.sigma_truth vn, L.sigma vn) vp)
    val program_for_pi = ex_in p programs (computes_truth (S.pi_truth vn, L.pi vn) vp)
  end
end;
