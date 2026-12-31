(* program/mktds/mktds_horner_programs.ML: programs that calculate with polynomials in Horner form and prove in PA what they calculate: a number times a
   polynomial, and the sum of two. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_polynomials.ML.dev.md. *)
use "mktds/mktds_polynomials.ML";
structure MKTDSHornerPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
         MKTDSChainRecursion MKTDSPolynomials
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure X = MKTDSExtensionArithmetic
    val (element, member_set, trees, numerals, programs) = (A.element, A.member_set, M.trees, A.numerals, T.programs)
    val (plus, times, equal, zero_) = (A.plus, A.times, A.equal, A.pa_zero)
    val [m, s, w, k] = List.map V ["m", "s", "w", "k"]
    val [vm, vs, vw, vk] = List.map Var [m, s, w, k]
    val (t', y', u') = (V "t'", V "y'", V "u'")
    fun wrong _ = raise MKTDS "horner_programs"
    val hx = assume (is_tree vx)
    fun tree_of h = allInE T.numerals_are_trees h
    val X_ = variable_
  in
    (* ---- values ----
       a value of a term s of PA is ((t, y), u), where (t, y) is a Horner form and u proves s = t *)
    fun value_body (m, x, s, w) (t, y, u) = conjs [eq w (pair (pair t y) u), mem (pair t y) horner, under m x (equal s t) u]
    val () = define_form ("isHornerValue", ["m", "x", "s", "w"], ex_in
        t' trees (ex_in y' trees (ex_in u' trees (value_body (vm, vx, vs, vw) (Var t', Var y', Var u')))))
    fun horner_value m x s w = sy "isHornerValue" [m, x, s, w]
    type form = {term : run, list : run, member : thm}
    fun form_term (f : form) = result_of (#term f)
    fun form_sets (f : form) = [member_set (#result (#term f)), member_set (#result (#list f))]
    fun form_inner (f : form) = #1 (horner_fact (form_sets f) (#member f))
    fun form_runs (f : form) = [#term f, #list f]
    (* the run of a value ((t, y), u), from the runs of its parts, for a formula defined by body: value w is the formula for the result w *)
    fun form_result (value_, body) hi (f : form) (ru : run, holds) =
      let val rw = both hi (both hi (#term f) (#list f)) ru
          val w = result_of rw val (t0, y0, u0) = (form_term f, result_of (#list f), result_of ru)
          val (t, y, u) = (fresh (), fresh (), fresh ())
          val th = exInI u (body w (t0, y0, Var u)) (#result ru) (andIs [refl w, #member f, holds])
          val th = exInI y (ex_in u trees (body w (t0, Var y, Var u))) (#result (#list f)) th
          val th = exInI t (ex_in y trees (ex_in u trees (body w (Var t, Var y, Var u)))) (#result (#term f)) th
      in (rw, close_def_with [t, y, u] (value_ w) th) end
    fun horner_result hi (m, x, s) = form_result (horner_value m x s, fn w => value_body (m, x, s, w)) hi
    (* use gets the parts of such a value, for the run r of it *)
    fun with_horner hi (r : run) h use = members (open_def h, fn (ht, h) => members (h, fn (hy, h) => members (h, fn (hu, h) =>
      case parts 3 h of
        [e, hD, holds] =>
          let val hs = [ht, hy, hu]
              val (rf, ru) = halves hs hi (renamed_result e r)
              val (rt, ry) = halves hs hi rf
          in use ({term = rt, list = ry, member = hD} : form, (ru, holds)) end
      | _ => wrong ())))
    (* the forms (a, ∅) and (t * x + b, (b, (t, y))) *)
    fun known_run hi rs u = run_for hi rs [] u
    fun number_form hi (ra : run, ha) : form = {term = ra, list = known_run hi [] zero, member = form_base ha}
    fun next_form_of hi (f : form) (rb : run, hb) : form =
      let val rs = rb :: form_runs f val (t, y, b) = (form_term f, result_of (#list f), element hb)
      in {term = known_run hi rs (next_form t b), list = known_run hi rs (pair b (pair t y)), member = form_next (form_sets f) (#member f) hb} end

    (* ---- laws of PA ----
       law n premises c: a premise comes with its coefficient in the sum that proves c, as a function of the points of the variables *)
    val one__ = fn _ : thm list => X.one_
    fun variable_of i = fn hs : thm list => element (List.nth (hs, i))
    fun law n premises c = sentence n (List.foldr (fn ((p, _), c) => oimp p c) c premises) (fn (hs, eqs) => fn q => case q of
        Node (_, _, [s, t]) => X.combine hs (ListPair.map (fn ((_, k), e) => (k hs, e)) (premises, eqs)) (s, t) | _ => wrong ())
    (* the formula under the context that a proof is about *)
    fun shown_formula h = case concl h of Node (_, _, [_, _, c, _]) => c | _ => wrong ()
    (* a judgement for the instance of a law at the terms of args (|- isInnerTerm t), from proofs (r, h) of its premises *)
    fun infer (p : place) rs law args proofs use =
      let val p = knowing rs p
          fun judge (r : run, h) = J {tree = context_tree p (shown_formula h), proof = r, holds = h}
          val parts_ = List.map (member_set o #result) (#known p)          (* a term of args may be a sum of known terms *)
          fun argument_ h : argument = let val {term, absent, sets} = term_argument h in {term = term, absent = absent, sets = sets @ parts_} end
      in derive_in p (detached (instantiated law (List.map argument_ args)) (List.map judge proofs)) (fn j => use (#proof j, #holds j)) end
    fun with_laws laws use = open_context any_context (fn opened =>
      let fun go [] ps = use opened (List.rev ps) | go (l :: ls) ps = with_sentence opened l (fn p => go ls (p :: ps)) in go laws [] end)

    (* ---- recursion on a Horner form ----
       base: |- some j in programs. for all qs and a in numerals, if premises, j gives for ((qs), a) a result with phi a; step: |- some k in programs. for all
       qs, b in numerals and trees t, y, z, if premises, (t, y) is a Horner form and phi t z, k gives for (((qs), (t * x + b, (b, (t, y)))), z) a result
       with phi (t * x + b). |- some p in programs. for all qs and each Horner form (t, y), if premises, p gives for ((qs), (t, y)) a result with phi t *)
    val [t1, y1, b1, z1, a1] = List.map V ["t1", "y1", "b1", "z1", "a1"]
    val [vt1, vy1, vb1, vz1, va1] = List.map Var [t1, y1, b1, z1, a1]
    val [ht1, hy1, hz1] = List.map (assume o is_tree) [vt1, vy1, vz1]
    val [ha1, hb1] = List.map (fn v => assume (mem v numerals)) [va1, vb1]
    val h_form = assume (mem (pair vt1 vy1) horner)
    fun with_chain base step use = members (base, fn (hj, j_law) => members (step, fn (hk, k_law) =>
      members (allInE (allInE (MKTDSArithmeticLaws.renamed chain_recursion) hj) hk, fn (hp, law) =>
        let val law = MKTDSArithmeticLaws.renamed (open_def_with (List.map (fn _ => fresh ()) [1, 2, 3, 4, 5, 6]) law)
        in use (hp, (j_law, andE1 law), (k_law, andE2 law)) end)))
    fun horner_loop qs premises phi base step =
      let
        val q = tuple (List.map element qs)
        val tq = M.tree (List.map as_tree qs) q
        val facts = List.map assume premises
      in with_chain base step (fn (hp, (j_law, at_base), (k_law, at_next)) =>
        let
          val p = element hp
          fun goal (t, y) = gives_w p (pair q (pair t y)) (phi t)
          fun give (t, y) (hw, c, h) = gives_result p (pair q (pair t y)) (phi t) (hw, c, h)
          val th = horner_induction (t1, y1, goal (vt1, vy1))
            [fn (_, _, [(ha, _)]) => members (all_law j_law (qs @ [ha]) facts, fn (hw, h) =>
               give (element ha, zero) (hw, law_at at_base [tq, tree_of ha, hw] [andE1 h], andE2 h)) | _ => wrong (),
             fn (_, sets, [(hf, SOME ih), (hb, _)]) =>
               let val (t, y) = parts_of_pair hf val (i, hy) = horner_fact sets hf val ht = term_tree i
                   val e = next_form t (element hb)
                   val hc = M.tree [ht, hy] (pair t y)
               in members (ih, fn (hz, h) => members (all_law k_law (qs @ [hb, ht, hy, hz]) (facts @ [hf, andE2 h]), fn (hw, h') =>
                    give (e, pair (element hb) (pair t y)) (hw, law_at at_next [tq, M.tree [ht, tree_of hb] e, tree_of hb, hc, hz, hw] [andE1 h, andE1 h'],
                        andE2 h'))) end | _ => wrong ()]
            h_form
          val th = impE (impI (set vt1) (impE (impI (set vy1) th) (member_set hy1))) (member_set ht1)
        in exInI k (typed_all (qs @ [ht1, hy1]) (imps (premises @ [concl h_form]) (gives_w vk (pair q (pair vt1 vy1)) (phi vt1)))) hp
             (all_trees (qs @ [ht1, hy1]) (impIs (premises @ [concl h_form]) th)) end) end
    (* the same from the bodies of the two programs. base hi rqs (ra, ha), step hi rqs (f, (rb, hb)) (rz, |- phi t z), each with the function for the end *)
    fun horner_program qs premises phi base step =
      let val q = tuple (List.map element qs) val n = length qs
          val ih = assume (phi vt1 vz1)
      in horner_loop qs premises phi
           (exists_program (qs @ [ha1]) premises (pair q va1) (phi va1) (fn (hi, rs) => fn done => base hi (List.take (rs, n)) (List.last rs, ha1) done))
           (exists_program (qs @ [hb1, ht1, hy1, hz1]) (premises @ [concl h_form, concl ih])
              (pair (pair q (pair (next_form vt1 vb1) (pair vb1 (pair vt1 vy1)))) vz1) (phi (next_form vt1 vb1)) (fn (hi, rs) => fn done =>
              case List.drop (rs, n) of [_, rb, rt, ry, rz] => step hi (List.take (rs, n)) ({term = rt, list = ry, member = h_form}, (rb, hb1)) (rz,
                  ih) done | _ => wrong ())) end
    (* its use: |- premises, the runs of qs with the theorems about their types, and the form *)
    fun use_horner hi program_ (rqs : (run * thm) list) hs (f : form) use =
      run_program hi program_ (both hi (tuple_run hi (List.map #1 rqs)) (both hi (#term f) (#list f))) (List.map #2 rqs @ [#result (#term f),
          #result (#list f)]) (hs @ [#member f]) use

    (* ---- a number times a polynomial ---- *)
    val hc = assume (mem vc numerals)
    val scale_law = law 6 [(equal (times xw xt) xu, variable_of 5), (equal (times xw xy) xx, one__)]
      (equal (times xw (plus (times xt xc) xy)) (plus (times xu xc) xx))
    val scale_program =          (* c * t *)
      with_laws [scale_law] (fn opened => fn [next_] => members (given_context any_context product_program, fn products =>
        horner_program [hx, hc] [] (fn t => horner_value vm vx (times vc t))
          (fn hi => fn [rx, rc] => (fn (ra, ha) => fn done =>
             operate (place_of hi rx [rc, ra] [] opened) products ((rc, hc), (ra, ha)) (fn (n, proof) =>
                 done (horner_result hi (vm, vx, times vc (element ha)) (number_form hi n) proof))) | _ => wrong)
          (fn hi => fn [rx, rc] => (fn (f, b as (rb, hb)) => fn (rz, ih) => fn done =>
             with_horner hi rz ih (fn (g, proof) => 
               let val p = place_of hi rx ([rc, rb] @ form_runs f @ form_runs g) [] opened
               in operate p products ((rc, hc), b) (fn (n, proof') =>
                    infer p [#1 n] next_ [inner_numeral hc, form_inner f, form_inner g, inner_numeral hb, inner_numeral (#2 n), inner_variable] [proof,
                        proof'] (fn proof =>
                      done (horner_result hi (vm, vx, times vc (next_form (form_term f) (element hb))) (next_form_of hi g n) proof))) end)) | _ => wrong))
                          | _ => wrong ())
  end
end;
