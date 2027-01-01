(* program/mktds/mktds_truth_recursion_parts.ML: the parts of terms, of formulas and of codes over a class of names are of the same kind, and a formula of a
   level has, without its first quantifier, the same level or the level before. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_truth_recursion_parts.ML.dev.md. *)
use "mktds/mktds_truth_recursion_statements.ML";
use "mktds/mktds_code_recursion_expressions.ML";
structure MKTDSTruthRecursionParts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure N = MKTDSArithmeticModel
    structure R = MKTDSExtensionTruth
    fun bounded_all_ (y, z, t, c) = sy MKTDSArithmeticFormulas.bounded_all [y, z, t, c]
    structure W = MKTDSTheoryTowers
    val (element, member_set) = (A.element, A.member_set)
    fun wrong s = raise MKTDS ("truth_recursion_parts: " ^ s)
    val n = V "n" val vn = Var n
    val d = V "d" val vd = Var d
    val hn = assume (mem vn W.omega)
    val renamed = MKTDSArithmeticLaws.renamed
    (* the variables of the claims, with names that no clause has *)
    val [y', d', a', b'] = List.map V ["@y", "@d", "@a", "@b"]
    val [vy', vd', va', vb'] = List.map Var [y', d', a', b']
    fun set_of_var x = assume (set (Var x))
  in
    (* ---- the levels without the first quantifier ---- *)
    fun after_quantifier (induct, level, make, form) =        (* all n in omega. all sets y, d: if Q y d is in the level n + 1, d is *)
      let
        val whole = level (N.next vn)
        fun p c = all_sets [y', d'] (imp (eq c (make vy' vd')) (mem vd' whole))
        val sets = List.map set_of_var [y', d']
        fun with_equation c prove = let val e = assume (eq c (make vy' vd')) in allSetIs [y', d'] (impI (concl e) (prove e)) end
        fun on_core h no = with_equation (element h) (fn e =>
              raa (mem vd' whole) (notE no (move form (sym e) (L.of_form (form (make vy' vd'), make) (hd sets, List.last sets)))))
        fun on_more hy hd_ _ = with_equation (make (element hy) (element hd_)) (fn e =>
              case L.equal_parts (sets @ [member_set hy, member_set hd_]) e of
                  [_, e2] => move (fn w => mem w whole) e2 hd_
                | _ => wrong "after_quantifier")
        val (sy_, sd) = (assume (set vy), assume (set vd))
        val h = assume (mem (make vy vd) whole)
        val th = impE (at_with [sy_, sd] [vy, vd] (allInE (renamed (induct hn p on_core on_more)) h)) (refl (make vy vd))
      in allInI n W.omega (allSetIs [y, d] (impI (concl h) th)) end
    val sigma_after_some = after_quantifier (L.sigma_induction, L.sigma, R.exists, L.some_formula)
    val pi_after_all = after_quantifier (L.pi_induction, L.pi, A.forall, L.all_formula)
    fun lower (induct, level, other, make, form) =            (* all n in omega. all c in the level n + 1: if c does not begin with Q, c is in the other level n *)
      let
        val goal = fn c => mem c (other vn)
        fun p c = imp (neg (form c)) (goal c)
        fun on_core h _ = impI (neg (form (element h))) h
        fun on_more hy hd_ _ =
          let val c = make (element hy) (element hd_) val no = assume (neg (form c))
          in impI (concl no) (raa (goal c) (notE no (L.of_form (form c, make) (member_set hy, member_set hd_)))) end
        val hc = assume (mem vc (level (N.next vn)))
      in allInI n W.omega (allInI c (level (N.next vn)) (allInE (induct hn p on_core on_more) hc)) end
    val sigma_is_pi = lower (L.sigma_induction, L.sigma, L.pi, R.exists, L.some_formula)
    val pi_is_sigma = lower (L.pi_induction, L.pi, L.sigma, A.forall, L.all_formula)

    (* ---- the parts of terms and of bounded formulas ----
       forms: variables xs, a tree u with these parts, and what is claimed of them, if the tree is in the class *)
    fun claim forms c = conjs (List.map (fn (xs, u, q) => all_sets xs (imp (eq c u) q)) forms)
    (* |- claim c, for a tree c made of the members facts; only the form of c itself can be equal to c, and own proves what is claimed then, from the
       equations of the parts *)
    fun by_form forms c facts own =
      let fun part (xs, u, q) =
            let val e = assume (eq c u) val sets = List.map set_of_var xs @ List.map member_set facts
                val result = SOME (L.equal_parts sets e) handle L.Different no => (ignore no; NONE)
                val th = case result of SOME es => own (q, e, es) | NONE => raa q ((ignore (L.equal_parts sets e); wrong "by_form") handle L.Different no => no)
            in allSetIs xs (impI (concl e) th) end
      in andIs (List.map part forms) end
    fun moved_parts facts (_, _, es) = andIs (ListPair.map (fn (e, h) => case concl h of Node (_, _, [_, t]) => move (fn w => mem w t) e h | _ => wrong "parts") (es, facts))
    fun same_kind forms c facts = by_form forms c facts (moved_parts facts)
    (* |- all sets xs: if the i-th form u(xs) is in the class, the claim for xs *)
    fun form_theorem class_ th i (xs, make) =
      let val us = List.map Var xs val u = make us val h = assume (mem u class_) val sets = List.map set_of_var xs
          val own = allInE (renamed th) h
      in allSetIs xs (impI (concl h) (impE (at_with sets us (List.nth (parts 3 own, i))) (refl u))) end
    fun one f us = f (hd us)
    fun two f us = f (hd us) (List.last us)
    val both_in = fn t => conj (mem va' t) (mem vb' t)
    val term_parts =
      let val forms = [([a'], A.succ va', mem va' A.terms), ([a', b'], A.plus va' vb', both_in A.terms), ([a', b'], A.times va' vb', both_in A.terms)]
          fun made f hs = let val hs = List.map #1 hs in same_kind forms (f (List.map element hs)) hs end
      in K.least_induction ("isTermClosed", A.terms) (claim forms)
           [made (one A.variable), made (fn _ => A.pa_zero), made (one A.succ), made (two A.plus), made (two A.times)] end
    val parts_of_next = form_theorem A.terms term_parts 0 ([a], one A.succ)
    val parts_of_sum = form_theorem A.terms term_parts 1 ([a, b], two A.plus)
    val parts_of_product = form_theorem A.terms term_parts 2 ([a, b], two A.times)
    val bounded_parts =
      let
        fun is_bounded_all (y, d) = ex_in z R.plain (ex_in u (L.bounds_for y vz) (ex_in a L.bounded (eq (A.forall y d) (bounded_all_ (y, vz, vu, va)))))
        val forms = [([a', b'], A.equal va' vb', both_in L.plain_terms), ([a', b'], oimp va' vb', both_in L.bounded),
              ([y', d'], A.forall vy' vd', is_bounded_all (vy', vd'))]
        fun made f hs = let val hs = List.map #1 hs in same_kind forms (f (List.map element hs)) hs end
        fun quantified [(hy, _), (hz, _), (hu, _), (hc, _)] =
              let
                val [y0, z0, u0, c0] = List.map element [hy, hz, hu, hc]
                (* the equation of the names turns what is known of y into the same for the given name *)
                fun own (_, e, e1 :: _) =
                      let
                        val whole = move (fn w => eq (A.forall vy' vd') (bounded_all_ (w, z0, u0, c0))) e1 (sym e)
                        val hu' = move (fn w => mem u0 (L.bounds_for w z0)) e1 hu
                        fun body_c z u c = eq (A.forall vy' vd') (bounded_all_ (vy', z, u, c))
                        fun body_u z u = ex_in a L.bounded (body_c z u va)
                      in exInI z (ex_in u (L.bounds_for vy' vz) (body_u vz vu)) hz (exInI u (body_u z0 vu) hu' (exInI a (body_c z0 u0 va) hc whole)) end
                  | own _ = wrong "quantified"
              in by_form forms (bounded_all_ (y0, z0, u0, c0)) [hy, hz, hu, hc] own end
          | quantified _ = wrong "quantified"
      in L.bounded_induction (claim forms) [made (fn _ => code_bot), made (two A.equal), made (two oimp), quantified] end
    val sides_of_bounded = form_theorem L.bounded bounded_parts 0 ([a, b], two A.equal)
    val parts_of_bounded = form_theorem L.bounded bounded_parts 1 ([a, b], two oimp)
    val bounded_after_all = form_theorem L.bounded bounded_parts 2 ([y, d], two A.forall)

    (* ---- the parts of codes over a class of names ---- *)
    val [name_of_variable, parts_of_code, parts_of_binder] =
      let val th = allE vn MKTDSCodeExpressions.codes_over_have_parts
          fun at i form = allI n (form_theorem (Fr.codes_over vn) th i form)
      in [at 0 ([y], one A.variable), at 1 ([a, b], two (fn a => fn b => code_app a b)), at 2 ([y, a], two (fn y => fn a => code_bind y a))] end
  end
end;
