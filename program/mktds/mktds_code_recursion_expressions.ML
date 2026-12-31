(* program/mktds/mktds_code_recursion_expressions.ML: the formulas of the arithmetical hierarchy whose variables are object names are object expressions.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_code_recursion.ML.dev.md. *)
use "mktds/mktds_truth_program_statements.ML";
structure MKTDSCodeExpressions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTruthProgramStatements
    structure W = MKTDSTheoryTowers
    val (element, member_set, variable) = (A.element, A.member_set, A.variable)
    fun wrong s = raise MKTDS ("code_expressions: " ^ s)
    val n = V "n" val vn = Var n
    val (y', a', b') = (V "y'", V "a'", V "b'")
    val [vy', va', vb'] = List.map Var [y', a', b']
    fun code_const y = sy "code_const" [y]
  in
    (* ---- the parts of a code over a class of names ---- *)
    val codes_over_have_parts =    (* all n. all c in codes_over(n): if c is a variable, an application or a binder, its parts are of the same kind *)
      let
        fun over u = mem u (Fr.codes_over vn)
        val forms = [([y'], variable vy', mem vy' vn), ([a', b'], code_app va' vb', conj (over va') (over vb')), ([y', a'], code_bind vy' va',
            conj (mem vy' vn) (over va'))]
        fun claim c = conjs (List.map (fn (xs, u, q) => all_sets xs (imp (eq c u) q)) forms)
        (* facts: about the parts of c, in the same order as the conclusion of its own form *)
        fun case_ i c facts =
          let val sets = List.map member_set facts
              fun part (k, (xs, u, q)) =
                let val e = assume (eq c u) val own = List.map (assume o set o Var) xs
                    val th = let val es = L.equal_parts (own @ sets) e
                             in if i = k then andIs (ListPair.map (fn (e, h) => move (fn w => case concl h of Node (_, _, [_, t]) => mem w t | _ =>
                                 wrong "case_") e h) (es, facts))
                                else wrong "case_" end handle L.Different no => raa q no
                in allSetIs xs (impI (concl e) th) end
          in andIs (List.map part (numbered forms)) end
        val th = Fr.induction_over vn claim
          [fn [(h, _)] => case_ 1 (variable (element h)) [h] | _ => wrong "variable", fn [(h, _)] => case_ 0 (code_const (element h)) [h] | _ =>
              wrong "constant",
           fn [(h1, _), (h2, _)] => case_ 2 (code_app (element h1) (element h2)) [h1, h2] | _ => wrong "application",
           fn [(h1, _), (h2, _)] => case_ 3 (code_bind (element h1) (element h2)) [h1, h2] | _ => wrong "binder"]
      in allI n th end
    (* from |- u in codes_over(n) these facts, and |- y in n for the names, for all parts that are variables here; u is opened *)
    fun parts_over sets hu =
      let
        val (u, names) = case concl hu of Node (_, _, [u, Node (_, _, [names])]) => (u, names) | _ => wrong "parts_over"
        fun have k us =
          let val th = List.nth (parts 3 (allInE (MKTDSArithmeticLaws.renamed (allE names codes_over_have_parts)) hu), k)
          in impE (at_with (List.map (is_set sets) us) us th) (refl u) end
      in case u of
          Var _ => [hu]
        | Node ("code_var", _, [y]) => [have 0 [y]]
        | Node ("code_const", _, _) => []
        | Node ("code_app", _, [a, b]) => let val th = have 1 [a, b] in parts_over sets (andE1 th) @ parts_over sets (andE2 th) end
        | Node ("code_bind", _, [y, a]) => let val th = have 2 [y, a] in andE1 th :: parts_over sets (andE2 th) end
        | Node _ => let val e = unfold (body_variables u) u in parts_over sets (move (fn w => mem w (Fr.codes_over names)) e hu) end
        | _ => wrong "parts_over" end

    (* ---- object expressions ---- *)
    val expressions = T.expressions
    val symbols = ["code_var", "pa_zero", "code_bot", "pa_succ"] @ List.map #2 T.two_symbols @ ["code_forall"]
    (* |- u in object_expressions, from |- y in the object names for its names y, and |- v in object_expressions for its parts v; other symbols are opened *)
    fun expression hs u =
      case List.find (fn h => concl h = mem u expressions) hs of
        SOME h => h
      | NONE => (case u of
          Node (f, _, us) =>
            (case List.find (fn (_, g) => g = f) (numbered symbols) of
              SOME (i, _) =>
                let val facts = List.map (fn (k, v) => if f = "code_var" orelse (f = "code_forall" andalso k = 1)
                                            then (case List.find (fn h => concl h = mem v T.object_names) hs of SOME h => h | NONE => wrong "a name")
                                                else expression hs v) (numbered us)
                in A.in_least (u, expressions) (is_set (List.map member_set facts) u) (fn (cs, lift) =>
                     List.foldl (fn (h, c) => allInE c (case concl h of Node (_, _, [_, t]) => if t = expressions then lift h else h | _ =>
                         h)) (List.nth (cs, i - 1)) facts) end
            | NONE => let val e = unfold (body_variables u) u in move (fn w => mem w expressions) (sym e) (expression hs (definiens e)) end)
        | _ => wrong "expression")
    fun claim u = imp (mem u T.object_codes) (mem u expressions)
    (* |- claim u: known: |- claim v for the parts v, or |- v in a set *)
    fun by_parts u known =
      let
        val h = assume (mem u T.object_codes)
        val sets = List.mapPartial (fn h => case concl h of Node ("In", _, _) => SOME (member_set h) | _ => NONE) known
        val parts_ = parts_over sets h
        fun up p = case concl p of
            Node (_, _, [v, t]) => if t = T.object_names then [p] else List.mapPartial (fn k => if concl k = claim v then SOME (impE k p) else NONE) known
          | _ => wrong "by_parts"
      in impI (concl h) (expression (List.concat (List.map up parts_)) u) end
    val terms_are_expressions = K.least_induction ("isTermClosed", A.terms) claim
      (let fun one f (h, SOME p) = by_parts (f (element h)) [h, p] | one _ _ = wrong "term"
           fun two f (h1, SOME p1) (h2, SOME p2) = by_parts (f (element h1) (element h2)) [h1, p1, h2, p2] | two _ _ _ = wrong "term"
       in [fn [(h, _)] => by_parts (variable (element h)) [h] | _ => wrong "term", fn _ => by_parts A.pa_zero [], fn [h] => one A.succ h | _ => wrong "term",
           fn [h, k] => two A.plus h k | _ => wrong "term", fn [h, k] => two A.times h k | _ => wrong "term"] end)
    fun term_claim ht = allInE terms_are_expressions (#1 (L.plain_term_parts ht))                (* ht: |- t in plain_terms *)
    val bounded_are_expressions = L.bounded_induction claim
      [fn _ => by_parts code_bot [],
       fn [(ha, _), (hb, _)] => by_parts (A.equal (element ha) (element hb)) [ha, hb, term_claim ha, term_claim hb] | _ => wrong "equation",
       fn [(ha, SOME p), (hb, SOME q)] => by_parts (oimp (element ha) (element hb)) [ha, hb, p, q] | _ => wrong "implication",
       fn [(hy, _), (hz, _), (ht, _), (hc, SOME p)] =>
            by_parts (sy MKTDSArithmeticFormulas.bounded_all (List.map element [hy, hz, ht, hc])) [hy, hz, ht, hc, p, term_claim (hd (parts 4
                (A.out_of ht)))] | _ => wrong "bounded"]
    val formulas_are_expressions =
      let
        val c' = V "c'" val vc' = Var c'
        fun all_ l = all_in c' l (claim vc')
        fun p n = conj (all_ (L.sigma n)) (all_ (L.pi n))
        fun closed_ (induct, make) (goes, l) h =
          let val th = induct l claim [fn [(hc, _)] => allInE h hc | _ => wrong "level",
                fn [(hy, _), (hc, SOME q)] => by_parts (make (element hy) (element hc)) [hy, hc, q] | _ => wrong "level"]
              val whole = right_side goes
          in move all_ (sym goes) (allInI c' whole (allInE th (assume (mem vc' whole)))) end
        val start = allInI c' L.bounded (allInE bounded_are_expressions (assume (mem vc' L.bounded)))
        fun step hn h = andI2 (closed_ (L.some_induction, R.exists) (allInE L.sigma_goes_on hn, L.pi (element hn)) (andE2 h))
                              (closed_ (L.all_induction, A.forall) (allInE L.pi_goes_on hn, L.sigma (element hn)) (andE1 h))
        val levels = L.both_kinds p (andI2 (move all_ (sym L.sigma_begins) start) (move all_ (sym L.pi_begins) start)) step
        val (hn, hc) = (assume (mem vn W.omega), assume (mem vc T.object_codes))
        val both_ = allInE (MKTDSArithmeticLaws.renamed levels) hn
        fun one own l = impE (allInE (own both_) (assume (mem vc l))) hc
        val h = assume (disj (mem vc (L.sigma vn)) (mem vc (L.pi vn)))
      in allInI n W.omega (allInI c T.object_codes (impI (concl h) (orE2 h (one andE1 (L.sigma vn)) (one andE2 (L.pi vn))))) end
  end
end;
