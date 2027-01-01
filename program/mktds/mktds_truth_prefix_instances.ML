(* program/mktds/mktds_truth_prefix_instances.ML: programs for the instances of the theorems of mktds_truth_prefix_facts.ML, and the rule that takes the first
   quantifier of a formula into the list of values. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_truth_prefix_facts.ML.dev.md.

   p is the name of the first move, t the term for the list of the other moves. *)
use "mktds/mktds_truth_bounded.ML";
use "mktds/mktds_truth_prefix_renaming.ML";
structure MKTDSTruthPrefixInstances =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramInstances MKTDSTruthPrefixRules MKTDSTruthPrefixLevels
    structure A = MKTDSArithmetic
    structure C = MKTDSArithmeticSearch
    structure F = MKTDSArithmeticFormulas
    structure N = MKTDSExtensionNumeralSums
    structure PF = MKTDSTruthPrefixFacts
    structure Q = MKTDSQuantifierRules
    structure R = MKTDSExtensionTruth
    structure RN = MKTDSTruthPrefixRenaming
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure Sy = MKTDSSymbolPrograms
    structure TB = MKTDSTruthBounded
    val (element, member_set, variable, forall, exists, iff_, pair_) = (A.element, A.member_set, A.variable, A.forall, R.exists, Q.iff_, F.pa_pair)
    datatype step = datatype RP.step
    fun wrong s = raise MKTDS ("prefix instances: " ^ s)
    val [a, b, p, q, t, x] = List.map V ["a", "b", "p", "q", "t", "x"]
    val [vp, vq, vt, vx] = List.map Var [p, q, t, x]
    val nothing_known = {trees = [], codes = [], absent = []} : known
  in
    val hp = S.in_ p A.names
    val ht = S.in_ t A.terms
    val (cx, cq) = (S.in_ x S.closed_terms, S.in_ q S.closed_terms)
    val ny = S.in_ y S.object_names
    fun is_not u v = neg (eq u v)
    (* |- u in pa_terms, by one lemma for each symbol; hs: such theorems, and |- y in names, for the parts that are not opened. [WHY] The number of a formula
       has its parts more than once in its definition, so a proof that opens all symbols takes minutes *)
    val term_lemmas = ref [] : ((string * int) * thm) list ref
    fun term_of hs u = case List.find (fn h => element h = u) hs of
        SOME h => if left_side h = u andalso (case concl h of Node (_, _, [_, k]) => k = S.closed_terms | _ => false) then MKTDSArithmeticEquations.term_of
           h else h
      | NONE => (case u of
          Node ("code_var", _, [y]) => A.variable_term (case List.find (fn h => element h = y) hs of SOME h => h | NONE => name_theorem y)
        | Node ("pa_zero", _, _) => A.zero_term
        | Node ("pa_succ", _, [a]) => A.succ_term (term_of hs a)
        | Node ("pa_plus", _, [a, b]) => A.plus_term (term_of hs a) (term_of hs b)
        | Node ("pa_times", _, [a, b]) => A.times_term (term_of hs a) (term_of hs b)
        | Node (f, [], us) => List.foldl (fn (v, th) => allInE th (term_of hs v)) (MKTDSArithmeticLaws.renamed (term_lemma (f, length us))) us
        | _ => wrong "term_of")
    and term_lemma (f, n) = case List.find (fn (k, _) => k = (f, n)) (!term_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = List.take (MKTDSProgramSteps.argument_names, n)
              val e = R.definition (sy f (List.map Var xs))
              val h = move (fn w => mem w A.terms) (sym e) (term_of (List.map (fn x => assume (mem (Var x) A.terms)) xs) (definiens e))
              val th = List.foldr (fn (x, th) => allInI x A.terms th) h xs
          in (term_lemmas := ((f, n), th) :: !term_lemmas; th) end

    (* ---- the instances of the theorems about the first move ---- *)
    val plain_names = [F.n_, F.u_, F.a_, F.b_, F.c_, PF.m_, PF.x_, PF.q_, PF.e_, PF.v_, PF.k_]
    val fixed_names = [S.list_name, v_, k_, F.y_, F.w_, F.z_] @ plain_names
    fun move_side p = List.map (is_not p) fixed_names
    fun moves_side t = List.map (fn z => not_free z t) plain_names
    val instance_side = move_side vp @ moves_side vt
    val (list_, v', k') = (S.list_, variable v_, variable k_)
    val (arg_v, arg_k) = (variable_argument [] hv, variable_argument [] hk)
    val arg_p = variable_argument (List.map assume (move_side vp)) hp
    val arg_t = {term = ht, absent = fn z => assume (not_free z vt)}
    (* |- PA proves c, from |- PA proves "for all n_, c". [WHY] by a lemma for all formulas: with the codes opened this took minutes *)
    val detached =
      let fun says c = MKTDSArithmeticEquations.shows c
          val (h1, h2) = (assume (says (oimp va vb)), assume (says va))
      in allSetIs [a, b] (impIs [concl h1, concl h2] (A.in_pa [assume (set va), assume (set vb)] vb (MKTDSProofCodes.App (MKTDSProofCodes.Known h1,
         MKTDSProofCodes.Known h2)))) end
    fun at_n_ th = case concl th of
        Node (_, _, [_, all_ as Node ("code_forall", _, [_, c])]) =>
          let val hc = R.plain_is_code (R.over [] c)
              val same = allInE (at_with [member_set hn] [F.n_] MKTDSArithmeticBounds.substitution_of_itself) hc
              val axiom = A.proved (A.instantiation_member hn (A.variable_term hn) same)
          in impEs (at_with [is_set [] all_, member_set hc] [all_, c] detached) [axiom, th] end
      | _ => wrong "at_n_"
    fun projection i cs s = case (i, cs) of
        (_, [_]) => s
      | (0, c :: cs) => Q.and_first (c, MKTDSExtensionAssignments.code_and_ cs) s
      | (_, c :: cs) => projection (i - 1) cs (Q.and_second (c, MKTDSExtensionAssignments.code_and_ cs) s)
      | _ => wrong "projection"
    (* one program for each formula of cs: the theorem th says all of them, for all values of the variables *)
    fun programs_of hs th args cs =
      let val (s, c) = instance_of (List.map assume instance_side @ List.map member_set hs) (at_n_ th) args
          val () = if c = MKTDSExtensionAssignments.code_and_ cs then () else wrong "programs_of: another formula"
      in List.map (fn (i, c) => RP.proof_rule hs instance_side [] c (projection (i - 1) cs s)) (numbered cs) end
    val quantified_inputs = [hp, ht, cq, cx]
    fun quantified_at signs (p, t, q, x) = PF.quantified_facts signs (variable p, x, q, list_, v', k', t)
    fun quantified (signs, th) = programs_of quantified_inputs th
          [arg_t, arg_p, closed_argument cx, closed_argument cq, list_argument, arg_v, arg_k] (quantified_at signs (vp, vt, vq, vx))
    val some_signs = (PF.some_sign, "code_exists")
    val all_signs = (PF.all_sign, "code_forall")
    val quantified_some = quantified (some_signs, PF.some_is_proved)
    val quantified_all = quantified (all_signs, PF.all_is_proved)
    val passed_inputs = [hp, ht, cx]
    fun passed_at signs (p, t, x) = PF.passed_facts signs (variable p, x, list_, t)
    fun passed (signs, th) = programs_of passed_inputs th [arg_t, arg_p, closed_argument cx, list_argument] (passed_at signs (vp, vt, vx))
    val passed_some = passed ((PF.some_sign, "some"), PF.some_passed_proved)
    val passed_all = passed ((PF.all_sign, "all"), PF.all_passed_proved)

    (* ---- a term is the value of some variable ---- *)
    val reflexive = #2 (N.by_points (forall F.v1 (A.equal (variable F.v1) (variable F.v1)))
          (MKTDSTruthClauses.for_points (fn ([h], _) => (fn _ => refl (element h)) | _ => wrong "reflexive")))
    fun some_value e =           (* (y, t): not for all y, not e(y, t), if y is not free in t *)
      let val side = [not_free y_ vt]
          val sets = List.map member_set [hy, ht]
          val c = oneg (e (variable y_, vt))
          val put_ = put_for (List.map assume side @ sets, []) y_ arg_t c
          val same = #1 (instance_of sets reflexive [arg_t])
          val all_ = forall y_ c
      in RP.proof_rule [hy, ht] side [] (oneg all_) (Lam (all_, App (App (Axiom (A.instantiation_member hy ht put_), Assumed all_), same))) end
    val some_left = some_value (fn (y, t) => A.equal y t)
    val some_right = some_value (fn (y, t) => A.equal t y)

    (* ---- the move p can be written with the parameters v and k ---- *)
    val some_parts =
      let
        val m = PF.m_ val hm = F.name_of m
        fun no p (a, b) = oneg (PF.may_be_move (p, a, b))
        fun all_ p (a, b) = TB.all_two (a, b) (no p)
        val (hv', hk') = (F.name_of PF.v_, F.name_of PF.k_)
        val (old, new) = (all_ (variable m) (v_, k_), all_ (variable m) (PF.v_, PF.k_))
        val there = TB.renamed_all (no (variable m)) ((hv, hk), (hv', hk'))
        val c = oneg old
        val th = TB.in_pa c (Lam (old, App (App (itself nothing_known hm (oneg new), Theorem (#2 PF.moves_are_written)), App (Theorem there, Assumed old))))
        val sides = List.map (is_not vp) [v_, k_, F.y_, F.w_, F.z_]
        val (s, c') = instance_of (List.map assume sides @ [member_set hp]) (A.generalised hm th) [variable_argument (List.map assume sides) hp]
        val goal = oneg (all_ (variable vp) (v_, k_))
      in if c' = goal then RP.proof_rule [hp] sides [] goal s else wrong "some_parts" end
  end
end;
