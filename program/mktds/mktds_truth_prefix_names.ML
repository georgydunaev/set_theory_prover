(* program/mktds/mktds_truth_prefix_names.ML: which variables are free in the truth formulas, in their parts and in the lists of moves. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_truth_prefix_facts.ML.dev.md. *)
use "mktds/mktds_truth_prefix_moved.ML";
structure MKTDSTruthPrefixNames =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure N = MKTDSArithmeticModel
    structure PI = MKTDSProgramInstances
    structure PM = MKTDSTruthPrefixMoved
    structure Q = MKTDSQuantifierPrefix
    structure R = MKTDSExtensionTruth
    structure RP = MKTDSRulePrograms
    structure ST = MKTDSSigmaTruth
    structure TP = MKTDSTreeProofs
    structure V' = MKTDSMetalemmaVerifier
    structure W = MKTDSTheoryTowers
    val (element, set_of, omega, next, names) = (A.element, A.member_set, W.omega, N.next, A.names)
    val [f, k, n, t, x, z] = List.map V ["f", "k", "n", "t", "x", "z"]
    val [vf, vk, vn, vt, vx, vz] = List.map Var [f, k, n, t, x, z]
    val n_ = F.n_
    val code_true_after = MKTDSEvaluationFormulas.code_true_after
    fun rewritten p e th = move p (sym e) th
    val (hf, hn, hz) = (assume (mem vf V'.codes), assume (mem vn omega), assume (mem vz names))
    val at_typed = MKTDSProgramSteps.at_typed
    val terms_are_codes = MKTDSArithmeticSearch.terms_are_codes
  in
    fun by_steps p base step = allInI n omega (W.natural_induction (n, p vn) base step hn)

    (* ---- z is not free in u, where u may bind z ----
       facts: |- not z = y, for the variables y that are free in u, and |- z is not free in v, for the parts v that are not opened *)
    val simple_symbols = ["code_var", "code_const", "pa_eq", "pa_zero", "pa_succ", "pa_plus", "pa_times", "pa_pair"]         (* they bind nothing *)
    fun absent_any facts z u = case List.find (fn th => concl th = not_free z u) facts of
        SOME th => th
      | NONE =>
          let fun lemma th ts hs = impEs (at_with (List.map (is_set facts) ts) ts th) hs
          in case u of
              Node ("code_bind", _, [y, a]) => if z = y then lemma TP.absent_own_binder [y, a] [] else two_cases (eq z y)
                (fn e => move (fn w => not_free w u) (sym e) (lemma TP.absent_own_binder [y, a] []))
                (fn no => lemma TP.absent_binder [z, y, a] [absent_any (no :: notI (eq y z) (notE no (sym (assume (eq y z)))) :: facts) z a])
            | Node ("code_app", _, [a, b]) => lemma TP.absent_application [z, a, b] [absent_any facts z a, absent_any facts z b]
            | Node (f, _, us) => if not (null us orelse List.exists (fn g => g = f) simple_symbols)
                                then let val e = R.definition u in move (not_free z) (sym e) (absent_any facts z (definiens e)) end
                                else PI.under_sets facts (PI.absent_from (facts, []) z u)
            | _ => raise MKTDS "absent_any" end

    (* ---- the formulas with quantifiers ---- *)
    val prefixes_are_codes =                           (* f in codes, n in omega: some_prefix(f, n) and all_prefix(f, n) are codes *)
      let
        val {some_begins, all_begins, some_goes_on, all_goes_on} = Q.prefixes (set_of hf)
        fun in_ e th = rewritten (fn w => mem w V'.codes) e th
        fun p n = conj (mem (Q.some_prefix vf n) V'.codes) (mem (Q.all_prefix vf n) V'.codes)
        fun step hn h =
          let fun one (make, h, e) = in_ (allInE e hn) (PM.code [Q.move_is_name hn, h] (make (Q.move_name (element hn)) (element h)))
          in andI2 (one (R.exists, andE2 h, some_goes_on)) (one (A.forall, andE1 h, all_goes_on)) end
      in allInI f V'.codes (by_steps p (andI2 (in_ some_begins hf) (in_ all_begins hf)) step) end
    (* all z in names, t in codes. z is not free in "for some z, t" and in "for all z, t" *)
    val (own_exists, own_forall) =
      let val ht = assume (mem vt V'.codes)
          fun one make = allInI z names (allInI t V'.codes (absent_any [set_of hz, set_of ht] vz (make vz vt)))
      in (one R.exists, one A.forall) end
    val absent_from_prefixes =                         (* z is an earlier move or not free in f: z is not free in some_prefix(f, n) and all_prefix(f, n) *)
      let
        val {some_begins, all_begins, some_goes_on, all_goes_on} = Q.prefixes (set_of hf)
        fun given_ n = disj (mem vz (Q.earlier n)) (not_free vz vf)
        fun says n = conj (not_free vz (Q.some_prefix vf n)) (not_free vz (Q.all_prefix vf n))
        fun p n = imp (given_ n) (says n)
        fun in_ e th = rewritten (not_free vz) e th
        val base = impI (given_ zero) (orE2 (assume (given_ zero))
              (members (A.out_of (assume (mem vz (Q.earlier zero))), fn (hk, _) => raa (says zero) (MKTDSTruthClasses.not_in_empty hk)))
              (let val h = assume (not_free vz vf) in andI2 (in_ some_begins h) (in_ all_begins h) end))
        fun step hn ih =
          let
            val n' = element hn val m = Q.move_name n'
            val h = assume (given_ (next n'))
            val at_n = allInE (allInE prefixes_are_codes hf) hn
            fun after h =
              let fun one (make, own, other, e) = in_ (allInE e hn) (absent_any [own h, set_of hz, set_of (Q.move_is_name hn), set_of (own at_n)] vz (make
                 m other))
              in andI2 (one (R.exists, andE2, Q.all_prefix vf n', some_goes_on)) (one (A.forall, andE1, Q.some_prefix vf n', all_goes_on)) end
            fun from_ih th = after (impE ih th)
            val cases = orE2 h
              (let val old = Q.earlier_or_last (hn, assume (mem vz (Q.earlier (next n'))))
                   val (p1, p2) = case concl old of Node (_, _, [p1, p2]) => (p1, p2) | _ => raise MKTDS "step"
                   fun same e =
                     let fun one (own, law, e') = in_ (allInE e' hn) (move (fn w => not_free w (definiens (allInE e' hn))) (sym e)
                                (allInE (allInE law (Q.move_is_name hn)) (own at_n)))
                     in andI2 (one (andE2, own_exists, some_goes_on)) (one (andE1, own_forall, all_goes_on)) end
               in orE2 old (from_ih (orI1 (not_free vz vf) (assume p1))) (same (assume p2)) end)
              (from_ih (orI2 (mem vz (Q.earlier n')) (assume (not_free vz vf))))
          in impI (concl h) cases end
      in allInI z names (allInI f V'.codes (by_steps p base step)) end

    (* ---- the lists of moves ---- *)
    val absent_from_moved =                            (* all z, k in names, t in pa_terms. not z = k, z not free in t --> z is not free in ((sign, k), t) *)
      let val (hk, ht) = (assume (mem vk names), assume (mem vt A.terms))
          val (no, h) = (assume (neg (eq vz vk)), assume (not_free vz vt))
          val no' = notI (eq vk vz) (notE no (sym (assume (eq vk vz))))
          fun one sign = PI.absent_from ([no, no', h, set_of hz, set_of hk, set_of ht], []) vz (F.pa_pair (F.pa_pair sign (A.variable vk)) vt)
      in allInI z names (allInI k names (allInI t A.terms (impIs [concl no, concl h] (andI2 (one Q.some_sign) (one Q.all_sign))))) end
    fun term_moves own hn = #1 (MKTDSFormulaLevels.plain_term_parts (own (allInE Q.moves_are_plain_terms hn)))      (* |- some_moves(n), all_moves(n) in
       pa_terms *)
    val absent_from_moves =                            (* z is no earlier move: z is not free in some_moves(n) and all_moves(n) *)
      let
        fun given_ n = neg (mem vz (Q.earlier n))
        fun p n = imp (given_ n) (conj (not_free vz (Q.some_moves n)) (not_free vz (Q.all_moves n)))
        fun in_ e th = rewritten (not_free vz) e th
        val at_zero = PI.absent_from ([set_of hz], []) vz A.pa_zero
        fun step hn ih =
          let
            val n' = element hn
            val no = assume (given_ (next n'))
            val old = let val h = assume (mem vz (Q.earlier n')) in notI (concl h) (notE no (Q.stays_earlier (hn, h))) end
            val hm = Q.move_is_name hn val m = element hm
            val apart = let val e = assume (eq vz m) in notI (concl e) (notE no (move (fn w => mem w (Q.earlier (next n'))) (sym e) (Q.last_is_earlier hn))) end
            val h = impE ih old
            fun one (own, part, e) = in_ (allInE e hn) (part (impEs (at_typed absent_from_moved [hz, hm, term_moves own hn]) [apart, own h]))
          in impI (concl no) (andI2 (one (andE2, andE1, #some_goes_on Q.moves)) (one (andE1, andE2, #all_goes_on Q.moves))) end
      in allInI z names (by_steps p (impI (given_ zero) (andI2 (in_ (#some_begins Q.moves) at_zero) (in_ (#all_begins Q.moves) at_zero))) step) end

    (* ---- the truth formulas ---- *)
    val absent_from_matrix =                           (* z is not n_ and not free in the term t: z is not free in code_true_after(t) *)
      let val ht = assume (mem vt A.terms)
          val (no, h) = (assume (neg (eq vz n_)), assume (not_free vz vt))
          val no' = notI (eq n_ vz) (notE no (sym (assume (eq n_ vz))))
      in allInI z names (allInI t A.terms (impIs [concl no, concl h] (absent_any [no, no', h, set_of hz, set_of ht] vz (code_true_after vt)))) end
    val matrix_is_code = let val ht = assume (mem vt A.terms) in allInI t A.terms (PM.code [allInE terms_are_codes ht] (code_true_after vt)) end
    val absent_from_truth =                            (* z is not n_: z is not free in sigma_truth(n) and pi_truth(n) *)
      let
        val no = assume (neg (eq vz n_))
        fun one (truth, prefix_, moves, own) =
          let val ht = term_moves own hn
              val c = code_true_after (moves vn)
              val at_ = at_typed absent_from_prefixes [hz, allInE matrix_is_code ht, hn]
              val th = two_cases (mem vz (Q.earlier vn))
                (fn h => impE at_ (orI1 (not_free vz c) h))
                (fn h => impE at_ (orI2 (mem vz (Q.earlier vn))
                   (impEs (at_typed absent_from_matrix [hz, ht]) [no, own (impE (at_typed absent_from_moves [hz, hn]) h)])))
          in rewritten (not_free vz) (unfold [] (truth vn)) (own th) end
      in allInI z names (allInI n omega (impI (concl no)
           (andI2 (one (ST.sigma_truth, Q.some_prefix, Q.some_moves, andE1)) (one (ST.pi_truth, Q.all_prefix, Q.all_moves, andE2))))) end

    (* ---- the names of the moves ---- *)
    val at_k = assume (mem vk omega)
    val fixed_names = MKTDSTruthPrefixInstances.fixed_names
    (* all k in omega. m_k is not y, for each name y of fixed_names *)
    val moves_are_apart =
      let val news = parts (length F.all_names) (allInE Q.move_names_are_new at_k)
          val (_, no) = R.plain_name (allInE Q.move_names_are_plain at_k)
          val m = Q.move_name vk
          fun apart y = case List.find (fn th => concl th = neg (eq m y)) news of
              SOME th => th
            | NONE => notI (eq m y) (notE no (move (fn w => mem w MKTDSFreshNames.parameters) (sym (assume (eq m y))) (valOf (PI.is_parameter y))))
      in allInI k omega (andIs (List.map apart fixed_names)) end
    fun says_apart u = conjs (List.map (fn y => neg (eq u y)) fixed_names)
    fun apart_parts th = parts (length fixed_names) th
    val fixed_are_later =                              (* all n in omega. no name of fixed_names is an earlier move *)
      let fun one (i, y) = let val h = assume (mem y (Q.earlier vn))
            in notI (concl h) (notE (List.nth (apart_parts (Q.of_earlier hn says_apart moves_are_apart h), i - 1)) (refl y)) end
      in allInI n omega (andIs (List.map one (numbered fixed_names))) end
    (* |- y is not free in some_moves(n), all_moves(n), for y in fixed_names *)
    fun fixed_absent hn =
      List.map (fn (i, y) => impE (at_typed absent_from_moves [PI.name_theorem y, hn]) (List.nth (apart_parts (allInE fixed_are_later hn), i - 1)))
         (numbered fixed_names)
  end
end;
