(* program/mktds/mktds_quantifier_prefix.ML: n quantifiers before a formula, by turns "for some" and "for all", with new variables, and the term for the list
   of these variables. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_formula_levels.ML";
structure MKTDSQuantifierPrefix =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure N = MKTDSArithmeticModel
    structure O = MKTDSTreeOrder
    structure R = MKTDSExtensionTruth
    structure S = MKTDSArithmeticSearch
    structure SC = MKTDSSideConditions
    structure Two = MKTDSTwoSequences
    structure W = MKTDSTheoryTowers
    val [f, k, n, q] = List.map V ["f", "k", "n", "q"]
    val [vf, vk, vn, vq] = List.map Var [f, k, n, q]
    val (element, set_of, omega, next) = (A.element, A.member_set, W.omega, N.next)
    val (plain, plain_codes, variable, names, parameters) = (R.plain, R.plain_codes, A.variable, A.names, Fr.parameters)
    fun is p e th = move p (sym e) th
    val hn = assume (mem vn omega)
    val z0 = W.zero_natural
    fun by_steps p base step = allInI n omega (W.natural_induction (n, p vn) base step hn)
  in
    (* ---- the new variables: the names m_0, m_1, ... ----
       [WHY] m_k is the name of k zeros and then 11110: no formula of these files uses it, and it is no parameter: these are zeros and then 11111. *)
    val first_move_name = List.foldl (fn (_, u) => bit1 u) (bit0 zero) [1, 2, 3, 4]
    val {begins = names_begin, goes_on = names_go_on} =
      MKTDSIteration.iterate {name = "move_name", step = "move_name_step", rows = "move_name_rows", value = "move_name_value", attempt = "isMoveNameAttempt"}
        (first_move_name, bit0)
    fun move_name k = sy "move_name" [k]
    fun name_at hn = allInE names_go_on hn                                            (* |- m_(n + 1) = bit0(m_n) *)
    val move_names_are_names = by_steps (fn k => mem (move_name k) names) (is (fn w => mem w names) names_begin (S.name [] first_move_name))
          (fn hn => fn h => is (fn w => mem w names) (name_at hn) (A.name_bit0 h))
    fun differs facts s t = #different (SC.prover facts) s t
    val parameters_have_parts =               (* a parameter is the first one, or bit0 of a parameter *)
      let val v = Fr.first_parameter
          fun p u = disj (eq u v) (ex_in q parameters (eq u (bit0 vq)))
      in K.least_induction ("isParameterClosed", parameters) p
           [fn _ => orI1 (ex_in q parameters (eq v (bit0 vq))) (refl v),
            fn [(h, _)] => let val u = bit0 (element h) in orI2 (eq u v) (give [h, refl u] [element h] (ex_in q parameters (eq u (bit0 vq)))) end
             | _ => raise MKTDS "parameters_have_parts"] end
    val move_names_are_plain =
      let
        (* |- u is no parameter, from proofs of Bot from u = the first one, and from |- a in parameters and u = bit0(a) *)
        fun none u first later = notI (mem u parameters) (orE2 (allInE parameters_have_parts (assume (mem u parameters)))
              (first (assume (eq u Fr.first_parameter))) (members (assume (ex_in q parameters (eq u (bit0 vq))), later)))
        fun p k = neg (mem (move_name k) parameters)
        val base = none first_move_name (notE (differs [] first_move_name Fr.first_parameter))
              (fn (h, e) => notE (MKTDSArithmeticEquations.given [set_of h] (differs [] first_move_name (bit0 (element h)))) e)
        val next_ =                  (* [WHY] with a variable for m_n: the proofs that names are different know variables and bits only *)
          let val u = va val su = assume (set u) val no = assume (neg (mem u parameters))
              val first = MKTDSArithmeticEquations.given [su] (differs [] (bit0 u) Fr.first_parameter)
              fun later (h, e) =
                let val v = element h
                    val other = notI (eq u v) (notE no (is (fn w => mem w parameters) (assume (eq u v)) h))
                in notE (MKTDSArithmeticEquations.given [su, set_of h] (differs [other] (bit0 u) (bit0 v))) e end
          in allSetI a (impI (concl no) (none (bit0 u) (notE first) later)) end
        fun step hn no = impE (allSetE next_ (set_of (allInE move_names_are_names hn))) no
        fun at_ e th = is (fn w => neg (mem w parameters)) e th
        val th = by_steps p (at_ names_begin base) (fn hn => fn h => at_ (name_at hn) (step hn h))
        val hx = allInE move_names_are_names hn
      in allInI n omega (A.into_class (move_name vn, plain) (set_of hx) (fn goal => by [hx, allInE th hn] goal)) end
    (* m_k is none of the names of the formulas: for each k the inequalities, in the order of F.all_names *)
    val move_names_are_new =
      let
        fun p u = conjs (List.map (fn v => neg (eq u v)) F.all_names)
        val next_ =
          let val sa = assume (set va) val h = assume (p va)
          in allSetI a (impI (p va) (andIs (List.map (fn v =>
                                             MKTDSArithmeticEquations.given [sa] (differs (parts (length F.all_names) h) (bit0 va) v)) F.all_names))) end
        fun step hn h = is p (name_at hn) (impE (allSetE next_ (set_of (allInE move_names_are_names hn))) h)
      in by_steps (p o move_name) (is p names_begin (andIs (List.map (differs [] first_move_name) F.all_names))) step end

    (* ---- the class of m_0, ..., m_(n - 1) ---- *)
    val () = define_term ("earlier_moves", ["n"], class x (ex_in k vn (eq vx (move_name vk))))
    fun earlier n = sy "earlier_moves" [n]
    fun move_is_name hn = allInE move_names_are_names hn
    fun is_earlier hk hn =                             (* |- m_k in earlier_moves(n), from |- k in omega and |- k in n *)
      A.into_class (move_name (element hk), earlier (right_side hn)) (set_of (move_is_name hk)) (give [hn, refl (move_name (element hk))] [element hk])
    fun last_is_earlier hn = is_earlier hn (W.own hn)                                                   (* |- m_n in earlier_moves(n + 1) *)
    fun stays_earlier (hn, h) =                        (* |- x in earlier_moves(n + 1), from |- x in earlier_moves(n) *)
      members (A.out_of h, fn (hk, e) => A.into_class (element h, earlier (next (element hn))) (set_of h) (give [W.weaker hk, e] [element hk]))
    fun earlier_or_last (hn, h) =                      (* |- x in earlier_moves(n) or x = m_n, from |- x in earlier_moves(n + 1) *)
      members (A.out_of h, fn (hk, e) =>
        let val (x', old, last) = (element h, mem (element h) (earlier (element hn)), eq (element h) (move_name (element hn)))
            val th = W.in_next hk
        in case concl th of
            Node (_, _, [p1, p2]) => orE2 th
              (orI1 last (A.into_class (x', earlier (element hn)) (set_of h) (give [assume p1, e] [element hk])))
              (orI2 old (trans e (cong move_name (assume p2))))
          | _ => raise MKTDS "earlier_or_last" end)
    val earlier_moves_are_below =                      (* all n in omega. each x in earlier_moves(n) is below m_n, as a tree *)
      let
        fun p n = all_in x (earlier n) (O.below_ vx (move_name n))
        fun tree_of h = allInE MKTDSArithmeticNumbers.names_are_trees h
        val base = allInI x (earlier zero) (members (A.out_of (assume (mem vx (earlier zero))), fn (hk, _) =>
              raa (O.below_ vx (move_name zero)) (MKTDSTruthClasses.not_in_empty hk)))
        val ha = assume (mem va names)
        val bit_is_above = allInI a names (valOf (O.below [tree_of ha] [] (va, bit0 va)))
        fun step hn h =
          let
            val hu = move_is_name hn
            val u = element hu
            val hx = assume (mem vx (earlier (next (element hn))))
            val new = is (fn w => O.below_ u w) (name_at hn) (allInE bit_is_above hu)
            val goal = O.below_ vx (move_name (next (element hn)))
            val cases = earlier_or_last (hn, hx)
            val sets = [set_of hx, set_of hu, set_of (move_is_name (W.next_natural hn))]
          in allInI x (earlier (next (element hn))) (case concl cases of
              Node (_, _, [p1, p2]) => orE2 cases
                (impEs (at_with sets [vx, u, move_name (next (element hn))] O.below_is_transitive) [allInE h (assume p1), new])
                (is (fn w => O.below_ w (move_name (next (element hn)))) (assume p2) new)
            | _ => raise MKTDS "earlier_moves_are_below") end
      in Fr.given_consistency (by_steps p base step) end
    val move_is_new =                                  (* all n in omega. not m_n in earlier_moves(n) *)
      let val h = assume (mem (move_name vn) (earlier vn))
      in Fr.given_consistency (allInI n omega (notI (concl h)
           (notE (allE (move_name vn) Fr.not_below_itself) (allInE (allInE earlier_moves_are_below hn) h)))) end
    (* |- p(x) for |- x in earlier_moves(n), from |- all k in omega. p(m_k) *)
    fun of_earlier hn p th h = members (A.out_of h, fn (hk, e) =>
      is p e (allInE th (allInE (open_def (allInE (open_def N.omega_is_transitive) hn)) hk)))

    (* ---- the list of the moves, and the quantifiers ----
       some_moves(n) = ((0, m_(n - 1)), ((1, m_(n - 2)), ((0, m_(n - 3)), ...))), a term of PA with 0 at the end; all_moves(n) begins with 1.
       some_prefix(f, n) = for some m_(n - 1), for all m_(n - 2), ... f; all_prefix(f, n) begins with "for all". *)
    val (some_sign, all_sign) = (A.pa_zero, A.succ A.pa_zero)
    fun moved (sign, k, t) = F.pa_pair (F.pa_pair sign (variable (move_name k))) t
    val moves = Two.two_sequences {some = "some_moves", all = "all_moves", both = "both_moves", parameter = NONE}
                  (fn _ => A.pa_zero, fn _ => A.pa_zero) (fn (k, _, t) => moved (some_sign, k, t), fn (k, _, t) => moved (all_sign, k, t)) (is_set [] zero)
    fun some_moves n = sy "some_moves" [n]
    fun all_moves n = sy "all_moves" [n]
    val prefixes = Two.two_sequences {some = "some_prefix", all = "all_prefix", both = "both_prefixes", parameter = SOME "f"}
                     (fn f => f, fn f => f) (fn (k, _, c) => R.exists (move_name k) c, fn (k, _, c) => A.forall (move_name k) c)
    fun some_prefix f n = sy "some_prefix" [f, n]
    fun all_prefix f n = sy "all_prefix" [f, n]

    val moves_are_plain_terms =                        (* all n in omega. some_moves(n) and all_moves(n) are terms over plain_names *)
      let
        val terms = L.plain_terms
        fun p n = conj (mem (some_moves n) terms) (mem (all_moves n) terms)
        fun in_ e th = is (fn w => mem w terms) e th
        val z = L.plain_term_of [] A.pa_zero
        fun step hn h =
          let val hm = allInE move_names_are_plain hn
              fun one (sign, t, e) = in_ (allInE e hn) (L.plain_term_of [hm, t] (moved (sign, element hn, element t)))
          in andI2 (one (some_sign, andE2 h, #some_goes_on moves)) (one (all_sign, andE1 h, #all_goes_on moves)) end
      in by_steps p (andI2 (in_ (#some_begins moves) z) (in_ (#all_begins moves) z)) step end
    val prefixes_are_plain =                           (* f in plain_codes: so are the formulas with quantifiers before f *)
      let
        val hf = assume (mem vf plain_codes)
        val {some_begins, all_begins, some_goes_on, all_goes_on} = prefixes (set_of hf)
        fun p n = conj (mem (some_prefix vf n) plain_codes) (mem (all_prefix vf n) plain_codes)
        fun in_ e th = is (fn w => mem w plain_codes) e th
        fun step hn h =
          let val hm = allInE move_names_are_plain hn
              fun one (make, t, e) = in_ (allInE e hn) (R.over [hm, t] (make (element hm) (element t)))
          in andI2 (one (R.exists, andE2 h, some_goes_on)) (one (A.forall, andE1 h, all_goes_on)) end
      in allInI f plain_codes (by_steps p (andI2 (in_ some_begins hf) (in_ all_begins hf)) step) end

    (* ---- the level ----
       [WHY] all_prefix(f, n) is in Pi_(n + 1) only for n > 0, since f is Sigma_1; so the induction speaks of Sigma_(n + 2). *)
    val prefix_levels =
      let
        val hf = assume (mem vf (L.sigma (next zero)))
        val {some_begins, all_begins, some_goes_on, all_goes_on} = prefixes (set_of hf)
        fun p n = conj (mem (some_prefix vf n) (L.sigma (next n))) (mem (all_prefix vf n) (L.sigma (next (next n))))
        fun is_in t e h = is (fn w => mem w t) e h
        fun grown hn h = L.up (andE1 (allInE L.levels_grow hn)) h
        val h1 = W.next_natural z0
        val base = andI2 (is_in (L.sigma (next zero)) some_begins hf) (is_in (L.sigma (next (next zero))) all_begins (grown h1 hf))
        fun step hn h =
          let
            val hm = allInE move_names_are_plain hn
            val hn1 = W.next_natural hn
            val hn2 = W.next_natural hn1
            fun closed (goes_on, more) lower hn c = let val e = allInE goes_on hn in move (mem (#2 c)) (sym e) (more lower (hm, move (mem (#1 c)) e (#3 c))) end
            val n' = element hn
            (* for some m, all_prefix(n): in Sigma_(n + 2), as all_prefix(n) is *)
            val (c1, c2) = (some_prefix vf n', all_prefix vf n')
            val some_ = closed (L.sigma_goes_on, L.some_more) (L.pi (next n')) hn1 (c2, R.exists (element hm) c2, andE2 h)
            (* for all m, some_prefix(n): in Pi_(n + 2), so in Sigma_(n + 3) *)
            val c1_in = L.up (andE1 (allInE L.levels_alternate hn1)) (andE1 h)
            val all_ = L.up (andE2 (allInE L.levels_alternate hn2))
                         (closed (L.pi_goes_on, L.all_more) (L.sigma (next n')) hn1 (c1, A.forall (element hm) c1, c1_in))
          in andI2 (is_in (L.sigma (next (next n'))) (allInE some_goes_on hn) some_) (is_in (L.sigma (next (next (next n')))) (allInE all_goes_on hn) all_) end
        val th = by_steps p base step
      in allInI f (L.sigma (next zero)) (allInI n omega (andE1 (allInE th hn))) end
  end
end;
