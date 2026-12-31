(* program/mktds/mktds_listed_proof_notion.ML: the notion of a proof from PA and the axioms that a program p lists, in the form that the search for the least
   proof needs (mktds_proof_notions.ML). Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_proof_notions.ML";
use "mktds/mktds_listed_provability.ML";
use "mktds/mktds_proof_contexts.ML";
structure MKTDSListedProofNotion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure AA = MKTDSAddedAxioms
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure PR = MKTDSProgramRuns
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionReflection
         MKTDSExtensionOpenFormulas MKTDSExtensionSmaller MKTDSExtensionDerivations MKTDSOpenProvability MKTDSExtensionListedProofs MKTDSListedProvability
    open MKTDSExtensionTuples.Words
    fun wrong _ = raise MKTDS "listed_proof_notion"
    val hs = List.nth (R.closed_variables, 3)                (* s stands for the quotation of the program p *)
    val s = element hs
    val vp = Var (V "p")
    val hp = assume (mem vp M.trees)
    val () = MKTDSProofNotions.define_proof_codes ("code_listed_proof_at_numeral", "code_least_listed_proof", ["s"])
               (fn (t, c) => code_truth (number "says_listed_proof" [t, Var (V "s"), c]))

    (* ---- from a proof of falsity ----
       w = ((v, (p, k)), (u, k)) with a proof u of k --> falsity in PA gives a proof of a that is a term in v, k, u and a. [WHY] The parts of w are no terms in w, so
       the bound is this term with w for each of v, k and u: numbers of pairs grow with their parts. *)
    fun proof_of_all (k, u, a) = Under (k, By (Twice a, By (First (p_bot, no a), By (u, Assumed k))))
    fun held (v, p, k, u) = pair_ (listing_point (v, p, k)) (pair_ u k)
    (* |- x is at most held (v, p, k, u), for x one of v, k and u. [WHY] As theorems with variables, since most_by takes variables for the points that it knows *)
    val [first_part, second_part, third_part] = List.map (fn i =>
          let val vs = List.take (leaves, 4)
          in all_points vs (O.most_by [] (Var (List.nth (leaves, i)), case List.map Var vs of [v, p, k, u] => held (v, p, k, u) | _ => wrong ())) end) [0, 2, 3]
    val [tv, tk, tu, ta, tp] = List.map (Var o V) ["v", "k", "u", "a", "p"]
    val pattern = held (tv, tp, tk, proof_point (proof_of_all (tk, Proved (assume (proves_point (tu, p_imp tk p_bot))), ta)))
    fun filled (v, k, u, a, p) = List.foldl (fn ((x, y), w) => put [] y (V x) w) pattern [("a", a), ("p", p), ("v", v), ("k", k), ("u", u)]
    fun as_term values w = case List.find (fn (x, _) => x = w) values of
        SOME (_, t) => t
      | NONE => (case w of
          Node ("point_pair", _, [_, a, b]) => F.pa_pair (as_term values a) (as_term values b)
        | Node ("point_zero", _, _) => A.pa_zero
        | Node (f, _, _ :: us) => if String.isPrefix "point_" f then number (String.extract (f, 6, NONE)) (List.map (as_term values) us) else wrong ()
        | _ => wrong ())
    (* |- w is at most w', where they have the same form, from such facts for the parts; growing: this theorem for each symbol, made at the first use *)
    val growing = ref [] : (string * thm) list ref
    fun grown hs facts (w, w') =
      if w = w' then at_points O.most_itself [point hs w]
      else case List.find (fn h => concl h = at_most w w') facts of
        SOME h => h
      | NONE => (case (w, w') of
          (Node (f, _, _ :: us), Node (g, _, _ :: us')) =>
            if f <> g then wrong ()
            else let val th = if f = "point_pair" then O.both_grow
                              else case List.find (fn (g, _) => f = g) (!growing) of SOME (_, th) => th | NONE => symbol_grows f (length us)
                 in impEs (at_points th (List.map (point hs) (us @ us'))) (List.map (grown hs facts) (ListPair.zip (us, us'))) end
        | _ => wrong ())
    and symbol_grows f n =
      let
        val vs = List.take (leaves, 2 * n)
        val hs = List.map (point_of o Var) vs
        val (us, us') = (List.map Var (List.take (vs, n)), List.map Var (List.drop (vs, n)))
        val given_ = List.map (fn (u, u') => assume (at_most u u')) (ListPair.zip (us, us'))
        val (e, e') = (R.definition (sy f (vh_ :: us)), R.definition (sy f (vh_ :: us')))
        val th = grown hs given_ (definiens e, definiens e')
        val th = move (fn w => at_most w (sy f (vh_ :: us'))) (sym e) (move (fn w => at_most (definiens e) w) (sym e') th)
        val th = all_points vs (impIs (List.map concl given_) th)
      in (growing := (f, th) :: !growing; th) end
  in
    type expr = expr
    type thm = thm
    fun number_says (t, a) = number "says_listed_proof" [t, s, a]
    fun proof_of r = listed_proof_of (s, r)
    fun provable_formula r = code_listed_provable_at (s, r)
    fun proof_at (r, t) = sy "code_listed_proof_at_numeral" [s, r, t]
    fun least_proof (r, t) = sy "code_least_listed_proof" [s, r, t]
    fun says (t, a) = symbol "says_listed_proof" [t, P.point s, a]
    fun with_provable h use = case concl h of
        Node (_, _, [_, p, a, n]) => cut_members (renamed_to (some_numeral (p, a, n)) (MKTDSExtensionNumerals.opened_fresh h), fn (hq, th) => with_listed_proof (andE2 th) (fn found => use (hq, andE1 th) found))
      | _ => wrong ()
    fun from_falsity_term (t, a) = as_term [(tv, t), (tk, t), (tu, t), (ta, a), (tp, s)] pattern
    fun from_falsity hs facts goal (t, a) h use =
      let val q = P.point s val hs = point_theorem (List.nth (R.closed_variables, 3)) :: hs
      in listed_proof_parts hs goal h (fn hs => fn (hl, hu, (v, k, u), more, equations) =>
        let
          val ts = facts @ more
          val ts = true_tree hs ts k :: true_tree hs ts p_bot :: true_tree hs ts a :: ts
          val (u', hu') = proved_by hs ts (proof_of_all (k, Proved hu, a))
          val w = held (v, q, k, u')
          val th = use_rule "listed_proof" hs (#1 (trees_of_proof (point hs u') (point hs (p_imp k a)) hu') :: hl :: hu' :: ts) (proves_listed (w, q, a))
          val e = equation_of equations t
          fun part (x, th) = move (fn w => at_most x w) (sym e) (at_points th (List.map (point hs) [v, q, k, u]))
        in use (point hs w, grown hs [part (v, first_part), part (k, second_part), part (u, third_part)] (w, filled (t, t, t, a, q)), th) end) end
    val programs = [hp]
    val closed_variables = [hs]
    val quotations = [own (s, vp)]
    fun is_proof (u, c) = PR.listed_proof u vp c
    fun real_proof ts (u, c) h =
      let val th = truth (hp :: ts) ("says_listed_proof", [u, vp, c]) [h]
      in case concl th of
           Node (_, _, [_, Node (_, _, [_, t, _, a])]) => move (fn w => proves_listed (t, w, a)) (sym (point_of_quotation (s, hp))) th
         | _ => wrong () end
    (* a proof u of c in PA gives one of (true --> c) *)
    fun weaker (u, c) = by_mp (by_axiom (oimp c (oimp AA.code_true c))) u
    fun from_arithmetic (u, c) = PR.held_proof (zero, vp, weaker (u, c), AA.code_true)
    fun arithmetic_proof ts (u, c) h =
      let
        val i = oimp AA.code_true c
        val [su, sc] = List.map A.member_set ts
        val sets = [su, sc]
        fun set_of u = is_set sets u
        val k = MKTDSProofContexts.axiom_k ts (c, AA.code_true)
        val first = impE (at_with [set_of (oimp c i)] [A.pa, oimp c i] axiom_lemma) k
        val th = impEs (at_with (List.map set_of [by_axiom (oimp c i), u, c, i]) [A.pa, by_axiom (oimp c i), u, c, i] mp_lemma) [first, h]
        val (t0, tk) = (M.tree [] zero, M.tree [] AA.code_true)
      in PR.listed_proof_intro (zero, vp, weaker (u, c), AA.code_true, c) [t0, tk, PR.listed_by 0 [vp] [hp] [], th] end
    val selector_names = ("least_listed_consistency_proof", "least_listed_proof_selector")
  end
end;
