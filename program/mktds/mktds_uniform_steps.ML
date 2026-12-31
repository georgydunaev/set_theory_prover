(* program/mktds/mktds_uniform_steps.ML: from a truth formula that meets Tarski's conditions up to q and a proof of this, the same for S(q), and a proof that q
   is no proof of falsity, all by explicit terms in a complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md.

   A state for the numeral q is a pair (x, c): x is put for the letter, and c is a proof of "the formula that is made of x meets the conditions up to q". *)
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_extension_reflection.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_numeral_sums.ML";
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_inner_examples.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_symbols.ML";
use "mktds/mktds_letter_absence.ML";
use "mktds/mktds_letter_proofs.ML";
use "mktds/mktds_letter_statements.ML";
use "mktds/mktds_letter_inner_formulas.ML";
structure MKTDSUniformSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    val h_complete = MKTDSLetterProofs.h_complete
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution
         MKTDSExtensionReflection MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionOpenFormulas MKTDSInvariantStatements MKTDSLetterTemplates MKTDSLetterImages
         MKTDSLetterAbsence MKTDSLetterStatements MKTDSLetterInnerFormulas MKTDSInnerExamples
    val [h', m', q', q0, c', zs, zu, zk, ze] = List.map V ["h", "m'", "q'", "q0", "c'", "zs", "zu", "zk", "ze"]
    val [vq', vq0, vm', vc', vzs, vzu, vzk, vze] = List.map Var [q', q0, m', c', zs, zu, zk, ze]
    val hq = point_of vq'
    fun p_imp a b = symbol "code_imp" [a, b]
    fun is_closed_term q = closed_facts q
  in
    (* the proof of e's conclusion from u, a proof of the "for all" formula f, and v; e is the instance of f *)
    val () = define_term ("by_instance", ["u", "v", "f", "e"], by_mp (by_mp (by_axiom (oimp (Var (V "f")) (Var (V "e")))) vu) vv)
    val () = constructors := !constructors @ ["by_instance"]
    val _ = point_of_tree_term (List.map (fn x => assume (mem (Var (V x)) M.trees)) ["u", "v", "f", "e"]) (sy "by_instance" (List.map (Var o V) ["u", "v", "f", "e"]))
    fun by_instance (u, v, f, e) = symbol "by_instance" [u, v, f, e]

    (* ---- the names in the statements ---- *)
    val names_ = [F.z_, F.x_, F.y_, F.d_, F.n_]
    val name_facts = List.concat (List.map (fn x => truth [] ("says_name", [x]) [F.name_of x] :: truth [] ("says_tree", [x]) [] ::
          List.mapPartial (fn y => if x = y then NONE else SOME (truth [] ("says_different", [x, y]) [F.apart x y])) names_) names_)
    val z = name_point F.z_
    fun p_var y = symbol "code_var" [y]
    fun succ_ q = symbol "pa_succ" [q]
    fun agrees t u = symbol "code_agrees_up_to" [t, u]
    (* q is a closed term: so the names are absent from it *)
    val closed_ = assume (is_closed_term vq')
    val [tq, sq, aq] = parts 3 closed_
    val q_absent = List.map (fn n => let val y = name_point n in impE (allInE aq (point [] y)) (true_tree [] name_facts y) end) names_

    (* ---- q is put for z_ ----
       (e, c): c with symbols, and e the same with q for z_. base: that z_ is absent from the parts that are not opened. *)
    fun put_for_z hs base =
      let
        fun go (e, c) =
          let
            val goal = puts (e, c, z, vq')
            fun by_rule name more = use_rule name hs (more @ base) goal
          in case known base goal of
              SOME th => th
            | NONE => if e = c andalso (isSome (known base (absent z c))) then by_rule "put_absent" [] else (case (e, c) of
                (Node ("point_code_app", _, [_, p, q]), Node ("point_code_app", _, [_, a, b])) => by_rule "put_application" [go (p, a), go (q, b)]
              | (Node ("point_code_const", _, _), _) => by_rule "put_absent" [absent_by hs base (z, c)]
              | (_, Node ("point_code_var", _, [_, y])) => if y = z then by_rule "put_variable" [] else by_rule "put_absent" [absent_by hs base (z, c)]
              | (Node ("point_code_bind", _, [_, _, p]), Node ("point_code_bind", _, [_, _, a])) => by_rule "put_binder" [go (p, a)]
              | _ => let val (de, dc) = (R.definition e, R.definition c)
                     in move (fn w => puts (w, c, z, vq')) (sym de) (move (fn w => puts (definiens de, w, z, vq')) (sym dc) (go (definiens de, definiens dc))) end) end
      in go end
    fun closed_base hs = closed_ :: tq :: q_absent @ name_facts
    val agrees_put =                 (* t a tree without z_, also in the truth formula made of t; u' is u with q for z_: the same for "t meets the conditions up to u" *)
      let
        val vs = List.take (leaves, 3)
        val [t, u, u'] = List.map Var vs
        val hs = hq :: List.map (point_of o Var) vs
        val given_ = List.map assume [tree t, absent z t, absent z (symbol "truth_from" [t]), puts (u', u, z, vq')]
        val same = List.map (fn v => let val w = symbol "code_true_at" [v, symbol "pa_pair" [p_var (name_point F.x_), p_var (name_point F.y_)]]
              in absent_by hs (given_ @ name_facts) (z, w) end) [t, symbol "truth_from" [t]]
        val base = same @ trees_of_put hs (List.last given_) @ given_ @ closed_base hs
      in all_points (vs @ [q']) (impIs (List.map concl (closed_ :: given_)) (put_for_z hs base (agrees t u', agrees t u))) end

    (* ---- the instance of a proved "for all z_, a --> b" at q, and modus ponens ---- *)
    fun for_all_z a = symbol "code_forall" [z, a]
    val instance_used =
      let
        val vs = List.take (leaves, 6)
        val us as [a, b, a', b', u, v] = List.map Var vs
        val hs = hq :: List.map (point_of o Var) vs
        val puts_ = List.map assume [puts (a', a, z, vq'), puts (b', b, z, vq')]
        val f = for_all_z (p_imp a b)
        val proofs = List.map assume [proves_point (u, f), proves_point (v, a')]
        val base = puts_ @ List.concat (List.map (trees_of_put hs) puts_) @ closed_base hs
        val e = p_imp a' b'
        val put_ = put_for_z hs base (e, p_imp a b)
        val c = p_imp f e
        val ax = by_theorem instance [(2, vq')] hs (put_ :: sq :: base) (judgement ("says_axiom", [c]))
        val [tu, _, tv, _] = List.concat (List.map (fn h => let val (u, c) = of_proof h val (t1, t2) = trees_of_proof (point hs u) (point hs c) h in [t1, t2] end) proofs)
        val base = tu :: tv :: base
        val mp = by_detachment hs base
        val th = mp (mp (axiom_proof hs base ax, hd proofs), List.nth (proofs, 1))
        val th = as_proof (sym (R.definition (by_instance (u, v, f, e)))) th
      in all_points (vs @ [q']) (impIs (List.map concl (closed_ :: puts_ @ proofs)) th) end

    (* ---- the state for q ----
       q0 is the parameter that takes turns with turn_name. *)
    val wrap0 = tree_point vq0
    val wrap1 = tree_point turn_name
    fun with0 x = symbol "code_wrapped" [wrap0, x]
    fun with1 x = symbol "code_wrapped" [wrap1, x]
    fun truth_ t = symbol "truth_from" [t]
    val () = define_form ("isGoodStateIn", ["h", "q0", "q'", "m'", "c'"],
      conj (sy "isInnerLetterFormula" [Var h', vm']) (proves_point (vc', agrees (with0 vm') vq')))
    fun good q (x, c) = sy "isGoodStateIn" [vh_, vq0, q, x, c]
    fun filled_ z x = sy "filled_template" [vh_, z, x]
    val hq0 = assume (mem vq0 Fr.parameters)
    val name0 = allInE Fr.parameters_are_names hq0
    val name1 = F.name_of turn_name
    val (t0, t1) = (M.name_tree name0, M.name_tree name1)
    val apart0 = apart_from hq0
    fun known_apart (u, v) = case List.find (fn h => concl h = neg (eq u v)) apart0 of
        SOME h => h
      | NONE => let val e = assume (eq u v)
                in notI (concl e) (notE (valOf (List.find (fn h => concl h = neg (eq v u)) apart0) handle Option => raise MKTDS "known_apart") (sym e)) end
    fun differs_from_z (tw, no) =    (* |- the point of the name w differs from z_, and z_ from it *)
      move (fn w => is_apart w (tree_point (element tw))) (point_of_tree_term [] F.z_) (truth [M.tree [] F.z_, tw] ("says_different", [F.z_, element tw]) [no])
    val apart_facts = [differs_from_z (t0, known_apart (F.z_, vq0)), differs_from_z (t1, F.apart F.z_ turn_name)]
    val fixed_points = [hq, tree_point_in t0, tree_point_in t1]
    val fixed_facts = List.map tree_true [t0, t1] @ apart_facts @ name_facts
    (* for |- x is a formula for the letter: |- x in points, |- x is a tree, |- z_ is absent from x *)
    fun about h =
      let val [p, t, a] = parts 3 (open_def h)
          val hz = point [] z
          val th = impEs (allInE a hz) [true_tree [] name_facts z,
                move (is_apart z) (sym (point_of_tree_term [] F.n_)) (valOf (known name_facts (is_apart z (name_point F.n_))))]
      in (p, t, th) end
    fun next_inner w h = impEs (alls [vh_, element (#1 (about h))] (if w = 0 then allInE inner_at_each_parameter hq0 else inner_in_turn_name)) [h_complete, h]
    fun as_letter_formula h = impEs (alls [vh_, element (#1 (about h))] inner_are_letter_formulas) [h_complete, h]
    (* c: |- u is a closed term, h: |- x is good for the letter, w: 0 or 1 for the wrapper: "the formula made of x meets the conditions up to e'", as
       the instance of "... up to e" at u, from put_: |- e' is e with u for z_ *)
    fun agrees_at (c, hu) w h put_ =
      let
        val (p, t, a) = about h
        val T = (if w = 0 then with0 else with1) (element p)
        val hs = hu :: p :: fixed_points
        val base = t :: a :: fixed_facts
        val th = #3 (about (next_inner w h))
        val (e', e) = (case arguments_of put_ of e' :: e :: _ => (e', e) | _ => raise MKTDS "agrees_at")
        val ts = trees_of_put hs put_
      in by_theorem agrees_put [] hs (c :: absent_by hs base (z, T) :: th :: put_ :: ts @ base) (puts (agrees T e', agrees T e, z, element hu)) end
    fun var_put (c, hu) = let val [t, _, _] = parts 3 c in use_rule "put_variable" [hu] (t :: name_facts) (puts (element hu, p_var z, z, element hu)) end
    fun succ_put (c, hu) = let val [t, _, _] = parts 3 c val base = var_put (c, hu) :: t :: name_facts
                           in put_by [hu] base (succ_ (element hu), succ_ (p_var z), z, element hu) end
    val succ_is_closed = all_points [q'] (impI (concl closed_)
      (let val w = V "w'" val hw = point_of (Var w) val tw = assume (tree (Var w)) val u = succ_ vq'
           val a = absent_by [hw, hq] [tw, tq, impE (allInE aq hw) tw] (Var w, u)
       in andIs [true_tree [hq] [tq] u, use_rule "term_successor" [hq] [tq, sq] (judgement ("says_term", [u])), allInI w points (impI (concl tw) a)] end))
    fun next_closed (c, hu) = (impE (at_points succ_is_closed [hu]) c, point [hu] (succ_ (element hu)))

    (* ---- what is supposed of the four templates ---- *)
    fun gives z statement = all h' (all m' (imps [concl h_complete, letter_formula vm'] (proves_point (filled_ z vm', statement vm'))))
    val falsity_ = falsity_quoted
    val no_proof = tree_point (oneg (code_proof_of falsity_))
    fun ends_for x u = p_imp (agrees (with0 x) u) (p_for_ no_proof u)
    and p_for_ a u = symbol "code_for_term" [a, u]
    fun goes_up x = symbol "invariant_goes_up" [wrap1, with0 x]
    fun is_kept x = symbol "invariant_is_kept" [wrap0, with1 x]
    fun ends x = for_all_z (ends_for x (p_var z))
    val given_start = assume (gives vzs (fn _ => symbol "invariant_starts" [wrap0]))
    val given_up = assume (gives vzu goes_up)
    val given_kept = assume (gives vzk is_kept)
    val given_end = assume (gives vze ends)
    val [hzs, hzu, hzk, hze] = List.map (fn v => assume (mem v templates)) [vzs, vzu, vzk, vze]
    fun at_formula given_ h = impEs (alls [vh_, element (#1 (about h))] given_) [h_complete, as_letter_formula h]

    (* ---- the terms ----
       (q, (x, c)) |-> (next_letter x, next_proof (q, x, c)), and at the end last_proof (q, x, c) *)
    fun middle_letter x = truth_ (with0 x)
    fun next_letter x = truth_ (with1 (middle_letter x))
    fun middle_proof (q, x, c) = by_instance (filled_ vzu x, c, goes_up x, p_imp (agrees (with0 x) q) (agrees (with1 (middle_letter x)) (succ_ q)))
    fun next_proof (q, x, c) =
      let val x1 = middle_letter x
      in by_instance (filled_ vzk x1, middle_proof (q, x, c), is_kept x1, p_imp (agrees (with1 x1) (succ_ q)) (agrees (with0 (next_letter x)) (succ_ q))) end
    fun last_proof (q, x, c) = by_instance (filled_ vze x, c, ends x, ends_for x q)
    val first_letter = tree_point (MKTDSTruthDefinitions.truth_from code_bot)
    val first_proof = filled_ vzs first_letter

    val falsity_closed = closed_number (quotation_number (M.tree [] code_bot))
    val no_proof_tree = MKTDSLetterSymbols.tree_is [MKTDSLetterSymbols.closed_tree falsity_closed] (oneg (code_proof_of falsity_))
    val first_points = let val h = tree_point_in (MKTDSLetterSymbols.tree_is [] (MKTDSTruthDefinitions.truth_from code_bot)) in (h, filled_point h hzs) end
    fun next_points (hq, hx, hc) =         (* |- the next letter and the next proof are points *)
      let val (q, x, c) = (element hq, element hx, element hc)
          val hs = hq :: hx :: hc :: tl fixed_points
          val h1 = point hs (middle_letter x)
          val hs = filled_point hx hzu :: filled_point h1 hzk :: hs
      in (point hs (next_letter x), point hs (next_proof (q, x, c))) end
    fun last_point (hq, hx, hc) = point (hq :: hx :: hc :: filled_point hx hze :: tree_point_in no_proof_tree :: tl fixed_points) (last_proof (element hq, element hx, element hc))

    (* ---- the steps ---- *)
    val [pc, px] = List.map point_of [vc', vm']
    val h_good = assume (good vq' (vm', vc'))
    val [inner0, proof0] = parts 2 (open_def h_good)
    fun next_truth_is p t e = trans e (cong (fn w => for_all_z (put_side w (definiens e))) (R.definition (symbol "next_truth" [p, t])))
    and put_side w f = case f of
        Node (_, _, [_, _, Node (i, _, [h, a, Node (g, _, [h', _, u])])]) => Node (i, [], [h, a, Node (g, [], [h', w, u])]) | _ => raise MKTDS "put_side"
    (* the proof of b at u from th: |- v proves f, d: |- f = for all z_, a --> b, and pr: |- c proves a at u *)
    fun detached_at (c, hu) hs (th, d) (put_a, put_b) pr =
      let
        val ((v, _), (w, _)) = (of_proof th, of_proof pr)
        val (a', b') = (hd (arguments_of put_a), hd (arguments_of put_b))
        val th = by_theorem instance_used [(6, element hu)] (hu :: hs) [c, put_a, put_b, as_formula d th, pr] (proves_point (by_instance (v, w, definiens d, p_imp a' b'), b'))
      in move (fn f => proves_point (by_instance (v, w, f, p_imp a' b'), b')) (sym d) th end
    (* good at q, X and C: good at S(q) for the next letter and the next proof *)
    val step_is_good =
      let
        val x = vm'
        val inner1 = next_inner 0 inner0
        val inner2 = next_inner 1 inner1
        val x1 = middle_letter x
        val (own, next_) = ((closed_, hq), next_closed (closed_, hq))
        val hs = [pc, px, #1 (about inner1), #1 (about inner2), filled_point px hzu, filled_point (#1 (about inner1)) hzk] @ fixed_points
        val up = at_formula given_up inner0
        val d_up = next_truth_is wrap1 (with0 x) (R.definition (goes_up x))
        val middle = detached_at own hs (up, d_up) (agrees_at own 0 inner0 (var_put own), agrees_at own 1 inner1 (succ_put own)) proof0
        val kept = at_formula given_kept inner1
        val d_kept = next_truth_is wrap0 (with1 x1) (R.definition (is_kept x1))
        val last = detached_at next_ (point hs (#1 (of_proof middle)) :: hs) (kept, d_kept) (agrees_at next_ 1 inner1 (var_put next_), agrees_at next_ 0 inner2 (var_put next_)) middle
      in close_def_with [] (good (succ_ vq') (next_letter x, next_proof (vq', x, vc'))) (andI2 inner2 last) end
    val first_is_good =                (* 0, the first letter and the first proof *)
      let
        val inner = impE (allE vh_ first_truth_is_inner) h_complete
        val e = point_of_tree_term [] (MKTDSTruthDefinitions.truth_from code_bot)
        val th = at_formula given_start inner
        val d = R.definition (symbol "invariant_starts" [wrap0])
        val d = trans d (cong (fn w => agrees w zero_code) (R.definition (symbol "next_truth" [wrap0, symbol "code_bot" []])))
        val d = trans d (cong (fn w => agrees (with0 w) zero_code) (sym e))
      in close_def_with [] (good zero_code (first_letter, first_proof)) (andI2 inner (as_formula d th)) end
    val z_not_in_quotation = E.not_free_in (is_set [] F.z_) falsity_closed
    val z_not_in_no_proof =
      move (fn w => absent w no_proof) (point_of_tree_term [] F.z_) (truth [M.tree [] F.z_, no_proof_tree] ("says_absent", [F.z_, element no_proof_tree])
        [absent_in [z_not_in_quotation] F.z_ (element no_proof_tree)])
    val last_is_proof =                (* good at q, X and C: the last term is a proof of "n_ is no proof of falsity" at q *)
      let
        val x = vm'
        val own = (closed_, hq)
        val hs = [pc, px, filled_point px hze, tree_point_in no_proof_tree] @ fixed_points
        val base = tree_true no_proof_tree :: z_not_in_no_proof :: var_put own :: closed_base [hq]
        val put_ = put_for_z hs base (p_for_ no_proof vq', p_for_ no_proof (p_var z))
      in detached_at own hs (at_formula given_end inner0, refl (ends x)) (agrees_at own 0 inner0 (var_put own), put_) proof0 end
    val last_is_proof = E.given [A.member_set falsity_closed] last_is_proof

    (* ---- the same as theorems without hypotheses ---- *)
    fun name_of_ h = case concl h of Node (_, _, [Var x, _]) => x | _ => raise MKTDS "name_of_"
    fun closed_ hs given_ xs premises th =         (* for the members of the classes hs, from given_; then for each h, for the points xs, from the premises *)
      let val th = allI h' (impI (concl h_complete) (Fr.given_consistency (all_points xs (impIs (List.map concl premises) th))))
      in List.foldr (fn (h, th) => case concl h of Node (_, _, [_, a]) => allInI (name_of_ h) a th | _ => raise MKTDS "closed_") (impIs (List.map concl given_) th) hs end
    val hq_closed = assume (is_closed_term vq')
    val first_is_good = closed_ [hq0, hzs] [given_start] [] [] first_is_good
    val step_is_good = closed_ [hq0, hzu, hzk] [given_up, given_kept] [q', m', c'] [hq_closed, h_good] step_is_good
    val last_is_proof = closed_ [hq0, hze] [given_end] [q', m', c'] [hq_closed, h_good] last_is_proof
    (* use gets |- q0 in parameters and, for the four statements, |- z in letter_templates and |- z gives the proofs; hs: |- PA proves the statements *)
    fun with_templates hs use =
      members (impEs (allInE statements_have_templates falsity_closed) hs, fn (hq, th) =>
        let fun go 1 th zs = one th (fn z => use (hq, List.rev (z :: zs)))
              | go n th zs = one (andE1 th) (fn z => go (n - 1) (andE2 th) (z :: zs))
            and one th k = members (th, k)
        in go 4 th [] end)
  end
end;
