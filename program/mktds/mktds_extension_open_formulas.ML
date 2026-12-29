(* program/mktds/mktds_extension_open_formulas.ML: the formula "a is provable at the numeral of n_", where the variable n_ of the formula a is free, and what it
   says in a complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_instances.ML";
structure MKTDSExtensionOpenFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionRefutation MKTDSExtensionInstances
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    val (k, n, q, f, a, c, x) = (V "k", V "n", V "q", V "f", V "a", V "c", V "x")
    val [vk, vn, vq, vf, va, vc, vx] = List.map Var [k, n, q, f, a, c, x]
    val [hk, hn, hq, hf, ha, hc, hx] = List.map point_of [vk, vn, vq, vf, va, vc, vx]
    val [xx, xy, xz, _, _, _] = List.map v rule_names
    val [n1, n2, n3, _, _, _] = rule_names
    val n_ = bound_name
    val xn = v n_
    fun number f us = sy ("number_" ^ f) us
    fun p_imp a b = symbol "code_imp" [a, b]
    fun p_for a t = symbol "code_for_term" [a, t]
    fun says_proof s t = number "says_proof" [s, t]
    val truth_ = truth_predicate
    val [ta, tc, tq] = List.map (assume o tree) [va, vc, vq]
  in
    (* ---- in an extension: a at the term q is "for all n_, if n_ = q then a" ---- *)
    fun opened_for a t =                 (* |- its number, opened; the name, the equation *)
      let val e = R.definition (p_for a t)
      in case definiens e of Node (_, _, [_, y, Node (_, _, [_, p, _])]) => (e, y, p) | _ => raise MKTDS "opened_for" end
    val names_known = name_facts
    fun distributed hs facts (y, p, r) th1 th2 =            (* |- for all y, r is provable, from: for all y, p --> r, and for all y, p *)
      let val u = p_imp (p_all y (p_imp p r)) (p_imp (p_all y p) (p_all y r))
      in detached hs (axiom_provable hs facts (use_rule "axiom_distribution" hs facts (judgement ("says_axiom", [u])))) [th1, th2] end
    val provable_everywhere = all_points [a, q] (                     (* if a is provable, it is provable at q *)
      let val h = assume (provable_point va) val hs = [ha, hq]
          val (e, y, p) = opened_for va vq
          val tp = true_tree hs (ta :: tq :: names_known) p
          val th = use_law weakened hs [p, va] [tp, ta, h]
          val th = use_law generalised hs [y, p_imp p va] [valOf (known names_known (judgement ("says_name", [y]))), th]
      in impIs (List.map concl [ta, tq, h]) (move provable_point (sym e) th) end)
    val detachment_at = all_points [a, c, q] (                        (* modus ponens at q *)
      let val hs = [ha, hc, hq] val i = p_imp va vc
          val (h1, h2) = (assume (provable_point (p_for i vq)), assume (provable_point (p_for va vq)))
          val (e1, y, p) = opened_for i vq
          val (e2, e3) = (#1 (opened_for va vq), #1 (opened_for vc vq))
          val facts = ta :: tc :: tq :: names_known
          val tp = true_tree hs facts p
          val s = axiom_is_provable "axiom_second" hs (tp :: facts) (symbol "axiom_s" [p, va, vc])
          val s = use_law generalised hs [y, p_imp (p_imp p i) (p_imp (p_imp p va) (p_imp p vc))] [valOf (known names_known (judgement ("says_name", [y]))), s]
          val facts = tp :: facts
          val th = distributed hs facts (y, p_imp p i, p_imp (p_imp p va) (p_imp p vc)) s (move provable_point e1 h1)
          val th = distributed hs facts (y, p_imp p va, p_imp p vc) th (move provable_point e2 h2)
      in impIs (List.map concl [ta, tc, tq, h1, h2]) (move provable_point (sym e3) th) end)

    (* ---- the formula "the formula with the number r is provable at the numeral of n_" ---- *)
    fun some_numeral (a, n) = ex_in k points (conj (numeral vk n) (provable_point (p_for a vk)))
    val () = define_form ("isProvableAtNumeral", ["h", "a", "n"], some_numeral (va, vn))
    fun provable_at a n = sy "isProvableAtNumeral" [vh_, a, n]
    val () = define_term ("code_provable_at_numeral", ["r"],
          R.exists F.u_ (sy "code_and" [sy "code_numeral_number" [F.pa_pair (v F.u_) xn], Pr.provable (number "code_for_term" [Var (V "r"), v F.u_])]))
    val () = constructors := !constructors @ ["code_provable_at_numeral"]
    fun code_provable_at r = sy "code_provable_at_numeral" [r]
    fun value_at_n env = R.value_name (R.value env xn)
    fun closed_value_of env r = R.value_name (R.value env r)
    fun at_intro a n hq kq th = folded_ (provable_at a n) (exInI k (conj (numeral vk n) (provable_point (p_for a vk))) hq (andI2 kq th))
    fun with_at th use = case concl th of          (* use gets |- q in points, |- q is the numeral of n and |- a is provable at q *)
        Node (_, _, [_, a, n]) => members (renamed_to (some_numeral (a, n)) (opened_fresh th), fn (hq, th) => use (hq, andE1 th, andE2 th)) | _ => raise MKTDS "with_at"
    fun symbol_for p reading_ =           (* |- reading <-> p, where p is defined as this *)
      let val (_, q) = F.sides reading_ val d = right_side (unfold (body_variables p) p)
          val out = let val h = assume q in impI q (folded_ p (renamed_to d h)) end
          val back = let val h = assume p in impI p (renamed_to q (opened_fresh h)) end
      in F.iff_trans reading_ (iffI out back) end
    and right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    fun atom f short = R.atoms := (f, fn env : R.environment => fn us =>
      let val u = sy f us val e = R.definition u
          val th = R.reading env (definiens e)
          val th = move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (#2 (F.sides th))) (sym e) th
      in short env us th end) :: !R.atoms
    val () = atom "code_provable_at_numeral" (fn env => fn [r] => symbol_for (provable_at (closed_value_of env r) (value_at_n env)) | _ => raise MKTDS "")

    (* ---- the formula "t is a proof of the formula with the number s" ---- *)
    val () = define_term ("code_is_proof_of", ["t", "s"], A.forall F.x_ (oimp (A.equal (v F.x_) (F.pa_pair (Var (V "t")) (Var (V "s")))) (sy "code_proof_predicate" [])))
    val () = constructors := !constructors @ ["code_is_proof_of"]
    fun code_is_proof_of (t, s) = sy "code_is_proof_of" [t, s]
    fun code_proof_of r = code_is_proof_of (xn, r)
    fun proof_reading (hn, ha) th =       (* |- .. <-> n is a proof of a, from |- .. <-> for all x: if x = (n, a), x is the number of a proof *)
      let val (_, q) = F.sides th
          val (n, a) = (element hn, element ha)
          val u = R.point_pair n a
          val i = at_points proof_number_meaning [hn, ha]
          val out = let val h = assume q in impI q (impE (iffE1 i) (impE (allInE h (point [hn, ha] u)) (refl u))) end
          val back = let val h = assume (proves_point (n, a)) val z = fresh () val e = assume (eq (Var z) u)
                in impI (concl h) (renamed_to q (allInI z points (impI (concl e) (move proof_number (sym e) (impE (iffE2 i) h))))) end
      in F.iff_trans th (iffI out back) end
    fun point_of_value env u = R.is_point (List.map #2 (List.map #2 (#values env)) @ List.map point_theorem R.closed_variables) (R.value_name (R.value env u))
    val () = atom "code_is_proof_of" (fn env : R.environment => fn [t, s] => (fn th =>
          let val sets = List.mapPartial (fn h => if occurs_in (element h) s then SOME (A.member_set h) else NONE) R.closed_variables
          in E.given sets (proof_reading (point_of_value env t, point_of_value env s) th) end) | _ => raise MKTDS "")

    (* ---- theorems of PA with the free variable n_ ----
       |- PA proves c, where prove gets what c says of each point n *)
    fun open_theorem c prove =
      let
        val (hall, th) = by_points (A.forall n_ c) (fn q => case q of
              Node (_, [x], [_, p]) => let val z = fresh () in allInI z points (prove (point_of (Var z)) (put [] (Var z) x p)) end | _ => raise MKTDS "open_theorem")
        val hc = R.over [] c
        fun parts_of u = u :: (case u of Node ("code_imp", _, us) => List.concat (List.map parts_of us) | Node ("code_neg", _, us) => List.concat (List.map parts_of us)
              | Node ("code_and", _, us) => List.concat (List.map parts_of us) | _ => [])
        val sets = List.map (A.member_set o R.over []) (parts_of c)
        val s = allInE (at_with [is_set [] n_] [n_] K.substitution_of_itself) (R.plain_is_code hc)
        val hy = F.name_of n_
      in (hc, A.in_pa sets c (App (Known (K.instance_of hy (A.variable_term hy) s), Known th))) end
    (* the converse: from |- PA proves c, what c says of the point n *)
    fun says_of_point c th hn =
      let val hc = R.over [] c
          val th = A.generalised (F.name_of n_) th
          val all_ = A.forall n_ c
          val hall = R.over [] all_
          val held = impE (iffE2 (R.holds_is_member (R.plain_is_code hall))) (P.theorem_in (R.plain_is_code hall) th)
          val i = R.reading (R.environment_of []) all_
      in allInE (impE (iffE1 i) held) hn end
  end
end;
