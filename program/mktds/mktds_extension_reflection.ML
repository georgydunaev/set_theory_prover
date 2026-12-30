(* program/mktds/mktds_extension_reflection.ML: in a complete extension, what the rules prove PA proves too. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   T is the formula "n_ is a true number", and code_for_term(T, t) says T of the term t. A number n is reflected if code_for_term(T, q) is
   provable for each quotation q of n. For each rule: if the premises are reflected, the conclusion is. *)
use "mktds/mktds_extension_substitution.ML";
structure MKTDSExtensionReflection =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure Cert = MKTDSCertificates
    structure C = MKTDSTreeCodes
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure TP = MKTDSTreeProofs
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution
    val element = A.element
    val points = P.points
    val variable = A.variable
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    fun not_free x c = sy "NotFreeIn" [x, c]
    val [n, q] = List.map V ["n", "q"]
    val vq = Var q
    fun code_tree hc = allInE M.codes_are_trees hc
  in
    (* ---- given formulas and names ---- *)
    val [absent_const, absent_app, absent_own, absent_bind] =
      let val vs as [vx, vy, va, vb] = List.map (Var o V) ["x", "y", "a", "b"]
          fun lemma xs facts c =
            let val sets = List.map (assume o set o Var) xs val hs = List.map assume facts
            in allSetIs xs (impIs facts (E.given sets (#not_free (MKTDSSideConditions.prover (hs @ sets)) vx c))) end
          val [x, y, a, b] = List.map V ["x", "y", "a", "b"]
      in [lemma [x, y] [] (sy "code_const" [vy]), lemma [x, a, b] [not_free vx va, not_free vx vb] (code_app va vb), lemma [x, a] [] (code_bind vx va),
          lemma [x, y, a] [not_free vx va] (code_bind vy va)] end handle Bind => raise MKTDS "absent lemmas"
    (* |- the name x is not free in the code c, from facts for parts of it *)
    fun absent_in facts x c =
      case known facts (not_free x c) of
        SOME th => th
      | NONE =>
          let fun use lemma us ths = impEs (at_with (List.map (is_set []) us) us lemma) ths in case c of
              Node ("code_app", _, [a, b]) => use absent_app [x, a, b] [absent_in facts x a, absent_in facts x b]
            | Node ("code_bind", _, [y, a]) => if x = y then use absent_own [x, a] [] else use absent_bind [x, y, a] [absent_in facts x a]
            | Node ("code_const", _, [y]) => use absent_const [x, y] []
            | Node ("code_var", _, [y]) => E.given [] (#not_free (MKTDSSideConditions.prover [F.apart x y]) x c)
            | Node (f, _, us) =>
                (case (SOME (#2 (F.lemma f)) handle MKTDS _ => NONE) of          (* [WHY] a pair names its parts more than once, so it is not opened *)
                   SOME th => use th (x :: us) (List.map (absent_in facts x) us)
                 | NONE => let val e = R.definition c in move (not_free x) (sym e) (absent_in facts x (right_side e)) end)
            | _ => raise MKTDS "absent_in" end
    (* the variables of the formulas of the rules: names that code_step does not have free *)
    val rule_names = [F.x_, F.y_, F.z_, F.u_, F.w_, F.t_]
    val bound_name = F.n_
    val seventh_name = F.q_                  (* one more variable, for formulas with n next to the six variables of a rule *)
    val T = code_truth (variable bound_name)
    val step_facts = List.map (fn x => Cert.step_absent x) rule_names
    val T_plain = R.over [] T
    val T_tree = code_tree (R.plain_is_code T_plain)
    val T_point = tree_point T
    (* |- the judgement (s, us) is true in h, from the trees ts, |- us are trees and the fact *)
    fun truth ts (s, us) facts =
      move is_true (point_of_tree_term ts (J.says (s, us))) (allInE truths_are_true (J.state (s, us) (List.map (M.tree ts) us @ facts)))
    fun name_point x = right_side (point_of_tree_term [] x)
    val names_ = rule_names @ [seventh_name, bound_name]
    val name_facts = List.concat (List.map (fn x => truth [] ("says_name", [x]) [F.name_of x] :: truth [] ("says_tree", [x]) [] ::
          List.mapPartial (fn y => if x = y then NONE else SOME (truth [] ("says_different", [x, y]) [F.apart x y])) names_) names_)
    val T_facts = truth [T_tree] ("says_tree", [T]) [] :: List.map (fn x => truth [T_tree] ("says_absent", [x, T]) [absent_in step_facts x T]) rule_names

    (* ---- the formula code_for_term ---- *)
    val () = define_term ("code_for_term", ["a", "b"], A.forall bound_name (oimp (A.equal (variable bound_name) vb) va))
    val () = constructors := !constructors @ ["code_for_term"]
    fun for_term t = sy "code_for_term" [T, t]
    fun for_point t = symbol "code_for_term" [T_point, t]
    val bound_point = name_point bound_name
    fun var_point x = symbol "code_var" [x]
    val _ = point_of_tree_term [assume (mem va M.trees), assume (mem vb M.trees)] (sy "code_for_term" [va, vb])       (* makes the symbol point_code_for_term *)
    val _ = add_put_lemma (fn (x, t) => [judgement ("says_different", [bound_point, x]), absent bound_point t, puts (var_point bound_point, var_point bound_point, x, t)])
              "point_code_for_term" 2
    val () = define_form ("isReflectedIn", ["h", "a", "n"], all_in q points (imp (quotes_ vq (Var n)) (provable_point (symbol "code_for_term" [va, vq]))))
    fun reflected n = sy "isReflectedIn" [vh_, T_point, n]
    fun use_reflected hs h hq = case (concl h, concl hq) of        (* |- code_for_term(T, q) is provable, from |- n is reflected and |- q is a quotation of n *)
        (Node (_, _, [_, _, n]), Node (_, _, [_, Node (_, _, [_, q', _])])) => impE (allInE (open_def h) (point hs q')) hq
      | _ => raise MKTDS "use_reflected"

    (* ---- provable formulas ---- *)
    val theorem_is_provable =          (* all c in trees. if PA proves c, the point of c is provable in h *)
      let val hc = assume (mem vc M.trees) val h = assume (proves A.pa vc)
          val th = members (impE (allInE TP.trees_have_tree_proofs hc) h, fn (hu, proof_) =>
                let val u = element hu val j = ("says_proof", [u, vc])
                    val th = truth [hu, hc] j [proof_]
                in provable_by (tree_point_in hu) th end)
      in allInI c M.trees (impI (concl h) th) end
    val instance_is_provable =         (* for points y, c, t and e: if (for all y, c) is provable, t a term and e is c with t for y, e is provable *)
      let
        val vs = List.take (leaves, 4)
        val hs = List.map (point_of o Var) vs
        val [y, c, t, e] = List.map Var vs
        val all_ = symbol "code_forall" [y, c]
        val i = symbol "code_imp" [all_, e]
        val h = assume (provable_point all_)
        val ths = List.map assume [judgement ("says_name", [y]), judgement ("says_term", [t]), puts (e, c, y, t)]
        val trees_ = trees_of_put hs (List.last ths)
        val ax = by_theorem instance [(2, t)] hs (ths @ trees_) (judgement ("says_axiom", [i]))
        val u = symbol "by_axiom" [i]
        val pr = use_rule "proof_axiom" hs (ax :: trees_) (proves_point (u, i))
        val pi = provable_by (point hs u) pr
      in all_points vs (impIs (concl h :: List.map concl ths) (impEs (at_points point_detachment [point hs all_, List.last hs]) [pi, h])) end

    (* ---- the rules in PA ----
       For a rule with the premises p1, ... and the conclusion c: PA proves "for all v0, ...: code_for_term(T, p1) --> ... --> code_for_term(T, c)". *)
    fun name_of_leaf (Var x) = let fun at (y :: ys, z :: zs) = if x = y then z else at (ys, zs) | at _ = raise MKTDS "name_of_leaf" in at (List.take (leaves, 6), rule_names) end
      | name_of_leaf _ = raise MKTDS "name_of_leaf"
    fun number_term j = C.tree_code (variable o name_of_leaf) (J.says j)
    fun rule_parts (r : J.rule) =
      let val us = List.map Var (List.take (leaves, #n r))
      in (List.take (leaves, #n r), List.map (fn u => ("says_tree", [u])) us @ #premises r us, #conclusion r us) end
    fun rule_statement r =
      let val (vs, js, c) = rule_parts r
          val body = List.foldr (fn (j, q) => oimp (for_term (number_term j)) q) (for_term (number_term c)) js
      in List.foldr (fn (v, q) => A.forall (name_of_leaf (Var v)) q) body vs end
    fun law_of (r : J.rule) = case #name r of "axiom_instance" => instance | "proof_detachment" => detachment | name => rule name
    fun rule_in_arithmetic r =
      let
        val c = rule_statement r
        val hc = R.over [] c
        val i = R.reading (R.environment_of []) c
        val q = right_side i
        val (vs, js, _) = rule_parts r
        val hs = List.map (point_of o Var) vs
        val law = at_points (law_of r) hs
        (* "for all x: if x = u, x is true" *)
        fun content p = case p of Node (_, [x], [_, Node (_, _, [e as Node (_, _, [_, u]), _])]) => (x, e, u) | _ => raise MKTDS "rule_in_arithmetic"
        fun walk [] facts p = let val (x, e, _) = content p in allInI x points (impI e (move is_true (sym (assume e)) (impEs law (List.rev facts)))) end
          | walk (_ :: js) facts (Node (_, _, [p, q])) =
              let val (_, _, u) = content p in impI p (walk js (impE (allInE (assume p) (point hs u)) (refl u) :: facts) q) end
          | walk _ _ _ = raise MKTDS "rule_in_arithmetic"
        fun at_vs [] q = q | at_vs (v :: vs) (Node (_, [x], [_, q])) = at_vs vs (put [] (Var v) x q) | at_vs _ _ = raise MKTDS "rule_in_arithmetic"
        val th = renamed_to q (all_points vs (walk js [] (at_vs vs q)))
      in (c, R.plain_is_code hc, shown (proved_by_completeness hc (impE (iffE2 i) th))) end
  end
end;
