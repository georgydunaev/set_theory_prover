(* program/mktds/mktds_extension_proofs.ML: true judgements about trees, substitutions and proofs in a complete extension. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_inversion.ML";
structure MKTDSExtensionProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion
    val element = A.element
    val points = P.points
    val variable = A.variable
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun number f us = sy ("number_" ^ f) us
    fun place i = List.nth (F.places, i)
    fun names n = List.take (F.places, n)
    val v = variable o place
  in
    fun arguments_of th = case concl th of Node (_, _, [_, Node (_, _, _ :: us)]) => us | _ => raise MKTDS "arguments_of"
    fun symbol f us = sy ("point_" ^ f) (vh_ :: us)
    fun judgement (s, us) = is_true (number_says (s, us))
    (* ---- rules applied ---- *)
    fun tree u = judgement ("says_tree", [u])
    fun known ths p = List.find (fn th => concl th = p) ths
    (* |- u is a tree, for u built with symbols from the known trees. tree_lemmas: for a symbol f, "if v0, ... are trees, f(v0, ...) is a tree",
       made at the first use, so that a term is not unfolded each time. *)
    val tree_lemmas = ref [] : (string * thm) list ref
    fun true_tree hs ths u = case known ths (tree u) of
        SOME th => th
      | NONE => (case u of
          Node ("point_pair", _, [_, a, b]) => impEs (at_points (rule "tree_pair") [point hs a, point hs b]) [true_tree hs ths a, true_tree hs ths b]
        | Node ("point_zero", _, _) => rule "tree_zero"
        | Node ("point_next", _, _) => rule "tree_one"
        | Node ("point_of_tree", _, _) => raise MKTDS "true_tree: not a known tree"
        | Node (f, _, _ :: us) =>
            let val th = (case List.find (fn (g, _) => f = g) (!tree_lemmas) of SOME (_, th) => th | NONE => add_tree_lemma f (length us))
            in impEs (at_points th (List.map (point hs) us)) (List.map (true_tree hs ths) us) end
        | _ => raise MKTDS "true_tree: not a known tree")
    and add_tree_lemma f n =
      let
        val vs = List.take (leaves, n)
        val us = List.map Var vs
        val e = O.view (sy f (vh_ :: us))
        val given_ = List.map (assume o tree) us
        val th = move tree (sym e) (true_tree (List.map (fn v => assume (mem (Var v) points)) vs) given_ (definiens e))
        val th = all_points vs (impIs (List.map concl given_) th)
      in (tree_lemmas := (f, th) :: !tree_lemmas; th) end
    (* |- the judgement target, from a theorem of the form of a rule and the known true judgements; hidden: values for the variables that the
       conclusion does not show. Judgements about trees are proved, and so are premises about sizes. *)
    fun by_theorem th hidden hs ths target =
      let
        fun content i q = case q of
            Node ("AllIn", [x], [_, q]) => content (i + 1) (put [] (Var (List.nth (leaves, i))) x q)
          | Node ("Imp", _, [_, q]) => content i q
          | _ => (i, q)
        val (n, pattern) = content 0 (concl th)
        fun matched ((Var x, u), found) =
              (case List.find (fn (y, _) => x = y) found of
                 SOME (_, u') => if u = u' then found else raise MKTDS "by_theorem: the conclusion is not of this form"
               | NONE => (x, u) :: found)
          | matched ((Node (f, _, us), Node (g, _, us')), found) =
              if f = g andalso length us = length us' then List.foldl matched found (ListPair.zip (us, us')) else raise MKTDS ("by_theorem: " ^ f ^ " and " ^ g)
          | matched _ = raise MKTDS "by_theorem: the conclusion is not of this form"
        val values = matched ((put [] (Var (V "h'")) (V "h") pattern, target), List.map (fn (i, u) => (List.nth (leaves, i), u)) hidden)
        val us = List.map (fn x => #2 (valOf (List.find (fn (y, _) => x = y) values)) handle Option => raise MKTDS "by_theorem: a variable without a value") (List.take (leaves, n))
        fun go th = case concl th of
            Node ("Imp", _, [p, _]) => go (impE th (case known ths p of
                SOME h => h
              | NONE => (case p of
                    Node (_, _, [_, Node ("point_says_tree", _, [_, u])]) => true_tree hs ths u
                  | Node (_, _, [_, s, t]) => O.most_by [] (s, t)
                  | _ => raise MKTDS "by_theorem: a premise that is not known")))
          | _ => th
      in go (at_points th (List.map (point hs) us)) end
    fun use_rule name = by_theorem (rule name) []
    fun most_chain hs (h1, h2) = case (concl h1, concl h2) of
        (Node (_, _, [_, s, t]), Node (_, _, [_, _, u])) => impEs (at_points O.most_most (List.map (point hs) [s, t, u])) [h1, h2]
      | _ => raise MKTDS "most_chain"
    fun equation_of ths u = case List.find (fn e => case concl e of Node (_, _, [s, _]) => s = u | _ => false) ths of
        SOME e => e | NONE => refl u

    (* ---- a proof is at least its formula ---- *)
    val formula_is_most = rule_induction ("says_proof", names 2, code_most (v 1) (v 0)) (fn ([hu, ha], h, ih) =>
        let val (u, a) = (element hu, element ha)
        in by_rules [hu, ha] (at_most a u) h (fn {rule, points = ps, premises, equations} =>
             let
               val hs = hu :: ha :: ps
               fun shown th = move (fn w => at_most a w) (sym (equation_of equations u)) th
               val u' = definiens (equation_of equations u)
             in case rule of
                 "proof_axiom" => shown (O.most_by [] (a, u'))
               | _ =>
                 let val (less_, true_) = List.nth (premises, 4)
                     val us = arguments_of true_
                     val th = ih (List.map (point hs) us, less_, true_)
                     val i = List.nth (us, 1)
                 in shown (most_chain hs (O.most_by [] (a, i), O.most_by [th] (i, u'))) end end) end
      | _ => raise MKTDS "formula_is_most")
    (* the rule of detachment, with nothing said about sizes *)
    val detachment =
      let
        val vs = List.take (leaves, 4)
        val hs = List.map (point_of o Var) vs
        val [u, w, a, c] = List.map Var vs
        val i = symbol "code_imp" [c, a]
        val proofs = List.map assume [judgement ("says_proof", [u, i]), judgement ("says_proof", [w, c])]
        val trees = List.map (assume o tree) [u, w, a, c]
        val sizes = [impE (at_points formula_is_most [point hs u, point hs i]) (hd proofs), impE (at_points formula_is_most [point hs w, point hs c]) (List.nth (proofs, 1))]
      in all_points vs (impIs (List.map concl (trees @ proofs)) (impEs (at_points (rule "proof_detachment") hs) (sizes @ trees @ proofs))) end

    (* ---- the instances of "for all" ----
       The conclusion of the rule axiom_instance does not show the term t that is put for y. If t is not at most the result e, then 0 in place of t
       gives e as well. *)
    fun absent_from_zero hs ths z = move (fn w => judgement ("says_absent", [z, w])) (sym (R.definition zero_code))
          (use_rule "absent_constant" hs ths (judgement ("says_absent", [z, definiens (R.definition zero_code)])))
    val put_term_is_most = rule_induction ("says_substitution", names 4,
          sy "code_or" [code_most (v 3) (v 0), code_truth (number "says_substitution" [v 0, v 1, v 2, sy "number_pa_zero" []])]) (fn (hxs as [he, hc, hy, ht], h, ih) =>
        let
          val [e, c, y, t] = List.map element hxs
          fun goal_at (e, c) = disj (at_most t e) (judgement ("says_substitution", [e, c, y, zero_code]))
        in by_rules hxs (goal_at (e, c)) h (fn {rule, points = ps, premises, equations} =>
             let
               val hs = hxs @ ps
               val (ee, ec) = (equation_of equations e, equation_of equations c)
               val (e', c') = (definiens ee, definiens ec)
               fun shown th = move (fn w => goal_at (w, c)) (sym ee) (move (fn w => goal_at (e', w)) (sym ec) th)
               val facts = List.map #2 premises
               fun by_ih i = let val (less_, true_) = List.nth (premises, i) in (ih (List.map (point hs) (arguments_of true_), less_, true_), hd (arguments_of true_)) end
               val (p1, p2) = (case goal_at (e', c') of Node (_, _, [p1, p2]) => (p1, p2) | _ => raise MKTDS "put_term_is_most")
               fun small (h, part) = orI1 p2 (most_chain hs (h, O.most_by [] (part, e')))
               fun with_zero more = orI2 p1 (use_rule rule hs (more @ facts) (put [] zero_code (V "t'") (judgement ("says_substitution", [e', c', y, Var (V "t'")]))))
             in shown (case rule of
                 "put_variable" => orI1 p2 (O.most_by [] (t, e'))
               | "put_absent" => with_zero []
               | "put_application" =>
                   let val ((i1, e1), (i2, e2)) = (by_ih (length premises - 2), by_ih (length premises - 1))
                       fun q i = (case concl i of Node (_, _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "put_term_is_most")
                   in orE2 i1 (small (#1 (q i1), e1)) (orE2 i2 (small (#1 (q i2), e2)) (with_zero [#2 (q i1), #2 (q i2)])) end
               | _ =>
                   let val (i, e1) = by_ih (length premises - 1)
                       val (p, q) = (case concl i of Node (_, _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "put_term_is_most")
                       val z = (case c' of Node (_, _, [_, z, _]) => z | _ => raise MKTDS "put_term_is_most")
                       val absent = absent_from_zero hs facts z
                   in orE2 i (small (p, e1)) (with_zero [q, absent]) end) end) end
      | _ => raise MKTDS "put_term_is_most")
    val instance =
      let
        val vs = List.take (leaves, 4)
        val hs = List.map (point_of o Var) vs
        val us as [y, c, t, e] = List.map Var vs
        val ths = List.map assume (List.map tree us @ [judgement ("says_name", [y]), judgement ("says_term", [t]), judgement ("says_substitution", [e, c, y, t])])
        val target = judgement ("says_axiom", [symbol "code_imp" [symbol "code_forall" [y, c], e]])
        val some = impE (at_points put_term_is_most (List.map (point hs) [e, c, y, t])) (List.last ths)
        val (p, q) = (case concl some of Node (_, _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "instance")
        val with_term = by_theorem (rule "axiom_instance") [(2, t)] hs (p :: ths) target
        val with_zero = by_theorem instance_with_zero [] hs (q :: use_rule "term_zero" hs [] (judgement ("says_term", [zero_code])) :: ths) target
      in all_points vs (impIs (List.map concl ths) (orE2 some with_term with_zero)) end
  end
end;
