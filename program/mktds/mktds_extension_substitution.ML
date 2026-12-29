(* program/mktds/mktds_extension_substitution.ML: true judgements about substitutions and quotations of terms with symbols, in a complete extension.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   For a symbol f of trees, number_f is its term of PA, and point_number_f the point of this term. So if q is the quotation of n, then
   point_number_f(q) is the quotation of point_f(n). *)
use "mktds/mktds_extension_provability.ML";
structure MKTDSExtensionSubstitution =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
  in
    (* e is c with t put for y *)
    fun puts (e, c, y, t) = judgement ("says_substitution", [e, c, y, t])
    fun absent x c = judgement ("says_absent", [x, c])
    val substitution_trees =
      let
        val vs = List.take (leaves, 4)
        val hs = List.map (point_of o Var) vs
        val [e, c, y, t] = List.map Var vs
        val h = assume (puts (e, c, y, t))
        fun goal (e, c) = conjs (List.map tree [e, c, y, t])
        val th = by_rules hs (goal (e, c)) h (fn {points = ps, premises, equations, ...} =>
              let val (e1, e2) = (equation_of equations e, equation_of equations c)
                  val ths = List.map #2 premises
                  val th = andIs (List.map (true_tree (hs @ ps) ths) [right_side e1, right_side e2, y, t])
              in move (fn w => goal (w, c)) (sym e1) (move (fn w => goal (right_side e1, w)) (sym e2) th) end)
      in all_points vs (impI (concl h) th) end
    fun trees_of_put hs h = parts 4 (impE (at_points substitution_trees (List.map (point hs) (arguments_of h))) h)

    (* ---- a lemma for each symbol ----
       put_lemma f: from substitutions of t for x in the arguments of f to the same in the whole. Trees: x and t. *)
    val put_lemmas = ref [] : (string * thm) list ref
    fun find table f = Option.map #2 (List.find (fn (g, _) => g = f) (!table))
    fun put_by hs ths (e, c, x, t) =
      let val goal = puts (e, c, x, t) in case known ths goal of
          SOME th => th
        | NONE => (case (e, c) of
            (Node ("point_code_app", _, [_, p, q]), Node ("point_code_app", _, [_, a, b])) =>
              use_rule "put_application" hs (put_by hs ths (p, a, x, t) :: put_by hs ths (q, b, x, t) :: ths) goal
          | (Node ("point_code_const", _, _), Node ("point_code_const", _, _)) =>
              use_rule "put_absent" hs (use_rule "absent_constant" hs ths (absent x c) :: ths) goal
          | (Node ("point_code_bind", _, [_, _, p]), Node ("point_code_bind", _, [_, _, a])) => use_rule "put_binder" hs (put_by hs ths (p, a, x, t) :: ths) goal
          | (Node ("point_code_forall", _, _), Node ("point_code_forall", _, _)) => put_opened hs ths (e, c, x, t)       (* what the binder needs is in ths *)
          | (Node (f, _, _ :: us), Node (g, _, _ :: us')) =>
              if f <> g then raise MKTDS "put_by: different symbols" else
              let val th = (case find put_lemmas f of SOME th => th | NONE => add_put_lemma (fn _ => []) f (length us))
              in by_theorem th [] hs (List.map (fn (e, c) => put_by hs ths (e, c, x, t)) (ListPair.zip (us, us')) @ ths) goal end
          | _ => raise MKTDS "put_by: not a known substitution") end
    and put_opened hs ths (e, c, x, t) =
      let val (de, dc) = (R.definition e, R.definition c)
          val th = put_by hs ths (right_side de, right_side dc, x, t)
      in move (fn w => puts (w, c, x, t)) (sym de) (move (fn w => puts (right_side de, w, x, t)) (sym dc) th) end
    and add_put_lemma more f n =               (* more (x, t): further hypotheses *)
      let
        val vs = List.take (leaves, 2 + 2 * n)
        val hs = List.map (point_of o Var) vs
        val x :: t :: us = List.map Var vs
        val (cs, es) = (List.take (us, n), List.drop (us, n))
        val start = List.map assume (tree x :: tree t :: more (x, t))
        val given_ = List.map (fn (e, c) => assume (puts (e, c, x, t))) (ListPair.zip (es, cs))
        val (e, c) = (sy f (vh_ :: es), sy f (vh_ :: cs))
        val ths = start @ given_ @ List.concat (List.map (fn h => List.take (trees_of_put hs h, 2)) given_)
        val th = put_opened hs ths (e, c, x, t)
        val th = all_points vs (impIs (List.map concl (start @ given_)) th)
      in (put_lemmas := (f, th) :: !put_lemmas; th) end

    val quoted_is_tree =             (* if q is the quotation of n, n is a tree *)
      let
        val vs = List.take (leaves, 2)
        val hs = List.map (point_of o Var) vs
        val [q, n] = List.map Var vs
        val h = assume (quotes_ q n)
        val th = by_rules hs (tree n) h (fn {points = ps, premises, equations, ...} =>
              let val e = equation_of equations n in move tree (sym e) (true_tree (hs @ ps) (List.map #2 premises) (right_side e)) end)
      in all_points vs (impI (concl h) th) end
    (* quote_lemma f: from quotations q of n, ... to the quotation point_number_f(q, ...) of point_f(n, ...) *)
    val quote_lemmas = ref [] : (string * thm) list ref
    fun quote_by hs ths (q, n) =
      let val goal = quotes_ q n in case known ths goal of
          SOME th => th
        | NONE => (case (q, n) of
            (Node ("point_pa_pair", _, [_, p, q]), Node ("point_pair", _, [_, a, b])) => use_rule "quotation_pair" hs (quote_by hs ths (p, a) :: quote_by hs ths (q, b) :: ths) goal
          | (_, Node ("point_zero", _, _)) => rule "quotation_zero"
          | (_, Node ("point_next", _, _)) => rule "quotation_one"
          | (Node (f, _, _ :: us), Node (g, _, _ :: us')) =>
              let val th = (case find quote_lemmas g of SOME th => th | NONE => add_quote_lemma (f, g) (length us'))
              in by_theorem th [] hs (List.map (quote_by hs ths) (ListPair.zip (us, us')) @ ths) goal end
          | _ => raise MKTDS "quote_by: not a known quotation") end
    and add_quote_lemma (f, g) n =
      let
        val vs = List.take (leaves, 2 * n)
        val hs = List.map (point_of o Var) vs
        val us = List.map Var vs
        val (qs, ns) = (List.take (us, n), List.drop (us, n))
        val given_ = List.map (fn (q, n) => assume (quotes_ q n)) (ListPair.zip (qs, ns))
        val (q, n) = (sy f (vh_ :: qs), sy g (vh_ :: ns))
        val (dq, dn) = (R.definition q, R.definition n)
        val trees_ = List.concat (List.map (fn h => let val [hq, hn] = List.map (point hs) (arguments_of h)
                                                    in [hd (facts_of_quotation hs h), impE (at_points quoted_is_tree [hq, hn]) h] end) given_)
        val th = quote_by hs (given_ @ trees_) (right_side dq, right_side dn)
        val th = move (fn w => quotes_ w n) (sym dq) (move (quotes_ (right_side dq)) (sym dn) th)
        val th = all_points vs (impIs (List.map concl given_) th)
      in (quote_lemmas := (g, th) :: !quote_lemmas; th) end
  end
end;
