(* program/mktds/mktds_extension_rules_provable.ML: the rules lead from reflected numbers to reflected numbers (MKTDSExtensionReflection), in each
   complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_reflection.ML";
structure MKTDSExtensionRulesProvable =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
  in
    fun lap s f = let val t = Time.now () val r = f () in print ("# lap " ^ s ^ " " ^ Time.toString (Time.- (Time.now (), t)) ^ "\n"); r end
    (* ---- one variable of a provable "for all x, a" ----
       x: the point of a name of rule_names; q: a quotation, with |- it is a tree and a term, and no variable occurs in it *)
    type quoted = {point : thm, is_tree : thm, is_term : thm, absent : thm, quotes : thm}
    fun quoted_from hs hq h : quoted =
      let val [t1, t2, a] = facts_of_quotation (hq :: hs) h in {point = hq, is_tree = t1, is_term = t2, absent = a, quotes = h} end
      handle Bind => raise MKTDS "quoted_from"
    fun put_in x q u = if u = var_point x then q else case u of
        Node ("point_of_tree", _, _) => u | Node (f, xs, us) => Node (f, xs, List.map (put_in x q) us) | _ => u
    fun no_name ({point = hq, absent = a, ...} : quoted) hx tx = impE (allInE a hx) tx           (* |- the name x is absent from q *)
    (* what a substitution of q for x needs: opaque: |- x is absent from u, for the parts u without definition *)
    fun substitution_facts hs x (q : quoted) opaque =
      let
        val t = element (#point q)
        fun kept (u, no) more = use_rule "put_absent" hs (no :: more) (puts (u, u, x, t))
        val trees_ = #is_tree q :: name_facts @ T_facts
        fun variable_ y =
          let val y = name_point y in
            if y = x then use_rule "put_variable" hs trees_ (puts (t, var_point x, x, t))
            else kept (var_point y, use_rule "absent_variable" hs trees_ (absent x (var_point y))) trees_ end
        val at_names = List.map (fn y => let val y = name_point y in no_name q (point [] y) (true_tree [] name_facts y) end) names_
      in List.map variable_ names_ @ List.map (fn (u, no, tu) => kept (u, no) (tu :: trees_)) opaque @ List.map #3 opaque @ at_names @ trees_ end
    val T_opaque = fn x => (T_point, valOf (known T_facts (absent x T_point)), hd T_facts)
    fun opaque_quoted x (q : quoted) = (element (#point q), no_name q (point [] x) (true_tree [] name_facts x), #is_tree q)
    (* |- a with q for x is provable, from |- "for all x, a" is provable *)
    fun instantiated hs (q : quoted) opaque th = lap "inst" (fn () =>
      case concl th of
        Node (_, _, [_, Node (_, _, [_, x, a])]) =>
          let
            val t = element (#point q)
            val e = put_in x t a
            val facts = substitution_facts hs x q (opaque x)
            val s = put_by hs facts (e, a, x, t)
          in impEs (at_points instance_is_provable (List.map (point hs) [x, a, t, e])) [th, valOf (known name_facts (judgement ("says_name", [x]))), #is_term q, s] end
      | _ => raise MKTDS "instantiated")
    (* the premises of a provable a1 --> ... --> c, from |- each a is provable *)
    fun detached hs th ths = List.foldl (fn (h, th) => case concl th of
        Node (_, _, [_, Node (_, _, [_, a, c])]) => impEs (at_points point_detachment [point hs a, point hs c]) [th, h] | _ => raise MKTDS "detached") th ths

    (* ---- the rules ---- *)
    (* |- n is reflected, from |- q is a quotation of n and |- code_for_term(T, q) is provable: n has no other quotation *)
    fun reflected_by hs hq th =
      let val [q, n] = arguments_of hq
          val u = reflected n
          val hr = point_of (Var (fresh ()))
          val r = element hr
          val h = assume (quotes_ r n)
          val same = impE (allInE (impE (at_points quotation_is_unique (List.map (point hs) [q, n])) hq) hr) h
          val name = (case r of Var x => x | _ => raise MKTDS "reflected_by")
          val body = allInI name points (impI (concl h) (move (fn w => provable_point (for_point w)) (sym same) th))
          val ys = body_variables u
      in impE (fold ys u) (renamed_to (left_side (fold ys u)) body) end handle Bind => raise MKTDS "reflected_by"
    and left_side th = case concl th of Node (_, _, [p, _]) => p | _ => raise MKTDS "left_side"
    (* for points v0, ... that are trees: if the numbers of the premises are reflected, that of the conclusion is *)
    fun rule_reflects r =
      let
        val vs = List.take (leaves, #n r)
        val hs = List.map (point_of o Var) vs
        val (code, hc, theorem) = rule_in_arithmetic r
        val whole = move provable_point (point_of_tree_term [T_tree] code) (impE (allInE theorem_is_provable (allInE M.codes_are_trees hc)) theorem)
        fun premises_of q = case q of Node ("Imp", _, [Node (_, _, [_, p]), q]) => let val (ps, c) = premises_of q in (p :: ps, c) end
          | Node (_, _, [_, c]) => ([], c) | _ => raise MKTDS "rule_reflects"
        val (ps, c) = premises_of (concl (at_points (law_of r) hs))
        val trees_ = List.map (fn v => assume (tree (Var v))) vs
        val given_ = List.map (assume o reflected) ps
        fun at_quotations (h :: more, t :: ts) k qs =
              members (impE (at_points quotations_exist [h]) t, fn (hq, hq') => at_quotations (more, ts) k (quoted_from hs hq hq' :: qs))
          | at_quotations _ k qs = k (List.rev qs)
        val th = at_quotations (hs, trees_) (fn qs : quoted list =>
          let
            val all_ = tree_point_in T_tree :: List.map #point qs @ hs
            fun go (_, []) th = th
              | go (before_, q :: later) th =
                  go (before_ @ [q], later) (instantiated all_ q (fn x => T_opaque x :: List.map (opaque_quoted x) before_) th)
            val th = go ([], qs) whole
            fun term_of_statement u = case u of Node ("point_code_for_term", _, [_, _, t]) => t | _ => raise MKTDS "rule_reflects"
            fun terms u = case u of Node ("point_code_imp", _, [_, a, b]) => term_of_statement a :: terms b | _ => [term_of_statement u]
            val ts = terms (case concl th of Node (_, _, [_, u]) => u | _ => raise MKTDS "rule_reflects")
            val quotations_ = lap "quote" (fn () => List.map (fn (q, n) => quote_by all_ (List.map #quotes qs @ List.map #is_tree qs @ trees_) (q, n)) (ListPair.zipEq (ts, ps @ [c])))
            val shown_ = ListPair.map (fn (h, hq) => use_reflected all_ h hq) (given_, quotations_)
          in lap "end" (fn () => reflected_by all_ (List.last quotations_) (detached all_ th shown_)) end) []
      in all_points vs (impIs (List.map concl (trees_ @ given_)) th) end
    fun named_rule (r : J.rule) = (#name r, rule_reflects r) handle MKTDS m => raise MKTDS (#name r ^ ": " ^ m)
  end
end;
