(* program/mktds/mktds_own_consistency.ML: MKTDS seen from inside: its axioms and definitions as the coded theory coded_mktds, and its own consistency scheme.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_coded_mktds.ML.dev.md. *)
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_coded_mktds.ML";
structure MKTDSOwnConsistency =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSQuotedLanguage MKTDSCodedMKTDS
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure Q = MKTDSMetalemmaVerifier
    structure S = MKTDSSelectorProofs
    val z = V "z"
    fun some_of codes = class z (Node ("Or", [], List.map (eq (Var z)) codes))
    fun name_symbol (d : definition) = (#name d, kind_of (#result d, length (#args d)))
    val primitive_symbols = [("In", kind_of (Form, 2)), ("Eq", kind_of (Form, 2)), ("choice", kind_of (Term, 1))]
    (* the class of the signs of the primitive symbols and of those that ds define, and the class of the codes of the sentences that define them *)
    fun signature_of ds = some_of (List.map (fn (s, k) => pair k (Q.sign_of s)) (primitive_symbols @ List.map name_symbol ds))
    (* [WHY] A symbol for the code of each defining sentence, so that no definition here is longer than the sentence that it codes. *)
    fun definition_code (d : definition) =
      let val name = "definition_of_" ^ #name d
      in if List.exists (fn e : definition => #name e = name) (definitions ()) then () else define_term (name, [], code_of (defining_sentence d)); sy name [] end
    fun definitions_of ds = some_of (List.map definition_code ds)
  in
    (* ---- MKTDS as the pedestal has it ---- *)
    val system_symbols = symbols_of (List.map (fn (_, _, p) => p) axioms)
    val () = List.app define_term
      [("mktds_signature", [], signature_of system_symbols), ("mktds_definitions", [], definitions_of system_symbols),
       ("coded_mktds", [], coded_theory (sy "mktds_signature" []) (sy "mktds_definitions" []))]
    (* the codes are those that the pedestal gives the axioms without a metavariable and the definitions *)
    val pedestal_codes = List.map is_pedestal_code (List.mapPartial (fn (_, _, p) => if null (metas p) then SOME p else NONE) axioms @ List.map defining_sentence system_symbols)
    val mktds = sy "coded_mktds" []

    (* ---- its consistency, in its own language ----
       [WHY] "x is no proof of falsity in coded_mktds" has symbols that are defined after the axioms, such as coded_mktds. The definition of a theory
       that lists the codes of its definitions cannot list the code of itself. So extended_mktds has the definitions that this formula needs besides, as the pedestal has
       them once they are made. *)
    val no_proof = neg (proof vx code_bot mktds)
    val own_symbols = symbols_of (no_proof :: List.map #3 axioms)
    val proof_code = code_of (proof vx code_bot mktds)
    val () = List.app define_term
      [("extended_signature", [], signature_of own_symbols), ("extended_definitions", [], definitions_of own_symbols),
       ("extended_mktds", [], coded_theory (sy "extended_signature" []) (sy "extended_definitions" []))]
    val extended = sy "extended_mktds" []

    (* ---- what the two theories prove ---- *)
    fun is_theory_ (t, g, d) = move theory (sym (unfold [] t)) (at_with [] [sy g [], sy d []] coded_theory_is_theory)
    val coded_mktds_is_theory = is_theory_ (mktds, "mktds_signature", "mktds_definitions")
    val extended_mktds_is_theory = is_theory_ (extended, "extended_signature", "extended_definitions")
    fun included t u =       (* two classes given by a list of their members *)
      let val v = fresh () val h = assume (mem (Var v) (sy t []))
      in close_def_with [v] (sub (sy t []) (sy u [])) (allInI v (sy t []) (A.into_class (Var v, sy u []) (A.member_set h) (fn goal =>
           orE goal (A.out_of h) (case concl (A.out_of h) of
               Node (_, _, ps) => List.map (fn p => case goal of
                   Node (_, _, qs) => let fun at k (q :: qs) = if q = p then k else at (k + 1) qs | at _ [] = raise MKTDS "included" in into (at 1 qs) qs (assume p) end
                 | _ => raise MKTDS "included") ps
             | _ => raise MKTDS "included")))) end
    val extended_mktds_is_larger =
      let val th = impEs (at_with [] (List.map (fn s => sy s []) ["mktds_signature", "mktds_definitions", "extended_signature", "extended_definitions"]) coded_theory_grows)
                     [included "mktds_signature" "extended_signature", included "mktds_definitions" "extended_definitions"]
          val th = move (fn t => sub t (coded_theory (sy "extended_signature" []) (sy "extended_definitions" []))) (sym (unfold [] mktds)) th
      in move (sub mktds) (sym (unfold [] extended)) th end

    (* ---- the consistency scheme ----
       A tree has a name in the language: its pairs, its ∅ and its {∅} are written with the symbols of MKTDS. The scheme has for each tree u the formula "u is no
       proof of falsity in coded_mktds". *)
    val [q, s, t, u] = List.map V ["q", "s", "t", "u"]
    val [vq, vs, vt, vu] = List.map Var [q, s, t, u]
    val q_zero = quoted ("empty_class", false, []) []
    val q_one = quoted ("singleton", false, [q_zero]) []
    fun q_pair a b = quoted ("pair", false, [a, b]) []
    val () = define_form ("isTreeNameClosed", ["r"], conjs [inr (pair q_zero zero), inr (pair q_one (one zero)),
      all_sets [s, a, t, b] (imps [inr (pair vs va), inr (pair vt vb)] (inr (pair (q_pair vs vt) (pair va vb))))])
    val () = define_term ("tree_names", [], least "isTreeNameClosed")
    val tree_names = sy "tree_names" []
    fun is_name q u = mem (pair q u) tree_names
    val trees_have_names =
      let
        fun claim u = ex q (conj (set vq) (is_name vq u))
        fun enter i (p, u) sets prove = A.in_least (pair p u, tree_names) (is_set sets (pair p u)) prove
        fun leaf i (p, u) = exI q (conj (set vq) (is_name vq u)) p (andI2 (is_set [] p) (enter i (p, u) [] (fn (cs, _) => List.nth (cs, i))))
        fun pair_case [(ha, h1), (hb, h2)] = obtain h1 (fn (p1, h1) => obtain h2 (fn (p2, h2) =>
              let val (a, b, p1, p2) = (A.element ha, A.element hb, Var p1, Var p2)
                  val sets = [andE1 h1, A.member_set ha, andE1 h2, A.member_set hb]
                  val whole = enter 2 (q_pair p1 p2, pair a b) sets (fn (cs, lift) => impEs (at_with sets [p1, a, p2, b] (List.nth (cs, 2))) [lift (andE2 h1), lift (andE2 h2)])
              in exI q (conj (set vq) (is_name vq (pair a b))) (q_pair p1 p2) (andI2 (is_set sets (q_pair p1 p2)) whole) end))
          | pair_case _ = raise MKTDS "trees_have_names"
      in MKTDSArithmeticEquations.induction ("isTreeClosed", M.trees, x, claim)
           [(0, fn _ => M.tree [] zero, fn _ => leaf 0 (q_zero, zero)), (0, fn _ => M.tree [] (one zero), fn _ => leaf 1 (q_one, one zero)),
            (2, fn hs => M.tree hs (pair (A.element (hd hs)) (A.element (List.last hs))), pair_case)] end
    (* "the tree with the name q is no proof of falsity" *)
    val x_name = name_of x
    fun no_proof_at q = case code_of no_proof of
        Node (s, _, [Node (f, _, [_, falsity, theory_]), bot_]) => Node (s, [], [Node (f, [], [q, falsity, theory_]), bot_]) | _ => raise MKTDS "no_proof_at"
    val () = define_term ("own_consistency_instances", [], class z (ex u (ex q (conjs [mem vu M.trees, set vq, is_name vq vu, eq (Var z) (no_proof_at vq)]))))
    val open_consistency = no_proof_at (A.variable x_name)          (* the one formula with the variable x *)
    (* its instance for a tree is the member of the scheme *)
    val language_ = "code_imp" :: "code_bot" :: "implication_sign" :: List.mapPartial (fn {name, ...} : definition => if String.isPrefix "quoted_" name then SOME name else NONE) (definitions ())
    val instances_are_substitutions =
      let val sq = assume (set vq)
          fun raw p = let val (r, _, _) = opened language_ p in r end
          val c = case raw (eq open_consistency open_consistency) of Node (_, _, [c, _]) => c | _ => raise MKTDS "raw"
          val th = S.substitution_theorem_with ([], []) [sq] x_name vq c
      in allSetI q (up_to language_ (sy "isSubstitution" [no_proof_at vq, open_consistency, x_name, vq]) th) end

    (* ---- the instances follow from the one formula ---- *)
    val g' = sy "extended_signature" []
    fun in_signature (sign_, k) =
      let val m = pair k sign_
      in A.into_class (m, g') (is_set [] m) (fn goal => case goal of
           Node (_, _, qs) => let fun at i (r :: rs) = if r = eq m m then i else at (i + 1) rs | at _ [] = raise MKTDS "in_signature" in into (at 1 qs) qs (refl m) end
         | _ => raise MKTDS "in_signature") end
    fun x_in_names (Node ("empty_class", _, _)) = A.empty_name
      | x_in_names (Node ("bit0", _, [n])) = A.name_bit0 (x_in_names n) | x_in_names (Node ("bit1", _, [n])) = A.name_bit1 (x_in_names n)
      | x_in_names _ = raise MKTDS "x_in_names"
    val expressions_ = sy "expressions" [g']
    fun enter (k, c) sets prove = A.in_least (pair k c, expressions_) (is_set sets (pair k c)) prove
    fun set_part h = case concl h of Node (_, _, [Node (_, _, [k, c]), _]) => (k, c) | _ => raise MKTDS "set_part"
    (* |- (kind, c) in expressions, for a code c without binders; hs: such facts for variables. The sets: that the variables are sets. *)
    fun typed sets hs c =
      case List.find (fn h => #2 (set_part h) = c) hs of
        SOME h => h
      | NONE => (case c of
          Node ("code_var", _, [n]) => enter (a_term, c) sets (fn (cs, _) => allInE (List.nth (cs, 2)) (x_in_names n))
        | Node ("code_bot", _, _) => enter (a_formula, c) sets (fn (cs, _) => List.nth (cs, 4))
        | Node ("code_imp", _, [a, b]) =>
            let val (ha, hb) = (typed sets hs a, typed sets hs b)
            in enter (a_formula, c) sets (fn (cs, lift) => impEs (at_with (List.map (is_set sets) [a, b]) [a, b] (List.nth (cs, 5))) [lift ha, lift hb]) end
        | Node (name, _, es) =>
            let
              val s = String.extract (name, String.size "quoted_", NONE)
              val n = length es
              val result = case List.find (fn d : definition => #name d = s) (definitions ()) of SOME d => #result d | NONE => raise MKTDS "typed"
              val sign_ = Q.sign_of s
              val head = enter (kind_of (result, n), sign_) sets (fn (cs, _) => allInE (open_def (hd cs)) (in_signature (sign_, kind_of (result, n))))
              fun apply (e, h) =
                let val (k, f) = set_part h
                    val k = case k of Node (_, _, [_, k]) => k | _ => raise MKTDS "typed"
                    val he = typed sets hs e
                in enter (k, code_app f e) sets (fn (cs, lift) => impEs (at_with (List.map (is_set sets) [k, f, e]) [k, f, e] (List.nth (cs, 1))) [lift h, lift he]) end
              val th = List.foldl apply head es
            in move (fn w => mem (pair (#1 (set_part th)) w) expressions_) (sym (unfold (body_variables c) c)) th end)
    val tree_names_are_terms =       (* the name of a tree is a term of extended_mktds *)
      let
        val h = assume (is_name vq vu)
        fun p (q, _) = is_term g' q
        val pair_case = fn ([p1, a, p2, b], _, [(_, SOME i1), (_, SOME i2)]) =>
               typed (List.map (assume o set) [p1, a, p2, b]) [i1, i2] (q_pair p1 p2)
             | _ => raise MKTDS "tree_names_are_terms"
        val th = Q.pair_induction ("isTreeNameClosed", tree_names) (q, u, p (vq, vu)) [fn _ => typed [] [] q_zero, fn _ => typed [] [] q_one, pair_case] h
      in allSetIs [q, u] (impI (concl h) th) end
    val strong_consistency_gives_instances =     (* if extended_mktds proves the one formula, it proves each member of the scheme *)
      let
        val h = assume (proves extended open_consistency)
        val parts_ = [sy "extended_signature" [], sy "extended_definitions" []]
        val whole = coded_theory (hd parts_) (List.last parts_)
        val def = unfold [] extended
        val h' = move (fn t => proves t open_consistency) def h
        val x_known = x_in_names x_name
        val every = impEs (at_with [] (parts_ @ [open_consistency, x_name]) (MKTDSArithmeticLaws.renamed coded_generalisation)) [h', x_known]
        val hz = assume (mem (Var z) (sy "own_consistency_instances" []))
        val th = obtain (A.out_of hz) (fn (u, th) => obtain th (fn (q, th) =>
          let
            val [hu, sq, hn, e] = parts 4 th
            val (q, u) = (Var q, Var u)
            val su = A.member_set hu
            val instance = no_proof_at q
            val body = oimp (A.forall x_name open_consistency) instance
            val term_ = impE (at_with [sq, su] [q, u] tree_names_are_terms) hn
            val formula_ = typed [] [] open_consistency
            val sub_ = allSetE instances_are_substitutions sq
            val m = A.into_class (body, sy "coded_instantiation_axioms" [g']) (is_set [sq] body) (fn goal =>
                  let fun some p [] = by [x_known, term_, formula_, sub_, refl body] p
                        | some (Node ("Ex", [y], [r])) (w :: ws) = exI y r w (some (put [] w y r) ws)
                        | some _ _ = raise MKTDS "instantiation"
                  in some goal [x_name, q, open_consistency, instance] end)
            val belongs = at_with [] parts_ (#2 (valOf (List.find (fn (s, _) => s = "coded_instantiation_axioms") coded_axioms_belong)))
            val m = allInE (open_def belongs) m
            val ax = impE (at_with [is_set [sq] body] [whole, body] (MKTDSArithmeticLaws.renamed proves_axiom)) m
            val proved_ = impE (impI (theory whole) (derive [sq] whole instance (App (Known ax, Known every)))) (at_with [] parts_ coded_theory_is_theory)
          in move (fn w => proves extended w) (sym e) (move (fn t => proves t instance) (sym def) proved_) end))
      in impI (concl h) (allInI z (sy "own_consistency_instances" []) th) end

    (* ---- the theorems of the paper for this scheme ----
       b stands for "is provable in extended_mktds". That a formula of MKTDS is such an operator, and that extended_mktds recognises proofs in coded_mktds, are hypotheses:
       for PA they are theorems. *)
    val b = V "b" val vb = Var b
    val operator_ = sy "isProvabilityOperator" [vb, extended]
    val recognised = sy "isProofFormula" [proof_code, code_bot, vb, extended]
    val fixed_ = sy "hasFixedPoints" [vb, extended]
    val own_scheme_provable =          (* extended_mktds proves: for each x, "x is no proof of falsity in coded_mktds" is provable *)
      allI b (impIs [operator_, recognised] (impEs (at_with [] [proof_code, vb, extended] (MKTDSArithmeticLaws.renamed S.consistency_scheme_provable))
        [extended_mktds_is_theory, assume operator_, assume recognised]))
    val own_scheme_not_strongly_provable =       (* but not the one formula, if it is consistent *)
      allI b (impIs [operator_, fixed_, recognised, consistent extended] (impEs (at_with [] [proof_code, vb, extended] (MKTDSArithmeticLaws.renamed S.consistency_scheme_not_strongly_provable))
        [extended_mktds_is_theory, assume operator_, assume fixed_, assume recognised, assume (consistent extended)]))
  end
end;
