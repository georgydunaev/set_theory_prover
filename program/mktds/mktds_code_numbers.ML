(* program/mktds/mktds_code_numbers.ML: "p is the number of a code", as a formula of PA, and in a complete extension: for each such p there is a name y that is
   not free in p, and the result of putting y for x in p. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_complete_induction.ML.dev.md.

   p is the number of a code if each finite set that contains, up to p, what the rules for codes build, contains p. The rules: variables, constants,
   applications and quantifiers. *)
use "mktds/mktds_inner_induction.ML";
use "mktds/mktds_extension_assignments.ML";
structure MKTDSCodeNumbers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionNumerals
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSInnerProofs MKTDSInnerInduction
    val v = A.variable
    val [xn, xy, xx, xq, xu] = List.map v [F.n_, F.y_, F.x_, F.q_, F.u_]
    val (x0, d0) = (point_term F.x_, point_term F.d_)
    val both = fn (p, q) => sy "code_and" [p, q]
    fun says f us = code_truth (number f us)
    fun wrong s = raise MKTDS ("code numbers: " ^ s)
    fun sides_of p = case p of Node (_, _, [p, q]) => (p, q) | _ => wrong "sides_of"
    fun andIs3 (a, b, c) = andI2 a (andI2 b c)
    fun known_ ths p = valOf (known ths p) handle Option => wrong "known_"
  in
    (* ---- the formula ---- *)
    val () = define_said ("code_contains_codes", "containsCodesIn", ["a", "b", "c"],
      let fun is_in t = code_entry t (va, vb, vc)
          fun rule_ (ps, t) = List.foldr (fn (p, q) => oimp p q) (is_in t) (ps @ [code_most t vc])
          val name_ = says "says_name" [xq]
          fun part f us = number f us
      in both (A.forall F.q_ (rule_ ([name_], part "code_var" [xq])),
           both (A.forall F.q_ (rule_ ([name_], part "code_const" [xq])),
             both (A.forall F.q_ (A.forall F.u_ (rule_ ([is_in xq, is_in xu], part "code_app" [xq, xu]))),
                   A.forall F.q_ (A.forall F.u_ (rule_ ([name_, is_in xu], part "code_bind" [xq, xu])))))) end)
    val () = define_said ("code_is_code_number", "isCodeNumberIn", ["n'"],
          let val (a, b, n) = (v F.a_, v F.b_, Var (V "n'"))
          in A.forall F.a_ (A.forall F.b_ (oimp (sy "code_contains_codes" [a, b, n]) (code_entry n (a, b, n)))) end)
    fun contains_codes (a, b, n) = sy "containsCodesIn" [vh_, a, b, n]
    fun code_number n = sy "isCodeNumberIn" [vh_, n]

    (* ---- names ---- *)
    (* two trees are equal, or "n is not k" and "k is not n" are true *)
    fun equal_or_different n k = disj (eq n k) (conj (different (n, k)) (different (k, n)))
    val trees_are_compared =
      let
        val vn = v (hd F.places)
        fun wide n = all_in (V "k") points (imp (tree (Var (V "k"))) (equal_or_different n (Var (V "k"))))
      in rule_induction ("says_tree", [hd F.places], A.forall F.y_ (oimp (says "says_tree" [xy])
              (sy "code_or" [A.equal vn xy, both (says "says_different" [vn, xy], says "says_different" [xy, vn])]))) (fn ([hn], h, ih) =>
           let
             val n = element hn
             val hk = new_point ()
             val k = element hk
             val tk = assume (tree k)
             val th = by_rules [hn, hk] (equal_or_different n k) h (fn {rule = r1, points = ps1, premises = pr1, equations = es1} =>
               by_rules [hn, hk] (equal_or_different n k) tk (fn {rule = r2, points = ps2, premises = pr2, equations = es2} =>
                 let
                   val (e1, e2) = (equation_of es1 n, equation_of es2 k)
                   val (n', k') = (definiens e1, definiens e2)
                   val hs = [hn, hk] @ ps1 @ ps2
                   val ths = List.map #2 (pr1 @ pr2)
                   fun same e = orI1 (conj (different (n', k')) (different (k', n'))) e
                   fun apart_ more (f, g) = orI2 (eq n' k')
                         (andI2 (use_rule f hs (more @ ths) (different (n', k'))) (use_rule g hs (more @ ths) (different (k', n'))))
                   val th = case (r1, r2) of
                       ("tree_pair", "tree_pair") =>
                         let
                           val ((n1, n2), (k1, k2)) = (case (n', k') of
                               (Node (_, _, [_, a, b]), Node (_, _, [_, c, d])) => ((a, b), (c, d)) | _ => wrong "pairs")
                           val smaller = by_smaller "says_tree" hs ih pr1
                           fun compared i (n, k) = impE (allInE (List.nth (smaller, i)) (point hs k)) (true_tree hs ths k)
                           val (c1, c2) = (compared 0 (n1, k1), compared 1 (n2, k2))
                           fun cases_ c = let val (p, q) = sides_of (concl c) in (assume p, assume q) end
                           val ((s1, d1), (s2, d2)) = (cases_ c1, cases_ c2)
                           val equal_ = trans (cong (fn w => symbol "pair" [w, n2]) s1) (cong (fn w => symbol "pair" [k1, w]) s2)
                         in orE2 c1 (orE2 c2 (same equal_) (apart_ [andE1 d2, andE2 d2] ("different_second", "different_second")))
                              (apart_ [andE1 d1, andE2 d1] ("different_first", "different_first")) end
                     | (f, g) => if f = g then same (refl n') else
                         let fun kind r = String.extract (r, 5, NONE)
                         in apart_ [] ("different_" ^ kind f ^ "_" ^ kind g, "different_" ^ kind g ^ "_" ^ kind f) end
                 in move (fn w => equal_or_different w k) (sym e1) (move (equal_or_different n') (sym e2) th) end))
           in renamed_to (wide n) (allInI (name_of hk) points (impI (concl tk) th)) end
         | _ => wrong "trees_are_compared") end
    (* above each point there is a name: bit1(y) is a name if y is one, and greater than y *)
    val names_have_no_bound =
      let
        fun above w = ex_in (V "y'") points (conj (is_name (Var (V "y'"))) (less w (Var (V "y'"))))
        val c = R.exists F.y_ (both (says "says_name" [xy], code_less xn xy))
        fun bit1_ y = symbol "bit1" [y]
        fun give w hs y ths = some_member (above w) (point hs (bit1_ y))
              (andI2 (use_rule "name_bit1" hs ths (is_name (bit1_ y))) (O.less_by (List.drop (ths, 2)) (w, bit1_ y)))
        val env = R.environment_of []
        fun at hn th = renamed_to (R.says env F.n_ c hn) th
        val empty_ = rule "name_empty"
        val name_ = hd (arguments_of empty_)
        val th = R.induction env (F.n_, c) (at zero_point (give zero_ [] name_ [empty_, impE (at_points names_are_trees [point [] name_]) empty_]))
              (fn (hm, ih) =>
              cut_members (ih, fn (hy, th) => at (point [hm] (next (element hm))) (give (next (element hm)) [hm, hy] (element hy)
                [andE1 th, impE (at_points names_are_trees [hy]) (andE1 th), andE2 th])))
        val hw = new_point ()
      in allInI (name_of hw) points (renamed_to (above (element hw)) (allInE th hw)) end

    (* ---- a name that fits ----
       y is a name greater than p, x and d_. The set of the n up to p that are trees without y and have a result of putting y for x contains what the rules for
       codes build, so p is in it. *)
    local
      val [y', p'] = [V "y'", V "n'"]              (* [WHY] y and p are bound in the theorems of MKTDSExtensionTruth *)
      val [vy, vp] = List.map Var [y', p']
      val [hy, hp] = List.map point_of [vy, vp]
      val at_y = var_point vy
      val bound_ = sum vp (sum x0 d0)
      fun some_result n = ex_in (V "e'") points (puts (Var (V "e'"), n, x0, at_y))
      fun fits n = conj (tree n) (conj (absent vy n) (some_result n))
    in
      val greater_name_fits =
        let
          val (is_y, above) = (assume (is_name vy), assume (less bound_ vy))
          val given_ = [is_y, above]
          val hs = [hy, hp]
          val code_ = assume (code_number vp)
          val ty = impE (at_points names_are_trees [hy]) is_y
          val tx = truth [] ("says_tree", [F.x_]) []
          fun below part rest =                                                                            (* part < y *)
            most_chain hs (most_intro (next part, next bound_) (point [] rest) (ring [] (sum (next part) rest) (next bound_)), above)
          fun not_y q hq small = notI (eq vy q) (notE (at_points not_less_itself [hq]) (move (fn w => less q w) (assume (eq vy q)) small))
          val p_below = below vp (sum x0 d0)
          fun apart_from z tz small hz = (* z < y: |- "y is not z", "z is not y" *)
            let val th = impE (allInE (impE (at_points trees_are_compared [hy]) ty) hz) tz
                val (e, d) = sides_of (concl th)
                val d = orE2 th (raa d (notE (not_y z hz small) (assume e))) (assume d)
            in [andE1 d, andE2 d] end
          val y_facts = ty :: tx :: apart_from x0 tx (below x0 (sum vp d0)) (point [] x0)
          val c = both (says "says_tree" [xn], both (says "says_absent" [xy, xn],
                R.exists F.u_ (says "says_substitution" [xu, xn, code_term F.x_, number "code_var" [xy]])))
          val env = in_env [(F.y_, hy)]
          val set_ = allInE (sets_by env (F.n_, c)) hp
          val goal = conj (absent vy vp) (some_result vp)
          val th = cut_members (set_, fn (ha, th) => cut_members (th, fn (hb, all_) =>
            let
              val set3 = (element ha, element hb, vp)
              fun inside hn small = impE (allInE all_ hn) small                      (* |- n is in the set <-> n fits *)
              fun entry_of hn (small, th) =
                folded_ (entry (element hn) set3) (andI2 small (impE (iffE2 (inside hn small)) (renamed_to (#2 (F.sides (inside hn small))) th)))
              fun fits_ hn h =
                let val th = open_def_with [] h in renamed_to (fits (element hn)) (impE (iffE1 (inside hn (andE1 th))) (andE2 th)) end
              fun result hs n (e, ths, absent_, put_) =
                andIs3 (true_tree hs ths n, absent_, some_member (some_result n) (point hs e) put_)
              (* the result for n where nothing is replaced *)
              fun unchanged hs ths n rule_ = result hs n (n, ths, #1 rule_, use_rule "put_absent" hs (#2 rule_ :: ths) (puts (n, n, x0, at_y)))
              fun small_part q hq n hn small =                                              (* q < y, for a part q of n *)
                let val hs = [hq, hn, hy, hp] in most_chain hs (O.less_by [] (q, n), most_chain hs (small,
                     impE (at_points O.less_is_most [hp, hy]) p_below)) end
              fun quantified n prove q = case q of
                  Node ("AllIn", [z], [_, q]) => let val h = new_point () in allInI (name_of h) points (quantified (n @ [h]) prove (put [] (element h) z q)) end
                | _ => imps_of n [] prove q
              and imps_of n ths prove (Node ("Imp", _, [p, q])) = impI p (imps_of n (ths @ [assume p]) prove q)
                | imps_of n ths prove q = renamed_to q (prove n ths)
              fun name_ [hq] [is_q, small] symbol_ =
                    let val q = element hq val n = symbol symbol_ [q] val hs = [hq, hy, hp]
                        val ths = impE (at_points names_are_trees [hq]) is_q :: is_q :: y_facts
                        val hn = point hs n
                    in (q, n, hs, ths, hn, small) end
                | name_ _ _ _ = wrong "name_"
              fun variable_ us hs_ =
                let val (q, n, hs, ths, hn, small) = name_ us hs_ "code_var"
                    val ths = apart_from q (hd ths) (small_part q (hd us) n hn small) (hd us) @ ths
                    val absent_ = use_rule "absent_variable" hs ths (absent vy n)
                    val th = orE2 (impE (at_points (same_or_different x0) [hd us]) (known_ ths (tree q)))
                      (let val e = assume (eq q x0)
                       in result hs n (at_y, ths, absent_,
                            move (fn w => puts (at_y, var_point w, x0, at_y)) (sym e)
                              (use_rule "put_variable" hs ths (puts (at_y, var_point x0, x0, at_y)))) end)
                      (let val d = assume (conj (different (q, x0)) (different (x0, q)))
                       in unchanged hs ths n (absent_, use_rule "absent_variable" hs (andE2 d :: ths) (absent x0 n)) end)
                in entry_of hn (small, th) end
              fun constant_ us hs_ =
                let val (q, n, hs, ths, hn, small) = name_ us hs_ "code_const"
                    fun none z = use_rule "absent_constant" hs ths (absent z n)
                in entry_of hn (small, unchanged hs ths n (none vy, none x0)) end
              fun application_ [h1, h2] [i1, i2, small] =
                    let val (a, b) = (element h1, element h2)
                        val (f1, f2) = (fits_ h1 i1, fits_ h2 i2)
                        val n = symbol "code_app" [a, b]
                        val hs = [h1, h2, hy, hp]
                        val ths = [andE1 f1, andE1 f2, andE1 (andE2 f1), andE1 (andE2 f2)] @ y_facts
                        val hn = point hs n
                        val th = cut_members (andE2 (andE2 f1), fn (he, p1) => cut_members (andE2 (andE2 f2), fn (he', p2) =>
                              let val hs = [he, he'] @ hs val e = symbol "code_app" [element he, element he']
                                  val ths = [p1, p2, hd (trees_of_put hs p1), hd (trees_of_put hs p2)] @ ths
                              in result hs n (e, ths, use_rule "absent_application" hs ths (absent vy n),
                                   use_rule "put_application" hs ths (puts (e, n, x0, at_y))) end))
                    in entry_of hn (small, th) end
                | application_ _ _ = wrong "application_"
              fun binder_ [hq, ha] [is_q, i, small] =
                    let val (q, a) = (element hq, element ha)
                        val f = fits_ ha i
                        val n = symbol "code_bind" [q, a]
                        val hs = [hq, ha, hy, hp]
                        val hn = point hs n
                        val tq = impE (at_points names_are_trees [hq]) is_q
                        val ths = apart_from q tq (small_part q hq n hn small) hq @ [tq, is_q, andE1 f, andE1 (andE2 f)] @ y_facts
                        val absent_ = use_rule "absent_binder" hs ths (absent vy n)
                        val th = orE2 (impE (at_points (same_or_different x0) [hq]) tq)
                          (let val e = assume (eq q x0)
                           in unchanged hs ths n (absent_, move (fn w => absent x0 (symbol "code_bind" [w, a])) (sym e)
                                (use_rule "absent_bound" hs ths (absent x0 (symbol "code_bind" [x0, a])))) end)
                          (let val d = assume (conj (different (q, x0)) (different (x0, q)))
                           in cut_members (andE2 (andE2 f), fn (he, p1) =>
                                let val hs = he :: hs val e = symbol "code_bind" [q, element he]
                                    val ths = [andE1 d, p1, hd (trees_of_put hs p1)] @ ths
                                    val ths = use_rule "absent_variable" hs ths (absent q at_y) :: ths
                                in result hs n (e, ths, absent_, use_rule "put_binder" hs ths (puts (e, n, x0, at_y))) end) end)
                    in entry_of hn (small, th) end
                | binder_ _ _ = wrong "binder_"
              val closed_ =
                let val whole = contains_codes set3
                    val q = definiens (unfold (body_variables whole) whole)
                    val (q1, q) = sides_of q val (q2, q) = sides_of q val (q3, q4) = sides_of q
                in folded_ whole (andI2 (quantified [] variable_ q1) (andI2 (quantified [] constant_ q2)
                     (andI2 (quantified [] application_ q3) (quantified [] binder_ q4)))) end
            in andE2 (fits_ hp (impE (allInE (allInE (opened_fresh code_) ha) hb) closed_)) end))
        in all_points [y', p'] (impIs (List.map concl (given_ @ [code_])) (renamed_to goal th)) end
    end
  end
end;
