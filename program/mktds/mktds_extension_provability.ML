(* program/mktds/mktds_extension_provability.ML: what the formula "the formula with the number t is provable in PA" says in a complete extension.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_trees.ML";
structure MKTDSExtensionProvability =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure C = MKTDSCertificates
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure Q = MKTDSExtensionCertificates
    structure R = MKTDSExtensionTruth
    structure TP = MKTDSTreeProofs
    structure W = MKTDSExtensionValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    (* [WHY] cut: MKTDSExtensionOrder.most_by takes for each variable the hypothesis that it is a point *)
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    val [f, g, t, u] = List.map V ["f", "g", "t", "u"]
    val [vf, vg, vt, vu] = List.map Var [f, g, t, u]
    val [hf, hg, ha, ht] = List.map point_of [vf, vg, va, vt]
    (* th: "for some x up to .., some y up to .., p": use gets |- x in points, ... and p *)
    fun opened_bounded th use =
      let fun go hs th = case concl th of
              Node ("ExIn", _, _) => members (th, fn (hx, th) => go (hx :: hs) (andE2 th))
            | _ => use (List.rev hs) th
      in go [] th end
    (* the second part of a certificate, at the points for its variables *)
    fun named_part q us = case (q, us) of
        (Node (_, [x], [_, Node (_, _, [_, rest])]), u :: us) => named_part (put [] u x rest) us
      | (Node (_, _, [_, Node (_, _, [named, _])]), []) => named | _ => raise MKTDS "named_part"
    (* the same statement, from the points for x, y, ... and |- p *)
    fun closed_bounded q hs prove = case (q, hs) of
        (Node (_, [x], [_, p]), h :: hs) => (case put [] (element h) x p of
            Node (_, _, [Node (_, _, [_, s, t]), rest]) => exInI x p h (andI2 (O.most_by [] (s, t)) (closed_bounded rest hs prove)) | _ => raise MKTDS "closed_bounded")
      | _ => prove q
  in
    fun proves_point (f, a) = judgement ("says_proof", [f, a])
    (* ---- the least certificate ----
       isProofNumberIn(h, n): what code_proof_predicate says about n *)
    val short_env = R.environment_of [(F.x_, ha)]
    val predicate = MKTDSProofFormula.predicate
    val predicate_reading = R.reading short_env predicate
    val () = define_form ("isProofNumberIn", ["h", "a"], #2 (F.sides predicate_reading))
    fun proof_number n = sy "isProofNumberIn" [vh_, n]
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    (* a reading with a symbol u for what it says *)
    fun with_symbol u q = let val ys = body_variables u in F.iff_trans (other_names q (right_side (unfold ys u))) (iffI (fold ys u) (unfold ys u)) end
    (* the reading of the formula c, which is written with the one symbol f and has the only free variable x, as holds_ n, where n is the value of x.
       [WHY] It is an instance of one theorem in any environment; named_atom would go through the formula each time. *)
    fun one_variable_atom (f, x, c) holds_ =
      let
        val (s, n) = (V "s", V "n")
        val (hs, hn) = (assume (R.assignment (Var s)), point_of (Var n))
        val e = assume (eq (MKTDSArithmeticModel.row (Var s) x) (element hn))
        val th = R.reading {hs = hs, values = [(x, (e, hn))], depth = 0} c
        val general = all_points [n] (allI s (impIs [concl hs, concl e] (F.iff_trans th (with_symbol (holds_ (element hn)) (#2 (F.sides th))))))
      in R.atoms := (f, fn env : R.environment => fn _ =>
           let val (e, h) = R.value_in env x
           in impEs (allE (R.assignment_name (#hs env)) (at_points general [h])) [#hs env, e] end) :: !R.atoms end
    val () = one_variable_atom ("code_proof_predicate", F.x_, predicate) proof_number
    (* for points f and g: the pair (f, g) is such a number <-> the judgement "f is a proof of g" is true *)
    val proof_number_meaning =
      let
        val n = R.point_pair vf vg
        val hn = point [hf, hg] n
        val j = number_says ("says_proof", [vf, vg])
        val goal = is_true j
        val pn = proof_number n
        val ys = body_variables pn
        val def = unfold ys pn
        val body = right_side def                       (* (all y. certificate y --> least y --> not answer y) --> False *)
        val all_ = (case body of Node (_, _, [p, _]) => p | _ => raise MKTDS "proof_number_meaning")
        val (y, (cert, least, answer)) = (case all_ of
            Node (_, [y], [_, Node (_, _, [cert, Node (_, _, [least, Node (_, _, [answer, _])])])]) => (y, (cert, least, answer)) | _ => raise MKTDS "proof_number_meaning")
        fun at m q = put [] m y q
        (* a certificate y for the pair (f, g): use gets a, b, c, |- y = (a, (b, c)), |- c = j and |- the set of a and b is correct up to c *)
        fun with_certificate h use = opened_bounded h (fn [hc, ha, hb] => (fn th =>
              let val [e, named, own] = parts 3 th
              in opened_bounded named (fn [h1, h2] => (fn th =>
                   let val both = impE (at_points pair_is_injective [hf, hg, h1, h2]) (andE1 th)
                       val e' = trans (andE2 th) (sym (trans (cong (fn w => number_says ("says_proof", [w, vg])) (andE1 both)) (cong (fn w => number_says ("says_proof", [element h1, w])) (andE2 both))))
                   in use (ha, hb, hc) (e, e', own) end) | _ => raise MKTDS "with_certificate") end) | _ => raise MKTDS "with_certificate")
        val out =
          let
            val h = assume body
            val no = assume (neg goal)
            val hy = point_of (Var y)
            val (hc, hl, ha) = (assume cert, assume least, assume answer)
            val th = with_certificate hc (fn hs => fn (e, ec, own) => opened_bounded ha (fn [hc', ha', hb'] => (fn th =>
                 let
                   val (ha, hb, hc) = hs
                   val e' = trans (sym e) (andE1 th)
                   val both = impE (at_points pair_is_injective [ha, point [hb, hc] (R.point_pair (element hb) (element hc)), ha', point [hb', hc'] (R.point_pair (element hb') (element hc'))]) e'
                   val inner = impE (at_points pair_is_injective [hb, hc, hb', hc']) (andE2 both)
                   val m = andE2 th
                   val m = move (fn w => member_of (element hc') (w, element hb')) (sym (andE1 both)) m
                   val m = move (fn w => member_of (element hc') (element ha, w)) (sym (andE1 inner)) m
                   val m = move (fn w => member_of w (element ha, element hb)) (sym (andE2 inner)) m
                   val true_ = true_intro (element hc) (ha, hb, hc) (andIs [own, at_points O.most_itself [hc], m])
                 in move is_true ec true_ end) | _ => raise MKTDS "proof_number_meaning"))
            val none = allInI y points (impIs [cert, least, answer] (notE no th))
          in impI pn (raa_not goal (impE (impE def (assume pn)) none)) end
        val back =
          let
            val h = assume goal
            val hj = point [hf, hg] j
            val every = assume all_
            val env = R.environment_of [(F.x_, hn)]
            val th = members (allInE Q.correct_sets_exist hj, fn (ha0, th) => members (th, fn (hb0, own) =>
              let
                val y0 = R.point_pair (element ha0) (R.point_pair (element hb0) j)
                val hy0 = point [ha0, hb0, hf, hg] y0
                val first = closed_bounded (at y0 cert) [hj, ha0, hb0] (fn _ => andIs [refl y0, closed_bounded (named_part (at y0 cert) [j, element ha0, element hb0]) [hf, hg]
                              (fn _ => andI2 (refl n) (refl j)), own])
                val c = MKTDSProofFormula.certificate F.y_
              in with_least env (F.y_, c) (bot ()) (hy0, renamed_to (R.says env F.y_ c hy0) first) (fn (hm, cm, minimal) =>
                   let
                     val m = element hm
                     val cm = renamed_to (at m cert) cm
                     val none_less =
                       let val [z1, z2] = [fresh (), fresh ()]
                           val (h1, h2) = (point_of (Var z1), point_of (Var z2))
                           val e = assume (eq (sum (Var z1) (next (Var z2))) m)
                           val less_ = most_intro (next (Var z1), m) h2 (trans (ring [h1, h2] (sum (next (Var z1)) (Var z2)) (sum (Var z1) (next (Var z2)))) e)
                           val no = impE (allInE minimal h1) less_
                           val said = (case concl no of Node (_, _, [p]) => assume p | _ => raise MKTDS "proof_number_meaning")
                           val th = allInI z1 points (allInI z2 points (impI (concl e) (impI (concl said) (notE no said))))
                       in renamed_to (at m least) th end
                     val answer_ = with_certificate cm (fn (ha, hb, hc) => fn (e, ec, own) =>
                       let val (a, b, c) = (element ha, element hb, element hc)
                           val inside = impE (iffE2 (impEs (at_points members_are_true [ha, hb, hc, hc]) [own, at_points O.most_itself [hc]])) (move is_true (sym ec) h)
                           val y = R.point_pair a (R.point_pair b c)
                       in move (fn w => at w answer) (sym e) (closed_bounded (at y answer) [hc, ha, hb] (fn _ => andI2 (refl y) inside)) end)
                   in impEs (allInE every hm) [cm, none_less, answer_] end) end))
          in impI goal (impE (fold ys pn) (impI all_ th)) end
      in all_points [f, g] (iffI out back) end

    (* ---- the formula code_provable ---- *)
    val () = define_form ("isProvableIn", ["h", "t"], ex_in f points (proves_point (vf, vt)))
    fun provable_point t = sy "isProvableIn" [vh_, t]
    fun with_proof h use = members (open_def_with [fresh ()] h, use)                       (* use gets |- f in points and |- f is a proof of t *)
    fun provable_by hf h = case concl h of
        Node (_, _, [_, Node (_, _, [_, _, t])]) => let val z = fresh () in close_def_with [z] (provable_point t) (exInI z (proves_point (Var z, t)) hf h) end
      | _ => raise MKTDS "provable_by"
    (* r is a closed term *)
    val r_term = R.closed_variable
    val vr_ = element r_term
    fun point_theorem h = allInE P.point_in (allInE E.closed_terms_are_terms h)        (* |- the point of the closed term is in points *)
    fun occurs_in v u = u = v orelse (case u of Node (_, _, us) => List.exists (occurs_in v) us | _ => false)
    fun right_side_of th = #2 (F.sides th)
    (* For a term with the point x: code_provable(t) holds <-> x is provable. th: the reading of code_provable(t); hx: |- x in points *)
    fun provable_says hx th =
      let
        val q = #2 (F.sides th)
        val x = element hx
        val goal = provable_point x
        val all_ = (case q of Node (_, _, [p, _]) => p | _ => raise MKTDS "provable_says")
        fun meaning hf = at_points proof_number_meaning [hf, hx]
        val out =
          let
            val h = assume q
            val no = assume (neg goal)
            val [z1, z2] = [fresh (), fresh ()]
            val (h1, h2) = (point_of (Var z1), point_of (Var z2))
            val p1 = assume (proof_number (Var z1))
            val e = assume (eq (Var z1) (R.point_pair (Var z2) x))
            val th = notE no (provable_by h2 (impE (iffE1 (meaning h2)) (move proof_number e p1)))
            val none = allInI z1 points (impI (concl p1) (allInI z2 points (impI (concl e) th)))
          in impI q (raa_not goal (impE h (renamed_to all_ none))) end
        val back =
          let val h = assume goal val every = assume all_
              val th = with_proof h (fn (hf, hp) =>
                let val n = R.point_pair (element hf) x
                in impE (allInE (impE (allInE every (point [hf, hx] n)) (impE (iffE2 (meaning hf)) hp)) hf) (refl n) end)
          in impI goal (impI all_ th) end
      in F.iff_trans th (iffI out back) end
    val () = R.atoms := ("code_provable", fn env : R.environment => fn us =>
      let val [t] = us
          val c = Pr.provable t
          val e = R.definition c
          val th = move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (right_side_of (R.reading env (definiens e)))) (sym e) (R.reading env (definiens e))
          val sets = List.mapPartial (fn h => if occurs_in (element h) t then SOME (A.member_set h) else NONE) R.closed_variables
      in E.given sets (provable_says (point (List.map point_theorem R.closed_variables) (R.value_name (R.value env t))) th) end) :: !R.atoms
    val provable_reading =         (* for a closed term r: code_provable(r) holds <-> r is provable *)
      R.reading (R.environment_of []) (Pr.provable vr_)
    (* for a tree t: "t is provable", with the quotation of t, is in h <-> the point of t is provable *)
    val provable_meaning =
      let
        val ht = assume (mem vt M.trees)
        val hq = closed_number (quotation_number ht)
        val hc = R.plain_is_code (R.over [] (Pr.provable vr_))
        val i = F.iff_trans (let val i = R.holds_is_member hc in iffI (iffE2 i) (iffE1 i) end) provable_reading
        val i = E.given [A.member_set r_term] i
        val i = allInE (allInI (V "r") E.closed_terms i) hq
        val q = mem (Pr.provable (Pr.quotation vt)) vh_
      in allInI t M.trees (move (fn w => iff q (provable_point w)) (sym (is_tree_point vt)) i) end

    (* ---- the second condition ---- *)
    val proof_is_tree =             (* if "f is a proof of g" is true, f is a tree, and g too *)
      let val h = assume (proves_point (vf, vg))
          fun goal f = conj (tree f) (tree vg)
          val th = by_rules [hf, hg] (goal vf) h (fn {points = ps, premises, equations, ...} =>
                let val e = equation_of equations vf val hs = hf :: hg :: ps val ths = List.map #2 premises
                in move goal (sym e) (andI2 (true_tree hs ths (right_side e)) (true_tree hs ths vg)) end)
      in all_points [f, g] (impI (concl h) th) end
    fun trees_of_proof hf hg h = let val th = impE (at_points proof_is_tree [hf, hg]) h in (andE1 th, andE2 th) end
    (* the parts of a tree are trees: from |- the pair (a, b) is a tree, hs: |- u in points for its variables *)
    fun pair_trees hs h = case concl h of
        Node (_, _, [_, Node (_, _, [_, u])]) =>
          let val e = O.view u in case right_side e of
              Node (_, _, [_, a, b]) =>
                let val goal = conj (tree a) (tree b)
                    val th = by_rules hs goal (move tree e h) (fn {premises = ps, ...} => andIs (List.map #2 ps))
                in (andE1 th, andE2 th) end
            | _ => raise MKTDS "pair_trees" end
      | _ => raise MKTDS "pair_trees"
    val implication_trees =          (* if (a --> c) is a tree, a and c are *)
      let val hs = [ha, point_of vc] val h = assume (tree (symbol "code_imp" [va, vc]))
          val (h1, h2) = pair_trees hs (#2 (pair_trees hs h))
          val (_, h3) = pair_trees hs (#2 (pair_trees hs h1))
      in all_points [a, c] (impI (concl h) (andI2 h3 h2)) end
    val point_detachment =          (* for points a and c: if (a --> c) and a are provable, c is *)
      let
        val hc = point_of vc
        val i = symbol "code_imp" [va, vc]
        val (h1, h2) = (assume (provable_point i), assume (provable_point va))
        val th = with_proof h1 (fn (hf, p1) => with_proof h2 (fn (hg, p2) =>
          let val hs = [hf, hg, ha, hc]
              val (t1, ti) = trees_of_proof hf (point hs i) p1
              val (t2, ta) = trees_of_proof hg ha p2
              val tc = andE2 (impE (at_points implication_trees [ha, hc]) ti)
              val u = symbol "by_mp" [element hf, element hg]
          in provable_by (point hs u) (by_theorem detachment [(3, va)] hs [p1, p2, t1, t2, ta, tc] (proves_point (u, vc))) end))
      in all_points [a, c] (impIs [concl h1, concl h2] th) end
    val part = TP.part
    fun part_of_implication sets (a, c) =         (* |- tree_part(a --> c) = (tree_part(a) --> tree_part(c)) *)
      let
        val raw = (case concl (unfold [] (oimp va vc)) of Node (_, _, [_, r]) => r | _ => raise MKTDS "part_of_implication")
        val k = (case raw of Node (_, _, [Node (_, _, [k, _]), _]) => k | _ => raise MKTDS "part_of_implication")
        val ek = TP.is_part (M.tree [] k)
        val e1 = trans (TP.part_app sets (k, a)) (cong (fn w => code_app w (part a)) ek)
        val e2 = trans (TP.part_app sets (code_app k a, c)) (cong (fn w => code_app w (part c)) e1)
      in up_to ["code_imp"] (eq (part (oimp a c)) (oimp (part a) (part c))) e2 end
    val shown = MKTDSFreshNames.given_consistency
    (* PA proves a, if a is in each complete extension h *)
    fun by_completeness hc th = impE (allInE MKTDSCompleteExtensions.in_complete_extensions_is_provable hc) (allI (V "h") (impI (MKTDSCompleteExtensions.complete vh_) th))
    val box = Pr.box
    val no_values = R.none_for_all
    fun holds c = R.holds c zero
    fun symmetric i = iffI (iffE2 i) (iffE1 i)
    (* for a set a: |- box(a) is a code without parameters, and |- box(a) holds in h <-> the tree part of a is provable *)
    val quotation_formula_is_plain =
      let val hc = R.over [] (Pr.provable vr_) in allInI (V "r") E.closed_terms (E.given [A.member_set r_term] hc) end
    fun box_def a = unfold (body_variables (box a)) (box a)
    fun box_is_plain sa = let val a = set_name sa val ht = TP.part_tree sa
      in move (fn w => mem w R.plain_codes) (sym (box_def a)) (allInE quotation_formula_is_plain (closed_number (quotation_number ht))) end
    and set_name sa = case concl sa of Node (_, _, [a]) => a | _ => raise MKTDS "set_name"
    fun box_meaning sa =
      let val a = set_name sa val i = allInE provable_meaning (TP.part_tree sa)
          val i = move (fn w => iff (mem w vh_) (provable_point (tree_point (part a)))) (sym (box_def a)) i
      in F.iff_trans (R.holds_is_member (R.plain_is_code (box_is_plain sa))) i end
    (* (a --> b) holds <-> if a holds, b holds; for plain codes a and b *)
    fun implication_holds (ha, hb) = impE (allE zero (allInE (allInE R.holds_implication (R.plain_is_code ha)) (R.plain_is_code hb))) no_values
    fun holds_by_implication (ha, hb) f =       (* f proves |- b holds, from |- a holds *)
      let val h = assume (holds (element ha)) in impE (iffE2 (implication_holds (ha, hb))) (impI (concl h) (f h)) end
    fun plain_implication (ha, hb) = R.over [ha, hb] (oimp (element ha) (element hb))
    (* |- PA proves c, from |- c in plain_codes and |- c holds in h *)
    fun proved_by_completeness hc th = let val hk = R.plain_is_code hc in by_completeness hk (impE (iffE1 (R.holds_is_member hk)) th) end
    val second_derivability_condition =          (* all sets a c. PA proves box(a --> c) --> box(a) --> box(c) *)
      let
        val [sa, sc] = List.map (assume o set) [va, vc]
        val i = oimp va vc
        val si = is_set [sa, sc] i
        val (pi, pa_, pc) = (box_is_plain si, box_is_plain sa, box_is_plain sc)
        val rest = plain_implication (pa_, pc)
        val (tta, ttc) = (TP.part_tree sa, TP.part_tree sc)
        val same = trans (cong tree_point (part_of_implication [sa, sc] (va, vc))) (point_of_tree_term [tta, ttc] (oimp (part va) (part vc)))
        val th = holds_by_implication (pi, rest) (fn h1 => holds_by_implication (pa_, pc) (fn h2 =>
          let val p1 = move provable_point same (impE (iffE1 (box_meaning si)) h1)
              val p2 = impE (iffE1 (box_meaning sa)) h2
          in impE (iffE2 (box_meaning sc)) (impEs (at_points point_detachment (List.map tree_point_in [tta, ttc])) [p1, p2]) end))
      in allSetIs [a, c] (shown (proved_by_completeness (plain_implication (pi, rest)) th)) end
  end
end;
