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
    val () = R.atoms := named_atom "code_proof_predicate" (fn env => with_symbol (proof_number (element (#2 (R.value_in env F.x_))))) :: !R.atoms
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
    val point_r = allInE P.point_in (allInE E.closed_terms_are_terms r_term)
    val provable_meaning =
      let
        val c = Pr.provable vr_
        val th = R.reading (R.environment_of []) c
        val q = #2 (F.sides th)
        val goal = provable_point (P.point vr_)
      in (th, q, goal) end
  end
end;
