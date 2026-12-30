(* program/mktds/mktds_extension_truth_clauses.ML: what the formula truth_from(t) says in a complete extension: Tarski's conditions for truth, where the
   formula t is asked about the parts. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   holdsAtPoint(h, t, x): the formula t holds if its variable n_ has the value x. isUniformIn(h, t): the values of the other variables do not matter. *)
use "mktds/mktds_truth_definitions.ML";
structure MKTDSExtensionTruthClauses =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Model = MKTDSArithmeticModel
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSTruthDefinitions
    structure TV = MKTDSExtensionTermValues
    val n_ = F.n_
    val xn = A.variable n_
    val pair_ = R.point_pair
    val (s, t, u, x) = (V "s'", V "t", V "u", V "x")               (* [WHY] s' because the theorems of MKTDSExtensionTruth bind s *)
    val [vs, vt, vu, vx] = List.map Var [s, t, u, x]
    val hx = point_of vx
    val ht = assume (mem vt R.plain_codes)
    val hs_ = assume (R.assignment vs)
  in
    val () = define_form ("holdsAtPoint", ["h", "t", "x"], R.holds vt (Model.update (sy "empty_class" []) n_ vx))
    fun holds_at t x = sy "holdsAtPoint" [vh_, t, x]
    val () = define_form ("isUniformIn", ["h", "t"], all s (imp (R.assignment vs) (all_in x points (iff (R.holds vt (Model.update vs n_ vx)) (holds_at vt vx)))))
    fun uniform t = sy "isUniformIn" [vh_, t]
    val h_uniform = assume (uniform vt)
    (* |- the formula t holds at an assignment with the value x for n_ <-> holdsAtPoint(h, t, x) *)
    fun by_uniform h_uniform hs hx = allInE (impE (allE (R.assignment_name hs) (open_def h_uniform)) hs) hx
    (* the reading of "t is true of u", for the variable t, with the hypotheses that t is a formula and uniform *)
    val () = R.atoms := ("code_true_at", fn env : R.environment => fn us =>
      let
        val (t, u) = (case us of [t, u] => (t, u) | _ => raise MKTDS "code_true_at")
        val (ht, h_uniform) = (assume (mem t R.plain_codes), assume (uniform t))
        val c = sy "code_true_at" us
        val e = R.definition c
        val e = trans e (R.definition (definiens e))
        val hs = #hs env
        val s = R.assignment_name hs
        val body = case definiens e of Node (_, _, [_, body]) => body | _ => raise MKTDS "code_true_at"
        val (eq_, own) = case body of Node (_, _, [eq_, own]) => (eq_, own) | _ => raise MKTDS "code_true_at"
        val (hb, he) = (R.over [ht] body, R.over [] eq_)
        val i = impE (allE s (allInE (allInE R.holds_universal (R.is_plain n_)) hb)) hs
        val z = fresh () val hz = point_of (Var z)
        val env' = R.extended env (n_, hz)
        val hs' = #hs env'
        val i_body = F.iff_trans (impE (allE (R.assignment_name hs') (allInE (allInE R.holds_implication (R.plain_is_code he)) (R.plain_is_code ht))) hs')
              (R.iff_imp (R.reading env' eq_, by_uniform h_uniform hs hz))
        val value_ = value_at env u
        val goal = holds_at t value_
        val all_ = #2 (F.sides i)
        (* z becomes the value of u *)
        val out = impE (allE value_ (allI z (impI (concl hz) (impI (eq (Var z) value_) (impI all_
              (impE (impE (iffE1 i_body) (allInE (assume all_) hz)) (assume (eq (Var z) value_)))))))) (point (List.map (#2 o #2) (#values env)) value_)
        val out = impE out (refl value_)
        val back = impI goal (renamed_to all_ (allInI z points (impE (iffE2 i_body) (impI (eq (Var z) value_) (move (holds_at t) (sym (assume (eq (Var z) value_))) (assume goal))))))
      in move (fn w => iff (R.holds w s) goal) (sym e) (F.iff_trans i (iffI out back)) end) :: !R.atoms

    (* ---- the conditions ---- *)
    val step_reading = R.reading (R.environment_of [(n_, hx)]) (truth_from vt)
    val () = define_form ("isTrueFrom", ["h", "t", "x"], #2 (F.sides step_reading))
    fun true_from t x = sy "isTrueFrom" [vh_, t, x]
    val truth_is_uniform =                   (* truth_from(t) is uniform if t is; and what it says at x *)
      let
        fun short i = F.iff_trans i (with_symbol (true_from vt vx) (#2 (F.sides i)))
        val env = {hs = hs_, values = [], depth = 0} : R.environment
        val own = F.iff_trans (iffI (unfold [] (holds_at (truth_from vt) vx)) (fold [] (holds_at (truth_from vt) vx))) (short step_reading)
        val any = short (R.reading (R.extended env (n_, hx)) (truth_from vt))
        val same = F.iff_trans any (iffI (iffE2 own) (iffE1 own))
        val th = close_def_with [s, x] (uniform (truth_from vt)) (allI s (impI (concl hs_) (allInI x points same)))
      in allInI t R.plain_codes (impI (concl h_uniform) (andI2 th (allInI x points own))) end

    (* the ways to a true formula: 0 an equation, 1 an implication, 2 a generalisation. goal, from |- the number u is true from t: use gets the number of
       the way, the points for its variables, and what it says of them; the names ws are eliminated, for hs: |- in points for the variables of u *)
    fun by_way goal hs h use =
      let
        fun way i th = with_points_ (if i = 0 then 4 else 3) th (fn hs' => fn th =>
              let val ws = List.map name_of hs'
                  val all_hs = hs' @ hs
              in let val (_, facts) = eliminate all_hs ws (solve all_hs (andE1 th), [], [andE2 th]) in use i hs' (hd facts) end
                 handle Clash no => raa goal no end)
        val th = opened_fresh h
      in case concl th of
          Node (_, _, [p, q as Node (_, _, [q1, q2])]) => orE2 th (cut_ p (way 0)) (orE2 (assume q) (cut_ q1 (way 1)) (cut_ q2 (way 2)))
        | _ => raise MKTDS "by_way" end
    and cut_ p f = f (assume p)
    fun to_way i u hs th =
      let val goal = true_from vt u
          val q = body_of goal
          val (p, wrap) = case q of
              Node (_, _, [p0, q' as Node (_, _, [p1, p2])]) => List.nth ([(p0, orI1 q'), (p1, fn th => orI2 p0 (orI1 p2 th)), (p2, fn th => orI2 p0 (orI2 p1 th))], i)
            | _ => raise MKTDS "to_way"
      in folded_ goal (wrap (intro_ p hs (fn q => renamed_to q (andI2 (refl u) th)))) end
    val [a, b, e, w, y, z] = List.map V ["a", "b", "e", "w", "y", "z"]
    val [va, vb, ve, vw, vy, vz] = List.map Var [a, b, e, w, y, z]
    val [ha, hb, he, hy] = List.map point_of [va, vb, ve, vy]
    fun evaluates e u w = sy "evaluatesTo" [vh_, e, u, w]
    fun condition xs i u says hs =
      let val p = true_from vt u
          val h = assume p
          val out = by_way says (List.map (point_of o Var) xs) h (fn j => fn _ => fn th => if i = j then renamed_to says th else raise MKTDS "condition")
          val back = to_way i u hs (assume says)
      in all_points xs (iffI (impI p out) (impI says back)) end
    (* the equation of a and b is true at e <-> some w is the value of both *)
    val true_equations =
      let val u = pair_ (symbol "pa_eq" [va, vb]) ve
          val both = conj (evaluates ve va vw) (evaluates ve vb vw)
          val says = ex_in w points both
          val p = true_from vt u
          val out = by_way says [ha, hb, he] (assume p) (fn _ => fn hs => fn th => some_member says (List.last hs) (renamed_to (put [] (element (List.last hs)) w both) th))
          val back = cut_members (assume says, fn (hw, th) => to_way 0 u [he, ha, hb, hw] th)
      in all_points [a, b, e] (iffI (impI p out) (impI says back)) end
    val true_implications = condition [a, b, e] 1 (pair_ (symbol "code_imp" [va, vb]) ve)
          (imp (holds_at vt (pair_ va ve)) (holds_at vt (pair_ vb ve))) [he, ha, hb]
    val true_generalisations = condition [y, a, e] 2 (pair_ (symbol "code_forall" [vy, va]) ve)
          (all_in w points (all_in z points (imp (updates (vz, ve, vy, vw)) (holds_at vt (pair_ va vz))))) [he, ha, hy]
    val falsity_is_not_true =
      let val h = assume (true_from vt (pair_ (symbol "code_bot" []) ve))
      in all_points [e] (notI (concl h) (by_way (bot ()) [he] h (fn _ => fn _ => fn _ => raise MKTDS "falsity_is_not_true"))) end
  end
end;
