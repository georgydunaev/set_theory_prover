(* program/mktds/mktds_prefix_truth.ML: when a formula with n quantifiers before it is true in a complete extension of PA: exactly if a set of points, which
   says for which moves the formula itself is true, is a win. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_quantifier_prefix.ML";
structure MKTDSPrefixTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure N = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure Q = MKTDSQuantifierPrefix
    structure R = MKTDSExtensionTruth
    structure Two = MKTDSTwoSequences
    structure W = MKTDSTheoryTowers
    structure X = MKTDSCompleteExtensions
    val [f, h, l, m, n, q, t, w] = List.map V ["f", "h", "l", "m", "n", "q", "t", "w"]
    val [vf, vh, vl, vm, vn, vq, vt, vw] = List.map Var [f, h, l, m, n, q, t, w]
    val (element, set_of, omega, next, row, update) = (A.element, A.member_set, W.omega, N.next, N.row, N.update)
    val (plain, plain_codes, points, zero_, holds, assignment, point_pair) = (R.plain, R.plain_codes, P.points, P.zero_, R.holds, R.assignment, R.point_pair)
    fun is p e th = move p (sym e) th
    val hh = P.hh
    val set_of_h = N.included_in X.codes_are_a_set (hd (parts 6 (open_def hh)))
    val next_zero = allInE P.next_point P.zero_point
  in
    (* ---- wins ----
       A set X of points is a win for n moves, and the player "for some" begins: some m, so that after the move (0, m) the rest of X is a win for n - 1
       moves, where the player "for all" begins. At the end the empty list 0 is in X. *)
    val () = List.app define_term
      [("after_move", ["h", "q", "m", "x"], class l (conj (mem vl points) (mem (point_pair (point_pair vq vm) vl) vx))),
       ("first_wins", ["h"], class x (mem zero_ vx)),
       ("wins_by_some", ["h", "w"], class x (ex_in m points (mem (sy "after_move" [vh, zero_, vm, vx]) vw))),
       ("wins_by_all", ["h", "w"], class x (all_in m points (mem (sy "after_move" [vh, P.next zero_, vm, vx]) vw)))]
    fun after_move q m x = sy "after_move" [vh, q, m, x]
    val wins = Two.two_sequences {some = "some_wins", all = "all_wins", both = "both_wins", parameter = SOME "h"}
                 (fn h => sy "first_wins" [h], fn h => sy "first_wins" [h])
                 (fn (_, h, w) => sy "wins_by_some" [h, w], fn (_, h, w) => sy "wins_by_all" [h, w])
    fun some_wins n = sy "some_wins" [vh, n]
    fun all_wins n = sy "all_wins" [vh, n]
    val points_are_a_set = N.included_in X.codes_are_a_set (close_def_with [y] (sub points MKTDSMetalemmaVerifier.codes)
          (allInI y points (R.point_code (assume (mem vy points)))))
    fun after_is_set (q, m, x) =
      let val u = after_move q m x
      in N.included_in points_are_a_set (close_def_with [y] (sub u points) (allInI y u (andE1 (A.out_of (assume (mem vy u)))))) end
    val sx = assume (set vx)
    fun rebound goal th = case goal of                                    (* the same formula, with the bound variable of goal *)
        Node ("ExIn", [y'], [_, p]) => members (th, fn (hx, h) => exInI y' p hx h)
      | Node ("AllIn", [y'], [a, _]) => allInI y' a (allInE th (assume (mem (Var y') a)))
      | _ => th
    fun member_iff e q =                          (* |- x in u <-> q, from |- u = t, where t is the class of the sets x with q *)
      let val (u, t) = (mem vx (left_side e), right_side e)
      in iffI (impI u (rebound q (A.out_of (move (mem vx) e (assume u)))))
              (impI q (is (mem vx) e (A.into_class (vx, t) sx (fn goal => rebound goal (assume q))))) end
    val {some_begins, all_begins, some_goes_on, all_goes_on} = wins set_of_h
    val wins_begin = allSetI x (andI2 (member_iff some_begins (mem zero_ vx)) (member_iff all_begins (mem zero_ vx)))
    val wins_go_on =
      let val hn = assume (mem vn omega)
      in allInI n omega (allSetI x (andI2 (member_iff (allInE some_goes_on hn) (ex_in m points (mem (after_move zero_ vm vx) (all_wins vn))))
                                          (member_iff (allInE all_goes_on hn) (all_in m points (mem (after_move (P.next zero_) vm vx) (some_wins vn)))))) end

    (* ---- the assignments that differ from s only at the variables of the moves ---- *)
    val () = List.app define_form
      [("agreesExcept", ["r", "s", "l"], all_set y (imp (neg (mem vy vl)) (eq (row vr vy) (row vs vy)))),
       ("movesDecide", ["h", "f", "t", "l", "s", "x"],
          all r (all v (imps [assignment vr, sy "agreesExcept" [vr, vs, vl], R.has_value vt vr vv] (iff (holds vf vr) (mem vv vx)))))]
    fun agrees r s l = sy "agreesExcept" [r, s, l]
    fun decide t l s x = sy "movesDecide" [vh, vf, t, l, s, x]            (* the formula f is true at r iff the value of t at r is in x *)

    (* ---- "for some" is true iff the formula is true for some point ---- *)
    val holds_existential =
      let
        val (hy, hc, hs) = (assume (mem vy plain), assume (mem vc plain_codes), assume (assignment vs))
        val e = R.definition (R.exists vy vc)
        fun code c = R.plain_is_code (R.over [hy, hc] c)
        fun negated c hs = impE (allE (R.assignment_name hs) (allInE R.holds_negation (code c))) hs
        val inner = A.forall vy (oneg vc)
        val i = F.iff_trans (negated inner hs) (F.iff_not (impE (allE vs (allInE (allInE R.holds_universal hy) (R.over [hc] (oneg vc)))) hs))
        val hm = assume (mem vm points)
        val at_m = holds vc (update vs vy vm)
        val no = negated vc (R.updated hs (set_of hy) hm)
        val all_ = case #2 (F.sides i) of Node (_, _, [p]) => p | _ => raise MKTDS "holds_existential"
        val some = ex_in m points at_m
        val out = impI (neg all_) (raa_not some (notE (assume (neg all_)) (allInI m points (impE (iffE2 no) (notI at_m
              (notE (assume (neg some)) (exInI m at_m hm (assume at_m))))))))
        val back = impI some (notI all_ (members (assume some, fn (hx, th) =>
              notE (impE (iffE1 (negated vc (R.updated hs (set_of hy) hx))) (allInE (assume all_) hx)) th)))
        val goal = is (fn w => iff (holds w vs) (neg all_)) e i
      in allInI y plain (allInI c plain_codes (allI s (impI (assignment vs) (F.iff_trans goal (iffI out back))))) end

    (* ---- one move ----
       s1 = s with m for the name of the move. If x decides f for n + 1 moves at s, then the rest of x after the move decides it for n moves at s1. *)
    fun rest_decides (sign, value_of_sign, moves, other_moves, goes_on) =
      let
        val hn = assume (mem vn omega)
        val (hs, hm) = (assume (assignment vs), assume (mem vm points))
        val l = Q.earlier (next vn)
        val hd_ = assume (decide (moves (next vn)) l vs vx)
        val y_ = Q.move_name vn
        val sy_ = set_of (Q.move_is_name hn)
        val s1 = update vs y_ vm
        val sets = [R.set_of_assignment hs, sy_, set_of hm]
        val hr = assume (assignment vr)
        val ha = assume (agrees vr s1 (Q.earlier vn))
        val hv = assume (R.has_value (other_moves vn) vr vv)
        val sx' = assume (set vy)
        val no = assume (neg (mem vy l))
        val no_last = notI (eq vy y_) (notE no (is (fn w => mem w l) (assume (eq vy y_)) (Q.last_is_earlier hn)))
        val old = mem vy (Q.earlier vn)
        val no_old = notI old (notE no (Q.stays_earlier (hn, assume old)))
        val same = trans (impE (allSetE (open_def ha) sx') no_old) (impE (at_with (sx' :: sets) [vs, y_, vm, vy] N.update_other) no_last)
        val agree = close_def_with [y] (agrees vr vs l) (allSetI y (impI (concl no) same))
        val at_y = trans (impE (allSetE (open_def ha) sy_) (allInE Q.move_is_new hn)) (at_with sets [vs, y_, vm] N.update_same)
        val of_variable = impEs (allInE (allSetE (allE vr R.value_of_variable) sy_) hm) [hr, at_y]
        val list = Q.moved (sign, vn, other_moves vn)
        val term_set = set_of (allInE (if moves (next vn) = Q.some_moves (next vn) then allInI n omega (andE2 (allInE Q.moves_are_plain_terms hn))
                                       else allInI n omega (andE1 (allInE Q.moves_are_plain_terms hn))) hn)
        val value = R.value_from (fn u => List.find (fn h => (case concl h of Node (_, _, [_, u', _, _]) => u' = u | _ => false)) [of_variable, hv],
                                  [sy_, term_set], R.set_of_assignment hr) list
        val w = R.value_name value
        val value' = is (fn u => R.has_value u vr w) (allInE goes_on hn) value
        val i = impEs (alls [vr, w] (open_def hd_)) [hr, agree, value']                       (* f holds at r iff ((q, m), v) is in x *)
        val v_point = let val (ht, e) = R.opened_value hv in move (fn u => mem u points) e (allInE P.point_in ht) end
        val rest = after_move value_of_sign vm vx
        val inside = mem vv rest
        val out = impI (mem w vx) (A.into_class (vv, rest) (set_of v_point) (fn goal => by [v_point, assume (mem w vx)] goal))
        val back = impI inside (andE2 (A.out_of (assume inside)))
        val th = close_def_with [r, v] (decide (other_moves vn) (Q.earlier vn) s1 rest)
              (allI r (allI v (impIs [concl hr, concl ha, concl hv] (F.iff_trans i (iffI out back)))))
      in allInI n omega (allI s (allSetI x (allInI m points (impIs [concl hs, concl hd_] th)))) end
    val some_rest_decides = rest_decides (Q.some_sign, zero_, Q.some_moves, Q.all_moves, #some_goes_on Q.moves)
    val all_rest_decides = rest_decides (Q.all_sign, P.next zero_, Q.all_moves, Q.some_moves, #all_goes_on Q.moves)

    (* ---- the theorem ---- *)
    fun claim n =
      let fun one (moves, prefix, wins) = imp (decide (moves n) (Q.earlier n) vs vx) (iff (holds (prefix vf n) vs) (mem vx (wins n)))
      in conj (one (Q.some_moves, Q.some_prefix, some_wins)) (one (Q.all_moves, Q.all_prefix, all_wins)) end
    val prefix_is_true_iff_win =
      let
        val hf = assume (mem vf plain_codes)
        val {some_begins = p0, all_begins = p0', some_goes_on = p1, all_goes_on = p1'} = Q.prefixes (set_of hf)
        val hs = assume (assignment vs)
        fun p n = all s (all_set x (imp (assignment vs) (claim n)))
        fun close th = allI s (allSetI x (impI (assignment vs) th))
        (* e: |- the formula = c; i: |- c holds <-> q; j: |- x is a win <-> q *)
        fun joined (e, i, j) = is (fn u => iff (holds u vs) (#1 (F.sides j))) e (F.iff_trans i (symmetric_iff j))
        val value_0 = allSetE R.value_of_zero (R.set_of_assignment hs)
        fun base (kind, moves, m0, p0) =
          let val hd_ = assume (decide (moves zero) (Q.earlier zero) vs vx)
              val same = close_def_with [y] (agrees vs vs (Q.earlier zero)) (allSetI y (impI (neg (mem vy (Q.earlier zero))) (refl (row vs vy))))
              val i = impEs (alls [vs, zero_] (open_def hd_)) [hs, same, is (fn u => R.has_value u vs zero_) m0 value_0]
          in impI (concl hd_) (joined (p0, i, kind (allSetE wins_begin sx))) end
        val base_ = close (andI2 (base (andE1, Q.some_moves, #some_begins Q.moves, p0)) (base (andE2, Q.all_moves, #all_begins Q.moves, p0')))
        fun step hn ih =
          let
            val n' = element hn
            val hy = allInE Q.move_names_are_plain hn
            val y_ = element hy
            val hm = assume (mem vm points)
            val s1 = update vs y_ vm
            fun one ((own, other), moves, sign, rest, p1, truth, quantified) =
              let
                val hd_ = assume (decide (moves (next n')) (Q.earlier (next n')) vs vx)
                val rest_ = after_move sign vm vx
                val th = impEs (allInE (allSetE (allE vs (allInE rest hn)) sx) hm) [hs, hd_]
                val ih' = impE (allSetE (allE s1 ih) (after_is_set (sign, vm, vx))) (R.updated hs (set_of hy) hm)
                val i = impE (other ih') th                                 (* the other prefix holds at s1 iff the rest is a win of the other *)
                val hc = other (allInE (allInE Q.prefixes_are_plain hf) hn)
                val whole = impE (allE vs (allInE (allInE truth hy) hc)) hs
              in impI (concl hd_) (joined (allInE p1 hn, F.iff_trans whole (quantified i), own (allSetE (allInE wins_go_on hn) sx))) end
            fun for_some i =
              let val (a, b) = F.sides i
                  fun way (a, b, j) = let val q = ex_in m points a in impI q (members (assume q, fn (hx, h) =>
                        exInI m b hx (impE (allInE (allInI m points j) hx) h))) end
              in iffI (way (a, b, iffE1 i)) (way (b, a, iffE2 i)) end
            fun for_all i = R.all_iff (m, i)
          in close (andI2
               (one ((andE1, andE2), Q.some_moves, zero_, some_rest_decides, p1, holds_existential, for_some))
               (one ((andE2, andE1), Q.all_moves, P.next zero_, all_rest_decides, p1', R.holds_universal, for_all))) end
        val th = W.natural_induction (n, p vn) base_ step (assume (mem vn omega))
      in Fr.given_consistency (allI h (impI (X.complete vh) (allInI f plain_codes (allInI n omega th)))) end
  end
end;
