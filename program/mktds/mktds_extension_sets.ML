(* program/mktds/mktds_extension_sets.ML: in a complete extension each formula describes a finite set, up to any bound. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   sets_by env (y, c): for each point w some a and b name a set that has the points x up to w for which the formula c holds with x for y. *)
use "mktds/mktds_extension_order.ML";
structure MKTDSExtensionSets =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic
    val v = A.variable
    val two = next one_
    val h_one = point [] one_
    val h_two = point [] two
    val (p, q, x) = (V "p'", V "q'", V "x'")
    val vx = Var x
  in
    fun new_point () = point_of (Var (fresh ()))
    fun name_of h = case element h of Var x => x | _ => raise MKTDS "name_of: no variable"
    fun some_member goal h th = case goal of Node (_, [x], [_, p]) => exInI x p h th | _ => raise MKTDS "some_member"
    (* 1 and 1 name a set without 0, 2 and 1 one with 0 *)
    val zero_is_out =
      let val d = assume (member_of zero_ (one_, one_))
      in notI (concl d) (with_quotient d (fn (hx, e) => with_cases hx (fn z => absurd (bot ()) [hx] [(one_, sym e), (two, z)] zero_)
           (fn (hj, z) => absurd (bot ()) [hx, hj] [(one_, e), (two, sym z)] (product two (element hj))))) end
    val zero_is_in = divides_intro (modulus zero_ one_, two) h_one (ring [] (product (modulus zero_ one_) one_) two)
    val only_zero =                                                                       (* x at most 0: x = 0 *)
      let val hx = point_of vx val h = assume (at_most vx zero_)
      in all_points [x] (impI (concl h) (with_most h (fn (hk, e) => with_cases hx (fn z => z) (fn (hj, z) =>
           absurd (eq vx zero_) [hx, hk, hj] [(one_, e), (one_, sym z)] (sum (element hj) (element hk)))))) end
    val most_next =                                                                       (* x at most S(m): x at most m, or x = S(m) *)
      let val [hx, hm] = List.map point_of [vx, Var (V "m")] val m = element hm
          val h = assume (at_most vx (next m))
      in all_points [x, V "m"] (impI (concl h) (with_most h (fn (hk, e) => with_cases hk
           (fn z => orI2 (at_most vx m) (combine [hx, hm, hk] [(one_, e), (one_, sym z)] (vx, next m)))
           (fn (hj, z) => orI1 (eq vx (next m)) (most_intro (vx, m) hj (combine [hx, hm, hk, hj] [(one_, e), (one_, sym z)] (sum vx (element hj), m))))))) end
    fun set_of_all says w (a, b) = all_in x points (imp (at_most vx w) (iff (member_of vx (a, b)) (says vx)))
    fun some_set says w = ex_in p points (ex_in q points (set_of_all says w (Var p, Var q)))
    (* c is without the names v0, v1 and w_; |- all w in points. some_set says w *)
    fun sets_by env (y, c) =
      let
        fun says u = put [] u x (R.says env y c (point_of vx))
        val (xa, xb, xw) = (v F.v0, v F.v1, v F.w_)
        val claim = R.exists F.v0 (R.exists F.v1 (A.forall y (oimp (code_most (v y) xw) (code_iff (code_member (v y) (xa, xb)) c))))
        fun at hw th = renamed_to (R.says env F.w_ claim hw) th
        fun plain hw th = renamed_to (some_set says (element hw)) th
        fun give w (ha, hb) prove =
          let val hx = new_point () val small = assume (at_most (element hx) w)
              val th = allInI (name_of hx) points (impI (concl small) (prove (hx, small)))
              val inner = ex_in q points (set_of_all says w (element ha, Var q))
          in some_member (some_set says w) ha (some_member inner hb (renamed_to (set_of_all says w (element ha, element hb)) th)) end
        val at_0 = says zero_
        fun base (h_a, own) = give zero_ (h_a, h_one) (fn (hx, small) =>
              move (fn w => iff (member_of w (element h_a, one_)) (says w)) (sym (impE (at_points only_zero [hx]) small)) own)
        val start = two_cases at_0 (fn h => base (h_two, by [h, zero_is_in] (iff (member_of zero_ (two, one_)) at_0)))
                                   (fn h => base (h_one, by [h, zero_is_out] (iff (member_of zero_ (one_, one_)) at_0)))
        fun step (hm, ih) =
          let
            val m = element hm val sm = next m val h_sm = point [hm] sm
            val never = at_points P.next_not_zero [zero_point]
          in cut_members (plain hm ih, fn (ha, th) => cut_members (th, fn (hb, th) =>
               let
                 val old = (element ha, element hb)
                 fun with_ (he, own) =          (* own: |- says (S m) <-> e = 0 *)
                   cut_members (at_points sets_can_be_extended [ha, hb, hm, he], fn (h1, th') => cut_members (th', fn (h2, th') =>
                     give sm (h1, h2) (fn (hx, small) =>
                       let val z = element hx
                           val goal = iff (member_of z (element h1, element h2)) (says z)
                           val new = impE (allInE th' hx) small
                       in two_cases (eq z sm)
                            (fn e => let val beyond = notI (at_most z m) (with_most (assume (at_most z m)) (fn (hk, e') =>
                                              absurd (bot ()) [hx, hm, hk] [(one_, e'), (one_, sym e)] (element hk)))
                                     in by [new, beyond, e, move (fn w => iff (says w) (eq (element he) zero_)) (sym e) own] goal end)
                            (fn no => let val within = by [impE (at_points most_next [hx, hm]) small, no] (at_most z m)
                                      in by [new, no, within, impE (allInE th hx) within] goal end) end)))
                 val yes = says sm
               in two_cases yes (fn h => with_ (zero_point, by [h, refl zero_] (iff yes (eq zero_ zero_))))
                                (fn h => with_ (h_one, by [h, never] (iff yes (eq one_ zero_)))) end)) end
        val th = R.induction env (F.w_, claim) (at zero_point start) (fn (hm, ih) => at (point [hm] (next (element hm))) (step (hm, ih)))
        val hw = new_point ()
      in allInI (name_of hw) points (plain hw (allInE th hw)) end
  end
end;
