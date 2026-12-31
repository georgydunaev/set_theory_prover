(* program/mktds/mktds_extension_assignments.ML: a number of a complete extension gives values to variables. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   An assignment e is the triple of a, b and c, which name a finite set of pairs (y, v). It gives the value v to y if (y, v) is in the set, and 0 to
   each y that is in no pair. *)
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_open_formulas.ML";
structure MKTDSExtensionAssignments =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProvability MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionSets
    val v = A.variable
    val [n_, a_, b_, c_, d_, q_, u_] = [F.n_, F.a_, F.b_, F.c_, F.v5, F.v4, F.u_]          (* [WHY] code_entry binds F.d_ and F.q_ itself *)
    val [xn, xa, xb, xc, xd, xq, xu] = List.map v [n_, a_, b_, c_, d_, q_, u_]
    val pair_ = R.point_pair
    val code_pair = F.pa_pair
    val [va, vb, vc] = List.map Var [V "a", V "b", V "c"]
    val (n, e, f, y, m) = (V "n'", V "e'", V "f'", V "y'", V "m'")          (* [WHY] m, n and s are bound in the theorems of MKTDSExtensionTruth *)
    val [vn, ve, vf, vy, vm] = List.map Var [n, e, f, y, m]
    val [hn, he, hy, hm] = List.map point_of [vn, ve, vy, vm]
  in
    (* |- a reading for the symbol f of a formula: the symbol short of what it says, for the values of its arguments *)
    fun value_atom f short = MKTDSExtensionOpenFormulas.atom f (fn env => fn us => fn th =>
      F.iff_trans th (with_symbol (sy short (vh_ :: List.map (value_at env) us)) (#2 (F.sides th))))
    fun code_or_ [c] = c | code_or_ (c :: cs) = sy "code_or" [c, code_or_ cs] | code_or_ [] = raise MKTDS "code_or_"
    fun code_and_ [c] = c | code_and_ (c :: cs) = sy "code_and" [c, code_and_ cs] | code_and_ [] = raise MKTDS "code_and_"
    fun some_ ys c = List.foldr (fn (y, c) => R.exists y c) c ys
    fun somes_ xs p = List.foldr (fn (x, p) => ex_in x points p) p xs
    fun opened_ p = open_def_with (body_variables p)
    (* |- q, which begins with "for some points", from the points hs and what is said of them; prove gets this *)
    fun intro_ q [] prove = prove q
      | intro_ (q as Node (_, [x], [_, p])) (h :: hs) prove = some_member q h (intro_ (put [] (element h) x p) hs prove)
      | intro_ _ _ _ = raise MKTDS "intro_"
    (* use gets the points of n quantifiers "for some points", and what is said of them *)
    fun with_points_ n th use = let fun go 0 hs th = use (List.rev hs) th | go n hs th = cut_members (th, fn (h, th) => go (n - 1) (h :: hs) th) in go n [] th end

    (* ---- the formulas ----
       The variables that they bind are a_, b_, c_, d_, q_ and u_, so that no argument may have these. *)
    fun code_entry t (a, b, c) = sy "code_is_entry" [t, a, b, c]
    fun code_among e t = sy "code_is_among" [e, t]
    fun code_assigns e y v = sy "code_assigns" [e, y, v]
    fun code_updates (f, e, y, m) = sy "code_updates" [f, e, y, m]
    val () = define_term ("code_is_entry", ["t", "a", "b", "c"], sy "code_and" [code_most (Var (V "t")) vc, code_member (Var (V "t")) (va, vb)])
    val () = define_form ("isEntryIn", ["h", "n'", "a", "b", "c"], conj (at_most vn vc) (member_of vn (va, vb)))
    val () = constructors := !constructors @ ["code_is_entry"]
    val () = value_atom "code_is_entry" "isEntryIn"
    fun define_said (code, short, names_, c) =
      let val args = List.map (Var o V) names_
          val xs = List.take ([F.n_, F.y_, F.x_, F.z_], length names_)
          val () = define_term (code, names_, c)
          val () = constructors := !constructors @ [code]
          val i = R.reading (R.environment_of (ListPair.zip (xs, List.map point_of args))) (sy code (List.map v xs))
      in define_form (short, "h" :: names_, #2 (F.sides i)); value_atom code short end
    val () = define_said ("code_is_among", "isAmongIn", ["e'", "n'"],
          some_ [a_, b_, c_] (sy "code_and" [A.equal ve (code_pair xa (code_pair xb xc)), code_entry vn (xa, xb, xc)]))
    val () = define_said ("code_assigns", "isAssignedIn", ["e'", "y'", "m'"],
          sy "code_or" [code_among ve (code_pair vy vm), sy "code_and" [A.equal vm A.pa_zero, A.forall d_ (oneg (code_among ve (code_pair vy xd)))]])
    val () = define_said ("code_updates", "isUpdateIn", ["f'", "e'", "y'", "m'"], A.forall q_ (A.forall u_ (code_iff (code_assigns vf xq xu)
          (sy "code_or" [sy "code_and" [A.equal xq vy, A.equal xu vm], sy "code_and" [oneg (A.equal xq vy), code_assigns ve xq xu]]))))
    fun entry n (a, b, c) = sy "isEntryIn" [vh_, n, a, b, c]
    fun among e n = sy "isAmongIn" [vh_, e, n]
    fun assigns e y m = sy "isAssignedIn" [vh_, e, y, m]
    fun updates (f, e, y, m) = sy "isUpdateIn" [vh_, f, e, y, m]

    (* ---- each finite set of pairs is an assignment ---- *)
    fun triple (a, b, c) = pair_ a (pair_ b c)
    val triple_is_injective =
      let val [a', b', c'] = List.map V ["a'", "b'", "c'"] val us as [ua, ub, uc] = List.map Var [a', b', c']
          val hs = List.map point_of [va, vb, vc] val hs' = List.map point_of us
          val e_ = assume (eq (triple (va, vb, vc)) (triple (ua, ub, uc)))
          val all_ = hs @ hs'
          val one = impE (at_points pair_is_injective [hd hs, point all_ (pair_ vb vc), hd hs', point all_ (pair_ ub uc)]) e_
          val two = impE (at_points pair_is_injective (tl hs @ tl hs')) (andE2 one)
      in all_points [V "a", V "b", V "c", a', b', c'] (impI (concl e_) (andIs [andE1 one, andE1 two, andE2 two])) end
    fun names_of_three [h1, h2, h3] = (element h1, element h2, element h3) | names_of_three _ = raise MKTDS "names_of_three"
    val entries_of_triple = all_points [V "a", V "b", V "c", n]     (* n is among the triple of a, b and c <-> n is an entry of them *)
      (let val hs = List.map point_of [va, vb, vc] val t = triple (va, vb, vc)
           val h = assume (among t vn) val h' = assume (entry vn (va, vb, vc))
           val out = with_points_ 3 (opened_fresh h) (fn hs' => fn th =>
                 let val (ua, ub, uc) = names_of_three hs'
                     val es = parts 3 (impE (at_points triple_is_injective (hs @ hs')) (andE1 th))
                     val th = move (fn w => entry vn (w, ub, uc)) (sym (hd es)) (andE2 th)
                     val th = move (fn w => entry vn (va, w, uc)) (sym (List.nth (es, 1))) th
                 in move (fn w => entry vn (va, vb, w)) (sym (List.nth (es, 2))) th end)
           val back = folded_ (concl h) (intro_ (body_of (concl h)) hs (fn q => renamed_to q (andI2 (refl t) h')))
       in iffI (impI (concl h) out) (impI (concl h') back) end)
    val among_is_bounded = all_points [e, n]                        (* what is among e is at most e *)
      (let val h = assume (among ve vn)
       in impI (concl h) (with_points_ 3 (opened_fresh h) (fn hs => fn th =>
            let val (a, b, c) = names_of_three hs
                val small = andE1 (open_def_with [] (andE2 th))
            in move (at_most vn) (sym (andE1 th)) (O.most_by [small] (vn, triple (a, b, c))) end)) end)
    (* |- some e: for each point x, x is among e <-> what the formula c says of x; small (hx, h): |- x is at most the point w, from |- this of x *)
    fun assignment_by env (y, c) hw small =
      let
        fun says u = R.says env y c u
        val all_ = allInE (sets_by env (y, c)) hw
        val x = fresh () val hx = point_of (Var x)
        val g = V "g'"
        val goal = ex_in g points (all_in (V "x'") points (iff (among (Var g) (Var (V "x'"))) (says (point_of (Var (V "x'"))))))
      in with_points_ 2 all_ (fn hs => fn th =>
           let
             val (p, q) = (element (hd hs), element (List.last hs))
             val w = element hw
             val t = triple (p, q, w)
             val i = at_points entries_of_triple [hd hs, List.last hs, hw, hx]
             val vx = Var x
             val s = renamed_to (says hx) (assume (says hx))
             val at_x = allInE th hx
             val open_ = iffI (unfold_imp (entry vx (p, q, w))) (fold_imp (entry vx (p, q, w)))
             val th = by [i, open_, at_x, impI (says hx) (small (hx, s))] (iff (among t vx) (says hx))
           in some_member goal (point (hw :: hs) t) (renamed_to (put [] t g (case goal of Node (_, _, [_, p]) => p | _ => raise MKTDS "assignment_by")) (allInI x points th)) end) end
    and unfold_imp p = let val h = assume p in impI p (open_def_with [] h) end
    and fold_imp p = let val h = assume (case body_of p of q => q) in impI (concl h) (folded_ p h) end

    (* ---- the assignment without entries, and one with one more value ---- *)
    val nothing_assigned = triple (one_, one_, zero_)
    val nothing_is_among = all_points [n] (notI (among nothing_assigned vn)
      (let val h = assume (among nothing_assigned vn)
           val h_one = point [] one_
           val both = open_def_with [] (impE (iffE1 (at_points entries_of_triple [h_one, h_one, zero_point, hn])) h)
           val e = impE (iffE1 (at_points O.most_zero [hn])) (andE1 both)
       in notE zero_is_out (move (fn w => member_of w (one_, one_)) e (andE2 both)) end))
    val nothing_assigned_gives_zero = all_points [y, m]             (* the value of y is m <-> m = 0 *)
      (let val h = assume (assigns nothing_assigned vy vm)
           val none = allInE nothing_is_among (point [hy, hm] (pair_ vy vm))
           val z' = eq vm zero_
           val out = let val th = opened_fresh h in by [th, none] z' end
           val q = body_of (concl h)
           val d = fresh ()
           val all_ = case q of Node (_, _, [_, Node (_, _, [_, all_])]) => all_ | _ => raise MKTDS "nothing_assigned"
           val none_ = renamed_to all_ (allInI d points (allInE nothing_is_among (point [hy, point_of (Var d)] (pair_ vy (Var d)))))
           val back = folded_ (concl h) (by [assume z', none_] q)
       in iffI (impI (concl h) out) (impI z' back) end)
    val assignments_have_updates =                                  (* for all e y m, some f is e with the value m for y *)
      let
        val [xe, xy, xm] = List.map v [F.x_, F.y_, F.t_]
        val env = in_env [(F.x_, he), (F.y_, hy), (F.t_, hm)]          (* [WHY] sets_by needs w_ for itself *)
        val c = sy "code_or" [sy "code_and" [code_among xe xn, A.forall d_ (oneg (A.equal xn (code_pair xy xd)))], A.equal xn (code_pair xy xm)]
        val own = pair_ vy vm
        val hs = [he, hy, hm]
        val w0 = sum ve own
        fun small (hx, h) =
          let val x = element hx
              val (p, q) = (case concl h of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "updates")
          in orE2 h (let val old = impE (at_points among_is_bounded [he, hx]) (andE1 (assume p))
                     in impEs (at_points O.most_most [hx, he, point hs w0]) [old, most_intro (ve, w0) (point hs own) (ring (hx :: hs) (sum ve own) w0)] end)
               (move (fn u => at_most u w0) (sym (assume q)) (most_intro (own, w0) he (ring hs (sum own ve) w0))) end
        val th = assignment_by env (n_, c) (point hs w0) small
        val goal = ex_in f points (updates (vf, ve, vy, vm))
      in all_points [e, y, m] (cut_members (th, fn (hg, all_) =>
           let
             val g = element hg
             val (hq, hu) = (new_point (), new_point ())
             val (q, u) = (element hq, element hu)
             val hs = hg :: hq :: hu :: hs
             fun pt x = point hs x
             (* (q, u) is among g <-> it is among e and q is not y, or it is (y, m) *)
             fun at_pair (hq, hu) =
               let val (q, u) = (element hq, element hu) val hs = hq :: hu :: hs
                   val x = pair_ q u
                   val i = allInE all_ (point hs x)
                   val all_d = case #2 (F.sides i) of Node (_, _, [Node (_, _, [_, all_d]), _]) => all_d | _ => raise MKTDS "updates"
                   fun same h = impE (at_points pair_is_injective [hq, hu, hy, point hs (right_side h)]) (trans h (refl (right_side h)))
                   val d = fresh () val hd_ = point_of (Var d)
                   val apart_ = let val no = assume (neg (eq q vy))
                                    val e = assume (eq x (pair_ vy (Var d)))
                                in impI (concl no) (renamed_to all_d (allInI d points (notI (concl e) (notE no (andE1 (impE (at_points pair_is_injective [hq, hu, hy, hd_]) e)))))) end
                   val equal_ = let val e = assume (eq q vy) val h = assume all_d
                                in impIs [concl e, concl h] (notE (allInE h hu) (cong (fn w => pair_ w u) e)) end
                   val e_ = assume (eq x own)
                   val back = let val e = assume (conj (eq q vy) (eq u vm)) in impI (concl e) (trans (cong (fn w => pair_ w u) (andE1 e)) (cong (pair_ vy) (andE2 e))) end
                   val forth = impI (concl e_) (impE (at_points pair_is_injective [hq, hu, hy, hm]) e_)
               in by [i, apart_, equal_, back, forth] (iff (among g x) (disj (conj (among ve x) (neg (eq q vy))) (conj (eq q vy) (eq u vm)))) end
             val i = at_pair (hq, hu)
             fun opened_assigned e = let val p = assigns e q u val b = body_of p in iffI (impI p (renamed_to b (opened_fresh (assume p)))) (impI b (folded_ p (assume b))) end
             val (i1, i2) = (opened_assigned g, opened_assigned ve)
             fun none_of i = case #2 (F.sides i) of Node (_, _, [_, Node (_, _, [_, all_])]) => all_ | _ => raise MKTDS "updates"
             val (n1, n2) = (none_of i1, none_of i2)
             val goal' = iff (assigns g q u) (disj (conj (eq q vy) (eq u vm)) (conj (neg (eq q vy)) (assigns ve q u)))
             val th = two_cases (eq q vy)
               (fn e =>
                 let val has = at_pair (hq, hm)
                     val has = by [has, e, refl vm] (among g (pair_ q vm))
                     val no = notI n1 (notE (allInE (assume n1) hm) has)
                 in by [i1, i, e, no] goal' end)
               (fn no =>
                 let val d = fresh () val hd_ = point_of (Var d)
                     val at_d = at_pair (hq, hd_)
                     val (h1, h2) = (assume n1, assume n2)
                     val to2 = impI n1 (renamed_to n2 (allInI d points (by [at_d, no, allInE h1 hd_] (neg (among ve (pair_ q (Var d)))))))
                     val to1 = impI n2 (renamed_to n1 (allInI d points (by [at_d, no, allInE h2 hd_] (neg (among g (pair_ q (Var d)))))))
                 in by [i1, i2, i, no, to1, to2] goal' end)
             val whole = updates (g, ve, vy, vm)
             val th = allInI (name_of hq) points (allInI (name_of hu) points th)
           in some_member goal hg (folded_ whole th) end)) end
  end
end;
