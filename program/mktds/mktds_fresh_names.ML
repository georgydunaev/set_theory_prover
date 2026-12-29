(* program/mktds/mktds_fresh_names.ML: names that a code does not use, and variables put for such names. Load after
   mktds_provability.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   codes_over(n) is the class of the codes whose variables, free or bound, have their names in the class n. parameters is an infinite class
   of names that no formula of these files uses. For each code there is a parameter that it does not use. *)
structure MKTDSFreshNames =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure S = MKTDSArithmeticSearch
    structure SP = MKTDSSelectorProofs
    structure V' = MKTDSMetalemmaVerifier
    val [e, k, m, n, p, q, t, w] = List.map V ["e", "k", "m", "n", "p", "q", "t", "w"]
    val [ve, vk, vm, vn, vp, vq, vt, vw] = List.map Var [e, k, m, n, p, q, t, w]
    val (names, codes, trees, numerals, has, element) = (A.names, V'.codes, M.trees, A.numerals, M.has, A.element)
    val (variable, sub_) = (A.variable, A.substitution)
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun code_const y = sy "code_const" [y]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    val set_ = assume o set
    val set_of = A.member_set
    fun inr u = mem u vr
  in
    fun given_consistency th = impE (impI (consistent A.pa) th) MKTDSArithmeticModel.arithmetic_is_consistent

    (* ---- codes over a class of names ---- *)
    val () = define_form ("isCodeClosedOver", ["r", "n"], conjs
      [all_in y vn (inr (variable vy)), all_in y names (inr (code_const vy)),
       all_in a vr (all_in b vr (inr (code_app va vb))), all_in y vn (all_in a vr (inr (code_bind vy va)))])
    val () = define_term ("codes_over", ["n"], class x (all r (imp (sy "isCodeClosedOver" [vr, vn]) (mem vx vr))))
    fun codes_over n = sy "codes_over" [n]
    (* |- all c in codes_over(n). p(c), as K.least_induction: a fact about codes_over(n) comes with p *)
    fun induction_over n p cases =
      let
        val least = codes_over n
        val (x, x') = (fresh (), c)
        val body = conj (mem (Var x) least) (p (Var x))
        val whole = class x body
        val goal = sy "isCodeClosedOver" [whole, n]
        val ys = body_variables goal
        fun members (Node ("And", _, [p, q])) = p :: members q | members p = [p]
        fun walk i g facts =
          case g of
            Node ("AllIn", [y], [k, g]) =>
              let val h = assume (mem (Var y) k)
                  val fact = if k = whole then let val th = impE (class_elim x body (Var y)) h in (andE1 th, SOME (andE2 th)) end else (h, NONE)
              in allInI y k (walk i g (facts @ [fact])) end
          | Node ("In", _, [u, _]) =>
              let
                val su = is_set (List.map (set_of o #1) facts) u
                val own = A.in_least (u, least) su (fn (cs, lift) =>
                  List.foldl (fn ((h, SOME _), c) => allInE c (lift h) | ((h, NONE), c) => allInE c h) (List.nth (cs, i)) facts)
              in impEs (class_intro x body u) [su, andI2 own (List.nth (cases, i) facts)] end
          | _ => raise MKTDS "induction_over"
        val closed_ = close_def_with ys goal (andIs (List.map (fn (i, g) => walk (i - 1) g []) (numbered (members (definiens (unfold ys goal))))))
        val h = assume (mem (Var x') least)
      in allInI x' least (andE2 (impE (class_elim x body (Var x')) (A.least_in h closed_))) end
    (* |- u in codes_over(n), by the clause i, from hs for its parts *)
    fun over_clause n i u hs = A.in_least (u, codes_over n) (is_set (List.map set_of hs) u) (fn (cs, lift) =>
      List.foldl (fn (h, c) => allInE c (case concl h of Node (_, _, [_, t]) => if t = codes_over n then lift h else h | _ => h)) (List.nth (cs, i)) hs)
    fun leaf f [(h, _)] = f h | leaf _ _ = raise MKTDS "leaf"
    (* for m included in n: codes over m are codes over n; and if n is a class of names, they are codes *)
    val codes_over_more =
      let val h = assume (sub vm vn)
          fun up h' = allInE (open_def h) h'
          val th = induction_over vm (fn u => mem u (codes_over vn))
            [leaf (fn h => over_clause vn 0 (variable (element h)) [up h]), leaf (fn h => over_clause vn 1 (code_const (element h)) [h]),
             K.binary (fn (_, h1) => fn (_, h2) => over_clause vn 2 (code_app (element h1) (element h2)) [h1, h2]),
             K.binder (fn h => fn (_, h2) => over_clause vn 3 (code_bind (element h) (element h2)) [up h, h2])]
      in allIs [m, n] (impI (concl h) th) end
    val codes_over_are_codes =
      let val h = assume (sub vn names)
          fun up h' = allInE (open_def h) h'
          val th = induction_over vn (fn u => mem u codes)
            [leaf (fn h => S.code [up h] (variable (element h))), leaf (fn h => S.code [h] (code_const (element h))),
             K.binary (fn (_, h1) => fn (_, h2) => S.code [h1, h2] (code_app (element h1) (element h2))),
             K.binder (fn h => fn (_, h2) => S.code [up h, h2] (code_bind (element h) (element h2)))]
      in allI n (impI (concl h) th) end

    (* ---- names other than q ---- *)
    val () = define_term ("other_names", ["q"], class x (conj (mem vx names) (neg (eq vx vq))))
    fun other_names q = sy "other_names" [q]
    fun other_name h = let val th = A.out_of h in (andE1 th, andE2 th) end                  (* |- y in names, |- not y = q *)
    fun without q = codes_over (other_names q)
    val without_is_code = allI q (impE (allE (other_names vq) codes_over_are_codes)
      (close_def_with [x] (sub (other_names vq) names) (allInI x (other_names vq) (#1 (other_name (assume (mem vx (other_names vq))))))))
    fun turned (th, x, y) = notI (eq x y) (notE th (sym (assume (eq x y))))        (* from |- not y = x *)
    val unused_is_absent =                       (* q a set. a code without q has no q free *)
      let
        val sq = set_ vq
        fun no facts sets u = E.given (sq :: sets) (#not_free (MKTDSSideConditions.prover (facts @ sq :: sets)) vq u)
        val th = induction_over (other_names vq) (not_free vq)
          [leaf (fn h => no [turned (#2 (other_name h), vq, element h)] [set_of h] (variable (element h))),
           leaf (fn h => no [] [set_of h] (code_const (element h))),
           K.binary (fn (h1, p1) => fn (h2, p2) => no [p1, p2] [set_of h1, set_of h2] (code_app (element h1) (element h2))),
           K.binder (fn h => fn (h2, p2) => no [turned (#2 (other_name h), vq, element h), p2] [set_of h, set_of h2] (code_bind (element h) (element h2)))]
      in allSetI q th end

    (* ---- parameters ---- *)
    val first_parameter = List.foldl (fn (_, u) => sy "bit1" [u]) zero [1, 2, 3, 4, 5]
    val parameters = sy "parameters" []
    val () = define_form ("isParameterClosed", ["r"], conj (inr first_parameter) (all_in a vr (inr (sy "bit0" [va]))))
    val () = define_term ("parameters", [], class x (all r (imp (sy "isParameterClosed" [vr]) (mem vx vr))))
    val first_is_parameter = A.in_least (first_parameter, parameters) (is_set [] first_parameter) (fn (cs, _) => hd cs)
    fun next_parameter h = let val u = sy "bit0" [element h] in A.in_least (u, parameters) (is_set [set_of h] u) (fn (cs, lift) => allInE (List.last cs) (lift h)) end
    val parameters_are_names = K.least_induction ("isParameterClosed", parameters) (fn u => mem u names)
      [fn _ => S.name [] first_parameter, fn [(_, SOME h)] => A.name_bit0 h | _ => raise MKTDS "parameters"]

    (* ---- for each code there is a parameter that it does not use ----
       Numbers of trees serve as sizes: each parameter with a larger number than some tree t is not used. *)
    val below_ = O.below_
    val hc = N.hc
    val p0 = A.pa_zero
    fun is s t = E.shows (A.equal s t)
    fun closed_numbers hs = List.map E.closed_numeral hs
    val not_below_itself = given_consistency                    (* no tree is below itself *)
      let val h = assume (below_ vt vt)
      in allI t (notI (concl h) (O.with_below h (fn (p as (hm, _, _), q, (hl, e)) =>
        let
          val (vm, l') = (element hm, element hl)
          val hs = [E.closed_numeral hm, hl, E.closed_numeral (#1 q)]
          val e = move (fn w => is (A.plus vm (A.succ l')) w) (sym (O.same_number p q)) e
          val e = L.law_at N.plus_cancels hs [vm, A.succ l', p0] [L.chain hs [e, L.symmetric hs (L.law_at L.plus_zero hs [vm] [])]]
        in notE (open_def hc) (L.law_at N.succ_not_zero hs [l'] [e]) end))) end
    fun larger n = ex_in q parameters (ex_in k numerals (conj (has vq vk) (O.less vn vk)))
    val some_parameter_above = given_consistency                    (* all t in trees. some q in parameters has a larger number *)
      let
        fun p n = ex_in q parameters (ex_in k numerals (conj (has vq vk) (O.less n vk)))
        fun intro n (hq, hk, h, d) = exInI q (ex_in k numerals (conj (has vq vk) (O.less n vk))) hq (exInI k (conj (has (element hq) vk) (O.less n vk)) hk (andI2 h d))
        fun use th f = members (th, fn (hq, th) => members (th, fn (hk, th) => f (hq, hk, andE1 th, andE2 th)))
        fun tree_of h = allInE M.names_are_trees (allInE parameters_are_names h)
        fun some_below ts (s, t) = case O.below ts [] (s, t) of SOME th => th | NONE => raise MKTDS "parameters: no proof that a number is smaller"
        fun less_of n (hk, hl, e) = close_def_with [V "l"] (O.less n (element hk)) (exInI (V "l") (is (A.plus n (A.succ (Var (V "l")))) (element hk)) hl e)
        val base = O.with_below (some_below [] (zero, first_parameter)) (fn (p, (hk, h, _), (hl, e)) =>
          let val e = move (fn w => is (A.plus w (A.succ (element hl))) (element hk)) (O.same_number p O.number_0) e
          in intro p0 (first_is_parameter, hk, h, less_of p0 (hk, hl, e)) end)
        fun step (hn, ih) = use ih (fn (hq, hk, h, d) =>
          let val hq' = next_parameter hq
              val n = element hn
          in members (open_def d, fn (hl, e) => O.with_below (some_below [tree_of hq] (element hq, element hq')) (fn (p, (hk', h', _), (hl', e')) =>
               let
                 val e' = move (fn w => is (A.plus w (A.succ (element hl'))) (element hk')) (O.same_number p (hk, h, tree_of hq)) e'
                 val hs = [hl, hl'] @ closed_numbers [hn, hk, hk']
                 val r = A.plus (element hl) (element hl')
                 val whole = A.plus (A.plus n (A.succ (element hl))) (A.succ (element hl'))
                 val th = L.chain hs [L.calculate hs (A.plus (A.succ n) (A.succ r)) whole, L.rewritten hs [e] whole, e']
               in intro (A.succ n) (hq', hk', h', less_of (A.succ n) (hk', L.closed hs r, th)) end)) end)
        val every = E.numeral_induction (n, p) base step
        val ht = assume (mem vt trees)
      in allInI t trees (O.with_number ht (fn (hn, h, _) => use (allInE every hn) (fn (hq, hk, h', d) =>
           let val hs = closed_numbers [hn, hk]
           in exInI q (below_ vt vq) hq (O.below_by hs ((hn, h, ht), L.reflexive hs (element hn)) ((hk, h', tree_of hq), L.reflexive hs (element hk)) (open_def_with [V "l"] d)) end))) end
    val () = define_form ("isUnusedAbove", ["c", "t"], all_in q parameters (imp (below_ vt vq) (mem vc (without vq))))
    fun unused_above c t = sy "isUnusedAbove" [c, t]
    fun other_member hy no = let val (y, q) = case concl no of Node (_, _, [Node (_, _, [y, q])]) => (y, q) | _ => raise MKTDS "other_member"
                             in A.into_class (y, other_names q) (set_of hy) (fn goal => by [hy, no] goal) end
    val codes_have_bounds = given_consistency                       (* all c in codes. some t in trees: c uses no parameter above t *)
      let
        fun claim c = ex_in t trees (unused_above c vt)
        val hq = assume (mem vq parameters)
        fun give c ht f = exInI t (unused_above c vt) ht (close_def_with [q] (unused_above c (element ht)) (allInI q parameters
          (let val h = assume (below_ (element ht) vq) in impI (concl h) (f h) end)))
        fun name_apart hy h =                     (* y below q: y in other_names(q) *)
          let val y = element hy
          in other_member hy (notI (eq y vq) (notE (allE vq not_below_itself) (move (fn w => below_ w vq) (assume (eq y vq)) h))) end
        fun name_tree hy = allInE M.names_are_trees hy
        fun later part (h1, h2) h = impEs (at_with [] [element (if part = 1 then h1 else h2), pair (element h1) (element h2), vq] O.below_is_transitive)
          [allInE (allInE (if part = 1 then O.first_part_is_below else O.second_part_is_below) h1) h2, h]
        fun used u h = impE (allInE (open_def u) hq) h
        val clause = over_clause (other_names vq)
      in K.code_induction claim
        [leaf (fn hy => give (variable (element hy)) (name_tree hy) (fn h => clause 0 (variable (element hy)) [name_apart hy h])),
         leaf (fn hy => give (code_const (element hy)) (name_tree hy) (fn _ => clause 1 (code_const (element hy)) [hy])),
         K.binary (fn (ha, p1) => fn (hb, p2) => members (p1, fn (h1, u1) => members (p2, fn (h2, u2) =>
           let val c = code_app (element ha) (element hb)
           in give c (M.tree [h1, h2] (pair (element h1) (element h2))) (fn h => clause 2 c [used u1 (later 1 (h1, h2) h), used u2 (later 2 (h1, h2) h)]) end))),
         K.binder (fn hy => fn (ha, p1) => members (p1, fn (h2, u2) =>
           let val c = code_bind (element hy) (element ha)
               val h1 = name_tree hy
           in give c (M.tree [h1, h2] (pair (element h1) (element h2))) (fn h => clause 3 c [name_apart hy (later 1 (h1, h2) h), used u2 (later 2 (h1, h2) h)]) end))] end
    (* k gets, for codes with the theorems hs, |- p in parameters and |- c in codes_over(other_names(p)) for each *)
    fun with_fresh hs k =
      let
        fun go [] ht us = members (allInE some_parameter_above ht, fn (hq, h) => k (hq, List.map (fn f => f hq h) (List.rev us)))
          | go (hc :: more) ht us = members (allInE codes_have_bounds hc, fn (h1, u) =>
              let
                val both = M.tree [ht, h1] (pair (element ht) (element h1))
                fun up part hq h = impEs (at_with [] [element (if part = 1 then ht else h1), element both, element hq] O.below_is_transitive)
                  [allInE (allInE (if part = 1 then O.first_part_is_below else O.second_part_is_below) ht) h1, h]
              in go more both ((fn hq => fn h => impE (allInE (open_def u) hq) (up 2 hq h)) :: List.map (fn f => fn hq => fn h => f hq (up 1 hq h)) us) end)
      in go hs (M.tree [] zero) [] end

    (* ---- a variable with an unused name q can be put for y, and back ---- *)
    val unused_names_can_be_put =
      let
        val (hq, sy_) = (assume (mem vq names), set_ vy)
        val sq = set_of hq
        val (y_, q_) = (variable vy, variable vq)
        fun body c e = conj (sub_ e c vy q_) (sub_ c e vq y_)
        fun claim c = ex e (body c ve)
        fun put facts subs sets y t c = E.given (sq :: sy_ :: sets) (SP.substitution_theorem_with (facts, subs) (sq :: sy_ :: sets) y t c)
        fun result h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "result"
        fun make facts subs1 subs2 sets c =
          let val h1 = put facts subs1 sets vy q_ c
              val h2 = put facts subs2 sets vq y_ (result h1)
          in exI e (body c ve) (result h1) (andI2 h1 h2) end
        fun apart hy = let val th = #2 (other_name hy) in [th, turned (th, vq, element hy)] end
        fun by_name (u : expr) f = orE2 (by [] (disj (eq vy u) (neg (eq vy u)))) (f true (assume (eq vy u))) (f false (assume (neg (eq vy u))))
        fun absent sets facts u = E.given (sq :: sy_ :: sets) (#not_free (MKTDSSideConditions.prover (facts @ sq :: sy_ :: sets)) vq u)
      in allSetI y (allInI q names (induction_over (other_names vq) claim
        [leaf (fn hu =>
           let val (u, sets) = (element hu, [set_of hu])
           in by_name u (fn true => (fn e => move (claim o variable) e (make [] [] [] [] y_))
                          | false => (fn no => make (no :: turned (no, u, vy) :: apart hu) [] [] sets (variable u))) end),
         leaf (fn hu => make [] [] [] [set_of hu] (code_const (element hu))),
         K.binary (fn (ha, p1) => fn (hb, p2) => obtain p1 (fn (_, h1) => obtain p2 (fn (_, h2) =>
           let val (a1, b1, a2, b2) = (andE1 h1, andE2 h1, andE1 h2, andE2 h2)
           in make [] [a1, a2] [b1, b2] ([set_of ha, set_of hb] @ List.map (fn h => hd (parts 3 (open_def h))) [a1, a2]) (code_app (element ha) (element hb)) end))),
         K.binder (fn hu => fn (ha, p1) => obtain p1 (fn (_, h1) =>
           let
             val (u, a) = (element hu, element ha)
             val sets = [set_of hu, set_of ha]
             val no_q = allInE (at_with [sq] [vq] unused_is_absent) ha
           in by_name u (fn true => (fn e => move (fn w => claim (code_bind w a)) e
                              (let val back = move (fn w => neg (eq w vq)) (sym e) (#2 (other_name hu))
                               in make [no_q, back, turned (back, vq, vy)] [] [] sets (code_bind vy a) end))
                          | false => (fn no => make (no :: turned (no, u, vy) :: apart hu) [andE1 h1] [andE2 h1] (hd (parts 3 (open_def (andE1 h1))) :: sets) (code_bind u a))) end))])) end
  end
end;
