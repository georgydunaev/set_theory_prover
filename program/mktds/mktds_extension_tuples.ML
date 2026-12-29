(* program/mktds/mktds_extension_tuples.ML: PA decides for each numeral if it is the number of a tuple. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   A formula c with the only free variable n_ is used as a predicate: code_for_term(c, t) says it of the term t. *)
use "mktds/mktds_extension_named.ML";
structure MKTDSExtensionTuples =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    val (m, t, s, x) = (V "m", V "t", V "s", V "x")
    val [vm, vt, vs, vx] = List.map Var [m, t, s, x]
    val [hm, ht, hs_, hx] = List.map point_of [vm, vt, vs, vx]
    val [xx, xy, _, _, _, _] = List.map v rule_names
    val [n1, n2, _, _, _, _] = rule_names
    val (equal, plus, times, succ) = (A.equal, A.plus, A.times, A.succ)
    val xn = v bound_name
    fun pair_ a b = R.point_pair a b
  in
    (* ---- predicates ---- *)
    (* given: |- names are absent from parts of the formula c, as absent_in takes them *)
    type predicate = {code : expr, plain : thm, tree : thm, point : expr, known : expr -> expr * thm * thm}
    fun predicate_of given_ c : predicate =
      let val plain = R.over [] c
          val tree = allInE M.codes_are_trees (R.plain_is_code plain)
          val is_tree_ = truth [tree] ("says_tree", [c]) []
          val point_ = tree_point c
          val table = ref [] : (expr * thm) list ref
          fun absent_ x = case List.find (fn (y, _) => y = x) (!table) of
              SOME (_, th) => th
            | NONE => (case List.find (fn y => name_point y = x) (rule_names @ [seventh_name]) of
                  SOME y => let val th = truth [tree] ("says_absent", [y, c]) [absent_in (given_ y) y c] in (table := (x, th) :: !table; th) end
                | NONE => raise MKTDS "predicate_of: another name")
      in {code = c, plain = plain, tree = tree, point = point_, known = fn x => (point_, absent_ x, is_tree_)} end
    fun define_predicate given_ (name, c) = (define_term (name, [], c); constructors := !constructors @ [name]; predicate_of given_ (sy name []))
    (* a symbol for what the predicate says of the number n. [WHY] The reading of the predicate in any environment is an instance of one theorem;
       name_reading would go through its formula each time. *)
    fun name_predicate (p : predicate) symbol_ =
      let
        val f = (case #code p of Node (f, _, _) => f | _ => raise MKTDS "name_predicate")
        val (vs, hs, hn) = (Var (V "s"), assume (R.assignment (Var (V "s"))), point_of (Var (V "n")))
        val e = assume (eq (MKTDSArithmeticModel.row vs bound_name) (element hn))
        val th = R.reading {hs = hs, values = [(bound_name, (e, hn))], depth = 0} (#code p)
        val () = define_form (symbol_, ["h", "n"], #2 (F.sides th))
        val u = sy symbol_ [vh_, element hn]
        val general = all_points [V "n"] (allI (V "s") (impIs [concl hs, concl e] (F.iff_trans th (with_symbol u (#2 (F.sides th))))))
      in R.atoms := (f, fn env : R.environment => fn _ =>
           let val (e, h) = R.value_in env bound_name
           in impEs (allE (R.assignment_name (#hs env)) (at_points general [h])) [#hs env, e] end) :: !R.atoms end
    val truth_predicate = predicate_of (fn _ => step_facts) T
    fun of_term (p : predicate) t = sy "code_for_term" [#code p, t]                    (* the formula *)
    fun of_point (p : predicate) t = symbol "code_for_term" [#point p, t]              (* its number *)
    (* |- c is provable, for a theorem c of PA about these predicates. pattern: for each "a" a quantifier "for all", for each "i" a premise. prove gets
       the points, the premises, and what is to be shown. *)
    fun theorem_about ps (pattern, c) prove =
      let
        fun go [] hs es q = prove (List.rev hs, List.rev es) q
          | go (#"a" :: more) hs es (Node (_, [x], [_, p])) = let val z = fresh () in allInI z points (go more (point_of (Var z) :: hs) es (put [] (Var z) x p)) end
          | go (#"i" :: more) hs es (Node (_, _, [p, q])) = impI p (go more hs (assume p :: es) q)
          | go _ _ _ _ = raise MKTDS "theorem_about: another form"
        val (hc, th) = by_points c (go (String.explode pattern) [] [])
        val tc = allInE M.codes_are_trees (R.plain_is_code hc)
      in move provable_point (point_of_tree_term (List.map #tree ps) (element hc)) (impE (allInE theorem_is_provable tc) th) end
    fun instance_about ps hs th qs = at_terms (List.map (tree_point_in o #tree) ps @ hs) (fn x => List.map (fn p : predicate => #known p x) ps) th qs
    fun detached_about ps hs th ths = detached (List.map (tree_point_in o #tree) ps @ hs) th ths
    (* ps: the predicates in th; qs: |- names, for its variables; ths: the premises are provable *)
    fun follow ps hs th qs ths =
      let val hs = List.map (point hs o #1 o named_parts) qs @ hs
      in detached_about ps hs (instance_about ps hs th (List.map (named_term hs) qs)) ths end
    (* "for all z, if z = x, p" at the point x *)
    fun said h hx = impE (allInE h hx) (refl (element hx))
    (* names of one number: what is provable of one is provable of the other *)
    fun change_lemma (p : predicate) =
      let val th = theorem_about [p] ("aaiiai", code_all_ [n1, n2] (oimp (equal xx xy) (oimp (of_term p xx) (of_term p xy))))
                     (fn ([_, _, hz], [e, h, e']) => (fn _ => impE (allInE h hz) (trans e' (sym e))) | _ => raise MKTDS "change_lemma")
          val hs = [ht, hs_, hx]
          val (h1, h2, h) = (assume (named vt vx), assume (named vs vx), assume (provable_point (of_point p vt)))
      in all_points [t, s, x] (impIs [concl h1, concl h2, concl h]
           (follow [p] hs th [h1, h2] [impEs (at_points same_value_is_proved [ht, hs_, hx]) [h1, h2], h])) end

    (* ---- pairs, and the numbers between them ----
       With k = a + b the pair of a and b is k * k + a + 2. The numbers from k * k + k + 3 to k * k + 2 * k + 2 are no pairs; number_between lists them. *)
    fun between_code s t = let val k = succ (plus s t) in succ (succ (plus (plus (times k k) k) (succ s))) end
    val () = define_term ("number_between", ["a", "b"], between_code va vb)
    val () = constructors := !constructors @ ["number_between"]
    fun code_between s t = sy "number_between" [s, t]
    val _ = R.reading (R.environment_of [(F.n_, ht), (F.y_, hx)]) (equal (code_between xn xy) xn)        (* makes the symbol point_between *)
    fun between a b = symbol "between" [a, b]
    fun opened_ u = unfold [] u
    val [a, b, a', b'] = List.map V ["a", "b", "a'", "b'"]
    val [va, vb, va', vb'] = List.map Var [a, b, a', b']
    val [ha, hb, ha', hb'] = List.map (point_of o Var) [a, b, a', b']
    fun core a b = sum (product (sum a b) (sum a b)) a
    fun core' a b = let val k = next (sum a b) in sum (sum (product k k) k) (next a) end
    fun some_two f u = ex_in a points (ex_in b points (eq u (f va vb)))
    fun two_intro f u (h1, h2) e = exInI a (ex_in b points (eq u (f va vb))) h1 (exInI b (eq u (f (element h1) vb)) h2 e)
    fun with_two th use = members (th, fn (h1, th) => members (th, fn (h2, e) => use (h1, h2, e)))
    val cores =
      let
        fun own i = disj (some_two core i) (some_two core' i)
        fun first i hs e = orI1 (some_two core' i) (two_intro core i hs e)
        fun second i hs e = orI2 (some_two core i) (two_intro core' i hs e)
        fun e_core s t = plus (times (plus s t) (plus s t)) s
        fun e_core' s t = let val k = succ (plus s t) in plus (plus (times k k) k) (succ s) end
        fun some f = R.exists n1 (R.exists n2 (equal xn (f xx xy)))
        fun follows hs i e v = combine hs [(one_, e)] (next i, v)
      in number_induction (sy "code_or" [some e_core, some e_core']) own
           (first zero_ (zero_point, zero_point) (ring [] zero_ (core zero_ zero_)))
           (fn (hi, ih) =>
              let val i = element hi val i' = next i
                  val (p, q) = (case own i of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "cores")
              in orE2 ih
                (with_two (assume p) (fn (h1, h2, e) => with_cases h2
                  (fn z => let val e = move (fn w => eq i (core (element h1) w)) z e in with_cases h1
                     (fn z => let val e = move (fn w => eq i (core w zero_)) z e in first i' (zero_point, point [] one_) (follows [hi] i e (core zero_ one_)) end)
                     (fn (h3, z) => let val e = move (fn w => eq i (core w zero_)) z e in second i' (zero_point, h3) (follows [hi, h3] i e (core' zero_ (element h3))) end) end)
                  (fn (h3, z) => let val e = move (fn w => eq i (core (element h1) w)) z e
                     in first i' (point [h1] (next (element h1)), h3) (follows [hi, h1, h3] i e (core (next (element h1)) (element h3))) end)))
                (with_two (assume q) (fn (h1, h2, e) => with_cases h2
                  (fn z => let val e = move (fn w => eq i (core' (element h1) w)) z e val w = next (next (element h1))
                     in first i' (zero_point, point [h1] w) (follows [hi, h1] i e (core zero_ w)) end)
                  (fn (h3, z) => let val e = move (fn w => eq i (core' (element h1) w)) z e
                     in second i' (point [h1] (next (element h1)), h3) (follows [hi, h1, h3] i e (core' (next (element h1)) (element h3))) end))) end) end
    fun cong_next e = case concl e of Node (_, _, [s, _]) => move (fn w => eq (next s) (next w)) e (refl (next s)) | _ => raise MKTDS "cong_next"
    val number_forms =       (* goal by m = 0, m = 1, m = pair(a, b) or m = between(a, b) *)
      fn hm => fn case0 => fn case1 => fn case2 => fn case3 =>
        with_cases hm case0 (fn (h1, e1) => with_cases h1 (fn z => case1 (trans e1 (cong_next z))) (fn (hi, e2) =>
          let val i = element hi
              val th = allInE cores hi
              val (p, q) = (case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "number_forms")
              fun whole f (h1, h2, e) = trans e1 (trans (cong_next e2) (trans (cong_next (cong_next e)) (sym (opened_ (f (element h1) (element h2))))))
          in orE2 th (with_two (assume p) (fn (h1, h2, e) => case2 (h1, h2, whole pair_ (h1, h2, e))))
               (with_two (assume q) (fn (h1, h2, e) => case3 (h1, h2, whole between (h1, h2, e)))) end))
    val between_is_no_pair =
      let val e = assume (eq (pair_ va' vb') (between va vb))
          val e1 = trans (sym (opened_ (pair_ va' vb'))) (trans e (opened_ (between va vb)))
          val (s, k) = (sum va' vb', next (sum va vb))
          val hs = [ha, hb, ha', hb']
          val th = by_order (point hs s, point hs k)
            (fn h => with_most h (fn (hj, e2) => let val j = element hj val p = sum s j in
               absurd (bot ()) (hj :: hs) [(one_, sym e1), (sum (sum k p) one_, e2)]
                 (sum (product (next one_) (product s j)) (sum (product j j) (sum vb' (sum j va)))) end))
            (fn h => with_most h (fn (hj, e2) => let val j = element hj val p = sum (next k) j in
               absurd (bot ()) (hj :: hs) [(one_, e1), (sum s p, e2)]
                 (sum (sum vb va') (sum (product j j) (product (next one_) (product j (next k))))) end))
      in all_points [a, b, a', b'] (notI (concl e) th) end

    (* ---- tuples ----
       The tuple of u1, ..., uj is the pair of u1 and the tuple of the others; j is 2 to 6. *)
    fun nested f [u] = u | nested f (u :: us) = f u (nested f us) | nested _ [] = raise MKTDS "nested"
    val code_tuple = nested F.pa_pair
    val number_tuple = nested pair_
    fun term_tuple us = nested (fn s => fn t => symbol "pa_pair" [s, t]) us
    val tuple_names = List.map (fn i => V ("u" ^ Int.toString i)) [1, 2, 3, 4, 5, 6]
    fun some_tuple j m = let val us = List.take (tuple_names, j) in List.foldr (fn (u, p) => ex_in u points p) (eq m (number_tuple (List.map Var us))) us end
    fun tuple_intro m hs e =
      let fun go _ [] = e
            | go (Node (_, [u], [_, p])) (h :: hs) = exInI u p h (go (put [] (element h) u p) hs)
            | go _ _ = raise MKTDS "tuple_intro"
      in go (some_tuple (length hs) m) hs end
    fun with_tuple j th use = let fun go 0 hs th = use (List.rev hs, th) | go j hs th = members (th, fn (h, th) => go (j - 1) (h :: hs) th) in go j [] th end
    (* no_tuple j: n_ is the tuple of no j numbers *)
    val no_tuples = List.map (fn j =>
      let val xs = List.take (rule_names, j)
      in (j, define_predicate (fn _ => []) ("code_no_tuple_" ^ Int.toString j, code_all_ xs (oneg (equal xn (code_tuple (List.map v xs)))))) end) [2, 3, 4, 5, 6]
    fun no_tuple j = #2 (valOf (List.find (fn (i, _) => i = j) no_tuples)) handle Option => raise MKTDS "no_tuple"
    fun refute q f = case q of Node ("Not", _, [e]) => notI e (f (assume e)) | _ => raise MKTDS "refute"
    val all_ = fn j => String.implode (List.tabulate (j, fn _ => #"a"))
    val no_pair = no_tuple 2
    val zero_is_no_pair = theorem_about [no_pair] ("aiaa", of_term no_pair A.pa_zero)
          (fn ([_, h1, h2], [e]) => (fn q => refute q (fn e' => notE (andE1 (at_points pair_is_not_small [h1, h2])) (trans (sym e') e))) | _ => raise MKTDS "")
    val one_is_no_pair = theorem_about [no_pair] ("aiaa", of_term no_pair (succ A.pa_zero))
          (fn ([_, h1, h2], [e]) => (fn q => refute q (fn e' => notE (andE2 (at_points pair_is_not_small [h1, h2])) (trans (sym e') e))) | _ => raise MKTDS "")
    val between_is_refuted = theorem_about [no_pair] ("aaaiaa", code_all_ [n1, n2] (of_term no_pair (code_between xx xy)))
          (fn ([h1, h2, _, h3, h4], [e]) => (fn q => refute q (fn e' => notE (at_points between_is_no_pair [h1, h2, h3, h4]) (trans (sym e') e))) | _ => raise MKTDS "")
    fun decided j m t = disj (some_tuple j m) (provable_point (of_point (no_tuple j) t))
    fun decision j prove = all_points [m, t] (let val h = assume (named vt vm) val goal = decided j vm vt
          in impI (concl h) (case goal of Node (_, _, [p, q]) => prove (h, p, q) | _ => raise MKTDS "decision") end)
    fun numeral_of hs u use = (* use gets |- q in points and |- q is a name of the point u *)
      members (at_points numerals_exist [point hs u], fn (hq, k) => use (hq, name_of_numeral [hq, point hs u] k))
    fun use_lemma th hs us ths = impEs (at_points th (List.map (point hs) us)) ths
    val changes = List.map (fn (j, p) => (j, change_lemma p)) no_tuples
    fun change j hs (h1, h2) th = (* |- what no_tuple j says of the name h2, from what it says of the name h1 *)
      let val ((t, x), (s, _)) = (named_parts h1, named_parts h2)
      in use_lemma (#2 (valOf (List.find (fn (i, _) => i = j) changes))) hs [t, s, x] [h1, h2, th] end
    val pairs_are_decided = decision 2 (fn (h, p, q) =>
      let val hs = [hm, ht]
          fun out (h1, e) th = orI2 p (change 2 hs (move (named (#1 (named_parts h1))) (sym e) h1, h) th)
      in number_forms hm (fn e => out (zero_is_named, e) zero_is_no_pair) (fn e => out (name_by [] [] (next_point n0, one_), e) one_is_no_pair)
           (fn (h1, h2, e) => orI1 q (tuple_intro vm [h1, h2] e))
           (fn (h1, h2, e) => numeral_of [h1] (element h1) (fn (hq, k1) => numeral_of [h2] (element h2) (fn (hr, k2) =>
              let val hs = [h1, h2, hq, hr] @ hs
                  val u = symbol "number_between" [element hq, element hr]
              in orI2 p (change 2 hs (move (named u) (sym e) (name_by hs [k1, k2] (u, between (element h1) (element h2))), h) (follow [no_pair] hs between_is_refuted [k1, k2] [])) end))) end)
    fun next_decision (j, before_) =
      let
        val (this, smaller) = (no_tuple j, no_tuple (j - 1))
        val not_pair = theorem_about [no_pair, this] ("aiai" ^ all_ j, code_all_ [n1] (oimp (of_term no_pair xx) (of_term this xx)))
              (fn (_ :: hz :: us, [h, e]) => (fn q => refute q (fn e' =>
                 notE (at_points (impE (allInE h hz) e) [hd us, point us (number_tuple (List.map element (tl us)))]) e')) | _ => raise MKTDS "")
        val not_second = theorem_about [smaller, this] ("aaiai" ^ all_ j, code_all_ [n1, n2] (oimp (of_term smaller xy) (of_term this (F.pa_pair xx xy))))
              (fn (h1 :: h2 :: _ :: us, [h, e]) => (fn q => refute q (fn e' =>
                 let val rest = point us (number_tuple (List.map element (tl us)))
                     val both = impE (at_points pair_is_injective [h1, h2, hd us, rest]) (trans (sym e) e')
                 in notE (at_points (said h h2) (tl us)) (andE2 both) end)) | _ => raise MKTDS "")
        val th = decision j (fn (h, p, q) =>
          let val hs = [hm, ht]
              val pair_case = (case concl (use_lemma pairs_are_decided hs [vm, vt] [h]) of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "next_decision")
          in orE2 (use_lemma pairs_are_decided hs [vm, vt] [h])
               (with_tuple 2 (assume (#1 pair_case)) (fn ([h1, h2], e) => numeral_of [h1] (element h1) (fn (hq, k1) => numeral_of [h2] (element h2) (fn (hr, k2) =>
                  let val hs = [h1, h2, hq, hr] @ hs
                      val some = use_lemma before_ hs [element h2, element hr] [k2]
                      val (p', q') = (case concl some of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "next_decision")
                      val u = term_tuple [element hq, element hr]
                  in orE2 some (with_tuple (j - 1) (assume p') (fn (us, e') => orI1 q (tuple_intro vm (h1 :: us) (trans e (move (fn w => eq (pair_ (element h1) (element h2)) (pair_ (element h1) w)) e' (refl (pair_ (element h1) (element h2))))))))
                       (orI2 p (change j hs (move (named u) (sym e) (name_by hs [k1, k2] (u, pair_ (element h1) (element h2))), h) (follow [smaller, this] hs not_second [k1, k2] [assume q']))) end)) | _ => raise MKTDS ""))
               (orI2 p (follow [no_pair, this] hs not_pair [h] [assume (#2 pair_case)])) end)
      in th end
    val tuples_are_decided = List.foldl next_decision pairs_are_decided [3, 4, 5, 6]        (* all m t. t is a name of m --> m is a tuple of 6, or PA proves that t is none *)
  end
end;
