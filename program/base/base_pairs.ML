(* program/base/base_pairs.ML: equality, subsets, unordered and ordered pairs in BASE.
   Load after base_prover.ML. Untrusted: every theorem is a value of BaseKernel.thm.

   BASE has no axiom of separation or pairing. Both are theorems here: a subclass of a set x is in a
   universe that contains x (tarski), and {a, b} is the image of {0, {0}} under a class of two
   pairs (replacement); {0, a} and {{0}, b} are sets because a universe of a contains 0 and {0}.

   A theorem is a sequent without hypotheses; BasePairs.theorems holds the kernel theorems. *)
structure BasePairs =
struct
  local
    open BaseLanguage BaseTableau
    infix 1 |>
    fun x |> f = f x
    structure D = BaseTrees
    val (a, b, c, d, f, u, x, y, z) = (v "a", v "b", v "c", v "d", v "f", v "u", v "x", v "y", v "z")
    fun all_list xs p = List.foldr (fn (x, p) => all x p) p xs
    fun conj_list ps = case List.rev ps of [] => neg Bot | q :: qs => List.foldl (fn (p, q) => conj p q) q qs
    fun assume_all ps = List.map D.assume ps
  in
    val ext = D.axiom "extensionality"
    (* equal classes have the same elements *)
    val eq_mem =
      let val h = D.assume (eq a b)
          val p = iff (mem x a) (mem x (v "m"))
      in D.allI "a" (D.allI "b" (D.impI (eq a b) (D.allI "x" (D.subst "m" p h (by [] [] (iff (mem x a) (mem x a))))))) end
    (* a member of a class is a set *)
    val mem_set = by [] [] (all "x" (all "y" (Imp (mem x y, set x))))

    (* exists_then x p th: from  H |- ex x. p  and  K |- q  (q without x) infer  H, K - p |- q *)
    fun exists_then x p ex_th body = D.exE x p ex_th body

    (* A set x is an element of a set u that is transitive, contains the subclasses of its
       elements, the power class of each element and {s, t} for its elements s, t, and contains 0. *)
    val uni = conj_list [set u, mem x u, use_abbr transitive [u], use_abbr hereditary [u],
                         use_abbr powerful [u], use_abbr pairful [u], mem empty u]
    val universe_for_set =
      let
        val cu = conj (mem x u) (use_abbr class_universe [u])
        val h = D.assume (conj (set u) cu)
        val parts = D.conjE2 (D.conjE2 h)
        val omega_in = D.conjE1 parts
        val t = D.conjE1 (D.conjE2 parts)
        val he = D.conjE1 (D.conjE2 (D.conjE2 parts))
        val po = D.conjE1 (D.conjE2 (D.conjE2 (D.conjE2 parts)))
        val pa = D.conjE2 (D.conjE2 (D.conjE2 (D.conjE2 (D.conjE2 parts))))
        val sub0 = by [] [] (sub empty omega)
        val zero = D.impE (D.allE empty (D.impE (D.allE omega he) omega_in)) sub0
        val all_parts = List.foldr (fn (p, NONE) => SOME p | (p, SOME q) => SOME (D.conjI p q)) NONE
                          [D.conjE1 h, D.conjE1 (D.conjE2 h), t, he, po, pa, zero]
        val exists = D.impE (D.allE x (D.axiom "tarski")) (D.assume (set x))
      in D.allI "x" (D.impI (set x) (D.exE "u" (conj (set u) cu) exists (D.exI "u" uni u (Option.valOf all_parts)))) end
    (* for a goal without u:  Set x |- goal  from a proof of the goal from the parts of uni *)
    fun with_universe t proof =
      let
        val uni_t = subst [("x", t)] uni
        fun split th = case D.concl th of
            Imp (Imp (_, Imp (_, Bot)), Bot) => (D.conjE1 th :: split (D.conjE2 th) handle BASE _ => [th])
          | _ => [th]
        fun take 0 th = [th] | take n th = D.conjE1 th :: take (n - 1) (D.conjE2 th)
      in D.exE "u" uni_t (D.impE (D.allE t universe_for_set) (D.assume (set t))) (proof (take 6 (D.assume uni_t))) end

    (* separation: a subclass of a set is a set *)
    val subclass_set =
      D.allI "x" (D.impI (set x) (D.allI "y"
        (with_universe x (fn parts => by [] [List.nth (parts, 1), List.nth (parts, 3)] (Imp (sub y x, set y))))))
    (* some set exists, it has the subclass 0, and tarski puts 0 in a universe, which contains omega *)
    val empty_is_set =
      let val zero = by [empty_def] [subclass_set, by [] [] (all "x" (sub empty x))] (all "x" (Imp (set x, set empty)))
      in D.exE "x" (set x) (D.axiom "set_exists") (D.impE (D.allE x zero) (D.assume (set x))) end
    val omega_is_set =
      let
        val cu = conj (mem empty u) (use_abbr class_universe [u])
        val omega_in = D.conjE1 (D.conjE2 (D.conjE2 (D.assume (conj (set u) cu))))
      in D.exE "u" (conj (set u) cu) (D.impE (D.allE empty (D.axiom "tarski")) empty_is_set)
           (D.exI "y" (mem omega (v "y")) u omega_in) end

    val power_set =
      with_universe x (fn p => by [power_def] [List.nth (p, 1), List.nth (p, 4)] (set (power x)))
    val power_set = D.allI "x" (D.impI (set x) power_set)
    val singleton_set =
      D.allI "x" (D.impI (set x) (with_universe x (fn p => by [upair_def] [List.nth (p, 1), List.nth (p, 5)] (set (singleton x)))))

    val zero = empty
    val one = singleton empty
    (* instances of a theorem ALL x1 ... xn. p *)
    fun at ts th = List.foldl (fn (t, th) => D.allE t th) th ts
    (* x1 ... xn sets imply p *)
    fun sets xs p = all_list xs (Imp (conj_list (List.map (set o v) xs), p))

    val zero_pairs =
      D.allI "a" (D.impI (set a) (with_universe a (fn p =>
        let
          val (pa, z0, a_in) = (List.nth (p, 5), List.nth (p, 6), List.nth (p, 1))
          fun pr s t hs ht = D.impE (D.allE t (D.impE (D.allE s pa) hs)) ht
          val one_in = pr empty empty z0 z0
          val (za, zb) = (pr empty a z0 a_in, pr one a one_in a_in)
          val (pz, po) = (pr one (upair empty a) one_in za, pr (singleton one) (upair one a) (pr one one one_in one_in) zb)
          fun is_s t m = D.exI "y" (mem t y) u m
          val parts = [is_s empty z0, is_s one one_in, is_s (upair empty one) (pr empty one z0 one_in), is_s (upair empty a) za,
                       is_s (upair one a) zb, is_s (pair empty a) pz, is_s (pair one a) po]
        in case List.rev parts of q :: qs => List.foldl (fn (p, q) => D.conjI p q) q qs | [] => raise Empty end)))

    (* what {A, B} = {C, D} says about its elements *)
    val upair_eq =
      let
        val h = eq (upair a b) (upair c d)
      in
        all_list ["a", "b", "c", "d"] (Imp (h, conj_list
          [Imp (set a, disj (eq a c) (eq a d)), Imp (set b, disj (eq b c) (eq b d)),
           Imp (set c, disj (eq c a) (eq c b)), Imp (set d, disj (eq d a) (eq d b))]))
        |> (fn goal => by [] [eq_mem] goal)
      end

    (* The first components are equal, and the second ones if the unordered pairs are sets; stated
       with names for the four unordered pairs. *)
    val pair_parts =
      let
        val (p, q, r, t) = (v "p", v "q", v "r", v "t")
        fun is_pair p a b = all "x" (iff (mem x p) (conj (set x) (disj (eq x a) (eq x b))))
        val hyp = [set a, set b, set c, set d, set p, set q, set r, set t,
                   is_pair p a a, is_pair q a b, is_pair r c c, is_pair t c d,
                   disj (eq p r) (eq p t), disj (eq q r) (eq q t), disj (eq r p) (eq r q), disj (eq t p) (eq t q)]
        val h = assume_all hyp
        fun use_ is = List.map (fn i => List.nth (h, i)) is
        val first = by [] (use_ [0, 2, 8, 10, 11, 12]) (eq a c)
        val a_is_c = D.assume (eq a c)
        fun second_if is p goal = D.impE (D.impI (eq a c) (by [] (a_is_c :: use_ is) (Imp (p, goal)))) first
        val second_1 = second_if [1, 3, 9, 11] (eq q t) (eq b d)
        val second_2 = second_if [1, 9, 10] (eq q r) (eq b a)
        val second_3 = second_if [3, 8, 11] (eq t p) (eq d a)
        val second = by [] ([second_1, second_2, second_3] @ use_ [13, 15]) (eq b d)
      in (hyp, D.conjI first second) end

    (* the lemma for the pairs themselves: sets a, b, c, d whose unordered pairs are sets *)
    val pair_inj_if_sets =
      let
        val (hyp, th) = pair_parts
        val closed = List.foldr (fn (p, th) => D.impI p th) th hyp
        val closed = List.foldr (fn (x, th) => D.allI x th) closed ["a", "b", "c", "d", "p", "q", "r", "t"]
        val ts = [a, b, c, d, singleton a, upair a b, singleton c, upair c d]
        fun members s t = by [] [] (all "x" (iff (mem x (upair s t)) (conj (set x) (disj (eq x s) (eq x t)))))
        val h = eq (pair a b) (pair c d)
        val abcd = [set a, set b, set c, set d, set (singleton a), set (upair a b), set (singleton c), set (upair c d)]
        val four = D.impE (at [singleton a, upair a b, singleton c, upair c d] upair_eq) (D.assume h)
        fun nth_part 0 th = D.conjE1 th | nth_part n th = nth_part (n - 1) (D.conjE2 th)
        fun discharge th (p :: ps) = discharge (D.impE th p) ps | discharge th [] = th
        val sets_ = assume_all abcd
        val cases = [D.impE (nth_part 0 four) (List.nth (sets_, 4)), D.impE (nth_part 1 four) (List.nth (sets_, 5)),
                     D.impE (nth_part 2 four) (List.nth (sets_, 6)), D.impE (D.conjE2 (D.conjE2 (D.conjE2 four))) (List.nth (sets_, 7))]
        val th = discharge (at ts closed) (sets_ @ [members a a, members a b, members c c, members c d] @ cases)
      in List.foldr (fn (x, th) => D.allI x th) (List.foldr (fn (p, th) => D.impI p th) th (abcd @ [h])) ["a", "b", "c", "d"] end

    (* th  proves  p1 --> (p2 --> ... goal);  the pi are proved by the sequents *)
    fun discharge th = List.foldl (fn (p, th) => D.impE th p) th
    fun part 0 th = D.conjE1 th | part n th = part (n - 1) (D.conjE2 th)
    (* z0: a set exists, so 0 and {0} are different sets *)
    val one_not_zero =
      by [] [at [empty, one] eq_mem, by [] [] (Imp (set empty, mem empty one))] (Imp (set empty, neg (eq empty one)))

    (* equal pairs of sets have equal first components, whatever the second ones are *)
    val first_eq =
      let
        val h = eq (pair a b) (pair c d)
        val three = D.impE (part 2 (D.impE (at [singleton a, upair a b, singleton c, upair c d] upair_eq) (D.assume h)))
                           (D.assume (set (singleton c)))
        val use = by [] [three, D.assume (set a), at [singleton c, singleton a] eq_mem, at [singleton c, upair a b] eq_mem] (eq a c)
      in List.foldr (fn (x, th) => D.allI x th)
           (D.impI (set a) (D.impI (set (singleton c)) (D.impI h use))) ["a", "b", "c", "d"] end

    (* Pairing. f = {(0, a), ({0}, b)} maps {0, {0}} onto {a, b}. *)
    val upair_set =
      let
        val (ha, hb) = (D.assume (set a), D.assume (set b))
        val (za, zb) = (D.impE (at [a] zero_pairs) ha, D.impE (at [b] zero_pairs) hb)
        val (set0, set1, set01) = (part 0 za, part 1 za, part 2 za)
        val (pa, pb) = (part 5 za, D.conjE2 (D.conjE2 (D.conjE2 (D.conjE2 (D.conjE2 (D.conjE2 zb))))))
        val body = disj (eq z (pair zero a)) (eq z (pair one b))
        val f = class "z" body
        val one_set = fn t => fn h => D.impE (at [t] singleton_set) h
        (* (x, y) = (n, e) with n = 0 or {0} gives x = n and y = e *)
        fun equal n e n_set e_set index =
          let
            val h = eq (pair x y) (pair n e)
            val x_is = discharge (at [x, y, n, e] first_eq) [D.assume (set x), one_set n n_set, D.assume h]
            val zy = D.impE (at [y] zero_pairs) (D.assume (set y))
            val moved = D.subst "x" h x_is (D.assume h)
            val ze = D.impE (at [e] zero_pairs) e_set
            val both = discharge (at [n, y, n, e] pair_inj_if_sets)
              [n_set, D.assume (set y), n_set, e_set, one_set n n_set, part index zy, one_set n n_set, part index ze, moved]
          in D.impI h (D.conjI x_is (D.conjE2 both)) end
        val value = disj (conj (eq x zero) (eq y a)) (conj (eq x one) (eq y b))
        val member = mem (pair x y) f
        val in_f = by [pair_def, empty_def, singleton_def] [equal zero a set0 ha 3, equal one b set1 hb 4] (Imp (member, value))
        val value_of = D.allI "x" (D.allI "y" (D.impI (set x) (D.impI (set y) in_f)))
        val single = by [pair_def, empty_def, singleton_def]
          (List.map (fn t => D.impE (at [t] (D.allI "q" (D.impI (set (v "q")) (D.impE (D.impE (at [v "x1", v "q"] value_of) (D.assume (set (v "x1")))) (D.assume (set (v "q")))))))
                                   (D.assume (set t))) [v "y1", v "z1"] @ [D.impE one_not_zero set0])
          (Imp (conj (mem (pair (v "x1") (v "y1")) f) (mem (pair (v "x1") (v "z1")) f), eq (v "y1") (v "z1")))
        val single = List.foldr (fn (x, th) => D.allI x (D.impI (set (v x)) th)) single ["x1", "y1", "z1"]
        val image_set = D.impE (at [upair zero one] (D.impE (at [f] (D.axiom "replacement")) single)) set01
        fun value_in n e n_in e_set p_set =
          let
            val p_in = by [pair_def] [p_set] (mem (pair n e) f)
            val hit = D.exI "x" (conj (mem x (upair zero one)) (mem (pair x e) f)) n (D.conjI n_in p_in)
          in by [pair_def, upair_def] [hit, e_set] (mem e (image f (upair zero one))) end
        val a_in = value_in zero a (by [empty_def] [set0] (mem zero (upair zero one))) ha pa
        val b_in = value_in one b (by [empty_def] [set1] (mem one (upair zero one))) hb pb
        val sub_image = by [image_def, empty_def] [a_in, b_in] (sub (upair a b) (image f (upair zero one)))
        val th = D.impE (at [upair a b] (D.impE (at [image f (upair zero one)] subclass_set) image_set)) sub_image
      in D.allI "a" (D.allI "b" (D.impI (set a) (D.impI (set b) th))) end

    (* ordered pairs of sets *)
    val pair_set =
      let
        fun up s t hs ht = discharge (at [s, t] upair_set) [hs, ht]
        val (ha, hb) = (D.assume (set a), D.assume (set b))
        val th = up (singleton a) (upair a b) (up a a ha ha) (up a b ha hb)
      in D.allI "a" (D.allI "b" (D.impI (set a) (D.impI (set b) th))) end
    val pair_inj =
      let
        val s = [set a, set b, set c, set d]
        val [ha, hb, hc, hd] = assume_all s
        val h = eq (pair a b) (pair c d)
        fun up s t hs ht = discharge (at [s, t] upair_set) [hs, ht]
        val th = discharge (at [a, b, c, d] pair_inj_if_sets)
                   [ha, hb, hc, hd, up a a ha ha, up a b ha hb, up c c hc hc, up c d hc hd, D.assume h]
      in List.foldr (fn (x, th) => D.allI x th)
           (List.foldr (fn (p, th) => D.impI p th) th (s @ [h])) ["a", "b", "c", "d"] end

    (* no class is an element of itself, and no two classes are elements of each other *)
    val not_in_itself =
      let
        val h = D.assume (mem x x)
        val s = D.exI "y" (mem x y) x h
        val r = D.impE (at [singleton x] (D.axiom "regularity")) (D.exI "u" (mem u (singleton x)) x (by [] [s] (mem x (singleton x))))
      in D.allI "x" (by [] [by [] [r, s] (Imp (mem x x, Bot)) |> (fn t => D.impI (mem x x) (D.impE t h))] (neg (mem x x))) end

    val theorems : (string * BaseKernel.thm) list = List.map (fn (n, s) => (n, D.theorem s))
      [("equal_classes_same_elements", eq_mem), ("element_is_set", mem_set),
       ("universe_for_set", universe_for_set), ("subclass_of_set_is_set", subclass_set),
       ("empty_is_set", empty_is_set), ("omega_is_set", omega_is_set), ("power_of_set_is_set", power_set),
       ("singleton_of_set_is_set", singleton_set), ("pairing", upair_set), ("pair_of_sets_is_set", pair_set),
       ("pair_injective", pair_inj), ("not_in_itself", not_in_itself)]
  end
end;
