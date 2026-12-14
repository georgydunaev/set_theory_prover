(* program/base/base_relations.ML: set existence, products, relations and functions in BASE.
   Load after base_sets.ML. Proofs: ClassProver, replayed in the kernel.
   BASE does not prove that a set exists: tarski, the only axiom that gives sets, needs one. So the
   theorem that the empty class is a set has the premise that some x is a set. *)

structure BaseRelations =
struct
  local
    open BaseNotation BaseLibrary BaseSets
    val (a, b, c, d, f, g, h, p, q, r, s, u, v, w, x, y, z) =
      (n "a", n "b", n "c", n "d", n "f", n "g", n "h", n "p", n "q", n "r", n "s", n "u", n "v", n "w", n "x", n "y", n "z")
    val set' = is_set
    fun ex_set x p = ex x (is_set (n x) AND p)
  in
    (* set existence *)
    val _ = pairs_theorem "subclass_of_set_is_set" (all "x" (set' x ==> all "y" (y SUB x ==> set' y)))
    val _ = pairs_theorem "empty_set_if_a_set_exists" (all "x" (set' x ==> set' empty))
    val _ = pairs_theorem "power_of_set_is_set" (all "x" (set' x ==> set' (power x)))
    val _ = pairs_theorem "singleton_of_set_is_set" (all "x" (set' x ==> set' (sing x)))
    val _ = pairs_theorem "pairing" (all "x y" (set' x ==> set' y ==> set' (upair x y)))
    val _ = pairs_theorem "pair_of_sets_is_set" (all "x y" (set' x ==> set' y ==> set' (pair x y)))
    val _ = pairs_theorem "pair_injective"
      (all "x y z u" (set' x ==> set' y ==> set' z ==> set' u ==> pair x y == pair z u ==> x == z AND y == u))
    val _ = pairs_theorem "not_in_itself" (all "x" (x NOTIN x))
    val _ = prove "set_of_equal" "" (all "a b" (a == b ==> set' a ==> set' b))
    val _ = prove "union_is_set" "union" (all "a" (set' a ==> set' (union a)))
    val _ = prove "join_as_union" "" (all "a b" (set' a ==> set' b ==> union (upair a b) == join a b))
    val _ = prove "join_is_set" "join_as_union set_of_equal union_is_set pairing"
      (all "a b" (set' a ==> set' b ==> set' (join a b)))
    val _ = prove "separation" "subclass_of_set_is_set" (all "a b" (set' a ==> set' (inter a b)))
    val _ = prove "diff_is_set" "subclass_of_set_is_set" (all "a b" (set' a ==> set' (diff a b)))
    val _ = prove "meet_is_set" "subclass_of_set_is_set meet_lower_bound" (all "a x" (x IN a ==> set' (meet a)))
    val _ = prove "successor_as_join" "" (all "a" (set' a ==> join a (sing a) == succ a))
    val _ = prove "successor_is_set" "successor_as_join join_is_set singleton_of_set_is_set set_of_equal"
      (all "a" (set' a ==> set' (succ a)))
    val _ = prove "universal_class_is_proper" "not_in_itself in_universal" (non (set' univ))
    val _ = prove "compl_of_set_is_proper" "universal_class_is_proper join_is_set join_compl set_of_equal"
      (all "a" (set' a ==> non (set' (compl a))))
    val _ = prove "union_of_power" "singleton_of_set_is_set" (all "a" (union (power a) == a))
    val _ = prove "set_if_power_is_set" "union_of_power union_is_set set_of_equal" (all "a" (set' (power a) ==> set' a))
    val _ = prove "set_if_union_is_set" "power_of_set_is_set subclass_of_set_is_set union_upper_bound members_are_sets"
      (all "a" (set' (union a) ==> set' a))
    val _ = prove "power_not_sub" "not_in_itself" (all "a" (set' a ==> non (power a SUB a)))
    val _ = prove "regularity_upair" "regularity"
      (all "a b" (ex "u" (u IN upair a b) ==> ex_in "u" (upair a b) (non (ex "x" (x IN u AND x IN upair a b)))))
    val _ = prove "not_in_each_other" "regularity_upair" (all "a b" (non (a IN b AND b IN a)))
    val _ = prove "in_successor" "" (all "a" (set' a ==> a IN succ a))
    val _ = prove "successor_injective" "not_in_each_other" (all "a b" (set' a ==> set' b ==> succ a == succ b ==> a == b))
    val _ = prove "successor_not_empty" "" (all "a" (set' a ==> non (succ a == empty)))
    val _ = prove "singleton_injective" "" (all "a b" (set' a ==> sing a == sing b ==> a == b))

    (* products *)
    val _ = define_term "product" "a b" (cls "p" (ex_in "x" a (ex_in "y" b (p == pair x y))))
    fun product a b = tm "product" [a, b]
    val _ = prove "in_product" "pair_injective pair_of_sets_is_set members_are_sets"
      (all "a b x y" (set' x ==> set' y ==> (pair x y IN product a b <=> x IN a AND y IN b)))
    val _ = prove "product_monotone" "" (all "a b c d" (a SUB c ==> b SUB d ==> product a b SUB product c d))
    val _ = prove "product_join" "" (all "a b c" (product a (join b c) == join (product a b) (product a c)))
    val _ = prove "product_empty" "" (all "a" (product a empty == empty))
    val _ = prove "empty_product" "" (all "a" (product empty a == empty))
    (* a product of sets is a set: it lies in the double power of the join *)
    val _ = prove "upair_sub" "" (all "c x y" (x IN c ==> y IN c ==> upair x y SUB c))
    val _ = prove "in_power" "" (all "c x" (set' x ==> x SUB c ==> x IN power c))
    val _ = prove "upair_in_power" "upair_sub in_power pairing members_are_sets"
      (all "c x y" (x IN c ==> y IN c ==> upair x y IN power c))
    val _ = prove "upairs_in_double_power" "upair_sub upair_in_power"
      (all "c x y" (x IN c ==> y IN c ==> upair (sing x) (upair x y) SUB power c))
    (* the same formula: pair x y abbreviates this unordered pair *)
    val _ = add "pair_sub_power" (all "c x y" (x IN c ==> y IN c ==> pair x y SUB power c))
      (valOf (#2 (get "upairs_in_double_power")))
    val _ = prove "pair_in_double_power" "pair_sub_power in_power pair_of_sets_is_set members_are_sets"
      (all "c x y" (x IN c ==> y IN c ==> pair x y IN power (power c)))
    val _ = prove "in_if_equal" "" (all "a b c" (a == b ==> b IN c ==> a IN c))
    val _ = prove "product_only_if" "" (all "a b p" (p IN product a b ==> ex_in "x" a (ex_in "y" b (p == pair x y))))
    val _ = prove "in_join_left" "members_are_sets" (all "a b x" (x IN a ==> x IN join a b))
    val _ = prove "in_join_right" "members_are_sets" (all "a b x" (x IN b ==> x IN join a b))
    val _ = prove "product_member_in_double_power" "product_only_if in_if_equal pair_in_double_power in_join_left in_join_right"
      (all "a b p" (p IN product a b ==> p IN power (power (join a b))))
    val _ = prove "product_sub" "product_member_in_double_power" (all "a b" (product a b SUB power (power (join a b))))
    val _ = prove "product_is_set" "product_sub join_is_set power_of_set_is_set subclass_of_set_is_set"
      (all "a b" (set' a ==> set' b ==> set' (product a b)))

    (* relations; a relation is a class of pairs of sets *)
    val _ = define_pred "Relation" "r" (all "p" (p IN r ==> ex_set "x" (ex_set "y" (p == pair x y))))
    val _ = define_term "domain" "r" (cls "x" (ex_set "y" (pair x y IN r)))
    val _ = define_term "range" "r" (cls "y" (ex_set "x" (pair x y IN r)))
    val _ = define_term "converse" "r" (cls "p" (ex_set "x" (ex_set "y" (p == pair y x AND pair x y IN r))))
    val _ = define_term "composite" "r s"                 (* first r, then s *)
      (cls "p" (ex_set "x" (ex_set "y" (ex_set "z" (p == pair x z AND pair x y IN r AND pair y z IN s)))))
    val _ = define_term "identity" "a" (cls "p" (ex_in "x" a (p == pair x x)))
    val _ = define_term "restriction" "r a" (cls "p" (p IN r AND ex_in "x" a (ex_set "y" (p == pair x y))))
    fun relation r = pr "Relation" [r]
    fun domain r = tm "domain" [r]
    fun range r = tm "range" [r]
    fun converse r = tm "converse" [r]
    fun composite r s = tm "composite" [r, s]
    fun identity a = tm "identity" [a]
    fun restriction r a = tm "restriction" [r, a]
    val prove_rel = unfold_all "Sub Relation"
    val _ = prove_rel "relation_member" "" (all "r p" (relation r ==> p IN r ==> ex_set "x" (ex_set "y" (p == pair x y))))
    val _ = prove "relation_sub_member" "relation_member in_if_equal eq_symmetric"
      (all "r s p" (relation r ==> set "x" (set "y" (pair x y IN r ==> pair x y IN s)) ==> p IN r ==> p IN s))
    val _ = prove "relation_sub" "relation_sub_member"
      (all "r s" (relation r ==> set "x" (set "y" (pair x y IN r ==> pair x y IN s)) ==> r SUB s))
    val _ = prove "relation_extensionality" "relation_sub sub_antisymmetric"
      (all "r s" (relation r ==> relation s ==> set "x" (set "y" (pair x y IN r <=> pair x y IN s)) ==> r == s))
    val _ = prove_rel "in_converse" "pair_injective pair_of_sets_is_set"
      (all "r x y" (set' x ==> set' y ==> (pair x y IN converse r <=> pair y x IN r)))
    val _ = prove_rel "converse_is_relation" "" (all "r" (relation (converse r)))
    val _ = prove "in_converse_converse" "in_converse"
      (all "r x y" (set' x ==> set' y ==> (pair x y IN converse (converse r) <=> pair x y IN r)))
    val _ = prove "converse_converse" "relation_extensionality converse_is_relation in_converse_converse"
      (all "r" (relation r ==> converse (converse r) == r))
    val _ = prove_rel "in_composite_if" "pair_of_sets_is_set"
      (all "r s x y z" (set' x ==> set' y ==> set' z ==> pair x y IN r ==> pair y z IN s ==> pair x z IN composite r s))
    val _ = prove_rel "in_composite_only_if" "pair_injective"
      (all "r s x z" (set' x ==> set' z ==> pair x z IN composite r s ==> ex_set "y" (pair x y IN r AND pair y z IN s)))
    val _ = prove_rel "composite_is_relation" "" (all "r s" (relation (composite r s)))
    val _ = prove_rel "in_identity" "pair_injective pair_of_sets_is_set"
      (all "a x y" (set' x ==> set' y ==> (pair x y IN identity a <=> x IN a AND x == y)))
    val _ = prove_rel "identity_is_relation" "" (all "a" (relation (identity a)))
    val _ = prove_rel "in_restriction" "pair_injective members_are_sets"
      (all "r a x y" (set' x ==> set' y ==> (pair x y IN restriction r a <=> x IN a AND pair x y IN r)))
    val _ = prove_rel "product_is_relation" "members_are_sets" (all "a b" (relation (product a b)))
    val _ = prove_rel "domain_of_converse" "in_converse" (all "r" (domain (converse r) == range r))
    val _ = prove_rel "range_of_converse" "in_converse" (all "r" (range (converse r) == domain r))
    val _ = prove_rel "converse_join" "" (all "r s" (converse (join r s) == join (converse r) (converse s)))
    val _ = prove_rel "domain_join" "" (all "r s" (domain (join r s) == join (domain r) (domain s)))
    val _ = prove_rel "range_join" "" (all "r s" (range (join r s) == join (range r) (range s)))
    val _ = prove_rel "domain_identity" "in_identity members_are_sets" (all "a" (domain (identity a) == a))
    val _ = prove_rel "relation_sub_product" "members_are_sets"
      (all "r" (relation r ==> r SUB product (domain r) (range r)))

    (* functions: single-valued classes *)
    fun single f = pr "SingleValued" [f]
    fun one_one f = pr "OneToOne" [f]
    val _ = new_preds := !new_preds @ [BaseLanguage.abbreviate "OneToOne" ["g"] (BaseHilbert.form_of (one_one g))]
    val prove_fun = unfold_all "Sub SingleValued OneToOne"
    val _ = prove_fun "identity_single_valued" "in_identity" (all "a" (single (identity a)))
    val _ = prove_fun "identity_one_to_one" "in_identity" (all "a" (one_one (identity a)))
    val _ = prove_fun "converse_single_valued" "in_converse" (all "f" (one_one f ==> single (converse f)))
    val _ = prove_fun "converse_one_to_one" "in_converse" (all "f" (single f ==> one_one (converse f)))
    val _ = prove_fun "sub_single_valued" "" (all "f g" (g SUB f ==> single f ==> single g))
    val _ = prove_fun "sub_one_to_one" "" (all "f g" (g SUB f ==> one_one f ==> one_one g))
    val _ = prove_fun "single_value" "" (all "f x y z" (single f ==> set' x ==> set' y ==> set' z ==> pair x y IN f ==> pair x z IN f ==> y == z))
    val _ = prove_fun "one_argument" "" (all "f x y z" (one_one f ==> set' x ==> set' y ==> set' z ==> pair x z IN f ==> pair y z IN f ==> x == y))
    val _ = prove "pair_left_equal" "" (all "r x y z" (x == y ==> pair x z IN r ==> pair y z IN r))
    val _ = prove "pair_right_equal" "" (all "r x y z" (x == y ==> pair z x IN r ==> pair z y IN r))
    val _ = prove "composite_value" "single_value pair_left_equal"
      (all "f g x y v z w" (single f ==> single g ==> set' x ==> set' y ==> set' v ==> set' z ==> set' w ==>
         pair x y IN f ==> pair y z IN g ==> pair x v IN f ==> pair v w IN g ==> z == w))
    val _ = prove "composite_argument" "one_argument pair_right_equal"
      (all "f g x y v z w" (one_one f ==> one_one g ==> set' x ==> set' y ==> set' v ==> set' z ==> set' w ==>
         pair x y IN f ==> pair y z IN g ==> pair w v IN f ==> pair v z IN g ==> x == w))
    val _ = prove "composite_single_value_half" "composite_value in_composite_only_if"
      (all "f g x y z w" (single f ==> single g ==> set' x ==> set' y ==> set' z ==> set' w ==>
         pair x y IN f ==> pair y z IN g ==> pair x w IN composite f g ==> z == w))
    val _ = prove "composite_single_value" "composite_single_value_half in_composite_only_if"
      (all "f g x z w" (single f ==> single g ==> set' x ==> set' z ==> set' w ==>
         pair x z IN composite f g ==> pair x w IN composite f g ==> z == w))
    val _ = prove "composite_one_argument_half" "composite_argument in_composite_only_if"
      (all "f g x y z w" (one_one f ==> one_one g ==> set' x ==> set' y ==> set' z ==> set' w ==>
         pair x y IN f ==> pair y z IN g ==> pair w z IN composite f g ==> x == w))
    val _ = prove "composite_one_argument" "composite_one_argument_half in_composite_only_if"
      (all "f g x z w" (one_one f ==> one_one g ==> set' x ==> set' z ==> set' w ==>
         pair x z IN composite f g ==> pair w z IN composite f g ==> x == w))
    val _ = prove_fun "single_valued_if" ""
      (all "f" (all "x y z" (set' x ==> set' y ==> set' z ==> pair x y IN f ==> pair x z IN f ==> y == z) ==> single f))
    val _ = prove_with [opened true "", folded true "", folded false ""] "composite_single_valued" "single_valued_if composite_single_value"
      (all "f g" (single f ==> single g ==> single (composite f g)))
    val _ = prove_fun "one_to_one_if" ""
      (all "f" (all "x y z" (set' x ==> set' y ==> set' z ==> pair x z IN f ==> pair y z IN f ==> x == y) ==> one_one f))
    val _ = prove_with [opened true "", folded true "", folded false ""] "composite_one_to_one" "one_to_one_if composite_one_argument"
      (all "f g" (one_one f ==> one_one g ==> one_one (composite f g)))
    val _ = prove "image_is_set" "replacement" (all "f a" (single f ==> set' a ==> set' (image f a)))
    val _ = prove "image_monotone" "" (all "f a b" (a SUB b ==> image f a SUB image f b))
    val _ = prove "image_join" "" (all "f a b" (image f (join a b) == join (image f a) (image f b)))
    val _ = prove "image_union" "members_are_sets union_upper_bound" (all "f a" (image f (union a) == cls "y" (ex_in "x" a (y IN image f x))))
    val _ = prove "in_image_if" "members_are_sets" (all "f a x y" (set' y ==> x IN a ==> pair x y IN f ==> y IN image f a))
    val _ = prove "in_image_only_if" "" (all "f a y" (y IN image f a ==> ex_in "x" a (pair x y IN f)))
    val _ = prove "image_composite_if" "in_composite_if in_image_if in_image_only_if members_are_sets"
      (all "r s a z" (z IN image s (image r a) ==> z IN image (composite r s) a))
    val _ = prove "image_composite_only_if" "in_composite_only_if in_image_if in_image_only_if members_are_sets"
      (all "r s a z" (z IN image (composite r s) a ==> z IN image s (image r a)))
    val _ = prove "image_composite" "extensionality image_composite_if image_composite_only_if"
      (all "r s a" (image (composite r s) a == image s (image r a)))
    val _ = prove "range_as_image" "members_are_sets" (all "r" (range r == image r (domain r)))
    val _ = prove "range_is_set" "range_as_image image_is_set set_of_equal eq_symmetric"
      (all "f" (single f ==> set' (domain f) ==> set' (range f)))
    val _ = prove "function_is_set"
      "relation_sub_product product_is_set range_is_set subclass_of_set_is_set"
      (all "f" (relation f ==> single f ==> set' (domain f) ==> set' f))
  end
end;
