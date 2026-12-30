(* program/base/base_sets.ML: algebra of classes and set existence in BASE. Load after base_library.ML.
   Each theorem is a statement, the names of the lemmas it needs, and a proof found by ClassProver
   and replayed in the pedestal. *)

structure BaseSets =
struct
  local
    open BaseNotation BaseLibrary
    val (a, b, c, d, f, g, p, q, u, v, w, x, y, z) =
      (n "a", n "b", n "c", n "d", n "f", n "g", n "p", n "q", n "u", n "v", n "w", n "x", n "y", n "z")
  in
    val _ = define_term "inter" "a b" (cls "x" (x IN a AND x IN b))
    val _ = define_term "join" "a b" (cls "x" (x IN a OR x IN b))
    val _ = define_term "diff" "a b" (cls "x" (x IN a AND x NOTIN b))
    val _ = define_term "compl" "a" (cls "x" (x NOTIN a))
    val _ = define_term "meet" "a" (cls "x" (all_in "y" a (x IN y)))
    fun inter a b = tm "inter" [a, b]
    fun join a b = tm "join" [a, b]
    fun diff a b = tm "diff" [a, b]
    fun compl a = tm "compl" [a]
    fun meet a = tm "meet" [a]

    (* axioms in surface syntax *)
    val _ = axiom "extensionality" (all "a b" (all "x" (x IN a <=> x IN b) ==> a == b))
    val _ = axiom "replacement" (all "f" (pr "isSingleValued" [f] ==> set "a" (is_set (image f a))))
    val _ = axiom "union_set" (set "a" (is_set (union a)))
    val _ = axiom "regularity"
      (all "a" (ex "u" (u IN a) ==> ex_in "u" a (non (ex "x" (x IN u AND x IN a)))))
    val _ = axiom "global_choice" (set "x" (ex "y" (y IN x) ==> tm "choice" [x] IN x))
    val _ = axiom "tarski" (set "x" (ex "u" (is_set u AND x IN u AND pr "isClassUniverse" [u])))

    (* the algebra of classes *)
    val _ = prove "eq_symmetric" "" (all "a b" (a == b ==> b == a))
    val _ = prove "eq_transitive" "" (all "a b c" (a == b AND b == c ==> a == c))
    val _ = prove "members_are_sets" "" (all "x a" (x IN a ==> is_set x))
    val _ = prove "sub_reflexive" "" (all "a" (a SUB a))
    val _ = prove "sub_transitive" "" (all "a b c" (a SUB b AND b SUB c ==> a SUB c))
    val _ = prove "sub_antisymmetric" "extensionality" (all "a b" (a SUB b AND b SUB a ==> a == b))
    val _ = prove "empty_sub" "" (all "a" (empty SUB a))
    val _ = prove "sub_empty" "" (all "a" (a SUB empty ==> a == empty))
    val _ = prove "nonempty_has_element" "" (all "a" (non (a == empty) <=> ex "x" (x IN a)))
    val _ = prove "sub_universal" "" (all "a" (a SUB univ))
    val _ = prove "in_universal" "" (all "x" (x IN univ <=> is_set x))
    val _ = prove "inter_idempotent" "" (all "a" (inter a a == a))
    val _ = prove "inter_commutative" "" (all "a b" (inter a b == inter b a))
    val _ = prove "inter_associative" "" (all "a b c" (inter (inter a b) c == inter a (inter b c)))
    val _ = prove "inter_empty" "" (all "a" (inter a empty == empty))
    val _ = prove "inter_universal" "" (all "a" (inter a univ == a))
    val _ = prove "inter_greatest_lower_bound" "" (all "a b c" (c SUB inter a b <=> c SUB a AND c SUB b))
    val _ = prove "join_idempotent" "" (all "a" (join a a == a))
    val _ = prove "join_commutative" "" (all "a b" (join a b == join b a))
    val _ = prove "join_associative" "" (all "a b c" (join (join a b) c == join a (join b c)))
    val _ = prove "join_empty" "" (all "a" (join a empty == a))
    val _ = prove "join_universal" "" (all "a" (join a univ == univ))
    val _ = prove "join_least_upper_bound" "" (all "a b c" (join a b SUB c <=> a SUB c AND b SUB c))
    val _ = prove "absorption_join" "" (all "a b" (join a (inter a b) == a))
    val _ = prove "absorption_inter" "" (all "a b" (inter a (join a b) == a))
    val _ = prove "distributive_inter" "" (all "a b c" (inter a (join b c) == join (inter a b) (inter a c)))
    val _ = prove "distributive_join" "" (all "a b c" (join a (inter b c) == inter (join a b) (join a c)))
    val _ = prove "compl_compl" "" (all "a" (compl (compl a) == a))
    val _ = prove "de_morgan_join" "" (all "a b" (compl (join a b) == inter (compl a) (compl b)))
    val _ = prove "de_morgan_inter" "" (all "a b" (compl (inter a b) == join (compl a) (compl b)))
    val _ = prove "inter_compl" "" (all "a" (inter a (compl a) == empty))
    val _ = prove "join_compl" "" (all "a" (join a (compl a) == univ))
    val _ = prove "diff_as_inter" "" (all "a b" (diff a b == inter a (compl b)))
    val _ = prove "diff_of_join" "" (all "a b c" (diff a (join b c) == inter (diff a b) (diff a c)))
    val _ = prove "diff_of_inter" "" (all "a b c" (diff a (inter b c) == join (diff a b) (diff a c)))
    val _ = prove "sub_as_inter" "" (all "a b" (a SUB b <=> inter a b == a))
    val _ = prove "sub_as_join" "" (all "a b" (a SUB b <=> join a b == b))
    val _ = prove "sub_as_diff" "" (all "a b" (a SUB b <=> diff a b == empty))
    val _ = prove "compl_antitone" "" (all "a b" (a SUB b ==> compl b SUB compl a))
    val _ = prove "union_monotone" "" (all "a b" (a SUB b ==> union a SUB union b))
    val _ = prove "union_join" "" (all "a b" (union (join a b) == join (union a) (union b)))
    val _ = prove "union_empty" "" (union empty == empty)
    val _ = prove "union_upper_bound" "" (all "a x" (x IN a ==> x SUB union a))
    val _ = prove "union_least" "" (all "a b" (all_in "x" a (x SUB b) <=> union a SUB b))
    val _ = prove "meet_empty" "" (meet empty == univ)
    val _ = prove "meet_lower_bound" "" (all "a x" (x IN a ==> meet a SUB x))
    val _ = prove "meet_join" "" (all "a b" (meet (join a b) == inter (meet a) (meet b)))
    val _ = prove "power_monotone" "" (all "a b" (a SUB b ==> power a SUB power b))
    val _ = prove "power_inter" "" (all "a b" (power (inter a b) == inter (power a) (power b)))
    val _ = prove "upair_commutative" "" (all "a b" (upair a b == upair b a))
    val _ = add "russell_class_is_proper" (non (is_set (cls "x" (x NOTIN x))))
              (Option.valOf (Option.map #2 (List.find (fn (m, _) => m = "russell_class_is_proper") BaseTheorems.theorems)))
  end
end;
