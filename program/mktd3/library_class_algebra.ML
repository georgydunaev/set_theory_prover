(**
  set_theory_prover/program/mktd3/library_class_algebra.ML
  The algebra of classes: union, intersection, complement, difference, power, big union and big
  intersection. Equations are proved by extensionality; `classEquation` and `routine` search for
  the propositional part and return a proof term, which the checker checks like any other.
**)

structure LibraryClassAlgebra =
struct

  open LibraryDefinitions

  val A = Var "A" and B = Var "B" and C = Var "C" and x = Var "x" and z = Var "z"
  fun Complement a = Kappa "c" (Not (In (Var "c") a))
  fun Difference a b = Kappa "d" (And (In (Var "d") a) (Not (In (Var "d") b)))

  fun equation id name xs lhs rhs =
    record id name (forallClasses xs (Eq lhs rhs)) (classEquation 3 xs lhs rhs)
  fun provedBySearch id name depth xs statement =
    record id name (forallClasses xs statement) (routine depth (forallClasses xs statement))

  (* the lattice of classes *)
  val thm_inter_comm = equation 400 "thm_inter_comm" ["A", "B"] (BinInter A B) (BinInter B A)
  val thm_union_comm = equation 401 "thm_union_comm" ["A", "B"] (BinUnion A B) (BinUnion B A)
  val thm_inter_assoc_eq = equation 402 "thm_inter_assoc_eq" ["A", "B", "C"] (BinInter (BinInter A B) C) (BinInter A (BinInter B C))
  val thm_union_assoc = equation 403 "thm_union_assoc" ["A", "B", "C"] (BinUnion (BinUnion A B) C) (BinUnion A (BinUnion B C))
  val thm_inter_idem = equation 404 "thm_inter_idem" ["A"] (BinInter A A) A
  val thm_union_idem = equation 405 "thm_union_idem" ["A"] (BinUnion A A) A
  val thm_inter_absorbs_union = equation 406 "thm_inter_absorbs_union" ["A", "B"] (BinInter A (BinUnion A B)) A
  val thm_union_absorbs_inter = equation 407 "thm_union_absorbs_inter" ["A", "B"] (BinUnion A (BinInter A B)) A
  val thm_inter_distrib_union = equation 408 "thm_inter_distrib_union" ["A", "B", "C"]
    (BinInter A (BinUnion B C)) (BinUnion (BinInter A B) (BinInter A C))
  val thm_union_distrib_inter_eq = equation 409 "thm_union_distrib_inter_eq" ["A", "B", "C"]
    (BinUnion A (BinInter B C)) (BinInter (BinUnion A B) (BinUnion A C))
  val thm_union_emptyset = equation 410 "thm_union_emptyset" ["A"] (BinUnion A EmptySet) A
  val thm_inter_emptyset = equation 411 "thm_inter_emptyset" ["A"] (BinInter A EmptySet) EmptySet
  val thm_inter_universal_class = equation 412 "thm_inter_universal_class" ["A"] (BinInter A UnivV) A
  val thm_union_universal_class = equation 413 "thm_union_universal_class" ["A"] (BinUnion A UnivV) UnivV

  (* complement and difference *)
  val thm_complement_involutive = equation 414 "thm_complement_involutive" ["A"] (Complement (Complement A)) A
  val thm_inter_complement = equation 415 "thm_inter_complement" ["A"] (BinInter A (Complement A)) EmptySet
  val thm_union_complement = equation 416 "thm_union_complement" ["A"] (BinUnion A (Complement A)) UnivV
  val thm_complement_union = equation 417 "thm_complement_union" ["A", "B"]
    (Complement (BinUnion A B)) (BinInter (Complement A) (Complement B))
  val thm_complement_inter = equation 418 "thm_complement_inter" ["A", "B"]
    (Complement (BinInter A B)) (BinUnion (Complement A) (Complement B))
  val thm_complement_emptyset = equation 419 "thm_complement_emptyset" [] (Complement EmptySet) UnivV
  val thm_complement_universal_class = equation 420 "thm_complement_universal_class" [] (Complement UnivV) EmptySet
  val thm_difference_as_inter = equation 421 "thm_difference_as_inter" ["A", "B"] (Difference A B) (BinInter A (Complement B))
  val thm_difference_self = equation 422 "thm_difference_self" ["A"] (Difference A A) EmptySet
  val thm_difference_union = equation 423 "thm_difference_union" ["A", "B", "C"]
    (Difference A (BinUnion B C)) (BinInter (Difference A B) (Difference A C))
  val thm_difference_inter = equation 424 "thm_difference_inter" ["A", "B", "C"]
    (Difference A (BinInter B C)) (BinUnion (Difference A B) (Difference A C))
  val thm_union_difference = equation 425 "thm_union_difference" ["A", "B"] (BinUnion (Difference A B) B) (BinUnion A B)
  val thm_inter_difference_disjoint = equation 426 "thm_inter_difference_disjoint" ["A", "B"] (BinInter (Difference A B) B) EmptySet

  (* pairs *)
  val thm_upair_comm = equation 427 "thm_upair_comm" ["A", "B"] (UPair A B) (UPair B A)

  (* the order by inclusion *)
  val thm_subset_inter = provedBySearch 430 "thm_subset_inter" 3 ["A", "B", "C"]
    (Iff (Subset C (BinInter A B)) (And (Subset C A) (Subset C B)))
  val thm_union_subset = provedBySearch 431 "thm_union_subset" 3 ["A", "B", "C"]
    (Iff (Subset (BinUnion A B) C) (And (Subset A C) (Subset B C)))
  val thm_inter_monotone = provedBySearch 432 "thm_inter_monotone" 3 ["A", "B", "C"]
    (Impl (Subset A B) (Subset (BinInter A C) (BinInter B C)))
  val thm_union_monotone = provedBySearch 433 "thm_union_monotone" 3 ["A", "B", "C"]
    (Impl (Subset A B) (Subset (BinUnion A C) (BinUnion B C)))
  val thm_complement_antitone = provedBySearch 434 "thm_complement_antitone" 3 ["A", "B"]
    (Impl (Subset A B) (Subset (Complement B) (Complement A)))
  val thm_big_union_monotone = provedBySearch 435 "thm_big_union_monotone" 4 ["A", "B"]
    (Impl (Subset A B) (Subset (UnionOf A) (UnionOf B)))
  val thm_big_inter_antitone = provedBySearch 436 "thm_big_inter_antitone" 4 ["A", "B"]
    (Impl (Subset A B) (Subset (InterOf B) (InterOf A)))
  val thm_member_subset_big_union = provedBySearch 437 "thm_member_subset_big_union" 3 ["A", "x"]
    (Impl (In x A) (Subset x (UnionOf A)))
  val thm_big_inter_subset_member = provedBySearch 438 "thm_big_inter_subset_member" 3 ["A", "x"]
    (Impl (In x A) (Subset (InterOf A) x))
  val thm_power_monotone = provedBySearch 439 "thm_power_monotone" 4 ["A", "B"]
    (Impl (Subset A B) (Subset (Power A) (Power B)))
  val thm_big_union_least = provedBySearch 440 "thm_big_union_least" 4 ["A", "B"]
    (Impl (Forall "x" TClass (Impl (In x A) (Subset x B))) (Subset (UnionOf A) B))

  val setRecords : TheoremRecord list = [
    thm_inter_comm, thm_union_comm, thm_inter_assoc_eq, thm_union_assoc, thm_inter_idem,
    thm_union_idem, thm_inter_absorbs_union, thm_union_absorbs_inter, thm_inter_distrib_union,
    thm_union_distrib_inter_eq, thm_union_emptyset, thm_inter_emptyset, thm_inter_universal_class,
    thm_union_universal_class, thm_complement_involutive, thm_inter_complement,
    thm_union_complement, thm_complement_union, thm_complement_inter, thm_complement_emptyset,
    thm_complement_universal_class, thm_difference_as_inter, thm_difference_self,
    thm_difference_union, thm_difference_inter, thm_union_difference,
    thm_inter_difference_disjoint, thm_upair_comm,
    thm_subset_inter, thm_union_subset, thm_inter_monotone, thm_union_monotone,
    thm_complement_antitone, thm_big_union_monotone, thm_big_inter_antitone,
    thm_member_subset_big_union, thm_big_inter_subset_member, thm_power_monotone,
    thm_big_union_least
  ]

end;
