(* program/base/base_pairs.ML: the theorems of theories/basic.base and theories/pairs.base, and those of pairs.base as
   sequents without hypotheses, for the proofs that a program makes (base_inference.ML, ../mktds/mktds_set_facts.ML).
   Load after base_reader.ML, in the folder program/. Untrusted: every theorem is a value of BasePedestal.thm. *)
structure BasePairs =
struct
  structure D = BaseTrees
  val basic = BaseReader.added_by "base/theories/basic.base"
  val pairs = BaseReader.added_by "base/theories/pairs.base"
  val eq_mem = BaseReader.sequent "equal_classes_same_elements"
  val empty_is_set = BaseReader.sequent "empty_is_set"
  val singleton_set = BaseReader.sequent "singleton_of_set_is_set"
  val one_not_zero = BaseReader.sequent "zero_is_not_one"
  val upair_set = BaseReader.sequent "pairing"
  val pair_set = BaseReader.sequent "pair_of_sets_is_set"
  val pair_inj = BaseReader.sequent "pair_injective"
  (* th  at terms;  th : p1 --> (p2 --> ... goal)  with proofs of the pi;  a part of a conjunction, from 0, but not the last *)
  fun at ts th = List.foldl (fn (t, th) => D.allE t th) th ts
  fun discharge th = List.foldl (fn (p, th) => D.impE th p) th
  fun part 0 th = D.conjE1 th | part n th = part (n - 1) (D.conjE2 th)
end;
