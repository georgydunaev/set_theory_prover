(* program/shared/libs/axiom_sets.ML: which axioms a theorem depends on, as a set of numbers. For the records of the axioms
   used (base/base_axioms_used.ML, mktds/mktds_axioms_used.ML). Untrusted: only the row "Axioms used" of a page reads it.
   [WHY] A record of every proof step would keep millions of steps in memory. One word for each theorem costs next to nothing;
   the systems that use it have fewer axioms than a word has bits. *)
structure AxiomSets =
struct
  type set = Word.word
  val empty : set = 0w0
  val union : set * set -> set = Word.orb
  fun unions sets = List.foldl union empty sets
  fun bit i = if i < Word.wordSize then Word.<< (0w1, Word.fromInt i) else raise Fail "AxiomSets: too many axioms"
  (* all: the names of the axioms of the system, always the same list *)
  fun only (all : string list) name : set =
    let fun find (_, []) = raise Fail ("AxiomSets: no axiom " ^ name) | find (i, n :: ns) = if n = name then bit i else find (i + 1, ns)
    in find (0, all) end
  (* in the order of the list *)
  fun names (all : string list) (set : set) =
    List.mapPartial (fn (i, n) => if Word.andb (set, bit i) = 0w0 then NONE else SOME n)
      (ListPair.zip (List.tabulate (length all, fn i => i), all))
end;
