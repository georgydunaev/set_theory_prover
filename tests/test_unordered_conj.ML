(** UnorderedConj: conjunctions given in different orders are the same formula and the
same theorem statement; conjuncts come back out. Read by tests/test_codec.py after
mktd1/main/all.ML has loaded the library up to mktd1/library/unordered_conj.ML. Prints
UCONJ_OK when every check holds. **)
local
  open GlobVar SeqKitBase
in
  val A = In (EVar vX) (EVar vB)
  val B = In (EVar vB) (EVar vX)
  val C = Eq (EVar vX) (EVar vB)
  val gl = [A, B, C]
  val t1 = UnorderedConj.conjI [hyp gl A, hyp gl B, hyp gl C]
  val t2 = UnorderedConj.conjI [hyp gl C, hyp gl A, hyp gl B]
  val u = UnorderedConj.ofList [B, C, A]
  fun same (f, g) = UnorderedConj.order (f, g) = EQUAL
  val checks =
    [ same (concl t1, concl t2),
      same (concl t1, UnorderedConj.conj u),
      same (concl (UnorderedConj.conjE u t1 B), B),
      List.length (UnorderedConj.conjuncts u t2) = 3 ]
  val _ = print (if List.all (fn b => b) checks then "UCONJ_OK\n" else "UCONJ_FAIL\n")
end;
