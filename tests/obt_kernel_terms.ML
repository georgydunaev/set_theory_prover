(* Read by tests/test_obt.py (TestKernelTerms): terms of every type former of the MKTD3 kernel, each with the
   type that the kernel infers, written as theorems of a theory file by mktd3/theories/term_to_obt.ML. *)
local
  open DependentSyntax
  val N = TNat
  fun lam x a b = Lam (x, a, b)
  val v = Var
  val plus = lam "m" N (lam "n" N (NatRec (lam "k" N N, v "n", lam "k" N (lam "h" N (Succ (v "h"))), v "m")))
  val Ntwo = TSum (N, N)
  fun prop a = lam "x" a (Id (a, v "x", v "x"))
  val arity = lam "x" N N
  val w = TW (N, arity)
  val terms =
    [("plus", plus),
     ("two", App (App (plus, NatLit 1), NatLit 1)),
     ("beyond_63_bits", TheoryReader.readTerm "(succ 9223372036854775807)"),
     ("reflexive", lam "n" N (NatRec (prop N, Refl (NatLit 0), lam "k" N (lam "h" (Id (N, v "k", v "k")) (Refl (Succ (v "k")))), v "n"))),
     ("swap", lam "s" Ntwo (SumRec (N, N, lam "s" Ntwo Ntwo, lam "a" N (InR (N, N, v "a")), lam "b" N (InL (N, N, v "b")), v "s"))),
     ("sum_cases", lam "s" Ntwo (SumRec (N, N, prop Ntwo, lam "a" N (Refl (InL (N, N, v "a"))), lam "b" N (Refl (InR (N, N, v "b"))), v "s"))),
     ("length", lam "l" (TList N) (ListRec (N, lam "l" (TList N) N, NatLit 0, lam "a" N (lam "t" (TList N) (lam "h" N (Succ (v "h")))), v "l"))),
     ("one_list", Cons (N, NatLit 3, Nil N)),
     ("leaves", lam "t" (TTree N) (TreeRec (N, lam "t" (TTree N) N, lam "a" N (NatLit 1),
        lam "l" (TTree N) (lam "r" (TTree N) (lam "h" N (lam "k" N (App (App (plus, v "h"), v "k"))))), v "t"))),
     ("a_tree", Branch (N, Leaf (N, NatLit 0), Leaf (N, NatLit 1))),
     ("w_first", lam "t" w (WRec (N, arity, lam "t" w N, lam "a" N (lam "s" (Pi ("y", N, w)) (lam "h" (Pi ("y", N, N)) (App (v "h", v "a")))), v "t"))),
     ("w_induction", lam "t" w (WRec (N, arity, prop w, lam "a" N (lam "s" (Pi ("y", N, w))
        (lam "h" (Pi ("y", N, Id (w, App (v "s", v "y"), App (v "s", v "y")))) (Refl (Sup (N, arity, v "a", v "s"))))), v "t"))),
     ("w_node", lam "s" (Pi ("y", N, w)) (Sup (N, arity, NatLit 2, v "s"))),
     ("large_identity", lam "A" (Universe 0) (lam "x" (v "A") (v "x"))),
     ("small_as_large", lam "A" (SmallUniverse 0) (App (lam "B" (Universe 0) (TList (v "B")), v "A"))),
     ("some_class", lam "B" (Pi ("_", TClass, TProp)) (lam "c" TClass (lam "b" (App (v "B", v "c"))
        (VerifiedTheorems.ExIntro ("x", TClass, App (v "B", v "x")) (v "c") (v "b"))))),
     ("some_class_again", lam "B" (Pi ("_", TClass, TProp)) (lam "e" (VerifiedTheorems.Exists "x" TClass (App (v "B", v "x")))
        (VerifiedTheorems.ExElim (v "e") (VerifiedTheorems.Exists "y" TClass (App (v "B", v "y"))) ("x", TClass, App (v "B", v "x")) "h"
          (VerifiedTheorems.ExIntro ("y", TClass, App (v "B", v "y")) (v "x") (v "h"))))),
     ("sets", lam "F" (Pi ("x", TSet, N)) (lam "s" TSet (App (v "F", v "s"))))]
  val constants = ProofExpressionToKernel.crossCheckContext
  val st : TermToObt.State = {constants = constants, used = ref (TermToObt.keywords @ List.map #1 terms @ List.map #1 constants), needed = ref [], abbrevs = [], expand = fn t => t}
  fun theorem (n, t) =
    let val ty = DependentTypeChecker.infer constants t
    in "Thm " ^ n ^ " :\n  " ^ TermToObt.pretty 2 (TermToObt.term st constants ty NONE) ^ "\n  := " ^
       TermToObt.pretty 5 (TermToObt.term st constants t (SOME ty)) ^ " ;\n" end
in
  val () = List.app (fn x => print ("@@" ^ theorem x)) terms
end;
