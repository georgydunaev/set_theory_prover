(* Conjunctions and disjunctions of lists in the ASCII notation (NOTATION.txt), after mktd1/main/all.ML: a formula that is
   printed and read again is the same formula, a chain is one list, and parentheses keep a nested list apart. *)
local
  open AnsiiParser GlobVar SeqKitBase
  val failures = ref 0
  fun check name good = if good then () else (failures := !failures + 1; print ("formula_lists FAILED: " ^ name ^ "\n"))
  val read = parseTruthExpression
  val (p, q, r) = (In (EVar va) (EVar vb), In (EVar vb) (EVar vc), Eq (EVar va) (EVar vc))
  val same = [("no members", Conj []), ("no members, or", Disj []), ("one member", Conj [p]), ("one member, or", Disj [p]),
              ("two", Conj [p, q]), ("three", Conj [p, q, r]), ("three, or", Disj [p, q, r]), ("nested right", Conj [p, Conj [q, r]]),
              ("nested left", Disj [Disj [p, q], r]), ("one in two", Conj [Conj [p], q]), ("or in and", Conj [Disj [p, q], r, Disj []]),
              ("and in or", Disj [Conj [p, q], r]), ("below a negation", Neg (Conj [p, q, r])),
              ("below a binder", Fora (TyVariable_id (va, TClass)) (Impl (Conj [p, r]) (Disj [p, Top]))), ("in a premise", Impl (Conj []) (Disj []))]
  val _ = List.app (fn (name, f) => check ("printed and read: " ^ name) (read (printAnsiiTruth f) = f) handle e =>
                      check (name ^ ": " ^ printAnsiiTruth f ^ ": " ^ exnMessage e) false) same
  fun reads text f = check ("reading " ^ text) (read text = f handle _ => false)
  val _ = (reads "a in b /\\ b in c /\\ a = c" (Conj [p, q, r]);
           reads "(a in b /\\ b in c) /\\ a = c" (Conj [Conj [p, q], r]);
           reads "/\\[a in b, b in c, a = c]" (Conj [p, q, r]);
           reads "\\/[]" (Disj []);
           reads "a in b /\\ b in c \\/ a = c" (Disj [Conj [p, q], r]))
  val _ = List.app (fn text => check ("refusing " ^ text) ((ignore (read text); false) handle _ => true))
    ["/\\[a in b", "/\\[,]", "/\\[a in b,]", "a in b /\\", "\\/[a in b; b in c]"]
in
val () = if !failures = 0 then print "formula_lists: OK\n" else ()
end;
