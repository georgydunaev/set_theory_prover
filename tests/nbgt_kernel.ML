(* tests/nbgt_kernel.ML: accepted and refused inferences of program/nbgt/nbgt_kernel.ML (axioms of
   logic, modus ponens, generalisation) and of the natural deduction derived from it
   (NBGTDeduction in program/nbgt/nbgt_theorems.ML).
   Run by tests/test_nbgt_kernel.py, after the three files of program/nbgt/. *)
local
  structure K = NBGTKernel
  open NBGTLanguage NBGTDeduction
  fun check name ok = print ((if ok then "@@ok " else "@@FAIL ") ^ name ^ "\n")
  fun refused name f = check name ((f (); false) handle NBGT _ => true)
  fun is th (h, p) = hyps th = h andalso concl th = p
  fun closed p = well_formed p andalso only_names [] p
  val (a_in_b, b_in_a) = (mem "a" "b", mem "b" "a")
  val ab = assume a_in_b
  val false_ab = assume (neg a_in_b)

  (* the kernel: axioms of logic and its two rules *)
  val (p, q) = (mem "a" "b", mem "b" "a")
  val _ = check "weakening" (K.concl (K.weakening p q) = Imp (p, Imp (q, p)))
  val _ = check "mp" (K.concl (K.mp (K.weakening (eq "a" "a") q) (K.refl "a")) = Imp (q, eq "a" "a"))
  val _ = check "frege" (K.concl (K.frege p q p) = Imp (Imp (p, Imp (q, p)), Imp (Imp (p, q), Imp (p, p))))
  val _ = check "double_negation" (K.concl (K.double_negation p) = Imp (neg (neg p), p))
  val _ = check "refl" (K.concl (K.refl "a") = eq "a" "a")
  val _ = check "instantiation" (K.concl (K.instantiation "x" (mem "x" "y") "z") = Imp (all "x" (mem "x" "y"), mem "z" "y"))
  val _ = check "instantiation does not capture"
    (K.concl (K.instantiation "x" (ex "y" (mem "x" "y")) "y") = Imp (all "x" (ex "y" (mem "x" "y")), ex "z" (mem "y" "z")))
  val _ = check "quantified_implication"
    (K.concl (K.quantified_implication "x" p (mem "x" "a")) = Imp (all "x" (Imp (p, mem "x" "a")), Imp (p, all "x" (mem "x" "a"))))
  val _ = check "leibniz" (K.concl (K.leibniz "x" (mem "x" "c") "a" "b") = Imp (eq "a" "b", Imp (mem "a" "c", mem "b" "c")))
  val _ = check "gen" (K.concl (K.gen "a" (K.refl "a")) = all "a" (eq "a" "a"))
  val _ = refused "mp with another premise" (fn () => K.mp (K.weakening p q) (K.refl "a"))
  val _ = refused "mp without an implication" (fn () => K.mp (K.refl "a") (K.refl "a"))
  val _ = refused "quantified_implication, x free in the premise"
    (fn () => K.quantified_implication "a" p (mem "x" "a"))
  val _ = refused "weakening, loose bound variable" (fn () => K.weakening (In (Bound 0, Free "a")) p)
  val _ = refused "instantiation, loose bound variable" (fn () => K.instantiation "x" (In (Bound 0, Free "a")) "y")

  (* natural deduction, derived *)
  (* accepted *)
  val _ = check "assume" (is ab ([a_in_b], a_in_b))
  val _ = check "impI discharges" (is (impI a_in_b ab) ([], Imp (a_in_b, a_in_b)))
  val _ = check "impI weakens" (is (impI b_in_a ab) ([a_in_b], Imp (b_in_a, a_in_b)))
  val _ = check "impE" (is (impE false_ab ab) ([neg a_in_b, a_in_b], Bot))
  val _ = check "raa removes only the negation"
    (is (raa a_in_b (impE false_ab ab)) ([a_in_b], a_in_b))
  val _ = check "raa keeps another hypothesis"
    (is (raa b_in_a (impE false_ab ab)) ([neg a_in_b, a_in_b], b_in_a))
  val _ = check "refl" (is (refl "a") ([], eq "a" "a"))
  val _ = check "subst" (is (subst "x" (mem "x" "a") (assume (eq "a" "b")) (assume (mem "a" "a")))
                            ([eq "a" "b", mem "a" "a"], mem "b" "a"))
  val _ = check "allI, name not in a hypothesis"
    (is (allI "c" ab) ([a_in_b], all "c" a_in_b))
  val _ = check "allI after the discharge"
    (is (allI "a" (impI a_in_b ab)) ([], all "a" (Imp (a_in_b, a_in_b))))
  val _ = check "renamed binders give equal formulas"
    (all "x" (ex "y" (mem "x" "y")) = all "u" (ex "v" (mem "u" "v")))

  (* variable capture: all x. ex y. x in y at y is "ex z. y in z", never "ex y. y in y" *)
  val everything_member = all "x" (ex "y" (mem "x" "y"))
  val at_y = allE "y" (assume everything_member)
  val _ = check "allE does not capture"
    (concl at_y = ex "z" (mem "y" "z") andalso concl at_y <> ex "y" (mem "y" "y"))
  val _ = check "subst does not capture"
    (concl (subst "x" (ex "y" (mem "x" "y")) (assume (eq "a" "y")) (assume (ex "y" (mem "a" "y"))))
     = ex "z" (mem "y" "z"))
  val _ = check "abbreviations do not capture"
    (set "y" = ex "z" (mem "y" "z") andalso sub "x" "y" = all "z" (Imp (mem "z" "x", mem "z" "y")))
  val _ = check "abbreviations take all arguments at once"
    (sub "b" "a" = all "x" (Imp (mem "x" "b", mem "x" "a")))

  (* refused *)
  val _ = refused "allI, name free in a hypothesis" (fn () => allI "a" ab)
  val _ = refused "allI, name free in one of two hypotheses"
    (fn () => allI "c" (impE (assume (Imp (mem "c" "c", a_in_b))) (assume (mem "c" "c"))))
  val _ = refused "exE with the witness free in the conclusion"
    (fn () => NBGTTheorems.exE "a" a_in_b (assume (ex "a" a_in_b)) ab)
  val _ = refused "allE on an implication" (fn () => allE "a" (impI a_in_b ab))
  val _ = refused "allE under a negation" (fn () => allE "a" (assume (ex "a" a_in_b)))
  val _ = refused "impE with another premise" (fn () => impE false_ab (assume b_in_a))
  val _ = refused "impE without an implication" (fn () => impE ab ab)
  val _ = refused "raa without a contradiction" (fn () => raa b_in_a ab)
  val _ = refused "subst without an equation" (fn () => subst "x" (mem "x" "b") ab ab)
  val _ = refused "subst with a theorem that is not the instance"
    (fn () => subst "x" (mem "x" "a") (assume (eq "a" "b")) (assume (mem "b" "a")))
  val _ = refused "subst against the direction of the equation"
    (fn () => subst "x" (mem "x" "a") (assume (eq "b" "a")) (assume (mem "a" "a")))
  val _ = refused "unknown axiom" (fn () => axiom "comprehension")
  val loose = In (Bound 0, Free "a")
  val _ = refused "assume, loose bound variable" (fn () => assume loose)
  val _ = refused "assume, loose under a binder" (fn () => assume (All (In (Bound 1, Bound 0))))
  val _ = refused "assume, negative index" (fn () => assume (All (In (Bound ~1, Bound 0))))
  val _ = refused "impI, loose bound variable" (fn () => impI loose ab)
  val _ = refused "raa, loose bound variable" (fn () => raa loose (impE false_ab ab))
  val _ = refused "subst, loose bound variable" (fn () => subst "x" loose (refl "a") ab)
  val _ = refused "abbreviation with a free variable that is no parameter"
    (fn () => abbreviate "Bad" ["x"] a_in_b)
  val _ = refused "abbreviation with a missing argument" (fn () => use_abbr subclass ["a"])

  (* the theory: finitely many closed formulas; every theorem is closed and has no hypothesis *)
  val _ = check "axioms are the list of the theory"
    (List.map (fn (n, _) => n) axioms =
     ["extensionality", "pairing", "membership", "intersection", "complement", "domain",
      "product_by_v", "circular_permutation", "transposition", "replacement", "union",
      "power_set", "infinity", "regularity", "global_choice", "tarski"])
  val _ = List.app (fn (n, p) => check ("axiom " ^ n) (closed p andalso is (axiom n) ([], p))) axioms
  val _ = List.app (fn (n, th) => check ("theorem " ^ n) (closed (K.concl th)))
            NBGTTheorems.theorems
  val _ = check "statement of no_self_member"
    (K.concl (#2 (valOf (List.find (fn (n, _) => n = "no_self_member") NBGTTheorems.theorems)))
     = all "x" (neg (mem "x" "x")))

  (* display: folding an abbreviation must not change the formula *)
  val _ = check "print, a parameter is not a bound variable"
    (NBGTPrint.formula (ex "y" (mem "y" "y")) <> NBGTPrint.formula (set "y"))
  val _ = check "print, a binder avoids the free names"
    (NBGTPrint.formula (All (In (Bound 0, Free "x"))) = NBGTPrint.formula (all "y" (mem "y" "x"))
     andalso String.isSubstring "y" (NBGTPrint.formula (all "y" (mem "y" "x"))))
in end;
