(* tests/nbgt_pedestal.ML: accepted and refused inferences of program/nbgt/nbgt_pedestal.ML (axioms of
   logic, modus ponens, generalisation) and of the natural deduction derived from it
   (NBGTDeduction in program/nbgt/nbgt_theorems.ML).
   Run by tests/test_nbgt_pedestal.py, after the three files of program/nbgt/. *)
val _ = PolyML.use "shared/libs/entry_names.ML";
local
  structure K = NBGTPedestal
  open NBGTLanguage NBGTDeduction
  fun check name ok = print ((if ok then "@@ok " else "@@FAIL ") ^ name ^ "\n")
  fun refused name f = check name ((f (); false) handle NBGT _ => true)
  fun is th (h, p) = hyps th = h andalso concl th = p
  fun closed p = well_formed p andalso only_names [] p
  fun m x y = mem (v x) (v y)
  fun e x y = eq (v x) (v y)
  val (a_in_b, b_in_a) = (m "a" "b", m "b" "a")
  val ab = assume a_in_b
  val false_ab = assume (neg a_in_b)

  (* the pedestal: axioms of logic and its two rules *)
  val (p, q) = (m "a" "b", m "b" "a")
  val _ = check "weakening" (K.concl (K.weakening p q) = Imp (p, Imp (q, p)))
  val _ = check "mp" (K.concl (K.mp (K.weakening (e "a" "a") q) (K.refl (v "a"))) = Imp (q, e "a" "a"))
  val _ = check "frege" (K.concl (K.frege p q p) = Imp (Imp (p, Imp (q, p)), Imp (Imp (p, q), Imp (p, p))))
  val _ = check "double_negation" (K.concl (K.double_negation p) = Imp (neg (neg p), p))
  val _ = check "refl" (K.concl (K.refl (v "a")) = e "a" "a")
  val _ = check "instantiation" (K.concl (K.instantiation "x" (m "x" "y") (v "z")) = Imp (all "x" (m "x" "y"), m "z" "y"))
  val _ = check "instantiation does not capture"
    (K.concl (K.instantiation "x" (ex "y" (m "x" "y")) (v "y")) = Imp (all "x" (ex "y" (m "x" "y")), ex "z" (m "y" "z")))
  val _ = check "quantified_implication"
    (K.concl (K.quantified_implication "x" p (m "x" "a")) = Imp (all "x" (Imp (p, m "x" "a")), Imp (p, all "x" (m "x" "a"))))
  val _ = check "leibniz" (K.concl (K.leibniz "x" (m "x" "c") (v "a") (v "b")) = Imp (e "a" "b", Imp (m "a" "c", m "b" "c")))
  val _ = check "gen" (K.concl (K.gen "a" (K.refl (v "a"))) = all "a" (e "a" "a"))
  val _ = refused "mp with another premise" (fn () => K.mp (K.weakening p q) (K.refl (v "a")))
  val _ = refused "mp without an implication" (fn () => K.mp (K.refl (v "a")) (K.refl (v "a")))
  val _ = refused "quantified_implication, x free in the premise"
    (fn () => K.quantified_implication "a" p (m "x" "a"))
  val _ = refused "weakening, loose bound variable" (fn () => K.weakening (In (Bound 0, Free "a")) p)
  (* terms *)
  val (a, b, c, x, y) = (v "a", v "b", v "c", v "x", v "y")
  val _ = check "instantiation with a term"
    (K.concl (K.instantiation "x" (mem x y) (upair a b)) = Imp (all "x" (mem x y), mem (upair a b) y))
  val _ = check "instantiation, a term with the name of a binder is not captured"
    (K.concl (K.instantiation "x" (ex "y" (mem x y)) (upair y y)) =
     Imp (all "x" (ex "y" (mem x y)), ex "z" (mem (upair y y) (v "z"))))
  val _ = check "instantiation, a term with the instantiated name"
    (K.concl (K.instantiation "x" (mem x a) (compl x)) = Imp (all "x" (mem x a), mem (compl x) a))
  val _ = check "leibniz with terms"
    (K.concl (K.leibniz "x" (mem x c) (inter a b) omega) = Imp (eq (inter a b) omega, Imp (mem (inter a b) c, mem omega c)))
  val _ = check "refl with a term" (K.concl (K.refl (choice a)) = eq (choice a) (choice a))
  val _ = refused "refl, unknown symbol" (fn () => K.refl (App ("iota", [a])))
  val _ = refused "refl, wrong arity" (fn () => K.refl (App ("upair", [a])))
  val _ = refused "weakening, wrong arity" (fn () => K.weakening (mem (App ("compl", [])) a) p)
  val _ = refused "instantiation, term with a bound variable" (fn () => K.instantiation "x" p (App ("compl", [Bound 0])))
  val _ = refused "leibniz, term with a bound variable" (fn () => K.leibniz "x" p (Bound 0) a)
  val _ = refused "instantiation, loose bound variable" (fn () => K.instantiation "x" (In (Bound 0, Free "a")) (v "y"))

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
  val _ = check "refl" (is (refl (v "a")) ([], e "a" "a"))
  val _ = check "subst" (is (subst "x" (m "x" "a") (assume (e "a" "b")) (assume (m "a" "a")))
                            ([e "a" "b", m "a" "a"], m "b" "a"))
  val _ = check "allI, name not in a hypothesis"
    (is (allI "c" ab) ([a_in_b], all "c" a_in_b))
  val _ = check "allI after the discharge"
    (is (allI "a" (impI a_in_b ab)) ([], all "a" (Imp (a_in_b, a_in_b))))
  val _ = check "renamed binders give equal formulas"
    (all "x" (ex "y" (m "x" "y")) = all "u" (ex "v" (m "u" "v")))

  (* variable capture: all x. ex y. x in y at y is "ex z. y in z", never "ex y. y in y" *)
  val everything_member = all "x" (ex "y" (m "x" "y"))
  val at_y = allE (v "y") (assume everything_member)
  val _ = check "allE does not capture"
    (concl at_y = ex "z" (m "y" "z") andalso concl at_y <> ex "y" (m "y" "y"))
  val _ = check "subst does not capture"
    (concl (subst "x" (ex "y" (m "x" "y")) (assume (e "a" "y")) (assume (ex "y" (m "a" "y"))))
     = ex "z" (m "y" "z"))
  val _ = check "abbreviations do not capture"
    (set (v "y") = ex "z" (m "y" "z") andalso sub (v "x") (v "y") = all "z" (Imp (m "z" "x", m "z" "y")))
  val _ = check "abbreviations take all arguments at once"
    (sub (v "b") (v "a") = all "x" (Imp (m "x" "b", m "x" "a")))

  (* refused *)
  val _ = refused "allI, name free in a hypothesis" (fn () => allI "a" ab)
  val _ = refused "allI, name free in one of two hypotheses"
    (fn () => allI "c" (impE (assume (Imp (m "c" "c", a_in_b))) (assume (m "c" "c"))))
  val _ = refused "exE with the witness free in the conclusion"
    (fn () => NBGTTheorems.exE "a" a_in_b (assume (ex "a" a_in_b)) ab)
  val _ = refused "allE on an implication" (fn () => allE (v "a") (impI a_in_b ab))
  val _ = refused "allE under a negation" (fn () => allE (v "a") (assume (ex "a" a_in_b)))
  val _ = refused "impE with another premise" (fn () => impE false_ab (assume b_in_a))
  val _ = refused "impE without an implication" (fn () => impE ab ab)
  val _ = refused "raa without a contradiction" (fn () => raa b_in_a ab)
  val _ = refused "subst without an equation" (fn () => subst "x" (m "x" "b") ab ab)
  val _ = refused "subst with a theorem that is not the instance"
    (fn () => subst "x" (m "x" "a") (assume (e "a" "b")) (assume (m "b" "a")))
  val _ = refused "subst against the direction of the equation"
    (fn () => subst "x" (m "x" "a") (assume (e "b" "a")) (assume (m "a" "a")))
  val _ = refused "unknown axiom" (fn () => axiom "comprehension")
  val loose = In (Bound 0, Free "a")
  val _ = refused "assume, loose bound variable" (fn () => assume loose)
  val _ = refused "assume, loose under a binder" (fn () => assume (All (In (Bound 1, Bound 0))))
  val _ = refused "assume, negative index" (fn () => assume (All (In (Bound ~1, Bound 0))))
  val _ = refused "impI, loose bound variable" (fn () => impI loose ab)
  val _ = refused "raa, loose bound variable" (fn () => raa loose (impE false_ab ab))
  val _ = refused "subst, loose bound variable" (fn () => subst "x" loose (refl (v "a")) ab)
  val _ = refused "abbreviation with a free variable that is no parameter"
    (fn () => abbreviate "Bad" ["x"] a_in_b)
  val _ = refused "abbreviation with a missing argument" (fn () => use_abbr subclass [v "a"])

  (* the theory: finitely many closed formulas; every theorem is closed and has no hypothesis *)
  val _ = check "axioms are the list of the theory"
    (List.map (fn (n, _) => n) axioms =
     ["extensionality", "upair_members", "mem_rel_members", "intersection", "complement", "domain",
      "product_by_v", "circular_permutation", "transposition", "image_members", "union_members",
      "power_members", "pairing", "replacement", "union_set", "power_set", "infinity",
      "omega_inductive", "omega_least", "regularity", "global_choice", "tarski",
      "universe_contains", "universe_least"])
  (* an axiom is not a conjunction (an equivalence or one defined property is allowed), also
     under its quantifiers and hypotheses *)
  fun defined p = List.exists (fn ab => NBGTPrint.match 0 (#body ab, p) (SOME []) <> NONE) abbreviations
  fun conjunction p =
    if defined p then false else
    case p of
      All q => conjunction q
    | Imp (Imp (Imp (c, d), Imp (Imp (e, f), Bot)), Bot) => not (c = f andalso d = e)
    | Imp (Imp (_, Imp (_, Bot)), Bot) => true
    | Imp (_, q) => conjunction q
    | _ => false
  val _ = List.app (fn (n, p) => check ("axiom " ^ n) (closed p andalso is (axiom n) ([], p))) axioms
  val _ = List.app (fn (n, p) => check ("axiom " ^ n ^ " is no conjunction") (not (conjunction p))) axioms
  val _ = check "every function symbol has an axiom"
    (List.all (fn (g, _) => List.exists (fn (_, p) =>
       not (all_terms (fn _ => fn App (h, _) => h <> g | _ => true) 0 p)) axioms) functions)
  val _ = List.app (fn (n, th) => check ("theorem " ^ n) (closed (K.concl th)))
            NBGTTheorems.theorems
  val _ = check "statement of no_self_member"
    (K.concl (#2 (valOf (List.find (fn (n, _) => n = "no_self_member") NBGTTheorems.theorems)))
     = all "x" (neg (m "x" "x")))
  val _ = check "print terms"
    (NBGTPrint.show_term (pair a (union (power empty))) =
     s_l_math_angle ^ "a, " ^ s_union ^ s_pow ^ s_empty_set ^ s_r_math_angle
     andalso NBGTPrint.show_term (successor (singleton a)) = "successor({a})"
     andalso NBGTPrint.show_term (compl (inter a universal)) = s_complement ^ "(a " ^ s_bin_inter ^ " V)")
  val _ = check "print, a term abbreviation is folded inside a formula abbreviation"
    (NBGTPrint.formula (set (pair a b)) = "isSet(" ^ s_l_math_angle ^ "a, b" ^ s_r_math_angle ^ ")")

  (* (x, y) = (x, x) for a proper class y, so the two conditions must speak about sets only *)
  val _ = check "isSingleValued quantifies over sets"
    (#body single_valued = all_set "x" (all_set "y" (all_set "z"
       (Imp (conj (mem (pair (v "x") (v "y")) (v "f")) (mem (pair (v "x") (v "z")) (v "f")), e "y" "z")))))

  (* display: folding an abbreviation must not change the formula *)
  val _ = check "print, a parameter is not a bound variable"
    (NBGTPrint.formula (ex "y" (m "y" "y")) <> NBGTPrint.formula (set (v "y")))
  val _ = check "print, a binder avoids the free names"
    (NBGTPrint.formula (All (In (Bound 0, Free "x"))) = NBGTPrint.formula (all "y" (m "y" "x"))
     andalso String.isSubstring "y" (NBGTPrint.formula (all "y" (m "y" "x"))))
  val _ = check "print, a name like LaTeX"
    (MarkedNames.plain (NBGTPrint.formula (m "\\Gamma_{12}" "A_{ij}")) = g_greek_cap_gamma ^ "_{12} " ^ s_in ^ " A_{ij}"
     andalso NBGTPrint.ascii_formula (m "\\Gamma_{12}" "A_{ij}") = "\\Gamma_{12} in A_{ij}")

  (* decision systems/rule-and-symbol-names *)
  val statements = List.map #1 axioms @ List.map #1 NBGTTheorems.theorems
  val symbols = List.map #1 functions @ List.map #name term_abbreviations @ List.map #name abbreviations
  val _ = check ("no axiom or theorem has the name of a symbol " ^ String.concatWith " " (EntryNames.shared (statements, symbols)))
    (null (EntryNames.shared (statements, symbols)) andalso EntryNames.shared (["union", "a", "union"], symbols) = ["union"])

  (* the labels "discouraged" and the citations of the proofs *)
  val citations = List.map (fn (n, pr) => (n, NBGTProof.citations_of NBGTTheorems.proofs pr)) NBGTTheorems.proofs
  fun cites user name = List.exists (fn (u, cs) => u = user andalso DiscouragedUsage.member cs name) citations
  val _ = check "a cited theorem is found, and its axioms are not"
    (cites "universal_class_members" "empty_is_empty" andalso not (cites "universal_class_members" "intersection"))
  val _ = List.app (DiscouragedUsage.checkLabel []) NBGTTheorems.discouraged
  val _ = List.app (fn f => check f false) (DiscouragedUsage.faults
    { labels = NBGTTheorems.discouraged, citations = citations,
      known = DiscouragedUsage.member (List.map #1 NBGTTheorems.proofs @ List.map #1 axioms) })
in end;
