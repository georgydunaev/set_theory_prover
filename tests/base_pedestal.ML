(* tests/base_pedestal.ML: accepted and refused inferences of program/base/base_pedestal.ML.
   Run by tests/test_base_pedestal.py, after the three files of program/base/. *)
local
  structure K = BasePedestal
  open BaseLanguage BaseDeduction
  fun check name ok = print ((if ok then "@@ok " else "@@FAIL ") ^ name ^ "\n")
  fun refused name f = check name ((f (); false) handle BASE _ => true)
  fun closed p = well_formed p andalso only_names [] p
  val (a, b, x, y) = (v "a", v "b", v "x", v "y")
  val refl = K.axiom "refl"
  fun meta2 s t = Meta ("G", [s, t])

  (* the minimal principles: no metavariable but P, Q, R, F; every axiom of the theory closed *)
  val _ = List.app (fn (n, p) => check ("axiom " ^ n) (well_formed p andalso K.concl (K.axiom n) = p)) logic_axioms
  val _ = List.app (fn (n, p) => check ("axiom " ^ n) (closed p andalso K.concl (K.axiom n) = p)) axioms
  val _ = check "comprehension is the only principle of the theory with a metavariable"
    (List.map #1 (List.filter (not o meta_free o #2) axioms) = ["comprehension_elim", "comprehension_intro"])
  (* a finite conjunction, also under quantifiers, is split into several axioms (docs/decided/decisions.txt, small-axioms).
     A conjunction under an existential quantifier cannot be split: the parts would lose the common witness. *)
  fun conjunction p =
    case p of
      All q => conjunction q
    | Imp (Imp (_, Imp (_, Bot)), Bot) => true
    | _ => false
  val _ = check "a quantified conjunction is found" (conjunction (K.concl BaseTheorems.comprehension))
  val _ = List.app (fn (n, p) => check ("axiom " ^ n ^ " is no conjunction") (not (conjunction p)))
            (logic_axioms @ axioms)
  val _ = refused "unknown axiom" (fn () => K.axiom "falsity")

  (* mp, gen, inst_term *)
  val wk = K.inst_meta "P" [] (eq x x) (K.axiom "weakening")
  val _ = check "mp" (K.concl (K.mp wk refl) = Imp (mQ, eq x x))
  val _ = refused "mp with another premise" (fn () => K.mp (K.axiom "weakening") refl)
  val _ = refused "mp without an implication" (fn () => K.mp refl refl)
  val _ = check "gen" (K.concl (K.gen "x" refl) = all "x" (eq x x))
  val _ = check "inst_term inside a class term is not captured"
    (K.concl (K.inst_term "a" y (K.inst_meta "P" [] (eq (class "y" (mem y a)) b) (K.axiom "double_negation")))
     = (fn p => Imp (neg (neg p), p)) (eq (class "z" (mem (v "z") y)) b))
  val _ = refused "inst_term, loose bound variable" (fn () => K.inst_term "x" (Bound 0) refl)
  val _ = refused "inst_term, loose bound variable in a class term" (fn () => K.inst_term "x" (Abs (In (Bound 1, Bound 0))) refl)
  val _ = refused "inst_term, unknown symbol" (fn () => K.inst_term "x" (App ("iota", [a])) refl)
  val _ = refused "inst_term, wrong arity" (fn () => K.inst_term "x" (App ("choice", [])) refl)

  (* inst_meta *)
  val _ = check "inst_meta, comprehension for a formula that quantifies over classes"
    (K.concl (K.inst_meta "F" ["u"] (all "y" (mem (v "u") y)) BaseTheorems.comprehension)
     = all "x" (iff (mem x (class "z" (all "y" (mem (v "z") y)))) (conj (set x) (all "y" (mem x y)))))
  val _ = check "inst_meta, a free name of the formula is not captured by a binder of the axiom"
    (K.concl (K.inst_meta "F" ["u"] (mem (v "u") x) BaseTheorems.comprehension)
     = all "z" (iff (mem (v "z") (class "y" (mem y x))) (conj (set (v "z")) (mem (v "z") x))))
  (* all x. {w | F(x)} = b with F(u) := all y. u in y: the argument passes under the new binder *)
  val _ = check "inst_meta, an argument under a binder of the formula"
    (BaseLanguage.inst_meta "F" ["u"] (all "y" (mem (v "u") y)) (all "x" (eq (class "w" (mF x)) b))
     = all "x" (eq (class "w" (all "y" (mem x y))) b))
  val _ = check "inst_meta, parameters are replaced at once"
    (BaseLanguage.inst_meta "G" ["x", "y"] (mem x y) (meta2 y x) = mem y x)
  val _ = check "inst_meta, a metavariable in the argument of itself"
    (BaseLanguage.inst_meta "F" ["u"] (mem (v "u") a) (mF (class "y" (mF y))) = mem (class "y" (mem y a)) a)
  val _ = refused "inst_meta, another arity" (fn () => K.inst_meta "F" [] Bot BaseTheorems.comprehension)
  val _ = refused "inst_meta, repeated parameters" (fn () => K.inst_meta "F" ["u", "u"] Bot BaseTheorems.comprehension)
  val _ = refused "inst_meta, loose bound variable" (fn () => K.inst_meta "F" ["u"] (In (v "u", Bound 0)) BaseTheorems.comprehension)
  val _ = refused "quantified_implication, P cannot contain the bound variable"
    (fn () => K.inst_meta "P" ["x"] (mem x a) (K.axiom "quantified_implication"))

  (* derived rules and theorems *)
  val _ = refused "allI, the name is free in a hypothesis" (fn () => allI "x" (assume (mem x a)))
  val _ = check "instances of an axiom with clashing names"
    (K.concl (BaseInstances.leibniz "y" (Imp (mP, mem y x)) y x)
     = Imp (eq y x, Imp (Imp (mP, mem y x), Imp (mP, mem x x))))
  val _ = List.app (fn (n, th) => check ("theorem " ^ n) (closed (K.concl th))) BaseTheorems.theorems
  (* (x, y) = (x, x) for a proper class y, so the condition must speak about sets only *)
  val _ = check "isSingleValued quantifies over sets"
    (#body single_valued = all_set "x" (all_set "y" (all_set "z"
       (Imp (conj (mem (pair x y) (v "f")) (mem (pair x (v "z")) (v "f")), eq y (v "z"))))))

  (* display *)
  val _ = check "print terms"
    (BasePrint.show_term (pair a (union (power empty))) =
     s_l_math_angle ^ "a, " ^ s_union ^ s_pow ^ s_empty_set ^ s_r_math_angle
     andalso BasePrint.show_term (class "x" (mF x)) = "{x | F(x)}")
  val _ = check "print, a parameter is not a bound variable"
    (BasePrint.formula (ex "y" (mem y y)) <> BasePrint.formula (set y))
  val _ = check "print, a name like LaTeX"
    (MarkedNames.plain (BasePrint.formula (mem (v "\\Gamma_{12}") (v "A_{ij}"))) = g_greek_cap_gamma ^ "_{12} " ^ s_in ^ " A_{ij}")
in end;
