(* tests/mktds_pedestal.ML: accepted and refused inferences of program/mktds/mktds_pedestal.ML, and the side conditions
   proved in the theory compared with their computation. Run by tests/test_mktds_pedestal.py. *)
local
  structure K = MKTDSPedestal
  structure S = MKTDSSideConditions
  open MKTDSLanguage MKTDSDeduction
  fun check name ok = print ((if ok then "@@ok " else "@@FAIL ") ^ name ^ "\n")
  fun refused name f = check name ((ignore (f ()); false) handle MKTDS _ => true)
  val (x, y, z) = (V "x", V "y", V "z")
  val (vx, vy, vz) = (Var x, Var y, Var z)
  val (P, Q, T) = (Meta ("P", Form), Meta ("Q", Form), Meta ("T", Term))
  val mx = MV "x"
  val empty = sy "empty_class" []
  fun not_equal s t = neg (eq s t)
  fun mk vars exprs = {vars = vars, exprs = exprs}

  (* the rules of a concrete proof decide their side conditions *)
  val other = all x (ex y (not_equal vx vy))
  val _ = refused "allE: a bound variable catches the term" (fn () => K.allE vy (K.assume other))
  val _ = check "allE: another term" (K.concl (K.allE vz (K.assume other)) = ex y (not_equal vz vy))
  val _ = refused "allE of a formula" (fn () => K.allE (bot ()) (K.assume other))
  val _ = refused "allI: free in a hypothesis" (fn () => K.allI x (K.assume (mem vx vy)))
  val _ = check "allI: not free" (K.concl (K.allI z (K.assume (mem vx vy))) = all z (mem vx vy))
  val _ = refused "leibniz: capture" (fn () => K.axiom "leibniz" (mk [("x", x)] [("P", ex y (mem vx vy)), ("S", vy), ("T", vz)]))
  val _ = refused "comprehension: capture" (fn () => K.axiom "comprehension_elim" (mk [("x", x)] [("P", ex y (mem vx vy)), ("T", vy)]))
  val _ = refused "comprehension: no sethood" (fn () =>
    K.impE (K.axiom "comprehension_intro" (mk [("x", x)] [("P", eq vx vx), ("T", vz)])) (refl vz))
  val _ = refused "impE: another premise" (fn () => K.impE (K.assume (imp P Q)) (K.assume Q))
  val _ = refused "an axiom with the wrong sort" (fn () => K.axiom "refl" (mk [] [("T", bot ())]))
  val _ = refused "unknown axiom" (fn () => K.axiom "falsity" none)
  val _ = refused "ill-formed" (fn () => K.assume (Node ("In", [], [vx])))
  val _ = refused "a metavariable with two sorts" (fn () => K.assume (mem (Meta ("P", Term)) (class x P)))

  (* definitions *)
  fun define name args body = fn () => K.define {name = name, args = args, body = body, result = Form}
  val A = Meta ("A", Term)
  val _ = refused "definition: a free variable" (define "D1" ["A"] (mem A (Var mx)))
  val _ = refused "definition: a name for a variable" (define "D2" ["A"] (all x (mem A vx)))
  val _ = refused "definition: another metavariable" (define "D3" ["A"] (eq (Meta ("B", Term)) A))
  val _ = refused "definition: a formula as argument" (define "D4" ["P"] (neg P))
  val _ = refused "definition: a primitive symbol" (define "And" ["A"] (mem A A))
  val _ = refused "definition: through itself" (define "D5" ["A"] (neg (sy "D5" [A])))
  val _ = check "definition" ((define "D6" ["A"] (conj (mem A A) (all mx (mem (Var mx) A))) (); true))
  val _ = refused "unfold: the auxiliary variable is free" (fn () => unfold [x] (set vx))
  val set_sentence = all x (iff (set vx) (ex y (mem vx vy)))
  val _ = check "a predicate symbol is defined by a sentence"
    (let val th = K.definition "isSet" [x, y] in K.concl th = set_sentence andalso K.is_theorem th end)
  val _ = refused "definition: a bound variable twice" (fn () => K.definition "isSet" [x, x])
  val _ = refused "definition: too few bound variables" (fn () => K.definition "isSet" [x])
  val _ = refused "definition: the instance binds the argument" (fn () => K.allE vy (K.definition "isSet" [x, y]))
  val _ = refused "definition: a connective has rules" (fn () => K.definition "And" [])
  val _ = check "each defined symbol is defined by a theorem"
    (List.all (fn d => K.is_theorem (K.definition (#name d) (MKTDSPrint.bound_names d))) (K.definitions ()))

  (* ---- the rules of the connectives and quantifiers ---- *)
  (* They are enough: each symbol is equivalent to its reading by simpler symbols. *)
  val (p, q) = (mem vx vz, mem vz vx)
  fun all_set x p = bi "AllSet" x [p]
  fun all_in x a p = bi "AllIn" x [a, p]
  fun ex_in x a p = bi "ExIn" x [a, p]
  fun one x p = bi "ExUnique" x [p]
  fun reads name form reading =
    let val (f, b) = reduction form
    in check ("the rules determine " ^ name)
         (K.is_theorem f andalso K.is_theorem b andalso null (K.hyps f @ K.hyps b) andalso
          (case reading of SOME r => K.concl f = imp form r andalso K.concl b = imp r form
                         | NONE => (case (K.concl f, K.concl b) of
                              (Node ("Imp", _, [g, Node ("Ex", [y], [r])]), Node ("Imp", _, [Node ("Ex", [y'], [r']), g'])) =>
                                g = form andalso g' = form andalso y = y' andalso r = r' andalso y <> x andalso
                                r = all x (iff p (eq vx (Var y)))
                            | _ => false)))
    end
  val _ = reads "Not" (neg p) (SOME (imp p (bot ())))
  val r = eq vx vy
  val (ands, ors) = (sy "And", sy "Or")
  val _ = List.app (fn (n, ps, conjunction, disjunction) =>
      (reads ("And of " ^ n) (ands ps) (SOME conjunction); reads ("Or of " ^ n) (ors ps) (SOME disjunction)))
    [("no formula", [], imp (bot ()) (bot ()), bot ()),
     ("one formula", [p], imp (imp p (bot ())) (bot ()), p),
     ("two formulas", [p, q], imp (imps [p, q] (bot ())) (bot ()), imp (neg p) q),
     ("three formulas", [p, q, r], imp (imps [p, q, r] (bot ())) (bot ()), imps [neg p, neg q] r),
     ("a formula twice", [p, p], imp (imps [p, p] (bot ())) (bot ()), imp (neg p) p),
     ("a formula and its negation", [p, imp p (bot ()), neg p],
      imp (imps [p, imp p (bot ()), neg p] (bot ())) (bot ()), imps [neg p, neg (imp p (bot ()))] (neg p))]
  val _ = reads "Iff" (iff p q) (SOME (conj (imp p q) (imp q p)))
  val _ = reads "Ex" (ex x p) (SOME (neg (all x (neg p))))
  val _ = reads "ExUnique" (one x p) NONE
  val _ = reads "AllSet" (all_set x p) (SOME (all x (imp (set vx) p)))
  val _ = reads "AllIn" (all_in x vy p) (SOME (all x (imp (mem vx vy) p)))
  val _ = reads "ExIn" (ex_in x vy p) (SOME (ex x (conj (mem vx vy) p)))
  (* They are not too strong: each demand of a rule is refused when it is not met. *)
  val a = K.assume
  val _ = refused "notI: not falsity" (fn () => K.notI p (a p))
  val _ = refused "notE: another formula" (fn () => K.notE (a (neg p)) (a q))
  fun says name th (hs, e) = check name (K.hyps th = hs andalso K.concl th = e andalso null (K.conds th))
  val _ = says "andI of three" (K.andI [a p, a q, a p]) ([p, q], ands [p, q, p])
  val _ = says "andI of none" (K.andI []) ([], ands [])
  val _ = says "andE: the last member" (K.andE 3 (a (ands [p, q, r]))) ([ands [p, q, r]], r)
  val _ = refused "andE of a disjunction" (fn () => K.andE 1 (a (disj p q)))
  val _ = refused "andE: member 0" (fn () => K.andE 0 (a (conj p q)))
  val _ = refused "andE: member 3 of 2" (fn () => K.andE 3 (a (conj p q)))
  val _ = refused "andE of the empty conjunction" (fn () => K.andE 1 (a (ands [])))
  val _ = says "orI: the second of three" (K.orI 2 [p, r] (a q)) ([q], ors [p, q, r])
  val _ = says "orI: the only member" (K.orI 1 [] (a q)) ([q], ors [q])
  val _ = refused "orI: a member before it is no formula" (fn () => K.orI 2 [vx] (a p))
  val _ = refused "orI: a member after it is no formula" (fn () => K.orI 1 [vx] (a p))
  val _ = refused "orI: member 0" (fn () => K.orI 0 [q] (a p))
  val _ = refused "orI: member 3 of 2" (fn () => K.orI 3 [q] (a p))
  val same = eq vx vx
  val _ = refused "orE of a conjunction" (fn () => K.orE p (a (conj p p)) [a p, a p])
  val _ = refused "orE: another conclusion" (fn () => K.orE p (a (disj p q)) [a p, a q])
  val _ = refused "orE: a case too few" (fn () => K.orE p (a (disj p q)) [a p])
  val _ = refused "orE: a case too many" (fn () => K.orE p (a (ors [p])) [a p, a p])
  val _ = refused "orE: the conclusion is no formula" (fn () => K.orE vx (a (ors [])) [])
  val _ = says "orE: only its own cases are discharged" (K.orE same (a (disj p q)) [a same, a same]) ([disj p q, same], same)
  val _ = says "orE: a case does not discharge the formula of another" (K.orE same (a (disj p q)) [K.andE 2 (K.andI [a q, a same]), a same])
    ([disj p q, q, same], same)
  val _ = says "orE of three" (K.orE same (a (ors [p, q, r])) (List.map (fn e => K.andE 2 (K.andI [a e, refl vx])) [p, q, r])) ([ors [p, q, r]], same)
  val _ = says "orE of the empty disjunction" (K.orE p (a (ors [])) []) ([ors []], p)
  (* side conditions go through all members of a list; its code depends on their number *)
  val _ = refused "allI: free in the last member of a hypothesis" (fn () => K.allI x (a (ands [eq vy vy, eq vy vy, p])))
  val _ = check "a list and a nested list have different codes"
    (length (List.foldl (fn (e, es) => if member e es then es else e :: es) []
       (List.map (fn e => K.statement (NotFree (x, e)))
          [ands [], ors [], ands [p], ands [p, q], ands [p, q, r], ands [p, ands [q, r]], ands [ands [p, q], r]])) = 7)
  val _ = check "a condition about a list is proved in the theory"
    (K.is_theorem (S.metalemma (NotFree (V "u", ands [p, q, r]))) andalso K.is_theorem (S.metalemma (FreeFor (vy, x, ors [p, r, ex z p]))))
  (* display *)
  val shown = MKTDSPrint.scope
  val (one_p, x_in_z) = (shown (ands [p]), shown p)
  val _ = check "lists are shown apart"
    (shown (ands []) = s_conj ^ "[]" andalso shown (ors []) = s_disj ^ "[]" andalso one_p = s_conj ^ "[" ^ x_in_z ^ "]" andalso
     shown (neg (ands [])) = s_neg ^ s_conj ^ "[]" andalso
     shown (ands [p, q, r]) <> shown (ands [p, ands [q, r]]) andalso shown (ands [p, ands [q, r]]) <> shown (ands [ands [p, q], r]))
  val _ = refused "iffI: not the converse" (fn () => K.iffI (a (imp p q)) (a (imp p q)))
  val _ = refused "iffE1 of an implication" (fn () => K.iffE1 (a (imp p q)))
  val _ = refused "exI: another instance" (fn () => K.exI x p vy (a p))
  val _ = refused "exI: capture" (fn () => K.exI x (all y (mem vx vy)) vy (a (all y (mem vy vy))))
  val _ = refused "exE: x is free in the conclusion" (fn () => K.exE (a (ex x p)) (a p))
  val _ = refused "exE: x is free in a hypothesis" (fn () =>
    K.exE (a (ex x p)) (K.andE 1 (K.andI [a (set vy), a p, a q])))
  val _ = refused "exUniqueI: another equation" (fn () => K.exUniqueI x p vy (a (mem vy vz)) (a (eq vx vz)))
  val _ = refused "exUniqueI: another instance" (fn () => K.exUniqueI x p vy (a p) (a (eq vx vy)))
  val _ = refused "exUniqueI: x is free in a hypothesis" (fn () => K.exUniqueI x p vy (a (mem vy vz)) (a (eq vx vy)))
  val _ = refused "exUniqueI: x is free in the term" (fn () => K.exUniqueI x p vx (a p) (refl vx))
  val _ = refused "exUniqueE1 of an existential formula" (fn () => K.exUniqueE1 (a (ex x p)))
  val _ = refused "exUniqueE2: another instance" (fn () => K.exUniqueE2 vx vy (a (one x p)) (a p) (a p))
  val _ = refused "exUniqueE2: capture" (fn () =>
    K.exUniqueE2 vy vy (a (one x (all y (mem vx vy)))) (a (all y (mem vy vy))) (a (all y (mem vy vy))))
  val _ = refused "allSetI: x is free in a hypothesis" (fn () => K.allSetI x (a p))
  val _ = check "allSetI: only isSet x is discharged" (K.concl (K.allSetI x (a (set vx))) = all_set x (set vx) andalso null (K.hyps (K.allSetI x (a (set vx)))))
  val _ = refused "allSetE: no set" (fn () => K.allSetE (a (all_set x p)) (a p))
  val _ = refused "allSetE: capture" (fn () => K.allSetE (a (all_set x (ex y (mem vx vy)))) (a (set vy)))
  val _ = refused "allInI: x is free in a hypothesis" (fn () => K.allInI x vy (a p))
  val _ = refused "allInI: x is free in the class" (fn () => K.allInI x vx (a (mem vx vx)))
  val _ = refused "allInE: another class" (fn () => K.allInE (a (all_in x vy p)) (a (mem vx vz)))
  val _ = refused "allInE: capture" (fn () => K.allInE (a (all_in x vz (ex y (mem vx vy)))) (a (mem vy vz)))
  val _ = refused "allInE: x is free in the class" (fn () => K.allInE (a (all_in x vx p)) (a (mem vz vx)))
  val _ = refused "exInI: another instance" (fn () => K.exInI x q (a (mem vy vz)) (a (mem vy vz)))
  val _ = refused "exInI: x is free in the class" (fn () => K.exInI x p (a (mem vx vx)) (a p))
  val _ = refused "exInE: x is free in the conclusion" (fn () => K.exInE (a (ex_in x vy p)) (a p))
  val _ = refused "exInE: x is free in the class" (fn () => K.exInE (a (ex_in x vx p)) (a (set vy)))

  (* theorem schemes: the conditions of an instance stay until they are proved *)
  fun scheme name = #theorem (valOf (List.find (fn s => #name s = name) MKTDSTheorems.schemes))
  val rename = scheme "rename_all"
  val good = K.instantiate (mk [("x", x), ("y", z)] [("P", ex y (not_equal vx vy))]) rename
  val bad = K.instantiate (mk [("x", x), ("y", y)] [("P", ex y (not_equal vx vy))]) rename
  val _ = check "a scheme is no theorem" (not (K.is_theorem rename))
  val _ = check "an instance is no theorem before its conditions are proved"
    (not (K.is_theorem good) andalso List.all (holds []) (K.conds good) andalso K.is_theorem (S.discharge_all good))
  val _ = check "a false instance" (K.concl bad = imp other (all y (ex y (not_equal vy vy))) andalso not (List.all (holds []) (K.conds bad)))
  val _ = refused "a false condition is not proved" (fn () => S.discharge_all bad)
  val _ = refused "discharge: another statement" (fn () => K.discharge (S.metalemma (Distinct (x, y))) bad)
  val _ = refused "discharge: a hypothesis is left" (fn () => K.discharge (K.assume (K.statement (hd (K.conds good)))) good)
  val _ = refused "discharge: by a conditional theorem" (fn () =>
    let val c = hd (K.conds good) val s = K.statement c
    in K.discharge (K.with_conditions [Distinct (x, x)] (S.metalemma c)) good end)
  val _ = refused "a statement with a metavariable" (fn () => K.statement (NotFree (x, P)))
  val _ = refused "an instance of the wrong sort" (fn () => K.instantiate (mk [] [("P", vx)]) rename)
  val _ = check "all_and has no condition, but metavariables"
    (null (K.conds (scheme "all_and")) andalso not (K.is_theorem (scheme "all_and")))

  (* ---- a scheme uses a scheme ---- *)
  structure U = MKTDSSchemes
  val (mz, mw) = (MV "z", MV "w")
  fun both_ways name own a s plain =
    let val th = U.theorem (U.instance own a s)
    in check name (K.conds th = own andalso K.concl th = K.concl (K.with_conditions own (K.instantiate a (scheme plain)))) end
  (* the condition: x is not free in all x. P *)
  val _ = both_ways "a condition that always holds is not collected" [] (mk [] [("P", all mx P)]) (MKTDSTheorems.proof_of_scheme "vacuous_all") "vacuous_all"
  val _ = check "the pedestal alone collects it"
    (not (null (K.conds (K.instantiate (mk [] [("P", all mx P)]) (scheme "vacuous_all")))))
  val own = [NotFree (mx, P), NotFree (mx, Q)]
  val _ = both_ways "the condition of P & Q follows from those of P and Q" own (mk [] [("P", conj P Q)]) (MKTDSTheorems.proof_of_scheme "vacuous_all") "vacuous_all"
  val _ = refused "a condition that does not follow" (fn () => U.instance [NotFree (mx, P)] (mk [] [("P", conj P Q)]) (MKTDSTheorems.proof_of_scheme "vacuous_all"))
  val _ = refused "a condition that is false" (fn () => U.instance [] (mk [("x", x)] [("P", conj P (mem vx vx))]) (MKTDSTheorems.proof_of_scheme "vacuous_all"))
  val _ = refused "capture in a scheme" (fn () => U.instance [Distinct (mx, mz)] (mk [] [("P", ex mz (conj P (mem (Var mx) (Var mz)))), ("T", Var mz)]) (MKTDSTheorems.proof_of_scheme "ex_intro"))
  (* class_member uses an axiom with a condition; w is bound in the formula *)
  val own = [Distinct (mx, mw), Distinct (mx, MV "y"), NotFree (mw, T), FreeFor (T, mx, P)]
  val formula = ("P", all mw (imp P (neg (mem (Var mx) (Var mw)))))
  val th = U.theorem (U.instance own (mk [] [formula]) (MKTDSTheorems.proof_of_scheme "class_member"))
  val _ = check "class_member for a formula with a binder"
    (List.all (fn c => member c own) (K.conds th) andalso null (K.hyps th) andalso
     K.concl th = K.concl (K.with_conditions own (K.instantiate (mk [] [formula]) (scheme "class_member"))))
  (* ex_elim of the library, proved from all_imp for not Q and not P; its condition is that x is not free in Q *)
  local
    open U
    val (h, e, n) = (all mx (imp P Q), ex mx P, neg Q)
    val moved = instance [NotFree (mx, Q)] (mk [] [("P", n), ("Q", neg P)]) (MKTDSTheorems.proof_of_scheme "all_imp")
    val none_of = allI mx (impI n (notI P (notE (assume n) (impE (allE (Var mx) (assume h)) (assume P)))))
    val each = impE (impE moved none_of) (assume n)
    val falsity = exE (assume e) (notE (allE (Var mx) each) (assume P))
    val dn = axiom "double_negation" (mk [] [("P", Q)])
  in
    val again = impI h (impI e (impE dn (impI (imp Q (bot ())) (impE (impI n falsity) (notI Q (impE (assume (imp Q (bot ()))) (assume Q)))))))
  end
  val _ = check "ex_elim from all_imp has the statement and the condition of the library"
    (K.concl (U.theorem again) = K.concl (scheme "ex_elim") andalso K.conds (U.theorem again) = K.conds (scheme "ex_elim")
     andalso null (K.hyps (U.theorem again)))
  (* the rules of lists in a scheme: three members and none *)
  local
    open U
    val three = Node ("And", [], [P, Q, bot ()])
    val turned = Node ("Or", [], [Q, P, (bot ())])
    val list = impI three (orI 2 [Q, (bot ())] (orE P (orI 1 [Q] (andE 1 (assume three))) [assume P, impE (impI Q (andE 1 (assume three))) (assume Q)]))
    val empty = impI (Node ("Or", [], [])) (orE Q (assume (Node ("Or", [], []))) [])
    val a = mk [] [("P", ex mz (mem (Var mz) T)), ("Q", neg P)]
    fun same s =
      let val (th, plain) = (U.theorem (U.instance [] a s), K.instantiate a (U.theorem s))
      in K.concl th = K.concl plain andalso null (K.hyps th) andalso null (K.conds th) end
  in
    val _ = check "the rules of lists run again" (same list andalso same empty)
    val _ = check "the list of three members" (K.concl (U.theorem list) = imp three turned)
  end
  (* leibniz decides its condition alone, so the instance is refused although the condition follows *)
  val equal = U.impE (U.axiom "leibniz" (mk [("x", mx)] [("P", P), ("S", Var mx), ("T", T)])) (U.assume (eq (Var mx) T))
  val _ = refused "leibniz: a condition that follows, but not without the conditions given" (fn () => U.instance [NotFree (mx, P)] none equal)
  (* a use of a scheme that uses a scheme *)
  val _ = both_ways "two levels of use" [Distinct (mx, mw), NotFree (mx, P)] (mk [] [("Q", all mw (conj P (ex mx Q)))]) again "ex_elim"
  val _ = refused "two levels of use: a condition that does not follow" (fn () =>
    U.instance [NotFree (mx, P)] (mk [] [("Q", Q)]) again)

  (* ---- metalemmas of several conditions, and of conditions with metavariables ---- *)
  fun statements cs = ands (List.map K.statement cs)
  val _ = check "one metalemma for all conditions of an instance"
    (let val lemma = S.metalemma_of_all (K.conds good)
     in length (K.conds good) > 1 andalso K.is_theorem lemma andalso null (K.hyps lemma) andalso
        K.concl lemma = statements (K.conds good) andalso K.is_theorem (S.discharge_by lemma good) end)
  val _ = refused "one metalemma: a condition is false" (fn () => S.metalemma_of_all (K.conds bad))
  val _ = check "a metalemma of other conditions removes nothing"
    (K.conds (S.discharge_by (S.metalemma_of_all [Distinct (x, y)]) good) = K.conds good)
  (* the conditions of a scheme that uses class_member for the formula "for all w, P implies that x is not in w" *)
  val given = [Distinct (mx, mw), Distinct (mx, MV "y"), Distinct (mw, MV "y"), NotFree (mw, T), NotFree (MV "y", T), FreeFor (T, mx, P)]
  val using = K.instantiate (mk [] [formula]) (scheme "class_member")
  val general = S.metalemma_scheme given (K.conds using)
  val _ = check "the conditions of a used scheme follow by one metalemma with metavariables"
    (K.is_theorem (#theorem general) andalso null (K.hyps (#theorem general)))
  val a_use = mk [("x", x), ("y", y), ("w", V "w")] [("P", ex z (mem vx vz)), ("T", class x (eq vx vz))]
  val _ = refused "a condition given is false for the instance" (fn () => S.at_instance general a_use)
  val a_use = mk [("x", x), ("y", y), ("w", V "w")] [("P", ex z (mem vx vz)), ("T", class x (eq vx vx))]
  val used = K.instantiate a_use using
  val _ = check "it gives the metalemma of an instance"
    (K.concl (S.at_instance general a_use) = statements (List.map (assign_cond a_use) (K.conds using)) andalso
     not (null (K.conds used)) andalso K.is_theorem (S.discharge_by (S.at_instance general a_use) used))
  fun follows given c = (ignore (S.metalemma_scheme given [c]); true) handle MKTDS _ => false
  val _ = check "metavariables: what follows"
    (follows [] (NotFree (mx, all mx P)) andalso follows [NotFree (mx, P), NotFree (mx, Q)] (NotFree (mx, conj P Q)) andalso
     follows [Distinct (MV "y", mx)] (NotFree (mx, set (Var (MV "y")))) andalso follows [NotFree (mx, P)] (FreeFor (T, mx, P)) andalso
     follows [NotFree (MV "P", P)] (NotFree (MV "P", neg P)))
  val _ = check "metavariables: what does not follow"
    (not (List.exists (fn (given, c) => follows given c)
       [([], NotFree (mx, P)), ([NotFree (mx, P)], NotFree (mx, conj P Q)), ([], Distinct (mx, MV "y")), ([], Distinct (mx, y)),
        ([], NotFree (mx, set (Var mx))), ([], NotFree (mx, set (Var (MV "y")))), ([], NotFree (mx, all (MV "y") (eq vx vx))),
        ([], FreeFor (T, mx, P)), ([FreeFor (T, mx, P)], FreeFor (T, mx, ex mw P))]))

  (* the prover succeeds exactly for the conditions that hold *)
  val seed = ref 0w12345 : Word.word ref
  fun random n =
    (seed := Word.andb (!seed * 0w1103515245 + 0w12345, 0wx7fffffff); Word.toInt (Word.mod (Word.>> (!seed, 0w8), Word.fromInt n)))
  fun name () = List.nth ([x, y, z], random 3)
  fun term 0 = Var (name ())
    | term n = case random 4 of 0 => class (name ()) (form (n - 1)) | 1 => choice (term (n - 1)) | _ => Var (name ())
  and form 0 = mem (term 0) (term 0)
    | form n = case random 6 of
        0 => imp (form (n - 1)) (form (n - 1)) | 1 => all (name ()) (form (n - 1)) | 2 => ex (name ()) (form (n - 1))
      | 3 => eq (term (n - 1)) (term (n - 1)) | 4 => set (term (n - 1)) | _ => mem (term (n - 1)) (term (n - 1))
  fun random_condition () = case random 5 of
      0 => Distinct (name (), name ()) | 1 => NotFree (name (), form 3) | _ => FreeFor (term 2, name (), form 3)
  fun proved c = K.concl (S.metalemma c) = K.statement c handle MKTDS _ => false
  val conditions = List.tabulate (300, fn _ => random_condition ())
  val wrong = List.filter (fn c => proved c <> holds [] c) conditions
  val _ = check "a condition is proved exactly when it holds" (null wrong)
  val _ = check "conditions of both kinds were tried"
    (List.exists (holds []) conditions andalso List.exists (not o holds []) conditions)

  (* ---- coded theories ---- *)
  structure C = MKTDSProofCodes
  structure SP = MKTDSSelectorProofs
  (* the codes of the connectives are those of the pedestal; both sides have the same codes when the definitions are opened *)
  fun same_code name s t = check name
    (let val (n, _, _) = MKTDSProver.opened ["code_bot", "code_imp", "code_all", "implication_sign", "universal_sign"] (eq s t)
     in case n of Node (_, _, [l, r]) => l = r | _ => false end)
  val _ = same_code "the code of falsity" C.code_bot (C.pedestal_code (bot ()))
  val _ = same_code "the code of an implication" (C.oimp (C.pedestal_code p) (C.pedestal_code q)) (C.pedestal_code (imp p q))
  val open_x = V ""
  val _ = same_code "the code of a universal formula" (C.code_all (C.pedestal_code (mem (Var open_x) vx))) (C.pedestal_code (all open_x (mem (Var open_x) vx)))
  (* isInstance is the substitution of the pedestal, and fails exactly where the pedestal refuses it *)
  fun code_of_term t = case K.statement (NotFree (x, t)) of Node (_, _, [_, c]) => c | _ => raise MKTDS "code_of_term"
  fun instance_agrees t e =
    let val possible = holds [] (FreeFor (t, open_x, e))
    in case SOME (K.concl (SP.instance_theorem (code_of_term t) (C.pedestal_code e))) handle MKTDS _ => NONE of
         SOME (Node ("isInstance", _, [r, _, _])) => possible andalso r = C.pedestal_code (put [] t open_x e)
       | _ => not possible end
  val names = [open_x, x, y]
  fun a_name () = List.nth (names, random 3)
  fun open_form 0 = mem (Var (a_name ())) (Var (a_name ()))
    | open_form n = case random 4 of
        0 => imp (open_form (n - 1)) (open_form (n - 1)) | 1 => all (List.nth ([x, y], random 2)) (open_form (n - 1))
      | 2 => all open_x (open_form (n - 1)) | _ => neg (open_form (n - 1))
  val instances = List.tabulate (60, fn _ => (Var (List.nth ([x, y, z], random 3)), open_form 3))
  val _ = check "isInstance is the substitution of the pedestal" (List.all (fn (t, e) => instance_agrees t e) instances)
  val _ = check "instances of both kinds were tried"
    (List.exists (fn (t, e) => holds [] (FreeFor (t, open_x, e))) instances andalso
     List.exists (fn (t, e) => not (holds [] (FreeFor (t, open_x, e)))) instances)
  (* coded Peano arithmetic: its language has the codes of the pedestal, and substitution is checked *)
  structure PA = MKTDSArithmetic
  local
    fun open_code e = let val (n, _, _) = MKTDSProver.opened PA.language (eq e e) in case n of Node (_, _, [l, _]) => l | _ => e end
    fun node s es = Node (s, [], es)
    val (cx, zero_) = (code_of_term vx, node "0" [])
    val whole = all x (eq (node "+" [node "S" [vx], node "*" [vx, zero_]]) vx)
    val x_name = case cx of Node (_, _, [n]) => n | _ => raise MKTDS "x_name"
    val coded = PA.forall x_name (PA.equal (PA.plus (PA.succ cx) (PA.times cx PA.pa_zero)) cx)
    val (empty_, one_) = (Node ("empty_class", [], []), Node ("bit0", [], [Node ("empty_class", [], [])]))
    val (v0, v1) = (PA.variable empty_, PA.variable one_)
  in
    val _ = check "the code of a formula of arithmetic" (open_code coded = open_code (C.pedestal_code whole))
    val _ = check "substitution in arithmetic" (null (K.hyps (PA.substituted (PA.forall one_ (PA.equal PA.pa_zero v1)) (PA.forall one_ (PA.equal v0 v1)) empty_ PA.pa_zero)))
    val _ = refused "substitution in arithmetic: a wrong result" (fn () => PA.substituted (PA.equal v0 PA.pa_zero) (PA.equal v0 v0) empty_ PA.pa_zero)
    val _ = refused "substitution in arithmetic: a caught variable" (fn () => PA.substituted (PA.forall one_ (PA.equal v1 v1)) (PA.forall one_ (PA.equal v0 v1)) empty_ v1)
    val _ = refused "a wrong axiom of arithmetic" (fn () => PA.axiom_proved "reflexivity_axioms" (PA.equal PA.pa_zero v0) [] [PA.pa_zero] [PA.zero_term])
  end
  (* the verifier: for a condition that holds, the formula that is proved is the code of the statement of the condition *)
  structure MV = MKTDSMetalemmaVerifier
  local
    fun open_all e = let val (n, _, _) = MKTDSProver.opened (MV.quotation_symbols @ PA.language @ ["code_neg"]) (eq e e)
                     in case n of Node (_, _, [l, _]) => l | _ => e end
    fun coded c = C.pedestal_code (case K.statement c of Node ("Not", _, [p]) => imp p (bot ()) | p => p)
    fun agrees c = case K.concl (MV.verified c) of
        Node (_, _, [Node (_, _, [_, Node (_, _, [_, Node ("Proves", _, [_, f])])])]) => null (K.hyps (MV.verified c)) andalso open_all f = open_all (coded c)
      | _ => false
    val some = [Distinct (x, y), NotFree (x, all x (mem vx vy)), NotFree (x, eq vy vy), FreeFor (vy, x, all z (mem vx vz)), FreeFor (vx, y, all y (eq vy vx))]
  in
    val _ = check "the verifier proves the code of the condition" (List.all agrees some)
    val _ = refused "the verifier: a false condition" (fn () => MV.verified (NotFree (x, mem vx vy)))
  end
  (* derivations inside a coded theory: wrong ones give no theorem *)
  val (fa, fb) = (Var (V "a"), Var (V "b"))
  val d = Var (V "d")
  val _ = refused "derive: another premise" (fn () => C.derive_proof [] d (C.App (C.Known (K.assume (C.proof vx (C.oimp fa fb) d)), C.Known (K.assume (C.proof vy fb d)))))
  val _ = refused "derive: an open assumption" (fn () => C.derive_proof [] d (C.Hyp fa))
  val _ = refused "derive: another formula" (fn () => C.derive [] d (C.oimp fa fb) (C.Lam (fa, C.Hyp fa)))
  val _ = refused "by: no tautology" (fn () => MKTDSProver.by [K.assume (disj p q)] p)
  val by = MKTDSProver.by
  val _ = check "by: lists" (List.all (fn e => null (K.hyps (by [] e)) andalso K.concl (by [] e) = e)
    [ands [], neg (ors []), iff (ands [p]) p, iff (ors [p]) p, iff (ands [p, q, r]) (conj p (conj q r)), iff (ors [p, q, r]) (disj (disj p q) r),
     iff (neg (ands [p, q, r])) (ors [neg p, neg q, neg r]), iff (neg (ors [p, q, r])) (ands [neg p, neg q, neg r])])
  val _ = refused "by: one member of a disjunction" (fn () => by [a (ors [p, q, r])] (ors [p, q]))
  val _ = refused "by: a conjunction from two of three members" (fn () => by [a p, a q] (ands [p, q, r]))
  val _ = check "by: a tautology" (null (K.hyps (MKTDSProver.by [] (disj (imp p q) (imp q p)))))

  (* the axioms are those of BASE, all definitions unfolded *)
  val _ = List.app (fn (n, _) =>
      if String.isPrefix "comprehension" n then ()
      else check ("axiom of BASE " ^ n) (K.is_theorem (MKTDSFromBase.leaf [] (BasePedestal.axiom n))))
    BaseLanguage.axioms
  (* ---- the source format ---- *)
  structure F = MKTDSReader
  fun read text = F.read {scheme = fn n => SOME (MKTDSTheorems.proof_of_scheme n) handle MKTDS _ => NONE, theorem = fn _ => NONE} ("theory MKTDS;\n" ^ text)
  fun not_read name why text = check ("a .mktds file is refused: " ^ name)
    ((ignore (read text); false) handle MKTDS m => String.isSubstring why m)
  fun read_scheme text = case read text of [F.Scheme {proof, ...}] => U.theorem proof | _ => raise MKTDS "read_scheme"
  val by_impI = " proof p = assume (P); done = impI (P) p; qed done;"
  val _ = check "a scheme is read" (K.concl (read_scheme ("scheme s \"\" : P --> P" ^ by_impI)) = imp P P)
  val _ = check "a scheme that uses a scheme is read"
    (let val th = read_scheme ("scheme s \"\" : (P /\\ Q) --> (forall x. P /\\ Q) if x not free in P, x not free in Q" ^
                               " proof done = scheme vacuous_all [P := (P /\\ Q)]; qed done;")
     in K.conds th = [NotFree (mx, P), NotFree (mx, Q)] end)
  val _ = check "the notation of formulas"
    (let fun form text = K.concl (read_scheme ("scheme s \"\" : (" ^ text ^ ") --> (" ^ text ^ ") proof p = assume (" ^ text ^
                                                "); done = impI (" ^ text ^ ") p; qed done;"))
         fun says text e = form text = imp e e
         val (mvx, mvy) = (Var mx, Var (MV "y"))
     in says "P /\\ Q /\\ P" (ands [P, Q, P]) andalso says "P /\\ (Q /\\ P)" (ands [P, ands [Q, P]]) andalso says "/\\[]" (ands []) andalso
        says "\\/[P]" (ors [P]) andalso says "P --> Q --> P" (imps [P, Q] P) andalso says "~ P \\/ Q" (ors [neg P, Q]) andalso
        says "x notin {y | y != T}" (neg (mem mvx (class (MV "y") (neg (eq mvy T))))) andalso
        says "exists! x. x in T" (bi "ExUnique" mx [mem mvx T]) andalso says "forall x set. exists y in T. x = y" (all_set mx (ex_in (MV "y") T (eq mvx mvy))) andalso
        says "choice(T) = omega" (eq (choice T) (sy "omega" [])) andalso says "Subclass(T, x)" (sy "Subclass" [T, mvx]) andalso
        says "T[S/x] = S" (eq (Sub (T, Meta ("S", Term), mx)) (Meta ("S", Term))) andalso
        says "\\alpha_1 in A_{ij}" (mem (Var (MV "\\alpha_1")) (Meta ("A_{ij}", Term))) end)
  (* ---- "Bot": the code of a name ---- *)
  val coded_names = ["Bot", "Imp", "=", "+", "x", "\\alpha_1", "a name"]
  val _ = check "the code of a name is that of the pedestal"
    (List.all (fn n => K.statement (Distinct (V n, V "y")) = neg (eq (MKTDSPrint.name_code n) (MKTDSPrint.name_code "y"))) coded_names)
  val _ = check "the code of a name is shown as a string"
    (List.all (fn n => MKTDSPrint.scope (sy "code_const" [MKTDSPrint.name_code n]) = "code_const(\"" ^ n ^ "\")") coded_names)
  val _ = check "other lists of bits are shown by their bits"
    (let fun bit0 t = sy "bit0" [t]
         val empty = sy "empty_class" []
     in List.map MKTDSPrint.scope [empty, bit0 empty, sy "bit1" [bit0 empty], MKTDSPrint.name_code "\"", MKTDSPrint.name_code "\n", bit0 (Var x)]
        = [s_empty_set, "'0'b", "'10'b", "'00100010'b", "'00001010'b", "bit0(x)"] end)
  val _ = check "a string in a .mktds file is the code of the name"
    (K.concl (read_scheme "scheme s \"\" : x = \"Bot\" --> x = \"Bot\" proof p = assume (x = \"Bot\"); done = impI (x = \"Bot\") p; qed done;")
     = (let val p = eq (Var mx) (MKTDSPrint.name_code "Bot") in imp p p end))
  val _ = check "bits in a .mktds file"
    (K.concl (read_scheme "scheme s \"\" : x = '01'b --> x = '01'b proof p = assume (x = '01'b); done = impI (x = '01'b) p; qed done;")
     = (let val p = eq (Var mx) (sy "bit0" [sy "bit1" [sy "empty_class" []]]) in imp p p end))
  val _ = check "a name written like LaTeX is shown with its letter"
    (MKTDSPrint.scope (mem (Var (V "\\alpha_1")) (Meta ("A_{ij}", Term))) = g_greek_small_alpha ^ "_1 " ^ String.concat (String.tokens Char.isSpace s_in) ^ " A_{ij}")
  val _ = List.app (fn (name, why, text) => not_read name why text)
    [("a second theory line", "scheme, theorem or discouraged expected", "theory BASE;"),
     ("a condition is not stated", "not among the side conditions", "scheme s \"\" : P --> (forall x. P) proof p = assume (P); a = allI x p; done = impI (P) a; qed done;"),
     ("another statement", "the last step proves", "scheme s \"\" : P --> Q" ^ by_impI),
     ("an assumption is left", "an assumption is left", "scheme s \"\" : P proof p = assume (P); qed p;"),
     ("a step that is wrong", "step q: impE", "scheme s \"\" : P --> P proof p = assume (P); q = impE p p; qed q;"),
     ("a step that does not exist", "no step q", "scheme s \"\" : P --> P proof p = impI (P) q; qed p;"),
     ("two steps of one name", "two steps p", "scheme s \"\" : P --> P proof p = assume (P); p = impI (P) p; qed p;"),
     ("an unknown rule", "no rule cheat", "scheme s \"\" : P proof p = cheat (P); qed p;"),
     ("a metavariable in a theorem", "no metavariable", "theorem s \"\" : P --> P" ^ by_impI),
     ("a mix of two connectives", "expected", "scheme s \"\" : P /\\ Q \\/ P" ^ by_impI),
     ("a scheme declared twice", "declared before", "scheme s \"\" : P --> P" ^ by_impI ^ " scheme s \"\" : P --> P" ^ by_impI),
     ("a false side condition", "s: a side condition is not proved",
      "theorem s \"\" : x = x --> (forall x. x = x) proof done = scheme vacuous_all [x := x, P := (x = x)]; qed done;"),
     ("a malformed name", "backslash", "scheme s \"\" : \\Foo_1 --> P" ^ by_impI),
     ("a label with an unknown reason", "unknown reason", "discouraged all_and : old;")]
  val _ = check "element_induction of the .mktds file is the theorem of mktds_set_induction.ML"
    (K.concl (MKTDSTheoryFiles.theorem "element_induction") = K.concl MKTDSSetInduction.element_induction)
  val _ = check "the definitions of .mktds libraries are none of the system"
    (let val names = List.map #name MKTDSProofCodes.system_definitions in member "isSet" names andalso not (member "complement" names) end)
  (* ---- the labels "usage discouraged" ---- *)
  val names = List.map #name MKTDSTheorems.schemes @ List.map #name MKTDSTheorems.entries
  val faults = DiscouragedUsage.faults {labels = !MKTDSTheorems.labels, known = fn n => member n names, citations = MKTDSTheorems.citations}
  val _ = check ("labels: " ^ String.concatWith "; " faults) (null faults andalso not (null (!MKTDSTheorems.labels)))
  val _ = check "labels: a citation of a discouraged scheme is found"
    (length (DiscouragedUsage.faults {labels = [("class_member", {reason = DiscouragedUsage.Demonstration, use = [], allowed = ["russell_class_is_proper"]})],
                                      known = fn n => member n names, citations = MKTDSTheorems.citations}) = 1)
  val _ = check "every theorem is one" (List.all (fn e => K.is_theorem (#theorem e) andalso null (K.hyps (#theorem e))) MKTDSTheorems.entries)
in end;
