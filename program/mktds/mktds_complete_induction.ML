(* program/mktds/mktds_complete_induction.ML: PA proves complete induction for each formula p: if for all x "p(y) for all y < x" implies p(x), then
   p(x) for all x; with the proof written out as a term. Example 1 of S. Artemov, "Serial Properties, Selector Proofs, and the Provability of
   Consistency" (arXiv:2403.12272). Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_induction.ML.dev.md.

   x is the variable with the empty name, e is p with the variable y for x, and y is not free in p. The proof is that of the paper: the axiom of
   induction for the formula "for all y < x, e". *)
use "mktds/mktds_explicit_proofs.ML";
use "mktds/mktds_proof_contexts.ML";
structure MKTDSCompleteInduction =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSExplicitProofs
    open MKTDSExtensionArithmetic MKTDSExtensionNumeralSums
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure S = MKTDSSelectorProofs
    structure U = MKTDSSubstitutionValues
    val (x_, b_, d_) = (F.x_, F.b_, F.d_)          (* d_ is bound in "at most" *)
    val (forall, variable, succ, zero_) = (A.forall, A.variable, A.succ, A.pa_zero)
    val (x, y) = (variable x_, variable vy)
    val [p, e, t] = List.map V ["p", "e", "t"]
    val (x', y') = (V "x", V "y")
    val [vp, ve, vt, vw] = List.map Var [p, e, t, V "w"]
    fun no a = oimp a code_bot
  in
    (* ---- the formulas ---- *)
    fun below_code t u = code_most (succ t) u                                       (* t < u *)
    val () = define_term ("code_for_all_below", ["y", "t", "e"], forall vy (oimp (below_code y vt) ve))
    val () = define_term ("complete_induction", ["y", "p", "e"],
          oimp (forall x_ (oimp (sy "code_for_all_below" [vy, x, ve]) vp)) (forall x_ vp))
    (* two theorems of PA: no number is less than 0; if b < S(x) and not b < x, then x = b *)
    fun nothing_below b = no (below_code b zero_)
    fun last_below b = oimp (below_code b (succ x)) (oimp (no (below_code b x)) (A.equal x b))
    val () = List.app define_term
      [("code_nothing_below_zero", [], forall b_ (nothing_below (variable b_))),
       ("code_last_below_next", [], forall b_ (last_below (variable b_)))]
    val (nothing_law, last_at) = (sy "code_nothing_below_zero" [], sy "code_last_below_next" [])
    val last_law = forall x_ last_at
    val () = constructors := !constructors @ ["code_for_all_below", "complete_induction", "code_nothing_below_zero", "code_last_below_next"]

    fun opened_law s q th = move (fn w => shows_ (q w)) (sym (unfold [] s)) th
    and shows_ q = proves A.pa q
    val nothing_is_proved =
      let val (_, th) = by_points (forall b_ (nothing_below (variable b_))) (fn q => case q of
            Node (_, [z], [_, Node (_, _, [e, bot])]) => 
              let val hz = point_of (Var (fresh ())) val h = assume (put [] (element hz) z e)
              in allInI (case element hz of Var v => v | _ => z) points (impI (concl h) (with_most h (fn (hk, e) =>
                   absurd bot [hz, hk] [(one_, e)] (sum (element hz) (element hk))))) end
          | _ => raise MKTDS "nothing_is_proved")
      in opened_law nothing_law (fn w => w) th end
    val last_is_proved =
      let val (_, th) = by_points (forall x_ (forall b_ (last_below (variable b_)))) (fn q => case q of
            Node (_, [z], [_, Node (_, [z'], [_, r])]) =>
              let val (v, v') = (fresh (), fresh ()) val (hx, hb) = (point_of (Var v), point_of (Var v'))
              in case put [] (Var v') z' (put [] (Var v) z r) of
                  Node (_, _, [l, Node (_, _, [n, e])]) =>
                    let val (h, no_) = (assume l, assume n)
                        val e' = by_three (hx, hb)           (* x < b, x = b or b < x *)
                          (fn h' => raa e (with_most h (fn (hk, e1) => with_most h' (fn (hj, e2) =>
                             absurd (bot ()) [hk, hj, hx, hb] [(one_, e1), (one_, e2)] (sum (element hk) (element hj))))))
                          (fn e => e) (fn h' => raa e (impE no_ h'))
                    in allInI v points (allInI v' points (impIs [l, n] e')) end
                | _ => raise MKTDS "last_is_proved" end
          | _ => raise MKTDS "last_is_proved")
      in opened_law last_at (forall x_) th end

    (* ---- the proof, written out ----
       u and w: proofs of the two theorems. Each term is one step, with the formula that it proves. *)
    val both = [x_, vy]                                                            (* below "for all x, for all y" *)
    val (this, next_, last_) = (below_code y x, below_code y (succ x), A.equal x y)       (* y < x, y < S(x), x = y *)
    fun all_below t = forall vy (oimp (below_code y t) ve)                          (* the definition of code_for_all_below *)
    val (at_x, at_next, at_zero) = (all_below x, all_below (succ x), all_below zero_)
    val given_ = forall x_ (oimp at_x vp)                                             (* the assumption of complete induction *)
    val advance = forall x_ (oimp at_x at_next)
    fun define f xs ((u, q) : written) : written = (define_term (f, xs, u); constructors := !constructors @ [f]; (sy f (List.map (Var o V) xs), q))
    (* for all x, y: (a --> e) --> (not a --> e) --> e *)
    val case_ = define "case_proof" ["y", "a", "e"] (written_below both (Lam (oimp va ve, Lam (oimp (no va) ve, App (Classical ve, Lam (no ve,
          App (Hyp (no ve), App (Hyp (oimp (no va) ve), Lam (va, App (Hyp (no ve), App (Hyp (oimp va ve), Hyp va)))))))))))
    (* for all x, y: y < S(x) --> not y < x --> x = y; from w *)
    val (last_y, last_all) = (last_below y, forall vy last_at)
    val last_used = define "last_below_proof" ["y", "w"] (detach both (axiom both (oimp last_at last_y))
          (by_mp (distributed x_ last_at last_all (by_axiom (forall x_ (oimp last_at last_all)))) vw, last_at))
    (* for all x, y: x = y --> p --> e *)
    val shown = oimp (forall x_ vp) (forall x_ vp)
    val moved_ = define "replacement_proof" ["y", "p", "e"] (detach both (axiom both (oimp shown (oimp last_ (oimp vp ve))))
          (written_below both (Lam (forall x_ vp, Hyp (forall x_ vp)))))
    (* for all x, y: (y < x --> e) --> p --> y < S(x) --> e *)
    fun at_case (u, _) a : written = (put [] a (V "a") u, put [] a (V "a") (#2 case_))
    val below_ = define "below_next_proof" ["y", "p", "e", "w"] (written_below both (Lam (oimp this ve, Lam (vp, Lam (next_,
          App (App (Written (at_case case_ this), Hyp (oimp this ve)),
               Lam (no this, App (App (Written moved_, App (App (Written last_used, Hyp next_), Hyp (no this))), Hyp vp))))))))
    (* (for all x: (for all y < x, e) --> p) --> (for all x: (for all y < x, e) --> (for all y < S(x), e)) *)
    val step_ =
      let
        val single = [x_]
        val rest = oimp vp (oimp next_ ve)
        val d1 = detach single (axiom single (distribution vy (oimp this ve) rest)) (#1 below_, forall vy (oimp (oimp this ve) rest))
        val d2 = axiom single (distribution vy vp (oimp next_ ve))
        val all_p = axiom single (oimp vp (forall vy vp))
        val both_ = written_below single (Lam (at_x, Lam (vp, App (App (Written d2, App (Written d1, Hyp at_x)), App (Written all_p, Hyp vp)))))
        val (u, q) = detach single (second single (at_x, vp, at_next)) both_
        val (a, b) = sides q
      in define "induction_step_proof" ["y", "p", "e", "w"] (distributed x_ a b u, oimp (forall x_ a) (forall x_ b)) end
    (* for all y < 0, e; from u *)
    val base_ =
      let val no_ = no (below_code y zero_)
          val none = detach [vy] (axiom [vy] (oimp nothing_law no_)) (by_mp (by_axiom (oimp nothing_law (forall vy nothing_law))) vu, nothing_law)
          val (t, q) = written_below [vy] (Lam (below_code y zero_, App (Classical ve, Lam (no ve, App (Written none, Hyp (below_code y zero_))))))
      in define "induction_base_proof" ["y", "e", "u"] (t, forall vy q) end
    (* from the base u: (given --> advance) --> given --> for all x, for all y < x, e *)
    val used =
      let val goal = forall x_ at_x
          val induction_ = axiom [] (oimp at_zero (oimp advance goal))
          val th = detach [] induction_ (vu, at_zero)
      in define "induction_axiom_proof" ["y", "p", "e", "u"] (detach [] (second [] (given_, advance, goal))
           (detach [] (first [] (oimp advance goal, given_)) th)) end
    (* from t, a proof of given --> for all x, for all y < x, e *)
    val end_ =
      let val (goal, whole) = (forall x_ at_x, forall x_ vp)
      in define "induction_end_proof" ["y", "p", "e", "t"]
           (detach [] (detach [] (second [] (given_, goal, whole)) (axiom [] (distribution x_ at_x vp))) (vt, oimp given_ goal)) end
    fun at_term (u, _) x t = put [] t x u
    (* the proof of complete_induction(y, p, e) *)
    val written_proof = at_term end_ t (by_mp (at_term used u (#1 base_)) (#1 step_))

    (* ---- the proof is one, in MKTDS ----
       y in names is not x and not the variable that "at most" binds, and is not free in p; e is p with y for x. *)
    fun differs z = neg (eq vy z)
    val conditions = [mem vy A.names, differs x_, differs d_, sy "NotFreeIn" [vy, vp], sy "isSubstitution" [ve, vp, x_, y]]
    val proof_symbols = ["code_at_most", "code_exists", "code_neg"] @ A.language
    fun turned_ h = case concl h of
        Node (_, _, [Node (_, _, [s, t])]) => let val e = eq t s in notI e (notE h (sym (assume e))) end
      | _ => raise MKTDS "turned_"
    fun only sets th = E.given (List.filter (fn h => List.exists (fn p => p = concl h) (hyps th)) sets) th
    (* for all sets x, t, for all e, c: if e is c with t for x, then c is c with x for x. [WHY] Not each set c is the code of an expression. *)
    val substitution_of_x =
      let
        val h = assume (A.substitution ve vc vx vt)
        val own = variable vx
        fun result facts subs sets c = only sets (S.substitution_theorem_with (facts, subs) sets vx own c)
        val th = U.substitution_induction (fn _ => fn c => A.substitution c c vx own)
              (fn sets => result [] [] sets own, fn sets => fn (a, no_) => result [no_] [] sets a,
               fn sets => fn ((a, _, _, i1), (b, _, _, i2)) => result [] [i1, i2] sets (code_app a b),
               fn sets => fn (y, d, _) => fn (a, _, _, i1) => result [d, turned_ d] [i1] sets (code_bind y a)) h
      in allSetIs [x', t] (allIs [e, c] (impI (concl h) th)) end
    val induction_is_proved =
      let
        val [hy, y_x, y_d, y_p, hs] = List.map assume conditions
        val (nothing_, last') = (proof vu nothing_law A.pa, proof vw last_law A.pa)
        val (hu, hw) = (assume nothing_, assume last')
        val [se, sp, _] = parts 3 (open_def hs)
        val sets = [A.member_set hy, se, sp, #1 (proof_sets hu), #1 (proof_sets hw)]
        val prover = MKTDSSideConditions.prover ([y_x, y_d] @ sets)
        val term_y = A.variable_term hy
        val hx = F.name_of x_
        val term_x = A.variable_term hx
        val no_xy = #not_free prover x_ (A.raw_term y)
        fun at_all th = List.foldl (fn (t, th) => allE t th) (at_with [is_set [] x_, is_set sets y] [x_, y] th) [ve, vp]
        val x_e = impEs (at_all U.substituted_variable_is_absent) [no_xy, hs]
        fun raw c = case #1 (opened proof_symbols (eq c c)) of Node (_, _, [_, c]) => c | _ => raise MKTDS "raw"
        fun absent facts c = up_to proof_symbols (not_free vy c) (#not_free (MKTDSSideConditions.prover (facts @ sets)) vy (raw c))
        fun put facts q c z t =          (* |- q is c with t for z *)
          up_to proof_symbols (A.substitution q c z t) (S.substitution_theorem_with (facts, []) sets z (A.raw_term t) (raw c))
        val hy_b = F.name_of b_
        (* c: the closed formula "for all b, q(b)". The axioms c --> q(y) and c --> for all y, c *)
        fun law_axioms s q =
          let
            fun goal_ w = mem w A.pa
            val e = sym (unfold [] s)
            val body = forall b_ (q (variable b_))
            val first = move (fn w => goal_ (oimp w (q y))) e (A.instantiation_member hy_b term_y (put [y_x, y_d] (q y) (q (variable b_)) b_ y))
            val same = eq vy b_                 (* y may be b: then it is bound in c *)
            val no_y = orE2 (by [] (disj same (neg same)))
                  (move (fn w => not_free w body) (sym (assume same))
                     (up_to proof_symbols (not_free b_ body) (#not_free (MKTDSSideConditions.prover []) b_ (raw body))))
                  (absent [assume (neg same), y_x, y_d] body)
          in [first, move (fn w => goal_ (oimp w (forall vy w))) e (MKTDSProofContexts.vacuous_member hy (is_set sets body) no_y)] end
        val itself = impE (at_all substitution_of_x) hs
        val replacement_ = oimp shown (oimp last_ (oimp vp ve))
        val replaced = A.axiom_member "replacement_axioms" replacement_ sets [x_, vp, x, y, vp, ve]
              [hx, term_x, term_y, itself, hs, refl replacement_]
        val at_ends = [put [y_x, x_e, turned_ y_x] at_zero at_x x_ zero_, put [y_x, x_e, turned_ y_x] at_next at_x x_ (succ x)]
        val induction_ = oimp at_zero (oimp (forall x_ (oimp at_x at_next)) (forall x_ at_x))
        val by_induction = A.axiom_member "induction_axioms" induction_ sets [x_, at_x, at_zero, at_next] (hx :: at_ends @ [refl induction_])
        val axioms_ = law_axioms nothing_law nothing_below @ law_axioms last_at last_below @
              [replaced, by_induction, MKTDSProofContexts.vacuous_member hy sp y_p]
        val th = check {proofs = [hu, hw], axioms = axioms_, names = [hx, hy], sets = sets} written_proof
        val th = up_to ["complete_induction", "code_for_all_below"] (proof written_proof (sy "complete_induction" [vy, vp, ve]) A.pa) th
      in allIs [y', p, e, u, V "w"] (impIs (conditions @ [nothing_, last']) (only sets th)) end
    val arithmetic_proves_complete_induction =       (* under the conditions PA proves complete_induction(y, p, e) *)
      with_proof nothing_is_proved (fn (u, hu) => with_proof last_is_proved (fn (w, hw) =>
        let val th = List.foldl (fn (t, th) => allE t th) induction_is_proved [vy, vp, ve, Var u, Var w]
        in allIs [y', p, e] (impIs conditions (proves_intro (impEs th (List.map assume conditions @ [hu, hw])))) end))
  end
end;
