(* program/mktds/mktds_proof_rules.ML: how a name, a term and a proof of a coded theory are reached.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The least classes say how a member gets in. Each theorem here says the converse: a member got in by one of the rules, from members. A formula
   of PA can check one such step. *)
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_substitution_values.ML";
structure MKTDSProofRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure K = MKTDSArithmeticBounds
    structure S = MKTDSSelectorProofs
    structure V = MKTDSMetalemmaVerifier
    structure U = MKTDSSubstitutionValues
    val [e, p, q, t, w] = List.map V ["e", "p", "q", "t", "w"]
    val [ve, vp, vq, vt, vw] = List.map Var [e, p, q, t, w]
    fun ors ps = Node ("Or", [], ps)
    fun not_free x c = sy "NotFreeIn" [x, c]
    val [bit0, bit1] = List.map (fn s => fn t => sy s [t]) ["bit0", "bit1"]
    val variable = A.variable
    (* |- p1 or ... or pn from |- pi, i = 0, 1, ... *)
    fun into ps i th = by [th] (ors ps)
    (* |- some x in t. x' = f(x), for the member h *)
    fun one_of x t f h = exInI x (eq (f (A.element h)) (f (Var x))) h (refl (f (A.element h)))
    fun some x t u f = ex_in x t (eq u (f (Var x)))
    fun two_of (x, y) t f (h1, h2) =
      let val (s1, s2) = (A.element h1, A.element h2)
      in exInI x (ex_in y t (eq (f s1 s2) (f (Var x) (Var y)))) h1 (exInI y (eq (f s1 s2) (f s1 (Var y))) h2 (refl (f s1 s2))) end
    fun some2 (x, y) (s, t) u f = ex_in x s (ex_in y t (eq u (f (Var x) (Var y))))
    val member = fn (h, _) => h : thm
  in
    (* ---- names and terms ---- *)
    fun name_forms u = [eq u zero, some a A.names u bit0, some a A.names u bit1]
    val name_rules =
      K.least_induction ("isNameClosed", A.names) (ors o name_forms)
        [fn _ => into (name_forms zero) 0 (refl zero),
         fn hs => let val h = member (hd hs) in into (name_forms (bit0 (A.element h))) 1 (one_of a A.names bit0 h) end,
         fn hs => let val h = member (hd hs) in into (name_forms (bit1 (A.element h))) 2 (one_of a A.names bit1 h) end]
    fun term_forms u = [some a A.names u variable, eq u A.pa_zero, some a A.terms u A.succ, some2 (a, b) (A.terms, A.terms) u A.plus, some2 (a, b) (A.terms, A.terms) u A.times]
    val term_rules =
      let
        fun two i f hs = let val (h1, h2) = (member (hd hs), member (List.last hs))
                         in into (term_forms (f (A.element h1) (A.element h2))) i (two_of (a, b) A.terms f (h1, h2)) end
      in K.least_induction ("isTermClosed", A.terms) (ors o term_forms)
        [fn hs => let val h = member (hd hs) in into (term_forms (variable (A.element h))) 0 (one_of a A.names variable h) end,
         fn _ => into (term_forms A.pa_zero) 1 (refl A.pa_zero),
         fn hs => let val h = member (hd hs) in into (term_forms (A.succ (A.element h))) 2 (one_of a A.terms A.succ h) end,
         two 3 A.plus, two 4 A.times] end

    (* |- some xs. p from th: |- p at the terms ts *)
    fun exs xs p = List.foldr (fn (x, p) => ex x p) p xs
    fun ex_intro [] _ [] th = th
      | ex_intro (x :: xs) p (t :: ts) th = exI x (exs xs p) t (ex_intro xs (put [] t x p) ts th)
      | ex_intro _ _ _ _ = raise MKTDS "ex_intro"
    (* the case i of a list of forms (xs, p), with the terms ts for xs *)
    fun form (xs, p) = exs xs p
    fun case_of forms i ts th = let val (xs, p) = List.nth (forms, i) in by [ex_intro xs p ts th] (ors (List.map form forms)) end

    (* ---- codes ---- *)
    (* [WHY] The forms use the variables y, a, b, p, q, which do not occur in the terms that they are about: u, x, t are variables of other names. *)
    fun not_free_forms u =
      [([y], conjs [eq u (variable vy), set vy, neg (eq vx vy)]), ([y], conjs [eq u (sy "code_const" [vy]), set vy]),
       ([a, b], conjs [eq u (code_app va vb), set va, set vb, not_free vx va, not_free vx vb]),
       ([a], conjs [eq u (code_bind vx va), set va]), ([y, a], conjs [eq u (code_bind vy va), set vy, set va, not_free vx va])]
    val not_free_rules =
      let
        val forms = not_free_forms
        fun case_ i keep (u, vs, sets, facts) = case_of (forms u) i vs (andIs (refl u :: List.map (is_set sets) vs @ (if keep then facts else [])))
      in allSetI x (allI w (V.least_parts (not_free vx) (fn u => ors (List.map form (forms u))) [case_ 0 true, case_ 1 false, case_ 2 true, case_ 3 false, case_ 4 true])) end
    fun sub_ e c = A.substitution e c vx vt
    fun substitution_forms (e, c) =
      [([], conj (eq c (variable vx)) (eq e vt)), ([], conj (not_free vx c) (eq e c)),
       ([a, b, p, q], conjs [eq c (code_app va vb), eq e (code_app vp vq), sub_ vp va, sub_ vq vb]),
       ([y, a, p], conjs [eq c (code_bind vy va), eq e (code_bind vy vp), set vy, neg (eq vy vx), not_free vy vt, sub_ vp va])]
    val substitution_rules =
      let
        val h = assume (sub_ ve vc)
        fun p e c = ors (List.map form (substitution_forms (e, c)))
        val th = U.substitution_induction p
          (fn _ => case_of (substitution_forms (vt, variable vx)) 0 [] (andI2 (refl (variable vx)) (refl vt)),
           fn _ => fn (u, no) => case_of (substitution_forms (u, u)) 1 [] (andI2 no (refl u)),
           fn _ => fn ((a, a', h1, _), (b, b', h2, _)) =>
             case_of (substitution_forms (code_app a' b', code_app a b)) 2 [a, b, a', b'] (andIs [refl (code_app a b), refl (code_app a' b'), h1, h2]),
           fn sets => fn (y, differ, no) => fn (a, a', h1, _) =>
             case_of (substitution_forms (code_bind y a', code_bind y a)) 3 [y, a, a'] (andIs [refl (code_bind y a), refl (code_bind y a'), is_set sets y, differ, no, h1])) h
      in allSetIs [x, t] (allIs [e, c] (impI (concl h) th)) end

    (* ---- proofs ---- *)
    (* u proves a: by an axiom, or by modus ponens from proofs v of c --> a and w of c *)
    fun proof_forms (u, a) =
      [([], conj (mem a vd) (eq u (by_axiom a))),
       ([v, w, c], conjs [eq u (by_mp vv vw), proof vv (oimp vc a) vd, proof vw vc vd])]
    val proof_rules =
      let
        val h = assume (proof vu va vd)
        val (u', a') = (fresh (), fresh ())
        fun says (u, a) = conj (proof u a vd) (ors (List.map form (proof_forms (u, a))))
        val spec = (u', a', says (Var u', Var a'))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun into sets st = impE (#1 (in_pairs sets spec st))
        fun out sets st th = impE (#2 (in_pairs sets spec st)) th
        val closed_ = prove_closed whole vd
          (fn a => fn m => into [] (by_axiom a, a) (andI2 (impE (at [vd, a] axiom_lemma) m) (case_of (proof_forms (by_axiom a, a)) 0 [] (andI2 m (refl (by_axiom a))))))
          (fn (u, v, a, b) => fn hp => fn hq =>
             let val (k1, k2) = (andE1 (out [] (u, oimp a b) hp), andE1 (out [] (v, a) hq))
             in into [] (by_mp u v, b) (andI2 (impEs (at [vd, u, v, a, b] mp_lemma) [k1, k2])
                  (case_of (proof_forms (by_mp u v, b)) 1 [u, v, a] (andIs [refl (by_mp u v), k1, k2]))) end)
        val (su, sa) = proof_sets h
      in allIs [d, u, a] (impI (concl h) (andE2 (out [su, sa] (vu, va) (proof_member h closed_)))) end

    (* ---- the axioms of PA ---- *)
    val scheme_classes = List.map (fn s => sy s []) A.scheme_names
    fun axiom_forms u = List.map (fn t => mem u t) scheme_classes @ [some2 (y, a) (A.names, A.pa) u A.forall]
    val arithmetic_rules =
      let
        val z' = fresh ()
        fun says u = conj (mem u A.pa) (ors (axiom_forms u))
        val whole = class z' (says (Var z'))
        fun enter su u th = impEs (class_intro z' (says (Var z')) u) [su, th]
        fun out u h = impE (class_elim z' (says (Var z')) u) h
        (* an axiom of the scheme number i *)
        fun scheme (i, t) =
          let
            val m = assume (mem vx t)
            val in_pa = A.in_least (vx, A.pa) (A.member_set m) (fn (cs, _) => allInE (open_def (List.nth (cs, i - 1))) m)
          in close_def_with [x] (sub t whole) (allInI x t (enter (A.member_set m) vx (andI2 in_pa (by [m] (ors (axiom_forms vx)))))) end
        val (y', a') = (fresh (), fresh ())     (* new names, since the forms bind y and a *)
        val general =
          let
            val (hy, ha) = (assume (mem (Var y') A.names), assume (mem (Var a') whole))
            val m = andE1 (out (Var a') ha)
            val u = A.forall (Var y') (Var a')
            val su = is_set [A.member_set hy, A.member_set m] u
            val in_pa = A.in_least (u, A.pa) su (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift m))
            val some = exInI y (ex_in a A.pa (eq u (A.forall vy va))) hy (exInI a (eq u (A.forall (Var y') va)) m (refl u))
          in allInI y' A.names (allInI a' whole (enter su u (andI2 in_pa (by [some] (ors (axiom_forms u)))))) end
        val closed_ = close_def_with [y', a'] (sy "isArithmeticClosed" [whole]) (andIs (List.map scheme (numbered scheme_classes) @ [general]))
        val m = assume (mem vx A.pa)
      in allInI x A.pa (andE2 (out vx (A.least_in m closed_))) end
  end
end;
