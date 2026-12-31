(* program/mktds/mktds_selector_proofs.ML: serial properties and selector proofs, after S. Artemov, "Serial Properties,
   Selector Proofs, and the Provability of Consistency" (arXiv:2403.12272). Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. Table of the paper's
   items: docs/explain/SELECTOR_PROOFS.md. *)
use "mktds/mktds_proof_steps.ML";
structure MKTDSSelectorProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    val [e, f, g, i, j, k, m, n, p, t] = List.map V ["e", "f", "g", "i", "j", "k", "m", "n", "p", "t"]
    val [ve, vf, vg, vi, vj, vk, vm, vn, vp, vt] = List.map Var [e, f, g, i, j, k, m, n, p, t]
    fun series f i = sy "isSeries" [f, i]
    fun selector s f i d = sy "isSelector" [s, f, i, d]
    fun instances d i = sy "hasInstances" [d, i]
    fun predicate p m d = sy "isProofPredicate" [p, m, d]
    fun verifier v s f i p m = sy "isVerifier" [v, s, f, i, p, m]
    fun selector_proof s u f i p m d = sy "isSelectorProof" [s, u, f, i, p, m, d]
    fun operator b d = sy "isProvabilityOperator" [b, d]
    fun fixed_points b d = sy "hasFixedPoints" [b, d]
    fun provability b d = sy "isProvabilityNotion" [b, d]
    fun proof_notion p m i d = sy "isProofNotion" [p, m, i, d]
    fun refutes_each p m a d = sy "refutesEachProof" [p, m, a, d]
    fun proof_formula e a b d = sy "isProofFormula" [e, a, b, d]
    fun consistency b = sy "consistency_formula" [b]
    fun ident a = sy "identity_proof" [a]
    fun double a = sy "double_negation_proof" [a]
    fun not_free_in y a = sy "NotFreeIn" [y, a]
  in
    (* ---- explicit proofs ---- *)
    val () = List.app define_term
      [("identity_proof", ["a"], by_mp (by_mp (by_axiom (axiom_s va (oimp va va) va)) (by_axiom (axiom_k va (oimp va va))))
                                       (by_axiom (axiom_k va va))),
       ("double_negation_proof", ["a"],
          by_mp (by_mp (by_axiom (axiom_s va (oimp (oneg va) va) (oneg (oneg va))))
                       (by_mp (by_axiom (axiom_k (oimp (oimp (oneg va) va) (oneg (oneg va))) va))
                              (by_mp (by_axiom (axiom_s (oneg va) va code_bot)) (ident (oneg va)))))
                (by_axiom (axiom_k va (oneg va)))),
       (* the element that f assigns to a *)
       ("value", ["f", "a"], sy "union" [image vf (one va)]),
       ("theory_at", ["r", "i"], image vr (one vi)),
       ("consistency_formula", ["b"], oneg (value vb code_bot))]
    fun box b a = value b a

    (* ---- definitions ----
       A series f of formulas over a class i of indices. A selector s for f gives for each n in i a proof s(n) of f(n).
       isSubstitution(e, c, x, t): e is c with the term t put for the variable with the name x, and nothing is caught.
       isInstance(e, c, t): the same for the variable with the empty name.
       p is a formula of d with this variable, and m says what terms name: (t, (u, a)) in m if t names the pair of u and a.
       p is a proof predicate if d decides p(t) correctly: it proves p(t) if u is a proof of a, else it refutes p(t).
       The indices are terms (numerals). A verifier is a formula "all x. c" where c(n) is p(t) for a name t of the pair of s(n) and f(n):
       the formula "all x. s(x):f(x)" of the paper.
       isProofNotion(p, m, i, d) and isProvabilityNotion(b, d) name what d must know about its proofs, and about what is provable. *)
    val () = List.app define_form
      [("isSeries", ["f", "i"], all_in n vi (set (value vf vn))),
       ("isSelector", ["s", "f", "i", "d"], all_in n vi (proof (value vs vn) (value vf vn) vd)),
       ("isApplicationClosed", ["r"],
           all_sets [a, b, c, e] (imps [mem (pair va vb) vr, mem (pair vc ve) vr] (mem (pair (code_app va vc) (code_app vb ve)) vr))),
       ("isBindingClosed", ["r", "x", "t"],
           all_sets [y, a, b] (imps [neg (eq vy vx), not_free_in vy vt, mem (pair va vb) vr]
              (mem (pair (code_bind vy va) (code_bind vy vb)) vr))),
       ("isSubstitutionClosed", ["r", "x", "t"], conjs
          [mem (pair (sy "code_var" [vx]) vt) vr,
           all_set a (imp (not_free_in vx va) (mem (pair va va) vr)),
           sy "isApplicationClosed" [vr], sy "isBindingClosed" [vr, vx, vt]]),
       ("isSubstitution", ["e", "c", "x", "t"],
           conjs [set ve, set vc, all r (imp (sy "isSubstitutionClosed" [vr, vx, vt]) (mem (pair vc ve) vr))]),
       ("isInstance", ["e", "c", "t"], sy "isSubstitution" [ve, vc, zero, vt]),
       ("hasInstances", ["d", "i"], all_in n vi (all_sets [c, e] (imp (instance ve vc vn) (proves vd (oimp (code_all vc) ve))))),
       ("isProofPredicate", ["p", "m", "d"], all_sets [t, u, a, e] (imps [mem (pair vt (pair vu va)) vm, instance ve vp vt]
          (conj (imp (proof vu va vd) (proves vd ve)) (imp (neg (proof vu va vd)) (proves vd (oneg ve)))))),
       ("isProofNotion", ["p", "m", "i", "d"], conjs [theory vd, instances vd vi, predicate vp vm vd]),
       ("refutesEachProof", ["p", "m", "a", "d"], all_sets [t, u, e] (imps [mem (pair vt (pair vu va)) vm, instance ve vp vt] (proves vd (oneg ve)))),
       ("isVerifier", ["v", "s", "f", "i", "p", "m"], conjs [series vs vi, series vf vi, ex c (conjs [set vc, eq vv (code_all vc),
          all_in n vi (ex t (ex e (conjs [set vt, mem (pair vt (pair (value vs vn) (value vf vn))) vm, instance ve vc vn, instance ve vp vt])))])]),
       ("isSelectorProof", ["s", "u", "f", "i", "p", "m", "d"], ex v (conj (verifier vv vs vf vi vp vm) (proof vu vv vd))),
       ("isDirected", ["r", "i"], all_in j vi (all_in k vi (ex_in n vi
          (conj (sub (sy "theory_at" [vr, vj]) (sy "theory_at" [vr, vn])) (sub (sy "theory_at" [vr, vk]) (sy "theory_at" [vr, vn])))))),
       (* the conditions of Hilbert, Bernays and Loeb on the map b that takes a to the formula "a is provable" *)
       ("isProvabilityOperator", ["b", "d"], conjs
          [all_set a (set (box vb va)),
           all_set a (imp (proves vd va) (proves vd (box vb va))),
           all_sets [a, c] (proves vd (oimp (box vb (oimp va vc)) (oimp (box vb va) (box vb vc)))),
           all_set a (proves vd (oimp (box vb va) (box vb (box vb va))))]),
       ("hasFixedPoints", ["b", "d"], all_set a (ex g (conjs [set vg,
           proves vd (oimp vg (oimp (box vb vg) va)), proves vd (oimp (oimp (box vb vg) va) vg)]))),
       ("isProvabilityNotion", ["b", "d"], conjs [theory vd, operator vb vd, fixed_points vb vd]),
       (* e is the open formula "x is a proof of a", x its free variable *)
       ("isProofFormula", ["e", "a", "b", "d"], conjs
          [set ve, proves vd (oimp ve (box vb va)), proves vd (oimp ve (box vb ve)), proves vd (oimp (oneg ve) (box vb (oneg ve))),
           all c (imps [disj (eq vc code_bot) (eq vc (box vb code_bot)), proves vd (oimp ve vc)] (proves vd (oimp (box vb va) vc)))])]

    (* statements as they are shown: all classes xs. hypotheses --> conclusion; then the facts are named *)

    (* ---- a selector proof with its verification in MKTDS (Example 3 of the paper) ---- *)
    val named_proofs = ["identity_proof", "double_negation_proof"]
    val double_negation_selected =
      let val th = derive_proof [] vd (Lam (va, Lam (oneg va, App (Hyp (oneg va), Hyp va))))
          val goal = proof (double va) (oimp va (oneg (oneg va))) vd
      in allI d (impI (theory vd) (allSetI a (up_to (named_proofs @ formula_symbols) goal th))) end

    (* ---- larger theories, and unions of theories ---- *)
    val proof_is_nonempty =      (* the empty class is no proof *)
      let
        val h = assume (proof zero va vd)
        val spec = (u, x, neg (eq vu zero))
        val whole = pairs_with u x (neg (eq vu zero))
        fun nonempty sets t (s1, s2) =    (* t is defined as a pair *)
          let val ze = fresh ()
          in impE (replace ze (neg (eq (Var ze) zero)) (sym (unfold [] t)))
               (impE (at [s1, s2] MKTDSSetFacts.pair_is_not_empty) (is_set sets s1)) end
        val hr = prove_closed whole vd
          (fn a => fn _ => impE (#1 (in_pairs [] spec (by_axiom a, a))) (nonempty [] (by_axiom a) (zero, a)))
          (fn (u, v, a, b) => fn _ => fn _ => impE (#1 (in_pairs [] spec (by_mp u v, b))) (nonempty [] (by_mp u v) (one zero, pair u v)))
        val (su, sa) = proof_sets h
        val out = impE (#2 (in_pairs [su, sa] spec (zero, va))) (proof_member h hr)
      in prove [a, d] [] (notI (proof zero va vd) (notE out (refl zero))) end
    val more_axioms =
      let
        val (h, s) = (assume (proof vu va vd), assume (sub vd ve))
        val hr = assume (closed vr ve)
        val (first, second) = closed_parts hr
        val less = prove_closed vr vd (fn a => fn m => impE (at [a] first) (allInE (open_def s) m))
                                      (fn (u, v, a, b) => fn p => fn q => impEs (at [u, v, a, b] second) [p, q])
        val (su, sa) = proof_sets h
      in prove [u, a, d, e] [sub vd ve, proof vu va vd]
           (close_def_with [r] (proof vu va ve) (andIs [su, sa, allI r (impI (closed vr ve) (proof_member h less))])) end
    (* A larger theory proves more, and is a theory. larger_proves gets |- d is included in e, and |- d proves a: |- e proves a *)
    val larger_theory_proves_more =
      let val (s, h) = (assume (sub vd ve), assume (proves vd va))
      in allIs [d, e, a] (impIs [concl s, concl h] (with_proof h (fn (w, hw) => proves_intro (impEs (at [Var w, va, vd, ve] more_axioms) [s, hw])))) end
    fun larger_proves s h = case (concl s, concl h) of
        (Node (_, _, [d, e]), Node (_, _, [_, a])) => impEs (at [d, e, a] larger_theory_proves_more) [s, h] | _ => raise MKTDS "larger_proves"
    val larger_theory_is_theory =
      let val (s, h, m) = (assume (sub vd ve), assume (theory vd), assume (mem vx propositional))
      in allIs [d, e] (impIs [concl s, concl h] (close_def_with [] (theory ve) (close_def_with [x] (sub propositional ve)
           (allInI x propositional (allInE (open_def s) (allInE (open_def (open_def h)) m)))))) end
    fun larger_is_theory s h = case concl s of
        Node (_, _, [d, e]) => impEs (at [d, e] larger_theory_is_theory) [s, h] | _ => raise MKTDS "larger_is_theory"

    (* ---- the element that a class of pairs assigns to a ---- *)
    (* all f a c. isSet a --> isSet c --> (a, c) in f --> (all sets y. (a, y) in f --> y = c) --> value(f, a) = c *)
    val value_of =
      let
        val only = all_set y (imp (mem (pair va vy) vf) (eq vy vc))
        val hs = [set va, set vc, mem (pair va vc) vf, only]
        val [ha, hc, hm, ho] = List.map assume hs
        val t = value vf va
        val [w, y1, x1, y2] = List.map (fn _ => fresh ()) [1, 2, 3, 4]
        val img = image vf (one va)
        (* the definitions, as equations with class terms on the right *)
        val value_def = unfold [] t
        val union_def = unfold [w, y1] (sy "union" [img])
        val image_def = unfold [y2, x1] img
        fun members th = (* t = {w | p}: from a member z of t to p[z/w] and back; sz: isSet z *)
          case concl th of
            Node (_, _, [t, k as Node ("Class", [w], [p])]) =>
              let val v = fresh ()
              in (fn hz => case concl hz of Node (_, _, [z, _]) => impE (class_elim w p z) (impE (replace v (mem z (Var v)) th) hz) | _ => raise MKTDS "members",
                  fn (z, sz, hp) => impE (replace v (mem z (Var v)) (sym th)) (impEs (class_intro w p z) [sz, hp])) end
          | _ => raise MKTDS "members"
        val (union_out, union_in) = members (trans value_def union_def)
        val (image_out, image_in) = members image_def
        (* z in {a} iff z = a *)
        val (one_out, one_in) = members (trans (unfold [] (one va)) (unfold [fresh ()] (sy "upair" [va, va])))
        val a_in = one_in (va, ha, orI1 (eq va va) (refl va))
        (* c in f[{a}] *)
        val c_in =
          image_in (vc, hc, exInI x1 (mem (pair (Var x1) vc) vf) a_in hm)
        val z = V "@e"                          (* the variable that extensional binds *)
        val below =     (* z in value(f, a) --> z in c *)
          let val h = mem (Var z) t
          in impI h (obtain (union_out (assume h)) (fn (y, hy) =>
               obtain (image_out (andE1 hy)) (fn (x, hx) =>
                 let
                   val x_is_a = by [one_out (andE1 hx)] (eq (Var x) va)
                   val v = fresh ()
                   val m = impE (replace v (mem (pair (Var v) (Var y)) vf) x_is_a) (andE2 hx)
                 in impE (replace v (mem (Var z) (Var v)) (impE (allSetE ho (impE (at [Var y, img] member_is_set) (andE1 hy))) m)) (andE2 hy) end))) end
        val above =
          let val h = mem (Var z) vc
          in impI h (union_in (Var z, impE (at [Var z, vc] member_is_set) (assume h), exInI y1 (mem (Var z) (Var y1)) c_in (assume h))) end
      in prove [f, a, c] hs (impEs (at [t, vc] extensional) [allI z below, allI z above]) end

    (* all a. isSet a --> a in {a} *)
    val self_member =
      let
        val def = trans (unfold [] (one va)) (unfold [x] (sy "upair" [va, va]))
        val z = fresh ()
      in case definiens def of
           Node (_, [w], [p]) =>
             allI a (impI (set va) (impE (replace z (mem va (Var z)) (sym def))
               (impEs (class_intro w p va) [assume (set va), orI1 (eq va va) (refl va)])))
         | _ => raise MKTDS "self_member" end
    (* H |- value(f, s) = t, where f is pairs_with x y p, fact is H |- p[s/x, t/y], and unique makes from
       p[s/x, w/y] |- p[s/x, w/y] the theorem w = t *)
    fun value_of_pairs sets (x, y, p) (s, t) fact unique =
      let
        val whole = pairs_with x y p
        val w = V "y"                                    (* the bound variable in value_of *)
        val h = mem (pair s (Var w)) whole
        val out = impE (#2 (in_pairs sets (x, y, p) (s, Var w))) (assume h)
        val only = allSetI w (impI h (unique (Var w) out))
      in impEs (at [whole, s, t] value_of) [is_set sets s, is_set sets t, impE (#1 (in_pairs sets (x, y, p) (s, t))) fact, only] end

    (* ---- Proposition 2(ii) and its corollaries ---- *)
    (* from Proves(d, a) and Proves(d, not a): Proves(d, c) *)
    fun explosion sets d yes no c = derive sets d c (App (Classical c, Lam (oneg c, App (Known no, Known yes))))
    (* ---- instances of open formulas ---- *)
    fun open_instance th = open_def (open_def th)
    fun instance_from th = case concl th of
        Node ("isSubstitution", _, [e, c, _, t]) => close_def_with [] (instance e c t) th | _ => raise MKTDS "instance_from"
    (* member: from |- isSubstitutionClosed(r, y, t) to |- (c, e) in r *)
    fun substitution_intro sets (e, c, y, t) member =
      let val r = fresh () val h = sy "isSubstitutionClosed" [Var r, y, t]
      in close_def_with [r] (sy "isSubstitution" [e, c, y, t]) (andIs [is_set sets e, is_set sets c, allI r (impI h (member (assume h)))]) end
    fun instance_intro sets (e, c, t) member = instance_from (substitution_intro sets (e, c, zero, t) member)
    (* For a term t and an expression c as the pedestal codes them: |- isSubstitution(e, c, x, t), where e is c with t for the
       variable of the name x. The proof follows c; raises MKTDS if a binder catches a variable of t. *)
    (* The code c may have variables that stand for codes: facts says of which names they are free, sets that they are sets,
       and subs gives theorems isSubstitution(e, c, x, t) for some of them. *)
    fun substitution_theorem_with (facts, subs) sets x t c =
      let
        fun known c = List.find (fn th => case concl th of Node (_, _, [_, c', x', t']) => c' = c andalso x' = x andalso t' = t | _ => false) subs
        fun known_result th = case concl th of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "substitution_theorem"
        val {different, not_free, absent, ...} = MKTDSSideConditions.prover (facts @ sets)
        fun result c =
          if absent x c then c
          else case c of
            Node ("code_var", _, _) => t
          | Node (s, _, [y, a]) => if s = "code_bind" then code_bind y (result a) else Node (s, [], [result y, result a])
          | Var _ => (case known c of SOME th => known_result th | NONE => raise MKTDS "substitution_theorem: not known")
          | _ => raise MKTDS "substitution_theorem: no code"
        fun member (relation, closed_, rules) c =
          let fun member_of c = member (relation, closed_, rules) c in
          if absent x c then impE (at_with [is_set sets c] [c] (List.nth (rules, 1))) (not_free x c)
          else case c of
            Node ("code_var", _, _) => hd rules
          | Node ("code_app", _, [a, b]) =>
              let val ts = [a, result a, b, result b]
              in impEs (at_with (List.map (is_set sets) ts) ts (open_def (List.nth (rules, 2)))) [member_of a, member_of b] end
          | Node ("code_bind", _, [y, a]) =>
              let val ts = [y, a, result a]
              in impEs (at_with (List.map (is_set sets) ts) ts (open_def (List.nth (rules, 3))))
                   [different y x, not_free y t, member_of a] end
          | Var _ => (case known c of SOME th => impE (allE relation (List.nth (parts 3 (open_def th), 2))) closed_ | NONE => raise MKTDS "substitution_theorem")
          | _ => raise MKTDS "substitution_theorem: no code" end
        fun relation_of h = case concl h of Node (_, _, [r, _, _]) => r | _ => raise MKTDS "substitution_theorem"
      in substitution_intro sets (result c, c, x, t) (fn h => member (relation_of h, h, parts 4 (open_def h)) c) end
    val substitution_theorem = substitution_theorem_with ([], []) []
    fun instance_theorem t c = instance_from (substitution_theorem zero t c)

    (* th with the hypothesis h in place of the parts of its definition *)
    fun from_notion h th = List.foldl (fn (part, th) => impE (impI (concl part) th) part) th (parts 3 (open_def (assume h)))

    (* a proof of the verifier gives for each n in i the formula "s(n) is a proof of f(n)", which d can only prove if it is true *)
    val given_selector = [proof_notion vp vm vi vd, selector_proof vs vu vf vi vp vm vd]
    val variables = [s, u, f, i, p, m, d]
    val (sn, fn_, pr) = (value vs vn, value vf vn, proof (value vs vn) (value vf vn) vd)
    (* Under these hypotheses and n in i: |- q, where from e, isSet e, Proves(d, e) and
       pr --> Proves(d, e), not pr --> Proves(d, not e)  the function use makes q *)
    fun with_assertion use =
      let
        val hn = assume (mem vn vi)
        fun member h = allInE (open_def h) hn
      in from_notion (hd given_selector) (obtain (open_def (assume (List.last given_selector))) (fn (_, h) =>
         let val [hs, hf, hv] = parts 3 (open_def (andE1 h))
         in obtain hv (fn (c, hc) =>
           let
             val (ss, sf) = (member hs, member hf)
             val [sc, is_all, each] = parts 3 hc
             val z = fresh ()
             val proved = impE (replace z (proves vd (Var z)) is_all) (proves_intro (andE2 h))
           in obtain (allInE each hn) (fn (t, ht) => obtain ht (fn (e, he) =>
                let
                  val [st, named, of_c, of_p] = parts 4 he
                  val se = andE1 (open_instance of_c)
                  val e_proved = at_with [sc, se] [Var c, Var e] (member (assume (instances vd vi)))
                  val e_proved = derive [se, sc] vd (Var e) (App (Known (impE e_proved of_c), Known proved))
                  val decided = impEs (at_with [st, ss, sf, se] [Var t, sn, fn_, Var e] (open_def (assume (predicate vp vm vd)))) [named, of_p]
                in use (sf, se, e_proved, andE2 decided) end)) end) end)) end
    (* not pr |- Proves(d, q) *)
    fun if_no_proof q = with_assertion (fn (sf, se, yes, no) => explosion [sf, se] vd yes (impE no (assume (neg pr))) q)
    (* provable by a selector --> each instance is provable *)
    val selector_gives_instances =
      let val th = by [impI pr (proves_intro (assume pr)), impI (neg pr) (if_no_proof fn_)] (proves vd fn_)
      in prove variables given_selector (allInI n vi th) end
    (* in a consistent theory the selector itself gives the proofs *)
    val consistent_selector_is_right =
      let val th = raa_not pr (notE (open_def (assume (consistent vd))) (if_no_proof code_bot))
      in prove variables (given_selector @ [consistent vd]) (close_def_with [n] (selector vs vf vi vd) (allInI n vi th)) end
    (* Corollary 1 *)
    val no_selector_for_falsity =
      let
        val q = eq fn_ code_bot
        val instance = allInE (impEs (at (List.map Var variables) selector_gives_instances) (List.map assume given_selector)) (assume (mem vn vi))
        val z = fresh ()
        val th = notI q (notE (open_def (assume (consistent vd))) (impE (replace z (proves vd (Var z)) (assume q)) instance))
      in prove variables (given_selector @ [consistent vd]) (allInI n vi th) end

    (* ---- provability operators ---- *)
    val falsity_box = box vb code_bot
    fun operator_facts () =
      let val [s, n, k, t] = parts 4 (open_def (assume (operator vb vd))) in
        {boxed = fn (a, sa) => allSetE s sa,
         necessity = fn (a, sa, th) => impE (allSetE n sa) th,
         distribute = fn (a, sa, c, sc) => at_with [sa, sc] [a, c] k,
         again = fn (a, sa) => allSetE t sa}
      end
    val {boxed, necessity, distribute, again} = operator_facts ()
    val bot_set = is_set [] code_bot
    (* |- isSet t for formulas of box, code_imp and code_neg over the sets given *)
    fun formula_set sets t =
      case List.find (fn th => concl th = set t) sets of
        SOME th => th
      | NONE => (case t of
          Node ("value", _, [_, a]) => boxed (a, formula_set sets a)
        | Node (_, _, []) => is_set [] t
        | Node (s, [], es) => at_with (List.map (formula_set sets) es) es (set_lemma s (length es))
        | _ => assume (set t))
    (* the sets that a derivation about these formulas needs: box b t for the subformulas *)
    fun boxes t = case t of
        Node ("value", _, [_, a]) => t :: boxes a | Node (_, _, es) => List.concat (List.map boxes es) | _ => []
    fun prove_in sets fs q t =
      let val all = List.concat (List.map (fn f => boxes (plain f)) (q :: fs))
      in derive (List.map (fn t => formula_set sets t) all @ sets) vd q t end
    (* necessitation and distribution as steps *)
    fun nec sets th = case concl th of
        Node (_, _, [_, a]) => necessity (a, formula_set sets a, th) | _ => raise MKTDS "nec"
    fun dist sets a c = distribute (a, formula_set sets a, c, formula_set sets c)
    fun derives_ p = proves vd p

    (* Loeb: from Proves(d, b(a) --> a) follows Proves(d, a) *)
    val loeb =
      let
        val h = assume (derives_ (oimp (box vb va) va))
        val th = obtain (allSetE (open_def (assume (fixed_points vb vd))) (assume (set va))) (fn (g, hg) =>
          let
            val g = Var g
            val [sg, forth, back] = parts 3 hg
            val sets = [sg]
            val bg = box vb g
            val fs = [bg, box vb bg, box vb va, box vb (oimp bg va), box vb (oimp g (oimp bg va))]
            val step =     (* b(g) --> a *)
              prove_in sets fs (oimp bg va) (Lam (bg, App (Known h,
                App (App (Known (dist sets bg va), App (App (Known (dist sets g (oimp bg va)), Known (nec sets forth)), Hyp bg)),
                     App (Known (again (g, sg)), Hyp bg)))))
            val gth = prove_in sets fs g (App (Known back, Known step))
          in prove_in sets fs va (App (Known step, Known (nec sets gth))) end)
      in prove [a, b, d] [set va, provability vb vd, concl h] (from_notion (provability vb vd) th) end
    fun use_loeb a sa th = impEs (at [a, vb, vd] loeb) [sa, assume (provability vb vd), th]
    val base = [theory vd, operator vb vd]
    val con = consistency vb
    val con_open = oneg falsity_box
    fun con_as p q th = up_to ("consistency_formula" :: formula_symbols) q th
    (* Goedel's second theorem *)
    val consistency_unprovable =
      let
        val h = assume (derives_ con)
        val th = use_loeb code_bot bot_set (con_as () (derives_ (oimp falsity_box code_bot)) h)
      in prove [b, d] [provability vb vd, consistent vd] (notI (concl h) (notE (open_def (assume (consistent vd))) th)) end

    (* What a provability operator says of f, if d proves b(not f) from not f:
       d proves b(f)   only if   d proves f from its consistency. If d proves b(f) from f: also if. *)
    val boxed_only_if =
      let
        val (sf, h, refl_) = (assume (set vf), assume (derives_ (box vb vf)), assume (derives_ (oimp (oneg vf) (box vb (oneg vf)))))
        val sets = [sf]
        val nf = oneg vf
        val th = prove_in sets [box vb nf, falsity_box, box vb vf, box vb (oimp nf code_bot)] (oimp con_open vf)
          (Lam (con_open, App (Classical vf, Lam (nf, App (Hyp con_open,
             App (App (Known (up_to_plain (derives_ (oimp (box vb nf) (oimp (box vb vf) falsity_box))) (dist sets vf code_bot)),
                       App (Known refl_, Hyp nf)), Known h))))))
      in prove [f, b, d] (base @ [set vf, concl refl_, concl h]) (con_as () (derives_ (oimp con vf)) th) end
    val boxed_if =
      let
        val (sf, h, refl_) = (assume (set vf), assume (derives_ (oimp con vf)), assume (derives_ (oimp vf (box vb vf))))
        val sets = [sf]
        val h' = con_as () (derives_ (oimp con_open vf)) h
        val (bf, nbf) = (box vb vf, oneg (box vb vf))
        val absurd = derive [sf] vd (oimp code_bot vf) (Lam (code_bot, App (Classical vf, Lam (oneg vf, Hyp code_bot))))
        val from_bot = App (Known (dist sets code_bot vf), Known (nec sets absurd))          (* b(Bot) --> b(f) *)
        val th = prove_in sets [bf, falsity_box, box vb (oimp code_bot vf)] bf
          (App (Classical bf, Lam (nbf, App (Hyp nbf, App (Known refl_, App (Known h',
             Lam (falsity_box, App (Hyp nbf, App (from_bot, Hyp falsity_box)))))))))
      in prove [f, b, d] (base @ [set vf, concl refl_, concl h]) th end

    (* ---- the consistency scheme ----  e is the open formula "x is a proof of Bot" *)
    fun formula_facts a = parts 5 (open_def (assume (proof_formula ve a vb vd)))
    (* Section 5.2: d proves b(not e) *)
    val consistency_scheme_provable =
      let
        val [se, w, _, dec, _] = formula_facts code_bot
        val th = prove_in [se] [falsity_box] (oimp con_open (oneg ve)) (Lam (con_open, Lam (ve, App (Hyp con_open, App (Known w, Hyp ve)))))
        val ne = oneg ve
      in prove [e, b, d] (base @ [proof_formula ve code_bot vb vd])
           (impEs (at [ne, vb, vd] boxed_if) (List.map assume base @ [formula_set [se] ne, dec, con_as () (derives_ (oimp con ne)) th])) end
    (* Proposition 3: d does not prove not e, that is, all x. x is no proof of Bot *)
    val consistency_scheme_not_strongly_provable =
      let
        val [se, _, _, _, quantifier] = formula_facts code_bot
        val h = assume (derives_ (oneg ve))
        val is_bot = orI1 (eq code_bot falsity_box) (refl code_bot)
        val th = impEs (allE code_bot quantifier) [is_bot, up_to_plain (derives_ (oimp ve code_bot)) h]
        val no = impEs (at [vb, vd] consistency_unprovable) (List.map assume [provability vb vd, consistent vd])
      in prove [e, b, d] [provability vb vd, proof_formula ve code_bot vb vd, consistent vd]
           (notI (concl h) (notE no (con_as () (derives_ con) th))) end
    (* Kurahashi and Sinclaire: e is "x is a proof of b(Bot)" *)
    val unprovability_of_inconsistency_not_provable =
      let
        val [se, _, sigma, _, quantifier] = formula_facts falsity_box
        val h = assume (derives_ (box vb (oneg ve)))
        val sets = [se]
        val th = prove_in sets [box vb ve, box vb (oneg ve), falsity_box] (oimp ve falsity_box)
          (Lam (ve, App (App (Known (up_to_plain (derives_ (oimp (box vb (oneg ve)) (oimp (box vb ve) falsity_box))) (dist sets ve code_bot)), Known h),
                    App (Known sigma, Hyp ve))))
        val is_box = orI2 (eq falsity_box code_bot) (refl falsity_box)
        val step = from_notion (provability vb vd) (impEs (allE falsity_box quantifier) [is_box, th])
        val bad = use_loeb falsity_box (from_notion (provability vb vd) (formula_set [] falsity_box)) step
        val no = neg (derives_ falsity_box)
      in prove [e, b, d] [provability vb vd, proof_formula ve falsity_box vb vd, no]
           (notI (concl h) (notE (assume no) bad)) end

    (* Proposition 3(i), the first half: d does not prove a. Then for each u it proves the formula "u is no proof of a". *)
    val unprovable_is_instance_provable =
      let
        val hs = [predicate vp vm vd, neg (proves vd va)]
        val pr = proof vu va vd
        val no = notI pr (notE (assume (List.last hs)) (proves_intro (assume pr)))
        val (h, k) = (mem (pair vt (pair vu va)) vm, instance ve vp vt)
        val th = impE (andE2 (impEs (at [vt, vu, va, ve] (open_def (assume (hd hs)))) [assume h, assume k])) no
      in prove [a, p, m, d] (set va :: hs) (close_def_with [t, u, e] (refutes_each vp vm va vd) (allSetIs [t, u, e] (impIs [h, k] th))) end

    (* Proposition 3(i) in one statement. p is the open formula "x is a proof of b(Bot)", and m names pairs (u, b(Bot)). If d does not
       prove b(Bot), it does not prove b(not p), but it proves each instance of not p: "u is no proof of b(Bot)" for each named u. *)
    val inconsistency_scheme_only_instances =
      let
        val no = neg (derives_ falsity_box)
        val hs = [provability vb vd, proof_formula vp falsity_box vb vd, predicate vp vm vd, no]
        val [hb, he, hp, hn] = List.map assume hs
        val not_scheme = impEs (at [vp, vb, vd] unprovability_of_inconsistency_not_provable) [hb, he, hn]
        val each = impEs (at [falsity_box, vp, vm, vd] unprovable_is_instance_provable) [from_notion (hd hs) (boxed (code_bot, bot_set)), hp, hn]
      in prove [p, m, b, d] hs (andI2 not_scheme each) end

    (* ---- Example 4: unions ----
       A proof from a union of theories is a proof from one of them, if each two of them are contained in one. *)
    val proof_in_directed_union =
      let
        val whole_theory = image vr vi
        fun at_index j = sy "theory_at" [vr, j]
        val hs = [sy "isDirected" [vr, vi], proof vu va whole_theory]
        fun some (u, a) = ex_in j vi (proof u a (at_index vj))
        val spec = (V "@u", V "@a", some (Var (V "@u"), Var (V "@a")))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun intro u a member th = exInI j (proof u a (at_index vj)) member th
        fun on_axiom t m =     (* t in r[i]  gives  t in r[{j}] for some j in i *)
          let
            val (w, x1) = (fresh (), fresh ())
            val (y2, x2) = (fresh (), fresh ())
            fun body th = case concl th of Node (_, _, [_, Node (_, [w], [p])]) => (w, p) | _ => raise MKTDS "union"
            val def = unfold [w, x1] whole_theory
            val z = fresh ()
            val (w', p) = body def
            val m' = impE (class_elim w' p t) (impE (replace z (mem t (Var z)) def) m)
          in obtain m' (fn (j, h) =>
               let
                 val sj = impE (at [Var j, vi] member_is_set) (andE1 h)
                 val st = impE (at [t, whole_theory] member_is_set) m
                 val def = trans (unfold [] (at_index (Var j))) (unfold [y2, x2] (image vr (one (Var j))))
                 val (w', p) = body def
                 val own = impE (at [Var j] self_member) sj
                 val inside = impEs (class_intro w' p t) [st, exInI x2 (mem (pair (Var x2) t) vr) own (andE2 h)]
                 val inside = impE (replace z (mem t (Var z)) (sym def)) inside
               in intro (by_axiom t) t (andE1 h) (impE (at_with [st] [at_index (Var j), t] axiom_lemma) inside) end) end
        fun on_mp (u, v, a, b) hu hv =
          obtain hu (fn (j, hj) => obtain hv (fn (k, hk) =>
            obtain (allInE (allInE (open_def (assume (hd hs))) (andE1 hj)) (andE1 hk)) (fn (n, hn) =>
              let fun up s th = impEs (at [#1 s, #2 s, #3 s, at_index (Var n)] more_axioms) [#1 th, #2 th]
                  val left = up (u, oimp a b, at_index (Var j)) (andE1 (andE2 hn), andE2 hj)
                  val right = up (v, a, at_index (Var k)) (andE2 (andE2 hn), andE2 hk)
              in intro (by_mp u v) b (andE1 hn)
                   (impEs (at [at_index (Var n), u, v, a, b] mp_lemma) [left, right]) end)))
        val h = assume (List.nth (hs, 1))
        val (su, sa) = proof_sets h
        val hr = prove_closed whole whole_theory
          (fn t => fn m => impE (#1 (in_pairs [] spec (by_axiom t, t))) (on_axiom t m))
          (fn (u, v, a, b) => fn p => fn q =>
             impE (#1 (in_pairs [] spec (by_mp u v, b)))
               (on_mp (u, v, a, b) (impE (#2 (in_pairs [] spec (u, oimp a b))) p) (impE (#2 (in_pairs [] spec (v, a))) q)))
      in prove [u, a, r, i] hs (impE (#2 (in_pairs [su, sa] spec (vu, va))) (proof_member h hr)) end
  end
end;
