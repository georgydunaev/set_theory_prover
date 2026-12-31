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
    fun operator b d = sy "isProvabilityOperator" [b, d]
    fun fixed_points b d = sy "hasFixedPoints" [b, d]
    fun provability b d = sy "isProvabilityNotion" [b, d]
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

    (* What a selector proof gives: mktds_selector_instances.mktds. *)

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

    (* What follows from the conditions alone, Loeb and Goedel among it: mktds_provability_logic.mktds. *)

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
