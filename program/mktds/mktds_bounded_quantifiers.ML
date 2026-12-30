(* program/mktds/mktds_bounded_quantifiers.ML: PA proves the steps by which "for all y up to t, p" and "for some y up to t, p" are decided one number after another;
   and the inputs of the program of mktds_quantifier_programs.ML. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_equation_programs.ML";
structure MKTDSBoundedQuantifiers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSEquationPrograms
    structure A = MKTDSArithmetic
    structure C = MKTDSCompleteExtensions
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure V' = MKTDSMetalemmaVerifier
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    fun no_ x c = sy "NotFreeIn" [x, c]
  in
    (* ---- names ----
       isInnerName(y): y is none of the names that the theorems here use, or that code_checked has. isInnerFormula(p): p is a code without these names. *)
    val used_names = term_names
    val outer_names = [F.n_, F.a_, F.b_, F.d_, F.q_]
    val [p, t'] = List.map V ["p", "t'"]
    val [vp, vt'] = List.map Var [p, t']
    val () = List.app define_form
      [("isInnerName", ["y"], conjs (mem vy A.names :: List.map (fn x => neg (eq vy x)) (used_names @ outer_names))),
       ("isInnerFormula", ["p"], conjs (mem vp V'.codes :: List.map (fn x => no_ x vp) used_names))]
    fun inner_name y = sy "isInnerName" [y]
    fun inner_formula p = sy "isInnerFormula" [p]
    val (h_name, h_formula, h_term) = (assume (inner_name vy), assume (inner_formula vp), assume (inner_term vt'))
    val hy :: y_apart = parts (1 + length (used_names @ outer_names)) (open_def h_name)
    val hp :: p_absent = parts 8 (open_def h_formula)
    val sets = List.map member_set [hy, hp]
    fun turned no = let val (s, t) = case concl no of Node (_, _, [Node (_, _, [s, t])]) => (s, t) | _ => wrong () in notI (eq t s) (notE no (sym (assume (eq t s)))) end
    val name_facts = y_apart @ List.map turned y_apart @ p_absent
    val y_ = A.variable vy val z_ = A.variable F.z_

    (* ---- derivations in PA ---- *)
    fun name_member x = if x = vy then hy else F.name_of x
    fun variable_argument x : argument =
      let val h = A.variable_term (name_member x)
          fun absent u = E.given sets (#not_free (MKTDSSideConditions.prover (name_facts @ sets)) u (A.variable x))
      in {term = h, absent = List.mapPartial (fn u => if u = x then NONE else SOME (absent u)) (vy :: used_names), sets = []} end

    val c_ = F.c_                    (* the variable of the bound: all sentences below use other names *)
    val itself = E.given sets (allInE (at_with [hd sets] [vy] K.substitution_of_itself) hp)            (* p with y put for y is p *)
    (* the facts of a derivation: about the names, p, and more terms *)
    fun tools (more : argument list) =
      let
        val facts = name_facts @ List.concat (List.map #absent more) val sets = sets @ List.concat (List.map #sets more)
        fun absent u c = E.given sets (up_to formula_names (no_ u c) (#not_free (MKTDSSideConditions.prover (facts @ sets)) u (raw_code c)))
        fun put_ (e, c, x, t) = E.given sets (up_to formula_names (A.substitution e c x t)
              (MKTDSSelectorProofs.substitution_theorem_with (facts, [itself]) sets x (raw_code t) (raw_code c)))
        (* from a derivation of "for all x, body": body with the term of the argument put for x *)
        fun at_ (d, c) (arg : argument) = case c of
            Node ("code_forall", _, [x, body]) =>
              let val t = element (#term arg) val e = put_code x t body
                  in (App (Known (A.proved (A.instantiation_member (name_member x) (#term arg) (put_ (e, body, x, t)))), d), e) end
          | _ => raise MKTDS "tools: no quantifier"
        fun prove q d = A.in_pa sets q d
        (* the closed theorem th at the terms of args, applied to derivations *)
        fun law ((_, th) : thm * thm) args ds =
          let val c = case concl th of Node (_, _, [_, c]) => c | _ => wrong ()
              val (d, _) = List.foldl (fn (a, d) => at_ d a) (Known th, c) args
          in List.foldl (fn (x, d) => App (d, x)) d ds end
        fun for_all x (a, b) th = C.for_all sets (name_member x) (absent x a) (a, b) th
      in {absent = absent, at_ = at_, prove = prove, law = law, for_all = for_all, put_ = put_} end
    val [arg_y, arg_z, arg_c] = List.map variable_argument [vy, F.z_, c_]
    val xb = A.variable c_
    fun app_argument f close (a : argument, b : argument) : argument =
      let val t = f (element (#term a)) (element (#term b))
          fun names (a : argument) = List.map (fn th => case concl th of Node (_, _, [u, _]) => u | _ => wrong ()) (#absent a)
          val both_ = List.filter (fn u => List.exists (fn v => u = v) (names b)) (names a)
          val sets = #sets a @ #sets b
          val facts = #absent a @ #absent b
      in {term = close (#term a) (#term b), sets = sets,
          absent = List.map (fn u => E.given sets (up_to formula_names (no_ u t) (#not_free (MKTDSSideConditions.prover (facts @ name_facts @ sets)) u (raw_code t)))) both_} end
    val arg_sum = app_argument plus A.plus_term (arg_y, arg_z)
    val arg_zero : argument = {term = A.zero_term, sets = [], absent = List.map (fn u => E.not_free_in (is_set [] u) E.zero_closed) used_names @ [E.not_free_in (hd sets) E.zero_closed]}
    fun arg_succ (a : argument) : argument = let val t = succ (element (#term a)) in {term = A.succ_term (#term a), sets = #sets a,
          absent = List.map (fn th => case concl th of Node (_, _, [u, _]) => E.given (sets @ #sets a) (up_to formula_names (no_ u t) (#not_free (MKTDSSideConditions.prover (th :: sets @ #sets a)) u (raw_code t))) | _ => wrong ()) (#absent a)} end

    (* ---- the formulas ----
       every w: "for all y up to w, p", as bounded_all writes it; each_at w: p for y = w, as a context with this assumption says it *)
    fun body u w = oimp (equal (plus y_ u) w) vp
    fun every w = A.forall vy (A.forall F.z_ (body z_ w))
    fun each_at w q = A.forall vy (oimp (equal y_ w) q)
    val plus_zero = equation 2 (oimp (equal (plus xw zero_) xt) (equal xw xt))
    val at_zero = equation 2 (oimp (equal xw xt) (equal (plus xw zero_) xt))
    val one_less = equation 3 (oimp (equal (plus xw (succ xt)) (succ xu)) (equal (plus xw xt) xu))
    val along = equation 3 (oimp (equal xw xt) (oimp (equal xu xw) (equal xu xt)))
    val against = sentence 3 (oimp (equal xw xt) (oimp (equal xu xt) (equal xu xw))) (fn (hs, [e1, e2]) => (fn q => Y.ring_goal hs [sym e1, e2] q) | _ => wrong)
    val no_sum = sentence 2 (oimp (equal (plus xw xt) zero_) (equal xw zero_)) (fn (hs as [h1, h2], [e]) => (fn q => X.with_cases h1 (fn e0 => e0)
          (fn (hk, ek) => X.absurd q (hk :: hs) [(X.one_, e), (X.one_, sym ek)] (X.sum (element hk) (element h2)))) | _ => wrong)

    fun conj_ a b = oneg (oimp a (oneg b))
    val {absent, at_, prove, law, for_all, put_} = tools []
    fun both_quantifiers tools_for_all a w th =     (* from a --> (y + z = w --> p): a --> every w *)
      tools_for_all vy (a, A.forall F.z_ (body z_ w)) (tools_for_all F.z_ (a, body z_ w) th)
    fun closed_c (q, th) = (q, A.generalised (name_member c_) th)
    val yz = plus y_ z_
    val p_no = oneg vp
    (* p for y = 0 gives p up to 0 *)
    val every_zero =
      let val a = each_at zero_ vp val e = equal yz zero_
      in both_quantifiers for_all a zero_ (prove (oimp a (oimp e vp)) (Lam (a, Lam (e, App (#1 (at_ (Hyp a, a) arg_y), law no_sum [arg_y, arg_z] [Hyp e]))))) end
    (* p up to c and p for y = S(c) give p up to S(c): induction on z *)
    val every_next =
      let
        val sc = succ xb val arg_sc = arg_succ arg_c
        val (b, e) = (every xb, each_at sc vp)
        val a = conj_ b e
        val (phi, phi0, phi1) = (body z_ sc, body zero_ sc, body (succ z_) sc)
        val (e0, e1) = (equal (plus y_ zero_) sc, equal (plus y_ (succ z_)) sc)
        val first = prove (oimp a phi0) (Lam (a, Lam (e0, App (#1 (at_ (C.right_of (b, e) (Hyp a), e) arg_y), law plus_zero [arg_y, arg_sc] [Hyp e0]))))
        val step = prove (oimp a (oimp phi phi1)) (Lam (a, Lam (phi, Lam (e1,
              App (#1 (at_ (at_ (C.left_of (b, e) (Hyp a), b) arg_y) arg_z), law one_less [arg_y, arg_z, arg_c] [Hyp e1])))))
        val steps = for_all F.z_ (a, oimp phi phi1) step
        val induction_ = A.induction_axiom (name_member F.z_) (put_ (phi0, phi, F.z_, zero_)) (put_ (phi1, phi, F.z_, succ z_))
        val all_z = prove (oimp a (A.forall F.z_ phi)) (Lam (a, App (App (Known induction_, App (Known first, Hyp a)), App (Known steps, Hyp a))))
        val all_y = for_all vy (a, A.forall F.z_ phi) all_z
      in prove (oimp b (oimp e (every sc))) (Lam (b, Lam (e, App (Known all_y, C.pair_of (b, e) (Hyp b, Hyp e))))) end
    fun contrapositive (a, b) th = prove (oimp (oneg b) (oneg a)) (Lam (oneg b, Lam (a, App (Hyp (oneg b), App (Known th, Hyp a)))))
    (* p not up to c: p not up to S(c) *)
    val not_every_next =
      let val a = every (succ xb) val e = equal yz xb
          val th = prove (oimp a (oimp e vp)) (Lam (a, Lam (e, App (#1 (at_ (at_ (Hyp a, a) arg_y) (arg_succ arg_z)), law sum_next [arg_y, arg_z, arg_c] [Hyp e]))))
      in contrapositive (a, every xb) (both_quantifiers for_all a xb th) end
    (* not p for y = c: p not up to c *)
    val not_every =
      let val (n_, b) = (each_at xb p_no, every xb) val a = conj_ n_ b val e = equal y_ xb
          val th = prove (oimp a (oneg e)) (Lam (a, Lam (e, App (App (#1 (at_ (C.left_of (n_, b) (Hyp a), n_) arg_y), Hyp e),
                App (#1 (at_ (at_ (C.right_of (n_, b) (Hyp a), b) arg_y) arg_zero), law at_zero [arg_y, arg_c] [Hyp e])))))
          val all_y = for_all vy (a, oneg e) th
      in prove (oimp n_ (oneg b)) (Lam (n_, Lam (b, App (#1 (at_ (App (Known all_y, C.pair_of (n_, b) (Hyp n_, Hyp b)), A.forall vy (oneg e)) arg_c),
            Known (A.reflexivity (#term arg_c)))))) end
    (* the bound t with the value c *)
    val bound_absent = [assume (no_ vy vt')]
    val arg_t : argument = let val {term, absent, sets} = term_argument h_term in {term = term, absent = absent @ bound_absent, sets = sets} end
    val at_bound = tools [arg_t]
    val (every_bound, not_every_bound) =
      let
        val {at_, prove, law, for_all, ...} = at_bound
        val e = equal vt' xb
        fun way (w1, w2) law_ =      (* t = c --> every w1 --> every w2 *)
          let val b = every w1 val a = conj_ e b val e' = equal yz w2
              val th = prove (oimp a (oimp e' vp)) (Lam (a, Lam (e', App (#1 (at_ (at_ (C.right_of (e, b) (Hyp a), b) arg_y) arg_z),
                    law law_ [arg_t, arg_c, arg_sum] [C.left_of (e, b) (Hyp a), Hyp e']))))
          in (b, both_quantifiers for_all a w2 th) end
        val (b1, th1) = way (xb, vt') along
        val (b2, th2) = way (vt', xb) against
        (* along: u = t and t = c give u = c; against: u = c and t = c give u = t *)
        val yes_ = prove (oimp e (oimp b1 (every vt'))) (Lam (e, Lam (b1, App (Known th1, C.pair_of (e, b1) (Hyp e, Hyp b1)))))
        val no__ = prove (oimp e (oimp (oneg b1) (oneg b2))) (Lam (e, Lam (oneg b1, Lam (b2, App (Hyp (oneg b1), App (Known th2, C.pair_of (e, b2) (Hyp e, Hyp b2)))))))
      in (yes_, no__) end

    (* ---- inputs with one more value ----
       value_layer(d, y): the pairs of x in d and the assumption y = n, for the numerals n *)
    val [m, n, k, w] = List.map V ["m", "n", "k", "w"]
    val [vm, vn, vk, vw] = List.map Var [m, n, k, w]
    fun is_value n = equal y_ n
    val () = define_term ("value_layer", ["d", "y"], class z (ex_in x vd (ex_in n numerals (eq vz (pair vx (is_value vn))))))
    fun value_layer d y = sy "value_layer" [d, y]
    val h_domain = assume (sub vd trees)
    val hxd = assume (mem vx vd)
    val tx = allInE (open_def h_domain) hxd
    val hn = assume (mem vn numerals)
    val ty = allInE names_are_trees hy
    fun tree_of h = allInE T.numerals_are_trees h
    fun assumption_tree hn = M.tree [ty, tree_of hn] (is_value (element hn))
    fun in_value_layer hxd hn =       (* |- (x, y = n) in value_layer(d, y) *)
      let val (x', n') = (element hxd, element hn)
          val u = pair x' (is_value n')
          val hu = M.tree [allInE (open_def h_domain) hxd, assumption_tree hn] u
          val (v1, v2) = (fresh (), fresh ())
      in A.into_class (u, value_layer vd vy) (member_set hu) (fn goal => case goal of
           Node (_, [a], [_, q]) => (case q of Node (_, [b], [_, _]) =>
             exInI a q hxd (case put [] x' a q of Node (_, _, [_, q']) => exInI b q' hn (refl u) | _ => wrong ()) | _ => wrong ())
         | _ => wrong ()) end
    fun of_value_layer h use =        (* use gets |- x in d, |- n in numerals and |- z = (x, y = n), from |- z in value_layer(d, y) *)
      members (A.out_of h, fn (h1, h) => members (h, fn (h2, e) => use (h1, h2, e)))
    val value_layer_is_domain =
      let val h = assume (mem vz (value_layer vd vy))
          val th = of_value_layer h (fn (h1, h2, e) => move is_tree (sym e) (M.tree [allInE (open_def h_domain) h1, assumption_tree h2] (pair (element h1) (is_value (element h2)))))
      in allI d (allI y (impIs [concl h_domain, concl h_name] (close_def_with [z] (sub (value_layer vd vy) trees) (allInI z (value_layer vd vy) th)))) end
  end
end;
