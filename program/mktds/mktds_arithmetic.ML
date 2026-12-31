(* program/mktds/mktds_arithmetic.ML: Peano arithmetic, PA, as a coded theory. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The language: 0, S, +, *, =, falsity, implication and "for all", coded as the pedestal codes such expressions. The theory
   is the class peano_arithmetic of its axioms; modus ponens is the only rule. *)
use "mktds/mktds_selector_proofs.ML";
use "mktds/mktds_set_induction.ML";
structure MKTDSArithmetic =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure S = MKTDSSelectorProofs
    structure I = MKTDSSetInduction
    val [e, f, i, n, t] = List.map V ["e", "f", "i", "n", "t"]
    val [ve, vf, vi, vn, vt] = List.map Var [e, f, i, n, t]
  in
    (* ---- the language ---- *)
    (* the constant that the pedestal writes in the code of an expression with n arguments and the symbol s *)
    fun sign s n =
      let fun head e = case e of Node ("code_app", _, [f, _]) => head f | _ => e
      in head (pedestal_code (Node (s, [], List.tabulate (n, fn _ => vx)))) end
    fun forall y a = sy "code_forall" [y, a]
    val pa_zero = sy "pa_zero" []
    fun succ a = sy "pa_succ" [a]
    fun plus a b = sy "pa_plus" [a, b]
    fun times a b = sy "pa_times" [a, b]
    fun equal a b = sy "pa_eq" [a, b]
    fun variable y = sy "code_var" [y]
    local fun two sign = code_app (code_app (sy sign []) va) vb in
      val () = List.app define_term
        [("code_forall", ["y", "a"], code_bind vy (code_app (sy "universal_sign" []) va)),
         ("succ_sign", [], sign "S" 1), ("plus_sign", [], sign "+" 2), ("times_sign", [], sign "*" 2),
         ("equality_sign", [], sign "Eq" 2),
         ("pa_zero", [], sign "0" 0),
         ("pa_succ", ["a"], code_app (sy "succ_sign" []) va),
         ("pa_plus", ["a", "b"], two "plus_sign"),
         ("pa_times", ["a", "b"], two "times_sign"),
         ("pa_eq", ["a", "b"], two "equality_sign")]
    end
    val signs = ["succ_sign", "plus_sign", "times_sign", "equality_sign", "universal_sign", "implication_sign"]
    val language = ["code_forall", "code_all", "code_imp", "code_bot", "pa_zero", "pa_succ", "pa_plus", "pa_times", "pa_eq"] @ signs
    val () = constructors := !constructors @ ["code_forall", "pa_zero", "pa_succ", "pa_plus", "pa_times", "pa_eq"] @ List.take (signs, 4)

    (* ---- least classes: {x | all r. closed(r) --> x in r} ---- *)
    val names = sy "names" []
    val terms = sy "pa_terms" []
    val numerals = sy "numerals" []
    val pa = sy "peano_arithmetic" []
    val () = List.app define_form
      [("isNameClosed", ["r"], conjs [inr zero, all_in a vr (inr (sy "bit0" [va])), all_in a vr (inr (sy "bit1" [va]))]),
       ("isNumeralClosed", ["r"], conj (inr pa_zero) (all_in a vr (inr (succ va))))]
    val () = List.app define_term [("names", [], least "isNameClosed"), ("numerals", [], least "isNumeralClosed")]
    val () = define_form ("isTermClosed", ["r"], conjs
      [all_in y names (inr (variable vy)), inr pa_zero, all_in a vr (inr (succ va)),
       all_in a vr (all_in b vr (inr (plus va vb))), all_in a vr (all_in b vr (inr (times va vb)))])
    val () = define_term ("pa_terms", [], least "isTermClosed")

    (* ---- the axioms: classes of formulas ---- *)
    fun substitution e c y t = sy "isSubstitution" [e, c, y, t]
    (* the pairs of axioms for S, + and *, for terms s and t *)
    val equations =
      [("successor_axioms", fn (s, t) => [oneg (equal (succ s) pa_zero), oimp (equal (succ s) (succ t)) (equal s t)]),
       ("addition_axioms", fn (s, t) => [equal (plus s pa_zero) s, equal (plus s (succ t)) (succ (plus s t))]),
       ("multiplication_axioms", fn (s, t) => [equal (times s pa_zero) pa_zero, equal (times s (succ t)) (plus (times s t) s)])]
    (* [WHY] The axiom of replacement has the premise "(for all y, c) --> (for all y, c)", which is provable. With it the axiom shows y and
       c, so that a check of the axiom need not search for them: the search has no bound in the axiom itself. *)
    fun shown_context y c = oimp (forall y c) (forall y c)
    val schemes =
      [("instantiation_axioms", class x (exs [y, c, t, e] (conjs [mem vy names, mem vt terms, substitution ve vc vy vt,
          eq vx (oimp (forall vy vc) ve)]))),
       ("distribution_axioms", class x (exs [y, a, b] (conjs [mem vy names, set va, set vb,
          eq vx (oimp (forall vy (oimp va vb)) (oimp (forall vy va) (forall vy vb)))]))),
       ("vacuous_axioms", class x (exs [y, a] (conjs [mem vy names, set va, sy "NotFreeIn" [vy, va], eq vx (oimp va (forall vy va))]))),
       ("reflexivity_axioms", class x (exs [t] (conj (mem vt terms) (eq vx (equal vt vt))))),
       ("replacement_axioms", class x (exs [y, c, s, t, a, b] (conjs [mem vy names, mem vs terms, mem vt terms,
          substitution va vc vy vs, substitution vb vc vy vt, eq vx (oimp (shown_context vy vc) (oimp (equal vs vt) (oimp va vb)))]))),
       ("induction_axioms", class x (exs [y, c, a, e] (conjs [mem vy names, substitution va vc vy pa_zero, substitution ve vc vy (succ (variable vy)),
          eq vx (oimp va (oimp (forall vy (oimp vc ve)) (forall vy vc)))])))] @
      List.map (fn (name, two) => (name, class x (exs [s, t] (conjs [mem vs terms, mem vt terms,
        Node ("Or", [], List.map (eq vx) (two (vs, vt)))])))) equations
    val () = List.app (fn (s, body) => define_term (s, [], body)) schemes
    val scheme_names = "propositional_axioms" :: List.map #1 schemes
    val () = define_form ("isArithmeticClosed", ["r"], conjs
      (List.map (fn s => sub (sy s []) vr) scheme_names @ [all_in y names (all_in a vr (inr (forall vy va)))]))
    val () = define_term ("peano_arithmetic", [], least "isArithmeticClosed")

    (* ---- membership ---- *)
    val (out_of, into_class, member_set, element) = (I.out_of, I.into_class, I.member_set, I.element)
    fun count (Node ("And", _, [_, q])) = 1 + count q | count _ = 1
    fun clauses hr = let val th = open_def hr in parts (count (concl th)) th end
    (* |- u in t for a least class t: build gets the clauses of a closed class r, and lift, from v in t to v in r *)
    fun in_least (u, t) su build = into_class (u, t) su (fn goal => case goal of
        Node (_, [r], [Node (_, _, [h, _])]) =>
          let val hr = assume h
              fun lift th = impE (allE (Var r) (out_of th)) hr
          in allI r (impI h (build (clauses hr, lift))) end
      | _ => raise MKTDS "in_least")
    (* u in t and closed(r, ...) give u in r *)
    fun least_in th hr = case concl hr of Node (_, _, r :: _) => impE (allE r (out_of th)) hr | _ => raise MKTDS "least_in"

    fun step k (f, t) ths =    (* the clause k of the least class t, used at members of t *)
      in_least (f (List.map element ths), t) (is_set (List.map member_set ths) (f (List.map element ths)))
        (fn (cs, lift) => List.foldl (fn (th, c) => allInE c (lift th)) (List.nth (cs, k)) ths)
    (* |- all x' in the least class. p(x'), where closed(k) is the formula "k is closed under the clauses". cases: for
       each clause, from the facts about its variables and its premises; a fact about the least class comes with p *)
    fun least_induction x' (closed, least) p cases =
      let
        val x = fresh ()
        val body = conj (mem (Var x) least) (p (Var x))
        val whole = class x body
        val goal = closed whole
        val ys = body_variables goal
        fun walk i g facts =
          case g of
            Node ("AllIn", [y], [k, g]) =>
              let val h = assume (mem (Var y) k)
                  val fact = if k = whole then let val th = impE (class_elim x body (Var y)) h in (andE1 th, SOME (andE2 th)) end else (h, NONE)
              in allInI y k (walk i g (facts @ [fact])) end
          | Node ("Imp", _, [h, g]) => impI h (walk i g (facts @ [(assume h, NONE)]))
          | Node ("In", _, [u, _]) =>
              let
                val su = is_set (List.mapPartial (fn (h, _) => case concl h of Node ("In", _, _) => SOME (member_set h) | _ => NONE) facts) u
                val own = in_least (u, least) su (fn (cs, lift) =>
                  List.foldl (fn ((h, p), c) => case concl c of Node ("Imp", _, _) => impE c h | _ => allInE c (if isSome p then lift h else h)) (List.nth (cs, i)) facts)
              in impEs (class_intro x body u) [su, andI2 own (List.nth (cases, i) facts)] end
          | _ => raise MKTDS "least_induction"
        val closed_ = close_def_with ys goal (andIs (List.map (fn (i, g) => walk (i - 1) g []) (numbered (conjuncts (definiens (unfold ys goal))))))
        val h = assume (mem (Var x') least)
      in allInI x' least (andE2 (impE (class_elim x body (Var x')) (least_in h closed_))) end
    val empty_name = step 0 (fn _ => zero, names) []
    fun name_bit0 th = step 1 (fn ts => sy "bit0" ts, names) [th]
    fun name_bit1 th = step 2 (fn ts => sy "bit1" ts, names) [th]
    fun variable_term th = in_least (variable (element th), terms) (is_set [member_set th] (variable (element th))) (fn (cs, _) => allInE (hd cs) th)
    val zero_term = step 1 (fn _ => pa_zero, terms) []
    fun succ_term th = step 2 (succ o hd, terms) [th]
    fun plus_term th1 th2 = step 3 (fn ts => plus (hd ts) (List.last ts), terms) [th1, th2]
    fun times_term th1 th2 = step 4 (fn ts => times (hd ts) (List.last ts), terms) [th1, th2]
    (* numerals are terms *)
    val numerals_are_terms =
      let
        val own = close_def_with [a] (sy "isNumeralClosed" [terms]) (andI2 zero_term (allInI a terms (succ_term (assume (mem va terms)))))
      in close_def_with [n] (sub numerals terms) (allInI n numerals (least_in (assume (mem vn numerals)) own)) end

    (* ---- axioms and rules ---- *)
    fun position s = let fun at k (r :: rs) = if r = s then k else at (k + 1) rs | at _ [] = raise MKTDS "position" in at 0 scheme_names end
    (* |- q in PA, for an axiom q of the class s, the witnesses of its description and the facts about them *)
    fun axiom_member s q sets witnesses facts =
      let
        val sq = is_set sets q
        fun some p [] = (case p of Node ("Or", _, _) => raise MKTDS "axiom_member" | _ => by facts p)
          | some (Node ("Ex", [y], [r])) (w :: ws) = exI y r w (some (put [] w y r) ws)
          | some _ _ = raise MKTDS "axiom_member"
        val inside = into_class (q, sy s []) sq (fn goal => some goal witnesses)
      in in_least (q, pa) sq (fn (cs, _) => allInE (open_def (List.nth (cs, position s))) inside) end
    fun proved m = impE (at_with [member_set m] [pa, element m] proves_axiom) m
    fun axiom_proved s q sets witnesses facts = proved (axiom_member s q sets witnesses (refl q :: facts))

    val arithmetic_is_theory =
      let val m = mem vx propositional
      in close_def_with [] (theory pa) (close_def_with [x] (sub propositional pa) (allInI x propositional
           (in_least (vx, pa) (member_set (assume m)) (fn (cs, _) => allInE (open_def (hd cs)) (assume m))))) end
    fun in_pa sets q t = impE (impI (theory pa) (derive sets pa q t)) arithmetic_is_theory

    (* the codes of the axioms are found by substitution *)
    fun raw p = let val (q, _, _) = opened language p in q end
    fun raw_term u = case raw (eq u u) of Node (_, _, [v, _]) => v | _ => raise MKTDS "raw_term"
    (* |- isSubstitution(e, c, y, t) for given codes: the terms are opened, and e is compared up to the names in language *)
    fun substituted_with facts sets e c y t =
      up_to language (substitution e c y t) (S.substitution_theorem_with facts sets y (raw_term t) (raw_term c))
    val substituted = substituted_with ([], []) []
    fun substitution_sets th = let val ps = parts 3 (open_def th) in [hd ps, List.nth (ps, 1)] end

    (* hy: y in names, ht: t in pa_terms, hs: isSubstitution(e, c, y, t) |- PA proves (all y. c) --> e *)
    fun instantiation_member hy ht hs = case concl hs of
        Node (_, _, [e, c, y, t]) =>
          let val q = oimp (forall y c) e
          in axiom_member "instantiation_axioms" q (member_set hy :: substitution_sets hs) [y, c, t, e] [hy, ht, hs, refl q] end
      | _ => raise MKTDS "instantiation_member"
    fun distribution sets hy (a, b) =
      let val y = element hy
      in axiom_proved "distribution_axioms" (oimp (forall y (oimp a b)) (oimp (forall y a) (forall y b))) (member_set hy :: sets)
           [y, a, b] [hy, is_set sets a, is_set sets b] end
    fun replacement hy hs ht ha hb = case (concl ha, concl hb) of      (* s = t --> c[s/y] --> c[t/y] *)
        (Node (_, _, [a, c, y, s]), Node (_, _, [b, _, _, t])) =>
          let
            val sets = List.map member_set [hy, hs, ht] @ substitution_sets ha @ substitution_sets hb
            val q = oimp (equal s t) (oimp a b)
            val whole = axiom_proved "replacement_axioms" (oimp (shown_context y c) q) sets [y, c, s, t, a, b] [hy, hs, ht, ha, hb]
          in in_pa sets q (App (Known whole, Lam (forall y c, Hyp (forall y c)))) end
      | _ => raise MKTDS "replacement"
    fun reflexivity ht = let val t = element ht in axiom_proved "reflexivity_axioms" (equal t t) [member_set ht] [t] [ht] end
    fun arithmetic (name, k) hs ht =     (* the member k of the pair of axioms with this name, for the terms s and t *)
      axiom_proved name (List.nth (#2 (valOf (List.find (fn (s, _) => s = name) equations)) (element hs, element ht), k)) (List.map member_set [hs, ht]) [element hs, element ht] [hs, ht]
    fun induction_axiom hy h0 h1 = case (concl h0, concl h1) of
        (Node (_, _, [a, c, y, _]), Node (_, _, [e, _, _, _])) =>
          axiom_proved "induction_axioms" (oimp a (oimp (forall y (oimp c e)) (forall y c)))
            (member_set hy :: substitution_sets h0 @ substitution_sets h1) [y, c, a, e] [hy, h0, h1]
      | _ => raise MKTDS "induction_axiom"

    (* The rule of generalisation: if PA proves a, it proves "for all y, a". *)
    val arithmetic_generalisation =
      let
        val (h, hy) = (proves pa va, assume (mem vy names))
        fun member m = in_least (forall vy (element m), pa) (is_set [member_set hy, member_set m] (forall vy (element m)))
                         (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift m))
        fun set_of th = case concl th of Node (_, _, [_, q]) => impE (at [pa, q] proves_is_set) th | _ => raise MKTDS "set_of"
        val th = induction pa (x, proves pa (forall vy vx)) (fn _ => fn m => proved (member m))
          (fn (a, b) => fn p => fn q =>
             let val sets = [assume (set a), assume (set b), member_set hy]
             in in_pa sets (forall vy b) (App (App (Known (distribution sets hy (a, b)), Known p), Known q)) end)
          (assume h)
      in prove [a, y] [h, concl hy] th end
    fun generalised hy th = case concl th of
        Node (_, _, [_, q]) => impEs (at [q, element hy] arithmetic_generalisation) [th, hy] | _ => raise MKTDS "generalised"

    (* ---- instances ----
       hasInstanceAxioms(d, i): the formulas (all x. c) --> c(n) are axioms of d, for n in i. *)
    val () = define_form ("hasInstanceAxioms", ["d", "i"],
      all_in n vi (all_sets [c, e] (imp (instance ve vc vn) (mem (oimp (code_all vc) ve) vd))))
    val all_is_forall =          (* all sets c. code_forall(∅, c) = code_all(c) *)
      allSetI c (up_to ["code_forall", "code_all"] (eq (forall zero vc) (code_all vc)) (refl (forall zero vc)))
    val arithmetic_has_instance_axioms =
      let
        val (hn, h) = (assume (mem vn terms), assume (instance ve vc vn))
        val m = instantiation_member empty_name hn (open_def h)
        val v = fresh ()
        val th = swap (mem (oimp (Var v) ve) pa) v (at [vc] all_is_forall) m
      in close_def_with [n, c, e] (sy "hasInstanceAxioms" [pa, terms]) (allInI n terms (allSetIs [c, e] (impI (concl h) th))) end
    val arithmetic_has_instances =
      let
        val hn = allInE (open_def numerals_are_terms) (assume (mem vn numerals))
        val h = instance ve vc vn
        val th = impE (at [vc, ve] (allInE (open_def arithmetic_has_instance_axioms) hn)) (assume h)
      in close_def_with [n, c, e] (sy "hasInstances" [pa, numerals]) (allInI n numerals (allSetIs [c, e] (impI h (proved th)))) end

    (* ---- Proposition 2(i): a strong proof gives a selector ----
       u proves "all x. c", and f(n) is c(n) for n in i. Then s(n) = by_mp(by_axiom((all x. c) --> f(n)), u) is a proof of f(n). *)
    val () =
      let val (k, w) = (V "k", V "w")
      in define_term ("instance_selector", ["f", "u", "c"],
           class z (exs [k, w] (conjs [set (Var k), set (Var w), eq vz (pair (Var k) (Var w)),
             eq (Var w) (by_mp (by_axiom (oimp (code_all vc) (value vf (Var k)))) vu)]))) end
    (* |- its value at n is by_mp(by_axiom((all x. c) --> f(n)), u); the bound variables are named as pairs_with names them *)
    fun instance_selector_value sets (f, u, c) n =
      let
        val (k, w) = (V "@k", V "@w")
        fun at k = by_mp (by_axiom (oimp (code_all c) (value f k))) u
        val chosen = sy "instance_selector" [f, u, c]
        val def = unfold [V "@pair", k, w] chosen
        val v = fresh ()
      in swap (eq (value (Var v) n) (at n)) v (sym def) (S.value_of_pairs sets (k, w, eq (Var w) (at (Var k))) (n, at n) (refl (at n)) (fn _ => fn out => out)) end
    val strong_proof_gives_selector =
      let
        val chosen = sy "instance_selector" [vf, vu, vc]
        val hs = [sy "hasInstanceAxioms" [vd, vi], proof vu (code_all vc) vd, set vc, all_in n vi (instance (value vf vn) vc vn)]
        val [axioms_, hu, sc, are] = List.map assume hs
        val hn = assume (mem vn vi)
        val (sn, inst) = (member_set hn, allInE are hn)
        val fn_ = value vf vn
        val sf = hd (parts 3 (S.open_instance inst))
        val (su, _) = proof_sets hu
        val sets = [sn, sf, su, sc]
        val q = oimp (code_all vc) fn_
        val ax = impE (at_with (is_set sets q :: sets) [vd, q] axiom_lemma) (impE (at_with sets [vc, fn_] (allInE (open_def axioms_) hn)) inst)
        val here = by_mp (by_axiom q) vu
        val th = impEs (at_with (is_set sets (by_axiom q) :: is_set sets (code_all vc) :: sets) [vd, by_axiom q, vu, code_all vc, fn_] mp_lemma) [ax, hu]
        val s_is = instance_selector_value sets (vf, vu, vc) vn
        val z' = fresh ()
      in prove [f, u, c, i, d] hs (close_def_with [n] (sy "isSelector" [chosen, vf, vi, vd])
           (allInI n vi (swap (proof (Var z') fn_ vd) z' (sym s_is) th))) end

    (* ---- an example: PA proves "for all x, 0 + x = x", by induction ---- *)
    val zero_plus_formula = equal (plus pa_zero open_variable) open_variable
    val arithmetic_proves_zero_plus =
      let
        val x_term = variable_term empty_name
        val z_name = name_bit0 empty_name
        val z = variable (element z_name)
        val (x, sx) = (open_variable, succ open_variable)
        val c = zero_plus_formula
        val at_succ = equal (plus pa_zero sx) sx
        val (h0, h1) = (substituted (equal (plus pa_zero pa_zero) pa_zero) c zero pa_zero, substituted at_succ c zero sx)
        val left = plus pa_zero x
        val context = equal (plus pa_zero sx) (succ z)
        val same = replacement z_name (plus_term zero_term x_term) x_term
                     (substituted (equal (plus pa_zero sx) (succ left)) context (element z_name) left)
                     (substituted at_succ context (element z_name) x)
        val step = in_pa [] (oimp c at_succ) (Lam (c, App (App (Known same, Hyp c), Known (arithmetic ("addition_axioms", 1) zero_term x_term))))
      in in_pa [] (forall zero c) (App (App (Known (induction_axiom empty_name h0 h1), Known (arithmetic ("addition_axioms", 0) zero_term zero_term)),
                                         Known (generalised empty_name step))) end
  end
end;
