(* program/mktds/mktds_proof_codes.ML: proofs of a coded theory as sets.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   A coded theory is a class D of sets, its axioms. Any set may be a formula; code_bot and code_imp are the codes that the
   pedestal gives to falsity and implication (MKTDSPedestal.statement). The one rule is modus ponens. A proof is a set that
   says how its formula was reached: by_axiom(a), or by_mp(u, v). *)
use "mktds/mktds_side_conditions.ML";
use "mktds/mktds_prover.ML";
structure MKTDSProofCodes =
struct
  (* the definitions of the system itself; those that a library gives belong to the library Selector proofs (decision mktds/library) *)
  val system_definitions =
    List.filter (fn d : MKTDSLanguage.definition => not (isSome (Libraries.home "symbol" (#name d)))) (MKTDSPedestal.definitions ())
  local open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver in
    (* ---- definitions ---- *)
    fun define_symbol result (name, args, body) =
      let
        (* named variables of the body become metavariables, as a definition demands; the arguments stand for terms *)
        fun meta e =
          case e of
            Var (V x) => if member x args then Meta (x, Term) else Var (MV x)
          | Node (s, xs, es) => Node (s, List.map (fn V x => MV x | y => y) xs, List.map meta es)
          | _ => e
      in define {name = name, args = args, body = meta body, result = result}; Libraries.give "symbol" name end
    val (define_form, define_term) = (define_symbol Form, define_symbol Term)

    val zero = sy "empty_class" []
    fun one t = sy "singleton" [t]
    fun pair s t = sy "pair" [s, t]
    fun image f a = sy "image" [f, a]
    fun sub a b = sy "Subclass" [a, b]
    val code_bot = sy "code_bot" []
    fun oimp a b = sy "code_imp" [a, b]
    fun oneg a = sy "code_neg" [a]
    fun by_axiom a = sy "by_axiom" [a]
    fun by_mp u v = sy "by_mp" [u, v]
    val propositional = sy "propositional_axioms" []
    fun closed r d = sy "isProofClosed" [r, d]
    fun proof u a d = sy "isProofOf" [u, a, d]
    fun proves d a = sy "Proves" [d, a]
    fun theory d = sy "isTheory" [d]
    fun consistent d = sy "isConsistent" [d]
    val [a, b, c, d, r, s, u, v, x, y, z] = List.map V ["a", "b", "c", "d", "r", "s", "u", "v", "x", "y", "z"]
    val [va, vb, vc, vd, vr, vs, vu, vv, vx, vy, vz] = List.map Var [a, b, c, d, r, s, u, v, x, y, z]

    (* the code that the pedestal gives to a formula *)
    fun pedestal_code p = case statement (NotFree (V "x", p)) of Node (_, _, [_, c]) => c | _ => raise MKTDS "pedestal_code"
    val implication_sign =
      case pedestal_code (imp (bot ()) (bot ())) of
        Node ("code_app", _, [Node ("code_app", _, [sign, _]), _]) => sign | _ => raise MKTDS "implication_sign"
    (* the constant that the pedestal writes in the code of "all x. p" *)
    val universal_sign = case pedestal_code (all (V "") (bot ())) of
        Node ("code_bind", _, [_, Node ("code_app", _, [sign, _])]) => sign | _ => raise MKTDS "universal_sign"
    fun code_app a b = sy "code_app" [a, b]
    fun code_bind y a = sy "code_bind" [y, a]
    (* the variable of an open formula; its name is the empty name *)
    val open_variable = sy "code_var" [zero]
    fun code_all a = sy "code_all" [a]
    fun axiom_k a b = sy "axiom_k" [a, b]
    fun axiom_s a b c = sy "axiom_s" [a, b, c]
    fun axiom_dn a = sy "axiom_dn" [a]
    val () = List.app define_term
      [("code_bot", [], pedestal_code (bot ())),
       ("implication_sign", [], implication_sign),
       ("code_imp", ["a", "b"], sy "code_app" [sy "code_app" [sy "implication_sign" [], va], vb]),
       ("code_neg", ["a"], oimp va code_bot),
       ("universal_sign", [], universal_sign),
       ("code_all", ["a"], code_bind zero (code_app (sy "universal_sign" []) va)),
       ("axiom_k", ["a", "b"], oimp va (oimp vb va)),
       ("axiom_s", ["a", "b", "c"], oimp (oimp va (oimp vb vc)) (oimp (oimp va vb) (oimp va vc))),
       ("axiom_dn", ["a"], oimp (oneg (oneg va)) va),
       ("propositional_axioms", [], class x (ex a (ex b (ex c (conjs [set va, set vb, set vc,
          disj (eq vx (axiom_k va vb)) (disj (eq vx (axiom_s va vb vc)) (eq vx (axiom_dn va)))]))))),
       ("by_axiom", ["a"], pair zero va),
       ("by_mp", ["u", "v"], pair (one zero) (pair vu vv))]
    (* r holds the pairs (proof, proved formula) of the theory d, and perhaps more *)
    val () = List.app define_form
      [("isProofClosed", ["r", "d"], conj
          (all_set a (imp (mem va vd) (mem (pair (by_axiom va) va) vr)))
          (all_sets [u, v, a, b] (imps [mem (pair vu (oimp va vb)) vr, mem (pair vv va) vr] (mem (pair (by_mp vu vv) vb) vr)))),
       ("isProofOf", ["u", "a", "d"], conjs [set vu, set va, all r (imp (closed vr vd) (mem (pair vu va) vr))]),
       ("Proves", ["d", "a"], ex u (proof vu va vd)),
       ("isTheory", ["d"], sub propositional vd),
       ("isConsistent", ["d"], neg (proves vd code_bot))]

    (* ---- sets ---- *)
    (* |- isSet t for a term of the constructors above; other terms: from the theorems sets, else a hypothesis *)
    val constructors = ref ["empty_class", "singleton", "pair", "bit0", "bit1", "code_var", "code_const", "code_app", "code_bind", "code_bot",
                        "implication_sign", "code_imp", "code_neg", "axiom_k", "axiom_s", "axiom_dn", "by_axiom", "by_mp", "universal_sign", "code_all"]                 (* mktds_arithmetic.ML adds its own *)
    (* isSet s(x1, ..., xn) for sets x1, ..., xn: proved once for each symbol *)
    val set_lemmas : (string * thm) list ref = ref []
    val upair_is_set = convert (all a (all b (imps [set va, set vb] (set (sy "upair" [va, vb]))))) (MKTDSFromBase.theorem BasePairs.upair_set)
    fun is_set sets t =
      case List.find (fn th => concl th = set t) sets of
        SOME th => th
      | NONE => (case t of
          Node ("singleton", _, [s]) => impE (allE s MKTDSSetFacts.singleton_is_set) (is_set sets s)
        | Node ("pair", _, [r, s]) => impEs (at [r, s] MKTDSSetFacts.pair_is_set) [is_set sets r, is_set sets s]
        | Node ("upair", _, [r, s]) => impEs (at [r, s] upair_is_set) [is_set sets r, is_set sets s]
        | Node ("empty_class", _, _) => MKTDSSetFacts.empty_is_set
        | Node (s, [], es) => if member s (!constructors) then at_with (List.map (is_set sets) es) es (set_lemma s (length es))
                              else assume (set t)
        | _ => assume (set t))
    and set_lemma s n =
      case List.find (fn (r, _) => r = s) (!set_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let
            val xs = List.take ([a, b, c, d], n)
            val t = Node (s, [], List.map Var xs)
            val e = unfold (body_variables t) t
            val z = fresh ()
            val th = allSetIs xs (impE (replace z (set (Var z)) (sym e)) (is_set [] (definiens e)))
          in (set_lemmas := (s, th) :: !set_lemmas; th) end

    (* equal pairs of sets have equal parts: th is |- pair(s, t) = pair(p, q) *)
    fun pair_parts sets th =
      case concl th of
        Node (_, _, [Node ("pair", _, [r, s]), Node ("pair", _, [t, u])]) =>
          let val th = impEs (at [r, s, t, u] MKTDSSetFacts.pair_injective) (List.map (is_set sets) [r, s, t, u] @ [th])
          in (andE1 th, andE2 th) end
      | _ => raise MKTDS "pair_parts"
    val zero_is_not_one = MKTDSSetFacts.zero_is_not_one

    (* The class of the pairs (x, y) of sets with p, and for sets s, t: |- p[s/x, t/y] --> (s, t) in it, and the converse *)
    fun pairs_with x y p =
      let val z = V "@pair" in class z (ex x (ex y (conjs [set (Var x), set (Var y), eq (Var z) (pair (Var x) (Var y)), p]))) end
    fun in_pairs sets (x, y, p) (s, t) =
      let
        val whole = pairs_with x y p
        val (z, body) = case whole of Node (_, [z], [q]) => (z, q) | _ => raise MKTDS "in_pairs"
        val (hs, ht) = (is_set sets s, is_set sets t)
        val st = pair s t
        val q = put [] t y (put [] s x p)
        fun inner s' = conjs [set s', set (Var y), eq st (pair s' (Var y)), put [] s' x p]
        val here = andIs [hs, ht, refl st, assume q]
        val some = exI x (ex y (inner (Var x))) s (exI y (inner s) t here)
        val into = impI q (impEs (class_intro z body st) [is_set [hs, ht] st, some])
        val m = assume (mem st whole)
        val out = obtain (impE (class_elim z body st) m) (fn (x', h) => obtain h (fn (y', h) =>
          let
            val [hx, hy, e, hp] = parts 4 h
            val (e1, e2) = pair_parts [hs, ht, hx, hy] e
            val w = fresh ()
            val th = impE (replace w (put [] (Var y') y (put [] (Var w) x p)) (sym e1)) hp
          in impE (replace w (put [] (Var w) y (put [] s x p)) (sym e2)) th end))
      in (into, impI (mem st whole) out) end

    (* ---- the least class of proofs ---- *)
    (* the parts of isProofClosed(r, d) *)
    fun prove_closed r d on_axiom on_mp =
      let
        val [a, u, v, b] = List.map (fn _ => fresh ()) [1, 2, 3, 4]
        val [va, vu, vv, vb] = List.map Var [a, u, v, b]
        val h = mem va d
        val first = allSetI a (impI h (on_axiom va (assume h)))
        val (p, q) = (mem (pair vu (oimp va vb)) r, mem (pair vv va) r)
        val second = allSetIs [u, v, a, b] (impIs [p, q] (on_mp (vu, vv, va, vb) (assume p) (assume q)))
      in close_def_with [a, u, v, b] (closed r d) (andI2 first second) end
    fun closed_parts th = let val th = open_def th in (andE1 th, andE2 th) end

    fun proof_intro u a d sets th_for =       (* th_for r (closed r d |- closed r d) proves pair(u, a) in r *)
      let val r = fresh ()
          val h = closed (Var r) d
      in close_def_with [r] (proof u a d) (andIs [is_set sets u, is_set sets a, allI r (impI h (th_for (Var r) (assume h)))]) end

    (* all d. all a set. a in d --> isProofOf(by_axiom(a), a, d) *)
    val axiom_lemma =
      let val h = mem va vd
      in allI d (allSetI a (impI h (proof_intro (by_axiom va) va vd [] (fn _ => fn hr =>
           impE (at [va] (#1 (closed_parts hr))) (assume h))))) end
    (* all d. all u v a b sets. proof u (a --> b) --> proof v a --> proof (by_mp(u, v)) b *)
    val mp_lemma =
      let
        val (p, q) = (proof vu (oimp va vb) vd, proof vv va vd)
        fun member r hr p = impE (allE r (andE2 (andE2 (open_def (assume p))))) hr
      in allI d (allSetIs [u, v, a, b] (impIs [p, q] (proof_intro (by_mp vu vv) vb vd [] (fn r => fn hr =>
           impEs (at [vu, vv, va, vb] (#2 (closed_parts hr))) [member r hr p, member r hr q])))) end
    fun proof_sets th = let val th = open_def th in (andE1 th, andE1 (andE2 th)) end      (* |- isSet u, |- isSet a *)
    (* H |- proof u a d  and  K |- closed r d   give   H, K |- pair(u, a) in r *)
    fun proof_member th hr =
      case concl hr of
        Node ("isProofClosed", _, [r, _]) => impE (allE r (andE2 (andE2 (open_def th)))) hr | _ => raise MKTDS "proof_member"

    (* ---- Proves ---- *)
    fun proves_intro th = case concl th of
        Node ("isProofOf", _, [u, a, d]) => let val w = fresh () in close_def_with [w] (proves d a) (exI w (proof (Var w) a d) u th) end
      | _ => raise MKTDS "proves_intro"
    fun with_proof th k = obtain (open_def th) k
    val proves_is_set =       (* all d a. Proves(d, a) --> isSet a *)
      allI d (allI a (impI (proves vd va) (with_proof (assume (proves vd va)) (fn (_, h) => #2 (proof_sets h)))))
    fun proved_set th = case concl th of
        Node ("Proves", _, [d, a]) => impE (at [d, a] proves_is_set) th | _ => raise MKTDS "proved_set"
    val proves_axiom = allI d (allSetI a (impI (mem va vd) (proves_intro (impE (at [vd, va] axiom_lemma) (assume (mem va vd))))))
    val proves_mp =
      let val (p, q) = (proves vd (oimp va vb), proves vd va)
      in allI d (allSetIs [a, b] (impIs [p, q]
           (with_proof (assume p) (fn (u, hu) => with_proof (assume q) (fn (v, hv) =>
              let val sets = [#1 (proof_sets hu), #1 (proof_sets hv)]
              in proves_intro (impEs (at_with sets [vd, Var u, Var v, va, vb] mp_lemma) [hu, hv]) end))))) end
    (* What holds for the axioms and is kept by modus ponens holds for all theorems. p: a formula with the variable x.
       base a: a in d, isSet a |- p[a/x]     step (a, b): p[a --> b / x], p[a/x], isSet b |- p[b/x] *)
    fun induction d (x, p) base step th =
      case concl th of
        Node ("Proves", _, [_, t]) => with_proof th (fn (w, h) =>
          let
            val u = fresh ()
            val spec = (u, x, p)
            val whole = pairs_with u x p
            fun into sets st = #1 (in_pairs sets spec st)
            fun out sets st = #2 (in_pairs sets spec st)
            val hr = prove_closed whole d (fn a => fn h => impE (into [] (by_axiom a, a)) (base a h))
                       (fn (u, v, a, b) => fn hp => fn hq =>
                          impE (into [] (by_mp u v, b)) (step (a, b) (impE (out [] (u, oimp a b)) hp) (impE (out [] (v, a)) hq)))
            val (su, sa) = proof_sets h
          in impE (out [su, sa] (Var w, t)) (proof_member h hr) end)
      | _ => raise MKTDS "induction"

    (* ---- proofs inside the coded theory ----
       A derivation is a term: Hyp a uses the assumption a, Known th a theorem |- Proves(d, a), Lam (a, t) discharges a.
       derive sets d q t eliminates each Lam by axiom_k and axiom_s, as in combinatory logic, and gives |- Proves(d, q), where
       q is the formula of t.
       Formulas are compared as terms, with negation and the names of the axioms opened (plain). *)
    datatype derivation = Hyp of expr | Known of thm | App of derivation * derivation | Lam of expr * derivation
                        | Classical of expr      (* ((a --> Bot) --> Bot) --> a *)
    fun plain e = case e of
        Node ("code_neg", _, [a]) => oimp (plain a) code_bot
      | Node ("axiom_k", _, [a, b]) => plain (oimp a (oimp b a))
      | Node ("axiom_s", _, [a, b, c]) => plain (oimp (oimp a (oimp b c)) (oimp (oimp a b) (oimp a c)))
      | Node ("axiom_dn", _, [a]) => plain (oimp (oneg (oneg a)) a)
      | Node (s, [], es) => Node (s, [], List.map plain es)
      | _ => e
    fun formula t =
      case t of
        Hyp a => plain a
      | Known th => (case concl th of Node ("Proves", _, [_, a]) => plain a | Node ("isProofOf", _, [_, a, _]) => plain a | _ => raise MKTDS "Known")
      | App (f, _) => (case formula f of Node ("code_imp", _, [_, b]) => b | _ => raise MKTDS "App: no implication")
      | Lam (a, t) => oimp (plain a) (formula t)
      | Classical a => let val a = plain a in oimp (oimp (oimp a code_bot) code_bot) a end
    val formula_symbols = ["code_neg", "axiom_k", "axiom_s", "axiom_dn"]
    (* H |- p gives H |- q, if p and q are equal when negation and the names of the axioms are opened *)
    fun up_to_plain q th = up_to formula_symbols q th
    (* all d. isTheory(d) --> for all sets: the axiom is in d *)
    val (k_member, s_member, dn_member) =
      let
        val h = assume (theory vd)
        val names = List.map (fn _ => fresh ()) [x, a, b, c]            (* so that no witness is caught *)
        val e = unfold names propositional
        val (z, p) = case definiens e of Node (_, [z], [p]) => (z, p) | _ => raise MKTDS "propositional_axioms"
        fun member t witnesses =
          let
            fun some q ws =
              case (q, ws) of
                (Node ("Ex", [y], [r]), w :: ws) => exI y r w (some (put [] w y r) ws)
              | _ => by (refl t :: List.map (is_set []) witnesses) q
            val inside = impEs (class_intro z p t) [is_set [] t, some (put [] t z p) witnesses]
            val w = fresh ()
          in allInE (open_def (open_def h)) (impE (replace w (mem t (Var w)) (sym e)) inside) end
        fun lemma xs t witnesses = allI d (impI (theory vd) (allSetIs xs (member t witnesses)))
      in (lemma [a, b] (axiom_k va vb) [va, vb, zero], lemma [a, b, c] (axiom_s va vb vc) [va, vb, vc], lemma [a] (axiom_dn va) [va, zero, zero]) end
    (* explicit: |- isProofOf(term, formula, d), where the term shows each axiom and each modus ponens; else |- Proves(d, formula) *)
    fun derive_with explicit sets d t =
      let
        val h = assume (theory d)
        fun inst th ts = at_with (List.map (is_set sets) ts) ts th
        fun ax (lemma, a, ts) =
          let val m = inst (impE (allE d lemma) h) ts
          in Known (impE (inst (allE d (if explicit then axiom_lemma else proves_axiom)) [a]) m) end
        fun k (a, b) = ax (k_member, axiom_k a b, [a, b])
        fun mp f x =
          case (concl f, concl x) of
            (Node (_, _, [u, _, _]), Node (_, _, [v, _, _])) =>
              let val (a, b) = implication (Known f) in impEs (inst (allE d mp_lemma) [u, v, a, b]) [up_to_plain (proof u (oimp a b) d) f, up_to_plain (proof v a d) x] end
          | _ => let val (a, b) = implication (Known f) in impEs (inst (allE d proves_mp) [a, b]) [up_to_plain (proves d (oimp a b)) f, up_to_plain (proves d a) x] end
        and implication t = case formula t of Node ("code_imp", _, [a, b]) => (a, b) | _ => raise MKTDS "derive: no implication"
        fun uses a t = case t of Hyp b => plain b = a | App (f, x) => uses a f orelse uses a x | _ => false
        (* t has no Lam *)
        fun lambda a t =
          if not (uses a t) then App (k (formula t, a), t)
          else case t of
            App (f, x) =>
              (case x of Hyp b => if plain b = a andalso not (uses a f) then f else split a f x | _ => split a f x)
          | _ => let val i = oimp a a in App (App (ax (s_member, axiom_s a i a, [a, i, a]), k (a, i)), k (a, a)) end
        and split a f x =
          let val (b, c) = implication f in App (App (ax (s_member, axiom_s a b c, [a, b, c]), lambda a f), lambda a x) end
        fun simple t = case t of
            Lam (a, t) => lambda (plain a) (simple t)
          | App (f, x) => let val (f, x) = (simple f, simple x)
                          in if #1 (implication f) = formula x then App (f, x) else raise MKTDS "derive: another premise" end
          | Classical a => ax (dn_member, axiom_dn (plain a), [plain a])
          | _ => t
        fun run t = case t of Known th => th | App (f, x) => mp (run f) (run x) | _ => raise MKTDS "derive: an open assumption"
      in run (simple t) end
    val derive_proof = derive_with true
    (* |- Proves(d, q), where the derivation t proves q *)
    fun derive sets d q t = up_to_plain (proves d q) (derive_with false sets d t)
  end
end;
