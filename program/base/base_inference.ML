(* program/base/base_inference.ML: a model of inference inside BASE: formulas, axioms, rules and
   derivability of Morse-Kelley-style class theory are classes of BASE, and theorems about them are
   theorems of BASE. Load after base_pairs.ML. Untrusted: every theorem is a BasePedestal.thm.

   The object theory. Classical first-order logic with equality and one binary predicate, "in",
   without function symbols, class terms or metavariables. A variable is an element of omega.
   Its Hilbert system is the substitution-free one of Tarski (A simplified formalization of
   predicate logic with identity, 1965; Kalish and Montague, same year), a side condition being
   only "the variable i does not occur in p". So no substitution has to be coded.

   Codes. Tags are 0, {0}, {{0}}, {{{0}}}; a code is falsum or (tag, (a, b)) with Kuratowski pairs:
     p => q = (0, (p, q))   all i p = (1, (i, p))   i ~ j = (2, (i, j))   i in j = (3, (i, j))
     falsum = 0, which is no pair
   Definitions (terms and predicates of BASE, no new principle):
     falsum, not(p), exists(i, p), and the codes to, forall, same, member above
     ClosedUnderFormation(a, w)  a contains falsum, i ~ j, i in j for i, j in w (ContainsAtoms), and
              with p, q also p => q and all i p (i in w)
     Form(w)  the least class with ClosedUnderFormation. Form = Form(omega). "i does not occur in
              p" is p in Form(omega - {i}).
     LogicalAxioms(a)  a contains all the axioms of logic: PropositionalAxioms, QuantifierAxioms and
              EqualityAxioms, each with one predicate for an axiom scheme, such as Frege(a)
     ContainsFormulas(a, t)  a contains the formulas in t
     ClosedUnderRules(a)     a is closed under modus ponens and generalisation
     Prov(t)  the least class with these three. t is any class: the axioms of a theory.
     SentenceLike(t, c)      t proves c => all i c for every variable i
   The axioms of logic, for all formulas p, q, r and variables i, j, k:
     weakening  p => (q => p)                     frege  (p => (q => r)) => ((p => q) => (p => r))
     double_negation  not not p => p              distribution  all i (p => q) => (all i p => all i q)
     vacuous  p => all i p, if i does not occur in p
     exists   exists i. i ~ j                     euclid  i ~ j => (i ~ k => j ~ k)
     left     i ~ j => (i in k => j in k)         right   i ~ j => (k in i => k in j)
   A least class is an intersection of all closed classes: the quantifier over classes of MK makes
   an inductive definition a single class term, and gives induction without numbers.

   Theorems (the list "theorems" at the end; the pedestal computes each one when the file is loaded):
     code_is_set, code_injective, code_is_not_falsum   codes of sets are sets, determine their
                       parts, and are not falsum
     formula_NAME      Form(w) is closed under each of the 5 clauses
     formula_induction a class closed under the clauses contains Form(w)
     formula_monotone  if w is a subclass of w2, then Form(w) is a subclass of Form(w2)
     provable_NAME     each of the 9 axioms of logic and each formula in t is provable from t; mp, gen
     provable_induction  a class closed under these 12 clauses contains Prov(t)
     provable_is_formula      Prov(t) is a subclass of Form
     identity_provable        t proves p => p
     equality_reflexive_provable   t proves i ~ i, for a variable i if there is another variable j
     equality_symmetric_provable   t proves i ~ j => j ~ i, for different variables i and j
     equality_transitive_provable  t proves i ~ j => (j ~ k => i ~ k), for different variables i and j
     explosion                if t proves falsum, then t proves every formula
     provable_from_provable   if t2 proves the formulas in t, then it proves all that t proves
     provable_monotone        a larger t proves more
     deduction                if t, c prove x, then t proves c => x, for a formula c with SentenceLike(t, c)
     refutation               if t, not c prove falsum, then t proves c, if SentenceLike(t, not c)

   Limits. The rule gen also applies to the formulas of t, so the free variables of an axiom count
   as generalised; that is why deduction has its condition on c. That a formula without free
   variables satisfies the condition is not proved here. No theorem here says that there
   is a formula or a variable, although BASE proves that the empty class and omega are sets (theories/pairs.base). The axioms of MK are not
   coded: t is any class. There is no definition of truth and no consistency statement.
   The object language has no class terms and no choice term, unlike the language of BASE. That the
   axioms of logic above are complete is a theorem of the literature, not proved here. The codes are
   not linked by a pedestal rule to the formulas of BASE. *)

structure BaseInference =
struct
  local
    open BaseLanguage BaseTableau BasePairs
    structure D = BaseTrees
    infix 1 |>
    fun x |> f = f x
    val (a, b, c, d, e, i, j, k, m, p, q, r, s, t, w, x, y, z) =
      (v "a", v "b", v "c", v "d", v "e", v "i", v "j", v "k", v "m", v "p", v "q", v "r", v "s", v "t", v "w", v "x", v "y", v "z")
  in
    (* helpers: lists, introduction and elimination of class terms *)
    fun alls xs p = List.foldr (fn (x, p) => all x p) p xs
    fun imps ps p = List.foldr Imp p ps
    fun conjs [] = neg Bot | conjs [p] = p | conjs (p :: ps) = conj p (conjs ps)
    fun conjs_intro [] = by [] [] (neg Bot) | conjs_intro [p] = p | conjs_intro (p :: ps) = D.conjI p (conjs_intro ps)
    fun mps th ths = List.foldl (fn (p, th) => D.impE th p) th ths
    fun generalise xs hs th = List.foldr (fn (x, th) => D.allI x th) (List.foldr (fn (h, th) => D.impI h th) th hs) xs
    fun comp_of t b = D.allE t (D.of_thm (BasePedestal.inst_meta "F" ["m!"] (instantiate (Free "m!") b) BaseTheorems.comprehension))
    fun set_by th = case D.concl th of In (t, s) => D.exI "m!" (mem t (Free "m!")) s th | _ => raise BASE "set_by"
    fun mem_elim th =
      case D.concl th of In (t, Abs b) => D.conjE2 (D.impE (D.conjE1 (comp_of t b)) th) | _ => raise BASE "mem_elim"
    fun mem_intro set_th (Abs b) t th = D.impE (D.conjE2 (comp_of t b)) (D.conjI set_th th)
      | mem_intro _ _ _ _ = raise BASE "mem_intro"
    (* use the sequents facts for the hypotheses of th *)
    fun cuts facts th =
      List.foldl (fn (f, th) => if List.exists (fn h => h = D.concl f) (D.hyps th)
                                then D.impE (D.impI (D.concl f) th) f else th) th facts

    (* codes *)
    datatype code = Var of term            (* a name for a formula code *)
                  | Falsum | Same of term * term | Member of term * term
                  | To of code * code | Forall of term * code
    fun tag 0 = empty | tag n = singleton (tag (n - 1))
    val code_def = abbreviate_term "code" ["a", "b", "c"] (pair a (pair b c))
    fun code_term n s t = use_term code_def [tag n, s, t]
    fun code u = case u of
        Var t => t | Falsum => empty | Same (i, j) => code_term 2 i j
      | Member (i, j) => code_term 3 i j | To (p, q) => code_term 0 (code p) (code q)
      | Forall (i, p) => code_term 1 i (code p)
    fun Not p = To (p, Falsum)
    fun Exists (i, p) = Not (Forall (i, Not p))
    val P = Var

    (* sets: every name under a code is a set *)
    fun tag_set 0 = empty_is_set
      | tag_set n = mps (at [tag (n - 1)] singleton_set) [tag_set (n - 1)]
    val code_is_set =
      generalise ["a", "b", "c"] [set a, set b, set c]
        (mps (at [a, pair b c] pair_set) [D.assume (set a), mps (at [b, c] pair_set) [D.assume (set b), D.assume (set c)]])
    (* sets_of: a function that gives |- isSet t for the names *)
    fun code_set sets_of u =
      let
        fun mk n s t hs ht = mps (at [tag n, s, t] code_is_set) [tag_set n, hs, ht]
        fun go u = case u of
            Var t => sets_of t | Falsum => empty_is_set
          | Same (i, j) => mk 2 i j (sets_of i) (sets_of j) | Member (i, j) => mk 3 i j (sets_of i) (sets_of j)
          | To (p, q) => mk 0 (code p) (code q) (go p) (go q)
          | Forall (i, p) => mk 1 i (code p) (sets_of i) (go p)
      in go u end

    (* A clause of an inductive definition: for all values of vars, if the premises hold then the
       code is in the class. A premise t in X, X the defined class itself, is Self t. A definition is a
       tree of clauses: a group is a named predicate of the class, the conjunction of its parts. *)
    datatype premise = Self of code | Side of form
    type clause = {name : string, vars : string list, premises : premise list, result : code}
    datatype rules = Clause of clause | Group of string * rules list
    fun clauses_of (Clause cl) = [cl] | clauses_of (Group (_, parts)) = List.concat (List.map clauses_of parts)
    (* the conjunction over the tree, as a formula and as a proof *)
    fun formula_of f (Clause cl) = f cl | formula_of f (Group (_, parts)) = conjs (List.map (formula_of f) parts)
    fun proof_of f (Clause cl) = f cl | proof_of f (Group (_, parts)) = conjs_intro (List.map (proof_of f) parts)
    fun premise_form q (Self u) = mem (code u) q | premise_form _ (Side p) = p
    fun clause_form q ({vars, premises, result, ...} : clause) =
      alls vars (imps (List.map (premise_form q) premises) (mem (code result) q))
    fun closed rules q = formula_of (clause_form q) rules
    fun least rules = class "x" (all "q" (Imp (closed rules q, mem x q)))

    (* A theorem about least clauses is first proved about a name l for it, from the hypotheses
       clause_form l and the induction hypothesis ind_form l: so the terms stay small. finish puts
       the class term for l and proves the hypotheses. *)
    fun ind_form l rules = all "x" (Imp (mem x l, all "q" (Imp (closed rules q, mem x q))))
    fun find_clause rules name =
      case List.find (fn cl : clause => #name cl = name) (clauses_of rules) of SOME cl => cl | NONE => raise BASE ("no clause " ^ name)
    fun use_clause l rules name ts = at ts (D.assume (clause_form l (find_clause rules name)))

    (* |- ALL q. (closed rules q --> clause_form q cl), with the clauses as metavariables *)
    fun projection rules name =
      let
        val all_ = formula_of (fn cl => Meta (#name cl, [q])) rules
        fun find th (Clause cl) = if #name cl = name then SOME th else NONE
          | find th (Group (_, parts)) = find_in th parts
        and find_in _ [] = NONE
          | find_in th [part] = find th part
          | find_in th (part :: parts) =
              case find (D.conjE1 th) part of NONE => find_in (D.conjE2 th) parts | found => found
        val th = D.theorem (D.allI "q" (D.impI all_ (Option.valOf (find (D.assume all_) rules))))
      in D.of_thm (List.foldl (fn (cl, th) => BasePedestal.inst_meta (#name cl) ["q"] (clause_form q cl) th) th (clauses_of rules)) end
    (* the clause name for the least class itself *)
    fun closure rules name =
      let
        val C = Meta ("C", [q])
        val l = class "x" (all "q" (Imp (C, mem x q)))
        val cl as {vars, premises, result, ...} = find_clause rules name
        val h_clause = all "q" (Imp (C, clause_form q cl))
        val hs = List.map (premise_form l) premises
        val assumed = List.map D.assume hs
        fun sets_of t =
          case List.find (fn h => case h of In (s, _) => s = t | _ => false) hs of
            SOME h => set_by (D.assume h) | NONE => raise BASE ("closure: no premise about a name in " ^ name)
        val inst = at (List.map v vars) (D.impE (D.allE q (D.assume h_clause)) (D.assume C))
        fun premise (Self u, h) = D.impE (D.allE q (mem_elim h)) (D.assume C) | premise (Side _, h) = h
        val th = mps inst (ListPair.map premise (premises, assumed))
        val set_r = case premises of
            Self _ :: Self _ :: Side _ :: _ => sets_of (code result)
          | _ => code_set sets_of result
        val th = generalise vars hs (mem_intro set_r l (code result) (D.allI "q" (D.impI C th)))
        val th = D.theorem (D.impI h_clause th)
      in D.impE (D.of_thm (BasePedestal.inst_meta "C" ["q"] (closed rules q) th)) (projection rules name) end
    fun ind_theorem rules =
      let
        val C = Meta ("C", [q])
        val l = class "x" (all "q" (Imp (C, mem x q)))
        val th = D.theorem (D.allI "x" (D.impI (mem x l) (mem_elim (D.assume (mem x l)))))
      in D.of_thm (BasePedestal.inst_meta "C" ["q"] (closed rules q) th) end
    (* Induction over the class l: phi x a formula about the term x. step is called for each clause
       with the premises for l and the induction hypotheses, and proves phi (result). *)
    fun induction l_name rules phi step =
      let
        val l = v l_name
        val q = class "x" (conj (mem x l) (phi x))
        fun one (cl as {name, vars, premises, result} : clause) =
          let
            val hs = List.map (premise_form q) premises
            fun split (Self u, h) = let val th = mem_elim (D.assume h) in (D.conjE1 th, SOME (D.conjE2 th)) end
              | split (Side _, h) = (D.assume h, NONE)
            val parts = ListPair.map split (premises, hs)
            val inl = mps (use_clause l rules name (List.map v vars)) (List.map #1 parts)
            val th = step name (List.map #1 parts) (List.mapPartial #2 parts)
            val _ = if D.concl th = phi (code result) then () else raise BASE ("induction: the step " ^ name)
          in generalise vars hs (mem_intro (set_by inl) q (code result) (D.conjI inl th)) end
        val h = D.assume (mem x l)
        val inq = D.impE (D.allE q (D.impE (D.allE x (D.assume (ind_form l rules))) h)) (proof_of one rules)
      in D.allI "x" (D.impI (mem x l) (D.conjE2 (mem_elim inq))) end

    (* formulas *)
    fun formula_rules w =
      Group ("ClosedUnderFormation",
        [Group ("ContainsAtoms",
           [Clause {name = "falsum", vars = [], premises = [], result = Falsum},
            Clause {name = "same", vars = ["i", "j"], premises = [Side (mem i w), Side (mem j w)], result = Same (i, j)},
            Clause {name = "member", vars = ["i", "j"], premises = [Side (mem i w), Side (mem j w)], result = Member (i, j)}]),
         Clause {name = "to", vars = ["p", "r"], premises = [Self (P p), Self (P r)], result = To (P p, P r)},
         Clause {name = "forall", vars = ["i", "p"], premises = [Side (mem i w), Self (P p)], result = Forall (i, P p)}])
    val form_def = abbreviate_term "Form" ["w"] (least (formula_rules w))
    fun form_in w = use_term form_def [w]
    val formulas = form_in omega
    val without_def = abbreviate_term "without" ["w", "a"] (class "x" (conj (mem x w) (neg (eq x a))))
    fun without w a = use_term without_def [w, a]

    (* Derivability from the class t. In proofs f is a name for Form and the metavariable N(i, p)
       stands for: i does not occur in p. *)
    val fs = v "f"
    fun fresh i p = Meta ("N", [i, p])
    val (vi, vj, vk) = (Side (mem i omega), Side (mem j omega), Side (mem k omega))
    val (fp, fq, fr) = (Side (mem p fs), Side (mem (v "q1") fs), Side (mem r fs))
    val (pp, pq, pr) = (P p, P (v "q1"), P r)
    fun axiom_scheme group name vars premises result =
      Group (group, [Clause {name = name, vars = vars, premises = premises, result = result}])
    fun provable_rules t =
      Group ("",
        [Group ("ContainsFormulas",
           [Clause {name = "axiom", vars = ["x"], premises = [Side (mem x fs), Side (mem x t)], result = P x}]),
         Group ("LogicalAxioms",
           [Group ("PropositionalAxioms",
              [axiom_scheme "Weakening" "weakening" ["p", "q1"] [fp, fq] (To (pp, To (pq, pp))),
               axiom_scheme "Frege" "frege" ["p", "q1", "r"] [fp, fq, fr]
                 (To (To (pp, To (pq, pr)), To (To (pp, pq), To (pp, pr)))),
               axiom_scheme "DoubleNegation" "double_negation" ["p"] [fp] (To (Not (Not pp), pp))]),
            Group ("QuantifierAxioms",
              [axiom_scheme "Distribution" "distribution" ["i", "p", "q1"] [vi, fp, fq]
                 (To (Forall (i, To (pp, pq)), To (Forall (i, pp), Forall (i, pq)))),
               axiom_scheme "VacuousQuantifier" "vacuous" ["i", "p"] [vi, fp, Side (fresh i p)] (To (pp, Forall (i, pp)))]),
            Group ("EqualityAxioms",
              [axiom_scheme "Existence" "exists" ["i", "j"] [vi, vj] (Exists (i, Same (i, j))),
               axiom_scheme "Euclidean" "euclid" ["i", "j", "k"] [vi, vj, vk]
                 (To (Same (i, j), To (Same (i, k), Same (j, k)))),
               axiom_scheme "LeftCongruence" "left" ["i", "j", "k"] [vi, vj, vk]
                 (To (Same (i, j), To (Member (i, k), Member (j, k)))),
               axiom_scheme "RightCongruence" "right" ["i", "j", "k"] [vi, vj, vk]
                 (To (Same (i, j), To (Member (k, i), Member (k, j))))])]),
         Group ("ClosedUnderRules",
           [Clause {name = "mp", vars = ["p", "r"], premises = [Self pp, Self (To (pp, pr)), fr], result = pr},
            Clause {name = "gen", vars = ["i", "p"], premises = [vi, Self pp], result = Forall (i, pp)}])])
    fun put_formulas th =     (* Form for f and its meaning for N, in a theorem without hypotheses *)
      BasePedestal.inst_term "f" formulas (BasePedestal.inst_meta "N" ["i", "p"] (mem p (form_in (without omega i))) th)
    fun put_formulas_in p = case BasePedestal.concl (put_formulas (D.theorem (D.impI p (D.assume p)))) of
        Imp (p, _) => p | _ => raise BASE "put_formulas_in"
    val prov_def = abbreviate_term "Prov" ["t"] (case put_formulas_in (eq (least (provable_rules t)) t) of
        Eq (l, _) => l | _ => raise BASE "Prov")
    fun prov t = use_term prov_def [t]

    (* Theorems about derivability. l is a name for Prov(t), l2 for Prov(t2), f for Form. *)
    val (l, l2, t2) = (v "l", v "l2", v "t2")
    fun axiom_of l t name ts premises = mps (use_clause l (provable_rules t) name ts) premises
    fun form_rule name ts premises = mps (use_clause fs (formula_rules omega) name ts) premises
    (* |- code u in f, if known proves it for the names *)
    fun is_form known u =
      case u of
        Var t => known t | Falsum => form_rule "falsum" [] []
      | Same (i, j) => form_rule "same" [i, j] [known i, known j]
      | Member (i, j) => form_rule "member" [i, j] [known i, known j]
      | To (p, q) => form_rule "to" [code p, code q] [is_form known p, is_form known q]
      | Forall (i, p) => form_rule "forall" [i, code p] [known i, is_form known p]
    (* The theorem ALL outer xs. (hs --> th) about the defined classes; outer: the free names of ls.
       lemmas: pairs of a hypothesis that uses the names, and the theorem that proves it in the end. ls: pairs of a name l and the
       class t of axioms with l = Prov(t). Everything is discharged while the classes are names;
       then they are put in, and the pedestal theorems about them are used by modus ponens. *)
    fun conclude_with lemmas ls outer xs hs th =
      let
        fun one l rules =
          List.map (fn cl => (clause_form (v l) cl, fn () => closure rules (#name cl))) (clauses_of rules) @
          [(ind_form (v l) rules, fn () => ind_theorem rules)]
        val stages = List.map (fn (l, t) => (l, one l (provable_rules t))) ls @ [("f", one "f" (formula_rules omega))]
        fun used th table = List.mapPartial (fn (p, proof) =>
          if List.exists (fn h => h = p) (D.hyps th) then SOME (p, proof ()) else NONE) table
        (* stages with the hypotheses that occur, and the theorems that prove them *)
        val needed = List.map (fn (l, table) => (l, used th table)) stages
        val lemmas = List.filter (fn (p, _) => List.exists (fn h => h = p) (D.hyps th)) lemmas
        val needed = needed @ [("", lemmas)]
        val left = List.filter (fn h => not (List.exists (fn g => g = h) hs) andalso
                     not (List.exists (fn (_, fs) => List.exists (fn (p, _) => p = h) fs) needed)) (D.hyps th)
        val _ = if List.null left then () else raise BASE "conclude: a hypothesis is left"
        val th = generalise xs hs th
        val all_hyps = List.concat (List.map (fn (_, fs) => List.map #1 fs) needed)
        val th = D.theorem (List.foldr (fn (h, th) => D.impI h th) th all_hyps)
        fun put ("", facts) th = List.foldl (fn ((_, fact), th) => BasePedestal.mp th (D.theorem fact)) th facts
          | put (l, facts) th =
          let
            val rules = if l = "f" then formula_rules omega
                        else provable_rules (case List.find (fn (m, _) => m = l) ls of SOME (_, t) => t | NONE => empty)
            val th = if l = "f" then BasePedestal.inst_meta "N" ["i", "p"] (mem p (form_in (without omega i))) th else th
            val th = BasePedestal.inst_term l (least rules) th
          in List.foldl (fn ((_, fact), th) => BasePedestal.mp th (D.theorem fact)) th facts end
        val th = List.foldl (fn (stage, th) => put stage th) th needed
      in D.of_thm (List.foldr (fn (x, th) => BasePedestal.gen x th) th outer) end
    val conclude = conclude_with []
    (* names that are assumed to be formulas, variables or provable *)
    fun known_from assumptions t =
      case List.find (fn th => case D.concl th of In (u, w) => u = t andalso (w = fs orelse w = omega) | _ => false) assumptions of
        SOME th => th | NONE => raise BASE "known_from"
    fun by_mp l t (pq : D.sequent) (pp : D.sequent) p q q_form = axiom_of l t "mp" [code p, code q] [pp, pq, q_form]

    (* every provable code is a formula *)
    val provable_is_formula =
      let
        val cl = provable_rules t
        fun step name premises hyps =
          let val {result, ...} = find_clause cl name
              fun known t = known_from (premises @ hyps) t
          in is_form known result end
      in conclude [("l", t)] ["t"] [] [] (induction "l" cl (fn x => mem x fs) step) end

    (* Derivations in the object theory: a pair of a code u and a sequent with conclusion
       code u in l. An inference is (l, t, known): the class, its axioms, and the formulas known. *)
    type inference = {l : term, t : term, known : term -> D.sequent}
    fun prove_axiom ({l, t, known} : inference) name vars codes =
      let
        val {premises, result, vars = all_vars, ...} = find_clause (provable_rules t) name
        val values = vars @ List.map code codes
        val table = ListPair.zip (all_vars, vars @ List.map code codes)
        fun value t = case t of Free x => (case List.find (fn (y, _) => y = x) table of SOME (_, u) => u | NONE => t) | _ => t
        (* the codes as data, so that is_form can look into them *)
        val code_table = ListPair.zip (List.drop (all_vars, List.length vars), codes)
        fun code_of x = case List.find (fn (y, _) => y = x) code_table of SOME (_, u) => u | NONE => raise BASE "prove_axiom"
        fun inside u = case u of
            Var (Free x) => code_of x | Var _ => u | Falsum => Falsum | Same (i, j) => Same (value i, value j)
          | Member (i, j) => Member (value i, value j) | To (p, q) => To (inside p, inside q)
          | Forall (i, p) => Forall (value i, inside p)
        fun premise (Side (In (Free x, w))) = if w = omega then known (value (Free x)) else is_form known (code_of x)
          | premise _ = raise BASE ("prove_axiom: use axiom_of for " ^ name)
      in (inside result, axiom_of l t name values (List.map premise premises)) end
    fun o_mp ({l, t, known} : inference) (To (p, q), pq) (p', pp) =
          if code p = code p' then (q, by_mp l t pq pp p q (is_form known q)) else raise BASE "o_mp"
      | o_mp _ _ _ = raise BASE "o_mp: not an implication"
    fun o_k inf p q = prove_axiom inf "weakening" [] [p, q]
    fun o_s inf p q r = prove_axiom inf "frege" [] [p, q, r]
    fun o_dn inf p = prove_axiom inf "double_negation" [] [p]
    fun o_identity inf p = o_mp inf (o_mp inf (o_s inf p (To (p, p)) p) (o_k inf p (To (p, p)))) (o_k inf p p)
    fun o_under inf g (u, th) = o_mp inf (o_k inf u g) (u, th)
    (* g => (a => b),  g => a *)
    fun o_apply inf (f as (To (g, To (a, b)), _)) x = o_mp inf (o_mp inf (o_s inf g a b) f) x
      | o_apply _ _ _ = raise BASE "o_apply"
    fun o_compose inf (ab as (To (a, b), _)) (bc as (To (_, c), _)) = o_apply inf (o_under inf a bc) ab
      | o_compose _ _ _ = raise BASE "o_compose"
    fun o_gen ({l, t, known} : inference) i (p, th) = (Forall (i, p), axiom_of l t "gen" [i, code p] [known i, th])
    fun in_class l (u, th) = if D.concl th = mem (code u) l then th else raise BASE "in_class"

    (* hypotheses of theorems *)
    fun of_formulas l = all "x" (Imp (mem x l, mem x fs))      (* the lemma provable_is_formula for the name l *)
    fun lemma_formulas (l, t) = (of_formulas (v l), at [t] provable_is_formula)
    fun formula_of_provable l h = case D.concl h of
        In (u, _) => D.impE (at [u] (D.assume (of_formulas l))) h | _ => raise BASE "formula_of_provable"
    fun standard_inference l t facts : inference = {l = l, t = t, known = known_from facts}

    val identity_provable =
      let val inf = standard_inference l t [D.assume (mem c fs)]
      in conclude [("l", t)] ["t"] ["c"] [mem c fs] (in_class l (o_identity inf (P c))) end

    (* an inconsistent theory proves every formula *)
    val explosion =
      let
        val inf = standard_inference l t [D.assume (mem c fs)]
        val bot = (Falsum, D.assume (mem (code Falsum) l))
      in conclude [("l", t)] ["t"] ["c"] [mem c fs, mem (code Falsum) l]
           (in_class l (o_mp inf (o_dn inf (P c)) (o_under inf (Not (P c)) bot))) end

    (* If every axiom in t is provable from t2, then everything provable from t is. *)
    fun replace_axioms step_axiom hyp =
      induction "l" (provable_rules t) (fn x => mem x l2) (fn name => fn premises => fn hyps =>
        case (name, premises, hyps) of
          ("axiom", [in_f, in_t], _) => step_axiom in_f in_t
        | ("mp", [_, _, r_f], [h1, h2]) => axiom_of l2 t2 "mp" [p, r] [h1, h2, r_f]
        | ("gen", [vi, _], [h]) => axiom_of l2 t2 "gen" [i, p] [vi, h]
        | _ => axiom_of l2 t2 name (List.map v (#vars (find_clause (provable_rules t) name))) premises)
    val provable_from_provable =
      let val h = all "x" (Imp (mem x fs, Imp (mem x t, mem x l2)))
      in conclude [("l", t), ("l2", t2)] ["t", "t2"] [] [h]
           (replace_axioms (fn in_f => fn in_t => mps (at [x] (D.assume h)) [in_f, in_t]) h) end
    val provable_monotone =
      let val h = sub t t2
      in conclude [("l", t), ("l2", t2)] ["t", "t2"] [] [h]
           (replace_axioms (fn in_f => fn in_t => axiom_of l2 t2 "axiom" [x] [in_f, D.impE (at [x] (D.assume h)) in_t]) h) end

    (* The deduction theorem. The formula c must behave like a sentence: SentenceLike(t, c). *)
    val plus_def = abbreviate_term "plus" ["t", "c"] (class "x" (disj (mem x t) (eq x c)))
    fun plus t c = use_term plus_def [t, c]
    fun sentence_in l u = all "i" (Imp (mem i omega, mem (code (To (u, Forall (i, u)))) l))
    val sentence_def = abbreviate "SentenceLike" ["t", "c"] (sentence_in (prov t) (P c))
    val sentence = sentence_in l
    val sentence_like = sentence (P c)
    val deduction =
      let
        val h = D.assume (mem c fs)
        val t_c = plus t c
        fun phi x = mem (code (To (P c, P x))) l
        fun step name premises hyps =
          let
            val facts = h :: premises @ List.map (formula_of_provable l2) (List.filter (fn p => case D.concl p of In (_, w) => w = l2 | _ => false) premises)
            val inf = standard_inference l t facts
            fun done (u, th) = if D.concl th = mem (code u) l then th else raise BASE "deduction"
          in
            case (name, premises, hyps) of
              ("axiom", [in_f, in_t], _) =>
                let
                  val from_t = D.impI (mem x t) (done (o_under inf (P c) (P x, axiom_of l t "axiom" [x] [in_f, D.assume (mem x t)])))
                  val is_c = D.assume (eq x c)
                  val c_is = D.subst "m" (eq (v "m") x) is_c (D.refl x)
                  val id = in_class l (o_identity inf (P c))
                  val from_c = D.impI (eq x c) (D.subst "m" (mem (code (To (P c, P (v "m")))) l) c_is id)
                  val (g, a, b) = (phi x, mem x t, eq x c)
                  val ng = D.assume (neg g)
                in D.raa g (D.impE ng (D.impE from_c (D.impE (mem_elim in_t) (D.impI a (D.impE ng (D.impE from_t (D.assume a))))))) end
            | ("mp", [_, _, _], [h1, h2]) =>
                done (o_apply inf (To (P c, To (P p, P r)), h2) (To (P c, P p), h1))
            | ("gen", [vi, _], [h1]) =>
                let
                  val all_imp = o_gen inf i (To (P c, P p), h1)
                  val moved = o_mp inf (prove_axiom inf "distribution" [i] [P c, P p]) all_imp
                  val c_all = (To (P c, Forall (i, P c)), D.impE (at [i] (D.assume sentence_like)) vi)
                in done (o_compose inf c_all moved) end
            | _ =>
                let val {vars, result, ...} = find_clause (provable_rules t) name
                in done (o_under inf (P c) (result, axiom_of l t name (List.map v vars) premises)) end
          end
        val th = induction "l2" (provable_rules t_c) phi step
      in conclude_with [lemma_formulas ("l2", t_c)] [("l", t), ("l2", t_c)] ["t", "c"] [] [mem c fs, sentence_like] th end

    (* Proof by contradiction: if falsum is provable from t and not c, then c is provable from t. *)
    val refutation =
      let
        val nc = Not (P c)
        val t_nc = plus t (code nc)
        val inf = standard_inference l t [D.assume (mem c fs)]
        val lemma = imps [mem (code nc) fs, sentence nc]
                      (all "x" (Imp (mem x l2, mem (code (To (nc, P x))) l)))
        val use_lemma = mps (D.assume lemma) [is_form (#known inf) nc, D.assume (sentence nc)]
        val bot = D.assume (mem (code Falsum) l2)
        val not_nc = (Not nc, D.impE (at [code Falsum] use_lemma) bot)
      in conclude_with [(lemma, at [t, code nc] deduction)] [("l", t), ("l2", t_nc)] ["t", "c"] []
           [mem c fs, sentence nc, mem (code Falsum) l2] (in_class l (o_mp inf (o_dn inf (P c)) not_nc)) end

    (* closure theorems and induction, for the defined classes *)
    fun formula_rule name = D.allI "w" (closure (formula_rules w) name)
    fun formula_rule_at t name = D.allE t (formula_rule name)
    val formula_induction = D.allI "w" (ind_theorem (formula_rules w))
    fun provable_rule name =
      D.of_thm (BasePedestal.gen "t" (put_formulas (D.theorem (closure (provable_rules t) name))))
    val provable_induction = D.of_thm (BasePedestal.gen "t" (put_formulas (D.theorem (ind_theorem (provable_rules t)))))

    (* i ~ i is provable: some j has j ~ i, and then euclid gives i ~ i. *)
    val equality_reflexive =
      let
        val (hi, hj, hd) = (mem i omega, mem j omega, neg (eq i j))
        val inf = standard_inference l t [D.assume hi, D.assume hj]
        val (ji, ii) = (Same (j, i), Same (i, i))
        val (not_ji, not_ii) = (Not ji, Not ii)
        val new = fresh j (code not_ii)
        val a_b = o_apply inf (prove_axiom inf "euclid" [j, i, i] []) (o_identity inf ji)
        val contra = o_apply inf (o_compose inf (o_k inf not_ii ji) (o_s inf ji ii Falsum)) (o_under inf not_ii a_b)
        val moved = o_mp inf (prove_axiom inf "distribution" [j] [not_ii, not_ji]) (o_gen inf j contra)
        val vacuous = (To (not_ii, Forall (j, not_ii)),
                       axiom_of l t "vacuous" [j, code not_ii] [D.assume hj, is_form (#known inf) not_ii, D.assume new])
        val absurd = o_compose inf (o_compose inf vacuous moved) (prove_axiom inf "exists" [j, i] [])
        val th = in_class l (o_mp inf (o_dn inf ii) absurd)
        val th = conclude [("l", t)] ["t", "i", "j"] [] [hi, hj, new] th
        (* not i ~ i is a formula in the variables without j *)
        val u = without omega j
        val set_i = set_by (D.assume hi)
        val i_in = case u of Abs _ => mem_intro set_i u i (D.conjI (D.assume hi) (D.assume hd)) | _ => raise BASE "without"
        val same = mps (at [i, i] (formula_rule_at u "same")) [i_in, i_in]
        val falsum = formula_rule_at u "falsum"
        val new_th = mps (at [code ii, code Falsum] (formula_rule_at u "to")) [same, falsum]
      in generalise ["t", "i", "j"] [hi, hj, hd] (mps (at [t, i, j] th) [D.assume hi, D.assume hj, new_th]) end

    (* Symmetry and transitivity of ~ inside the object theory, for different variables i and j.
       i ~ i is first a hypothesis, then equality_reflexive proves it. *)
    local
      val (hi, hj, hk, hd) = (mem i omega, mem j omega, mem k omega, neg (eq i j))
      val inf = standard_inference l t (List.map D.assume [hi, hj, hk])
      val (ij, ji, ii) = (Same (i, j), Same (j, i), Same (i, i))
      val h_ii = mem (code ii) l
      (* i ~ j => (i ~ i => j ~ i),  i ~ i *)
      val symmetric = o_apply inf (prove_axiom inf "euclid" [i, j, i] []) (o_under inf ij (ii, D.assume h_ii))
      val transitive = o_compose inf symmetric (prove_axiom inf "euclid" [j, i, k] [])
      fun finish names hs u =
        let val th = conclude [("l", t)] ("t" :: names) [] (hs @ [h_ii]) (in_class l u)
            val refl_ = mps (at [t, i, j] equality_reflexive) (List.map D.assume [hi, hj, hd])
        in generalise ("t" :: names) (hs @ [hd])
             (mps (at (t :: List.map v names) th) (List.map D.assume hs @ [refl_])) end
    in
      val equality_symmetric = finish ["i", "j"] [hi, hj] symmetric
      val equality_transitive = finish ["i", "j", "k"] [hi, hj, hk] transitive
    end

    (* A formula in the variables of w is one in the variables of any larger class. *)
    val formula_monotone =
      let
        val (w2, h) = (v "w2", sub w (v "w2"))
        val larger = form_in w2
        fun wider vi = case D.concl vi of In (u, _) => D.impE (at [u] (D.assume h)) vi | _ => raise BASE "formula_monotone"
        val least_w = least (formula_rules w)
        fun step (cl as {name, vars, premises, ...} : clause) =
          let
            val hs = List.map (premise_form larger) premises
            val ths = ListPair.map (fn (Self _, p) => D.assume p | (Side _, p) => wider (D.assume p)) (premises, hs)
          in generalise vars hs (mps (at (List.map v vars) (formula_rule_at w2 name)) ths) end
        val hx = mem x least_w
        val into = D.impE (D.allE larger (D.impE (at [w, x] formula_induction) (D.assume hx)))
                     (proof_of step (formula_rules w))
      in generalise ["w", "w2"] [h] (D.allI "x" (D.impI hx into)) end

    (* codes of sets determine their parts, and none is falsum *)
    val code_injective =
      let
        val (hs, h) = (List.map set [a, b, c, d, e, k], eq (use_term code_def [a, b, c]) (use_term code_def [d, e, k]))
        val [sa, sb, sc, sd, se, sk] = List.map D.assume hs
        val outer = mps (at [a, pair b c, d, pair e k] pair_inj)
                      [sa, mps (at [b, c] pair_set) [sb, sc], sd, mps (at [e, k] pair_set) [se, sk], D.assume h]
        val inner = mps (at [b, c, e, k] pair_inj) [sb, sc, se, sk, D.conjE2 outer]
      in generalise ["a", "b", "c", "d", "e", "k"] (hs @ [h]) (D.conjI (D.conjE1 outer) inner) end
    fun disj_left p q = let val np = neg (D.concl p) in D.impI np (D.raa q (D.impE (D.assume np) p)) end
    val code_is_not_falsum =
      let
        val hs = List.map set [a, b, c]
        val u = use_term code_def [a, b, c]
        val h = eq u empty
        val one = D.impE (at [a] singleton_set) (D.assume (set a))
        val inside = case u of Abs _ => mem_intro one u (singleton a) (disj_left (D.refl (singleton a)) (eq (singleton a) (upair a (pair b c))))
                             | _ => raise BASE "code"
        val bad = mem_elim (D.subst "m" (mem (singleton a) (v "m")) (D.assume h) inside)
      in generalise ["a", "b", "c"] hs (D.impI h bad) end

    (* abbreviations for printing, the more special later *)
    val term_definitions =
      let fun named name xs u = abbreviate_term name xs (code u)
      in [code_def, named "to" ["p", "q"] (To (P p, P q)), named "forall" ["i", "p"] (Forall (i, P p)),
          named "same" ["i", "j"] (Same (i, j)), named "member" ["i", "j"] (Member (i, j)),
          named "falsum" [] Falsum, named "not" ["p"] (Not (P p)), named "exists" ["i", "p"] (Exists (i, P p)),
          form_def, without_def, prov_def, plus_def] end
    (* the named groups of rules, predicates of the class a. Those of single axiom schemes serve to
       read the definition of LogicalAxioms; theorems show the schemes themselves. *)
    local
      fun predicate extra name rules =
        let val body = put_formulas_in (closed rules a)
        in abbreviate name ("a" :: List.filter (fn x => occurs x body) extra) body end
      fun is_scheme (Group (_, [Clause _])) = true | is_scheme _ = false
      fun predicates _ _ (Clause _) = []
        | predicates wanted extra (rules as Group (name, parts)) =
            List.concat (List.map (predicates wanted extra) parts) @
            (if name <> "" andalso wanted (name, rules) then [predicate extra name rules] else [])
      fun scheme (name, rules) = name <> "ContainsFormulas" andalso is_scheme rules
    in
      val scheme_definitions = predicates scheme [] (provable_rules t)
      val definitions = predicates (not o scheme) ["w"] (formula_rules w) @
                        predicates (not o scheme) ["t"] (provable_rules t) @ [sentence_def]
    end
    val theorems : (string * BasePedestal.thm) list = List.map (fn (n, s) => (n, D.theorem s))
      ([("code_is_set", code_is_set), ("code_injective", code_injective), ("code_is_not_falsum", code_is_not_falsum)] @
       List.map (fn c : clause => ("formula_" ^ #name c, formula_rule (#name c))) (clauses_of (formula_rules w)) @
       [("formula_induction", formula_induction), ("formula_monotone", formula_monotone)] @
       List.map (fn c : clause => ("provable_" ^ #name c, provable_rule (#name c))) (clauses_of (provable_rules t)) @
       [("provable_induction", provable_induction), ("provable_is_formula", provable_is_formula),
        ("identity_provable", identity_provable), ("equality_reflexive_provable", equality_reflexive),
        ("equality_symmetric_provable", equality_symmetric), ("equality_transitive_provable", equality_transitive),
        ("explosion", explosion), ("provable_from_provable", provable_from_provable),
        ("provable_monotone", provable_monotone), ("deduction", deduction), ("refutation", refutation)])
  end
end;
