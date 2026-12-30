(* program/mktds/mktds_coded_mktds.ML: the rules and axioms of MKTDS as a coded theory, read off the pedestal.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_coded_mktds.ML.dev.md. *)
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_quoted_language.ML";
structure MKTDSCodedMKTDS =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSQuotedLanguage
    structure A = MKTDSArithmetic
    structure Q = MKTDSMetalemmaVerifier
    val [d, e, f, g, k, t] = List.map V ["d", "e", "f", "g", "k", "t"]
    val [vd, ve, vf, vg, vk, vt] = List.map Var [d, e, f, g, k, t]
    fun ors ps = Node ("Or", [], ps)
    fun some_of codes = class x (ors (List.map (eq vx) codes))
  in
    (* ---- terms and formulas ----
       An expression has a kind: that of the terms, that of the formulas, or "takes a term and gives the kind k". The class expressions(g) has the pairs of a
       kind and an expression; g is the signature: the pairs of a kind and a sign. *)
    val a_term = zero
    val a_formula = one zero
    fun takes k = pair (one zero) k
    fun kind_of (Term, n) = if n = 0 then a_term else takes (kind_of (Term, n - 1))
      | kind_of (Form, n) = if n = 0 then a_formula else takes (kind_of (Form, n - 1))
    fun quoted_class y p = quoted ("Class", true, [p]) [y]
    val () = define_form ("isExpressionClosed", ["r", "g"], conjs
      [sub vg vr,
       all_sets [k, f, a] (imps [inr (pair (takes vk) vf), inr (pair a_term va)] (inr (pair vk (code_app vf va)))),
       all_in y A.names (inr (pair a_term (A.variable vy))),
       all_in y A.names (all_set a (imp (inr (pair a_formula va)) (inr (pair a_term (quoted_class vy va))))),
       inr (pair a_formula code_bot),
       all_sets [a, b] (imps [inr (pair a_formula va), inr (pair a_formula vb)] (inr (pair a_formula (oimp va vb)))),
       all_in y A.names (all_set a (imp (inr (pair a_formula va)) (inr (pair a_formula (A.forall vy va)))))])
    val () = define_term ("expressions", ["g"], class x (all (V "r") (imp (sy "isExpressionClosed" [vr, vg]) (inr vx))))
    fun is_term g t = mem (pair a_term t) (sy "expressions" [g])
    fun is_formula g p = mem (pair a_formula p) (sy "expressions" [g])

    (* ---- the axioms ----
       [WHY] They are made from the list of the pedestal, so that no axiom can be copied wrongly. A metavariable becomes a variable for a term or a formula, and
       P[t/x] becomes some e with isSubstitution(e, P, x, t): this holds for no e if t is not free for x in P, so the side condition is included. The
       axiom of double negation is one of propositional logic. *)
    fun coded_name name = "coded_" ^ name ^ "_axioms"
    fun lower m = String.map Char.toLower m
    fun axiom_class p =
      let
        val p = expanded p
        fun names_in e = case e of
            Var (MV x) => [x] | Node (_, xs, es) => List.mapPartial (fn MV x => SOME x | _ => NONE) xs @ List.concat (List.map names_in es)
          | Sub (e, t, x) => names_in (Var x) @ names_in e @ names_in t | _ => []
        fun once [] = [] | once (x :: xs) = x :: once (List.filter (fn y => y <> x) xs)
        val names = once (names_in p)
        val ms = once (metas p)
        val substitutions : (expr * expr) list ref = ref []
        fun meta (Meta (m, _)) = Var (V (lower m))
          | meta (Sub (Meta (m, _), t, x)) =
              let val e' = Var (V ("e" ^ Int.toString (length (!substitutions) + 1)))
              in substitutions := !substitutions @ [(e', sy "isSubstitution" [e', Var (V (lower m)), name_of x, code_with meta t])]; e' end
          | meta _ = raise MKTDS "axiom_class"
        val code = code_with meta p
        val subs = !substitutions
        val variables = List.map V names @ List.map (V o lower o #1) ms @ List.map (fn (Var v, _) => v | _ => raise MKTDS "axiom_class") subs
        val facts = List.map (fn y => mem (Var (V y)) A.names) names @
                    List.map (fn (m, s) => (if s = Term then is_term else is_formula) vg (Var (V (lower m)))) ms @ List.map #2 subs
        val z = V "z"
      in class z (List.foldr (fn (v, q) => ex v q) (conjs (facts @ [eq (Var z) code])) variables) end
    val schemes = List.filter (fn (name, _, _) => name <> "double_negation") axioms
    val () = List.app (fn (name, _, p) => define_term (coded_name name, ["g"], axiom_class p)) schemes
    val () = define_term ("coded_instantiation_axioms", ["g"], class (V "z") (ex y (ex t (ex (V "p") (ex e (conjs
      [mem vy A.names, is_term vg vt, is_formula vg (Var (V "p")), sy "isSubstitution" [ve, Var (V "p"), vy, vt], eq (Var (V "z")) (oimp (A.forall vy (Var (V "p"))) ve)]))))))
    val scheme_names = List.map (coded_name o #1) schemes @ ["coded_instantiation_axioms"]

    (* ---- the theory ----
       coded_theory(g, d): the theory with the signature g and the class d of the codes of definitions. The rules of natural deduction give what follows
       from the axioms of propositional logic and of "for all" by modus ponens; that with p also "for all y, p" is a theorem is built into the axioms.
       [WHY] The axioms of "for all" for an implication and for a formula without y are those of PA: they speak of no language. *)
    val included_classes = [propositional, sy "distribution_axioms" [], sy "vacuous_axioms" []] @ List.map (fn s => sy s [vg]) scheme_names @ [vd]
    val () = define_form ("isCodedTheoryClosed", ["r", "g", "d"], conjs
      (List.map (fn t => sub t vr) included_classes @ [all_in y A.names (all_in a vr (inr (A.forall vy va)))]))
    val () = define_term ("coded_theory", ["g", "d"], class x (all (V "r") (imp (sy "isCodedTheoryClosed" [vr, vg, vd]) (inr vx))))
    fun coded_theory g d = sy "coded_theory" [g, d]
    val whole = coded_theory vg vd

    (* ---- first theorems, for all g and d ---- *)
    fun for_all_theories th = allIs [g, d] th
    fun part i =                      (* |- the class i of these is included in the theory *)
      let val t = List.nth (included_classes, i)
          val h = assume (mem vx t)
      in close_def_with [x] (sub t whole) (allInI x t (A.in_least (vx, whole) (A.member_set h) (fn (cs, _) => allInE (open_def (List.nth (cs, i))) h))) end
    val coded_theory_is_theory = for_all_theories (close_def_with [] (theory whole) (part 0))
    (* each class of axioms is included in the theory *)
    val coded_axioms_belong = ListPair.map (fn (i, s) => (s, for_all_theories (part i))) (List.tabulate (length scheme_names, fn i => i + 3), scheme_names)
    val definitions_belong = for_all_theories (part (length scheme_names + 3))
    fun proved m = impE (at_with [A.member_set m] [whole, A.element m] (MKTDSArithmeticLaws.renamed proves_axiom)) m
    fun inside i m = allInE (open_def (part i)) m
    val coded_generalisation =         (* all g d a y. if the theory proves a, it proves "for all y, a" *)
      let
        val (h, hy) = (proves whole va, assume (mem vy A.names))
        val sy_ = A.member_set hy
        fun all_ a = A.forall vy a
        fun member m = A.in_least (all_ (A.element m), whole) (is_set [sy_, A.member_set m] (all_ (A.element m)))
                         (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift m))
        val theory_ = at [vg, vd] coded_theory_is_theory
        val th = induction whole (x, proves whole (all_ vx)) (fn _ => fn m => proved (member m))
          (fn (a, b) => fn p => fn q =>
             let
               val sets = [assume (set a), assume (set b), sy_]
               val body = oimp (all_ (oimp a b)) (oimp (all_ a) (all_ b))
               val m = A.into_class (body, sy "distribution_axioms" []) (is_set sets body) (fn goal =>
                     let fun some p [] = by [hy, hd sets, List.nth (sets, 1), refl body] p
                           | some (Node ("Ex", [y], [r])) (w :: ws) = exI y r w (some (put [] w y r) ws)
                           | some _ _ = raise MKTDS "distribution"
                     in some goal [vy, a, b] end)
               val step_ = proved (inside 1 m)
               val th = derive sets whole (all_ b) (App (App (Known step_, Known p), Known q))
             in impE (impI (theory whole) th) theory_ end)
          (assume h)
      in for_all_theories (allIs [a, y] (impIs [h, concl hy] th)) end
    (* ---- a larger theory ---- *)
    val [vg', vd'] = List.map (Var o V) ["g1", "d1"]
    val (more_signs, more_definitions) = (assume (sub vg vg'), assume (sub vd vd'))
    fun class_sub t f = let val v = fresh () in fn u => close_def_with [v] (sub t u) (allInI v t (f (assume (mem (Var v) t)))) end
    fun clauses_with names h = let val th = open_def_with names h in parts (A.count (concl th)) th end          (* the clauses with these bound names *)
    (* |- z in expressions(g1), from |- z in expressions(g) *)
    fun more_expressions h =
      let val z = A.element h
      in A.into_class (z, sy "expressions" [vg']) (A.member_set h) (fn goal => case goal of
           Node (_, [r], [Node (_, _, [closed_, _])]) =>
             let val cs = clauses_with [k, f, a, y, b] (assume closed_)
                 val whole_ = close_def_with [k, f, a, y, b] (sy "isExpressionClosed" [Var r, vg])
                       (andIs (class_sub vg (fn h => allInE (open_def (hd cs)) (allInE (open_def more_signs) h)) (Var r) :: tl cs))
             in allI r (impI closed_ (A.least_in h whole_)) end
         | _ => raise MKTDS "more_expressions") end
    (* a class of axioms for g is one of those for g1: the same witnesses *)
    fun more_axioms_of s =
      class_sub (sy s [vg]) (fn h =>
        let
          fun follow th goal = case (concl th, goal) of
              (Node ("Ex", _, _), Node ("Ex", [y], [q])) => obtain th (fn (w, th) => exI y q (Var w) (follow th (put [] (Var w) y q)))
            | (Node ("And", _, [p, _]), Node ("And", _, [q, r])) => andI2 (moved (andE1 th) q) (follow (andE2 th) r)
            | (_, q) => moved th q
          and moved th q = if concl th = q then th else more_expressions th
        in A.into_class (A.element h, sy s [vg']) (A.member_set h) (follow (A.out_of h)) end) (sy s [vg'])
    val coded_theory_grows =           (* a larger signature and more definitions give a larger theory *)
      let
        val larger = coded_theory vg' vd'
        val h = assume (mem vx whole)
        val scheme_parts = List.map more_axioms_of scheme_names
        fun through (s1, s2) t u = class_sub t (fn h => allInE (open_def s2) (allInE (open_def s1) h)) u
        val th = A.into_class (vx, larger) (A.member_set h) (fn goal => case goal of
           Node (_, [r], [Node (_, _, [closed_, _])]) =>
             let val cs = clauses_with [y, a] (assume closed_)
                 val n = length scheme_names
                 val new = List.take (cs, 3) @ ListPair.map (fn (s, (p, c)) => through (p, c) (sy s [vg]) (Var r)) (scheme_names, ListPair.zip (scheme_parts, List.drop (cs, 3))) @
                           [through (more_definitions, List.nth (cs, n + 3)) vd (Var r), List.last cs]
             in allI r (impI closed_ (A.least_in h (close_def_with [y, a] (sy "isCodedTheoryClosed" [Var r, vg, vd]) (andIs new)))) end
         | _ => raise MKTDS "coded_theory_grows")
      in allIs [g, d, V "g1", V "d1"] (impIs [concl more_signs, concl more_definitions] (close_def_with [x] (sub whole larger) (allInI x whole th))) end
  end
end;
