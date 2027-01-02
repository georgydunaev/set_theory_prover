(* program/nbgt/nbgt_pedestal.ML: the pedestal of NBGT, a minimal LCF-style proof checker for NBG
   (von Neumann-Bernays-Goedel class theory, finitely axiomatised) with Tarski's axiom.
   Design and axiom choices: nbgt_pedestal.ML.dev.md.

   Language: classical first-order logic with equality; one sort (classes); the only predicate
   is membership; terms are variables and applications of the function symbols listed in
   `functions` (unordered pair, intersection, complement, choice, universe, ...). Each symbol is
   specified by axioms about its terms, so no axiom asserts "there exists a class such that".
   Every other notion is an abbreviation: an SML value that expands to a term or a formula.
   Trusted: this whole file. It loads nothing. It shares no code with program/mktd3/library/nbg_*.mktd3. *)

structure NBGTLanguage =
struct
  exception NBGT of string

  (* Locally nameless: a bound variable is the number of binders between it and its own, a free
     variable is a name. So alpha-equivalent formulas are equal, and putting a term without
     bound variables in place of a name can never be captured by a binder.
     [HOW I KNOW] docs/reference/models/nbgt_model.tex, "lem:subst"; tests/nbgt_pedestal.ML, "instantiation does not capture". *)
  datatype term = Bound of int | Free of string | App of string * term list
  datatype form = Bot | In of term * term | Eq of term * term | Imp of form * form | All of form

  (* the function symbols and their arities; their axioms are in `axioms` below *)
  val functions : (string * int) list =
    [("upair", 2), ("mem_rel", 0), ("inter", 2), ("compl", 1), ("dom", 1), ("cross_v", 1),
     ("circ", 1), ("transp", 1), ("image", 2), ("union", 1), ("power", 1), ("omega", 0),
     ("choice", 1), ("universe", 1)]

  (* f is applied to the variables of a term; d is the number of binders above the term *)
  fun map_term f d t = case t of App (g, ts) => App (g, List.map (map_term f d) ts) | _ => f d t
  fun map_terms f d p =
    case p of
      Bot => Bot
    | In (s, t) => In (map_term f d s, map_term f d t)
    | Eq (s, t) => Eq (map_term f d s, map_term f d t)
    | Imp (a, b) => Imp (map_terms f d a, map_terms f d b)
    | All a => All (map_terms f (d + 1) a)

  (* ok is asked about every subterm, applications included *)
  fun all_term ok d t = ok d t andalso (case t of App (_, ts) => List.all (all_term ok d) ts | _ => true)
  fun all_terms ok d p =
    case p of
      Bot => true
    | In (s, t) => all_term ok d s andalso all_term ok d t
    | Eq (s, t) => all_term ok d s andalso all_term ok d t
    | Imp (a, b) => all_terms ok d a andalso all_terms ok d b
    | All a => all_terms ok (d + 1) a

  (* no bound variable without its binder, and every symbol with its arity *)
  fun well_formed p =
    all_terms (fn d => fn Bound i => 0 <= i andalso i < d
                        | Free _ => true
                        | App (g, ts) => List.exists (fn s => s = (g, List.length ts)) functions) 0 p
  (* a term that may be put in place of a name; it may have free names *)
  fun well_formed_term t = well_formed (Eq (t, t))
  fun occurs x p = not (all_terms (fn _ => fn t => t <> Free x) 0 p)
  fun only_names xs p =
    all_terms (fn _ => fn Free y => List.exists (fn x => x = y) xs | _ => true) 0 p

  fun abstract x p = map_terms (fn d => fn t => if t = Free x then Bound d else t) 0 p
  (* the body of a quantifier at the term t *)
  fun instantiate t p = map_terms (fn d => fn s => if s = Bound d then t else s) 0 p
  (* all names at once: [(x, t), ...] puts the term t for the name x *)
  fun put pairs (Free x) = (case List.find (fn (a, _) => a = x) pairs of SOME (_, t) => t | NONE => Free x)
    | put _ t = t
  fun subst pairs p = map_terms (fn _ => put pairs) 0 p
  fun subst_term pairs t = map_term (fn _ => put pairs) 0 t

  (* connectives and quantifiers; a binder is a name *)
  val v = Free
  fun mem s t = In (s, t)
  fun eq s t = Eq (s, t)
  fun neg p = Imp (p, Bot)
  fun conj p q = neg (Imp (p, neg q))
  fun disj p q = Imp (neg p, q)
  fun iff p q = conj (Imp (p, q)) (Imp (q, p))
  fun all x p = All (abstract x p)
  fun ex x p = neg (All (neg (abstract x p)))

  (* the function symbols *)
  fun upair a b = App ("upair", [a, b])
  val mem_rel = App ("mem_rel", [])
  fun inter a b = App ("inter", [a, b])
  fun compl a = App ("compl", [a])
  fun dom a = App ("dom", [a])
  fun cross_v a = App ("cross_v", [a])
  fun circ a = App ("circ", [a])
  fun transp a = App ("transp", [a])
  fun image f a = App ("image", [f, a])
  fun union a = App ("union", [a])
  fun power a = App ("power", [a])
  val omega = App ("omega", [])
  fun choice a = App ("choice", [a])
  fun universe a = App ("universe", [a])

  (* Abbreviations: a name, parameters and a term or formula whose free variables are the
     parameters. Applied to terms, they expand. *)
  type term_abbreviation = {name : string, params : string list, body : term}
  type abbreviation = {name : string, params : string list, body : form}
  fun abbreviate_term name params body : term_abbreviation =
    if well_formed_term body andalso only_names params (Eq (body, body))
    then {name = name, params = params, body = body} else raise NBGT ("abbreviation " ^ name)
  fun abbreviate name params body : abbreviation =
    if well_formed body andalso only_names params body then {name = name, params = params, body = body}
    else raise NBGT ("abbreviation " ^ name)
  fun use_term ({name, params, body} : term_abbreviation) args =
    if List.length args = List.length params then subst_term (ListPair.zip (params, args)) body
    else raise NBGT ("arguments of " ^ name)
  fun use_abbr ({name, params, body} : abbreviation) args =
    if List.length args = List.length params then subst (ListPair.zip (params, args)) body
    else raise NBGT ("arguments of " ^ name)

  local
    val (a, b, f, g, u, w, x, y, z) = (v "a", v "b", v "f", v "g", v "u", v "w", v "x", v "y", v "z")
  in
    val singleton_def = abbreviate_term "singleton" ["x"] (upair x x)
    fun singleton t = use_term singleton_def [t]
    (* Kuratowski: (x, y) = {{x, x}, {x, y}} *)
    val pair_def = abbreviate_term "pair" ["x", "y"] (upair (singleton x) (upair x y))
    fun pair s t = use_term pair_def [s, t]
    val empty_def = abbreviate_term "empty_class" [] (inter mem_rel (compl mem_rel))
    val empty = use_term empty_def []
    val universal_def = abbreviate_term "universal_class" [] (compl empty)
    val universal = use_term universal_def []
    val successor_def = abbreviate_term "successor" ["x"] (union (upair x (singleton x)))
    fun successor t = use_term successor_def [t]

    val term_abbreviations : term_abbreviation list =     (* in order of definition *)
      [singleton_def, pair_def, empty_def, universal_def, successor_def]

    val is_set = abbreviate "isSet" ["x"] (ex "y" (mem x y))
    fun set t = use_abbr is_set [t]
    fun all_set x p = all x (Imp (set (v x), p))
    fun all_in x a p = all x (Imp (mem (v x) a, p))
    fun ex_in x a p = ex x (conj (mem (v x) a) p)

    val subclass = abbreviate "Subclass" ["a", "b"] (all_in "x" a (mem x b))
    fun sub s t = use_abbr subclass [s, t]
    val is_empty = abbreviate "isEmpty" ["a"] (all "x" (neg (mem x a)))
    (* [WHY] The quantifiers range over sets: for a proper class y, {x, y} = {x}, so (x, y) is
       (x, x); over all classes, no f with some (x, x) in it would be single-valued. *)
    val single_valued = abbreviate "isSingleValued" ["f"]
      (all_set "x" (all_set "y" (all_set "z"
        (Imp (conj (mem (pair x y) f) (mem (pair x z) f), eq y z)))))
    val inductive = abbreviate "isIndClass" ["a"]
      (conj (mem empty a) (all_in "x" a (mem (successor x) a)))
    val one_to_one = abbreviate "isOneToOne" ["g"]
      (all_set "x" (all_set "y" (all_set "z"
        (Imp (conj (mem (pair x z) g) (mem (pair y z) g), eq x y)))))
    (* some class is an injection of a into b *)
    val injects = abbreviate "Injects" ["a", "b"]
      (ex "g" (conj (use_abbr single_valued [g])
              (conj (use_abbr one_to_one [g])
                    (all_in "x" a (ex_in "y" b (mem (pair x y) g))))))
    val transitive = abbreviate "isTransClass" ["u"] (all_in "x" u (sub x u))
    val hereditary = abbreviate "isHereditary" ["u"] (all_in "x" u (all "y" (Imp (sub y x, mem y u))))
    val powerful = abbreviate "isPowerful" ["u"] (all_in "x" u (mem (power x) u))
    val pairful = abbreviate "isPairful" ["u"] (all_in "x" u (all_in "y" u (mem (upair x y) u)))
    val tight = abbreviate "isTight" ["u"]
      (all "b" (Imp (sub b u, iff (neg (use_abbr injects [u, b])) (mem b u))))
    val class_universe = abbreviate "isClassUniverse" ["u"]
      (conj (mem omega u)
      (conj (use_abbr transitive [u])
      (conj (use_abbr hereditary [u])
      (conj (use_abbr powerful [u])
      (conj (use_abbr tight [u]) (use_abbr pairful [u]))))))
    (* what Tarski's axiom says of universe(x) *)
    val set_universe = abbreviate "isUniverse" ["u"] (conj (set u) (use_abbr class_universe [u]))

    val abbreviations : abbreviation list =     (* in order of definition *)
      [is_set, subclass, is_empty, single_valued, inductive, one_to_one, injects, transitive,
       hereditary, powerful, pairful, tight, class_universe, set_universe]

    (* t is a subclass of every class a that satisfies the hypotheses hs *)
    fun least t a hs = all a (List.foldr Imp (sub t (v a)) hs)

    (* The axioms: a finite list of closed formulas, none of them a conjunction. Sources and
       choices: nbgt_pedestal.ML.dev.md. *)
    val axioms : (string * form) list =
      [("extensionality",
        all "a" (all "b" (Imp (all "x" (iff (mem x a) (mem x b)), eq a b)))),
       (* the class-forming symbols *)
       ("upair_members",
        all "x" (all "y" (all "z" (iff (mem z (upair x y)) (conj (set z) (disj (eq z x) (eq z y))))))),
       ("mem_rel_members",
        all_set "x" (all_set "y" (iff (mem (pair x y) mem_rel) (mem x y)))),
       ("intersection",
        all "a" (all "b" (all "x" (iff (mem x (inter a b)) (conj (mem x a) (mem x b)))))),
       ("complement",
        all "a" (all_set "x" (iff (mem x (compl a)) (neg (mem x a))))),
       ("domain",
        all "a" (all_set "x" (iff (mem x (dom a)) (ex "y" (mem (pair x y) a))))),
       ("product_by_v",
        all "a" (all_set "u" (iff (mem u (cross_v a)) (ex "x" (ex "y" (conj (eq u (pair x y)) (mem x a))))))),
       ("circular_permutation",
        all "a" (all_set "x" (all_set "y" (all_set "z"
          (iff (mem (pair (pair x y) z) (circ a)) (mem (pair (pair y z) x) a)))))),
       ("transposition",
        all "a" (all_set "x" (all_set "y" (all_set "z"
          (iff (mem (pair (pair x y) z) (transp a)) (mem (pair (pair x z) y) a)))))),
       ("image_members",
        all "f" (all "a" (all "y" (iff (mem y (image f a)) (conj (set y) (ex_in "x" a (mem (pair x y) f))))))),
       ("union_members",
        all "a" (all "x" (iff (mem x (union a)) (ex_in "y" a (mem x y))))),
       ("power_members",
        all "a" (all "x" (iff (mem x (power a)) (conj (set x) (sub x a))))),
       (* sets *)
       ("pairing",
        all_set "x" (all_set "y" (set (upair x y)))),
       ("replacement",
        all "f" (all_set "a" (Imp (use_abbr single_valued [f], set (image f a))))),
       ("union_set",
        all_set "a" (set (union a))),
       ("power_set",
        all_set "a" (set (power a))),
       ("infinity", set omega),
       ("omega_inductive", use_abbr inductive [omega]),
       ("omega_least", least omega "a" [use_abbr inductive [a]]),
       ("regularity",
        all_set "a" (Imp (ex "u" (mem u a),
          ex_in "u" a (neg (ex "x" (conj (mem x u) (mem x a))))))),
       ("global_choice",
        all_set "x" (Imp (ex "u" (mem u x), mem (choice x) x))),
       ("tarski",
        all_set "x" (use_abbr set_universe [universe x])),
       ("universe_contains",
        all_set "x" (mem x (universe x))),
       ("universe_least",
        all_set "x" (least (universe x) "u" [use_abbr set_universe [u], mem x u]))]
  end
end;

(* Hilbert style: a theorem has no hypotheses. Seven logical axiom schemas (each a function from
   formulas, names and terms to an instance) and two rules, modus ponens and generalisation, after the
   axioms and rules of logic of the MKTD1A outline.
   [HOW I KNOW] Every theorem holds in every model of the axioms, on paper: docs/reference/models/nbgt_model.tex, "[Soundness]".
   Of a checker written as a theory file, not of this file, it is machine-checked that it reports only what the rules
   prove: program/obt/checkers/nbgt_checker_correct.obt, "checker_correct". *)
signature NBGT_PEDESTAL =
sig
  type thm                                                  (* |- p *)
  val concl : thm -> NBGTLanguage.form
  (* axioms of the theory *)
  val axiom : string -> thm                                 (* a member of NBGTLanguage.axioms *)
  (* axioms of logic *)
  val weakening : NBGTLanguage.form -> NBGTLanguage.form -> thm
                                          (* p q:     |- p --> (q --> p) *)
  val frege : NBGTLanguage.form -> NBGTLanguage.form -> NBGTLanguage.form -> thm
                                          (* p q r:   |- (p --> (q --> r)) --> ((p --> q) --> (p --> r)) *)
  val double_negation : NBGTLanguage.form -> thm
                                          (* p:       |- ((p --> Bot) --> Bot) --> p *)
  val instantiation : string -> NBGTLanguage.form -> NBGTLanguage.term -> thm
                                          (* x p t:   |- (all x. p) --> p[t/x] *)
  val quantified_implication : string -> NBGTLanguage.form -> NBGTLanguage.form -> thm
                                          (* x p q:   |- (all x. p --> q) --> (p --> all x. q), x not free in p *)
  val refl : NBGTLanguage.term -> thm    (* t:       |- t = t *)
  val leibniz : string -> NBGTLanguage.form -> NBGTLanguage.term -> NBGTLanguage.term -> thm
                                          (* x p a b: |- a = b --> (p[a/x] --> p[b/x]) *)
  (* rules *)
  val mp : thm -> thm -> thm              (* |- p --> q  and  |- p   give   |- q *)
  val gen : string -> thm -> thm          (* |- p   gives   |- all x. p *)
end;

structure NBGTPedestal :> NBGT_PEDESTAL =
struct
  open NBGTLanguage
  datatype thm = Thm of form

  fun concl (Thm p) = p
  (* a formula given by the user is checked before it enters a theorem *)
  fun checked rule p = if well_formed p then p else raise NBGT (rule ^ ": not a well-formed formula")
  fun checked_term rule t = if well_formed_term t then t else raise NBGT (rule ^ ": not a well-formed term")

  fun axiom name =
    case List.find (fn (n, _) => n = name) axioms of
      SOME (_, p) => Thm p
    | NONE => raise NBGT ("axiom: no axiom " ^ name)
  fun weakening p q = Thm (Imp (checked "weakening" p, Imp (checked "weakening" q, p)))
  fun frege p q r =
    let val (p, q, r) = (checked "frege" p, checked "frege" q, checked "frege" r)
    in Thm (Imp (Imp (p, Imp (q, r)), Imp (Imp (p, q), Imp (p, r)))) end
  fun double_negation p = Thm (Imp (neg (neg (checked "double_negation" p)), p))
  (* [WHY] t has no bound variable and bound variables are nameless, so p[t/x] captures nothing. *)
  fun instantiation x p t =
    Thm (Imp (all x (checked "instantiation" p), subst [(x, checked_term "instantiation" t)] p))
  fun quantified_implication x p q =
    if occurs x p then raise NBGT ("quantified_implication: " ^ x ^ " is free in the premise")
    else Thm (Imp (all x (Imp (checked "quantified_implication" p, checked "quantified_implication" q)),
                   Imp (p, all x q)))
  fun refl t = Thm (eq (checked_term "refl" t) t)
  fun leibniz x p a b =
    let val (a, b) = (checked_term "leibniz" a, checked_term "leibniz" b)
    in Thm (Imp (eq a b, Imp (subst [(x, a)] (checked "leibniz" p), subst [(x, b)] p))) end

  fun mp (Thm (Imp (p, q))) (Thm r) = if p = r then Thm q else raise NBGT "mp: not the premise"
    | mp _ _ = raise NBGT "mp: not an implication"
  (* [WHY] A theorem has no hypotheses and holds for every value of its free names, so every
     name may be generalised. *)
  fun gen x (Thm p) = Thm (all x p)
end;
