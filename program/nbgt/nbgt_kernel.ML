(* program/nbgt/nbgt_kernel.ML: the kernel of NBGT, a minimal LCF-style proof checker for NBG
   (von Neumann-Bernays-Goedel class theory, finitely axiomatised) with Tarski's axiom.
   FROZEN: see nbgt_kernel.ML.dev.md before changing anything.

   Language: classical first-order logic with equality; one sort (classes); the only predicate
   is membership; the only terms are variables. Every other notion is an abbreviation: an SML
   value that expands to a formula of this language.
   Trusted: this whole file. It loads nothing. NBGT is not program/nbg/ (the .nbg compiler). *)

structure NBGTLanguage =
struct
  exception NBGT of string

  (* Locally nameless: a bound variable is the number of binders between it and its own, a free
     variable is a name. So alpha-equivalent formulas are equal, and putting a name in place of
     a variable can never be captured by a binder. *)
  datatype term = Bound of int | Free of string
  datatype form = Bot | In of term * term | Eq of term * term | Imp of form * form | All of form

  fun map_terms f d p =     (* f gets the number of binders above the term *)
    case p of
      Bot => Bot
    | In (s, t) => In (f d s, f d t)
    | Eq (s, t) => Eq (f d s, f d t)
    | Imp (a, b) => Imp (map_terms f d a, map_terms f d b)
    | All a => All (map_terms f (d + 1) a)

  fun all_terms ok d p =
    case p of
      Bot => true
    | In (s, t) => ok d s andalso ok d t
    | Eq (s, t) => ok d s andalso ok d t
    | Imp (a, b) => all_terms ok d a andalso all_terms ok d b
    | All a => all_terms ok (d + 1) a

  (* no bound variable without its binder *)
  fun well_formed p = all_terms (fn d => fn Bound i => 0 <= i andalso i < d | Free _ => true) 0 p
  fun occurs x p = not (all_terms (fn _ => fn t => t <> Free x) 0 p)
  fun only_names xs p =
    all_terms (fn _ => fn Bound _ => true | Free y => List.exists (fn x => x = y) xs) 0 p

  fun abstract x p = map_terms (fn d => fn t => if t = Free x then Bound d else t) 0 p
  (* the body of a quantifier at the variable y *)
  fun instantiate y p = map_terms (fn d => fn t => if t = Bound d then Free y else t) 0 p
  (* all names at once: [(x, y), ...] puts y for x *)
  fun rename pairs p =
    map_terms (fn _ => fn Bound i => Bound i
                        | Free x => (case List.find (fn (a, _) => a = x) pairs of
                                       SOME (_, b) => Free b | NONE => Free x)) 0 p

  (* connectives and quantifiers, named variables *)
  fun mem x y = In (Free x, Free y)
  fun eq x y = Eq (Free x, Free y)
  fun neg p = Imp (p, Bot)
  fun conj p q = neg (Imp (p, neg q))
  fun disj p q = Imp (neg p, q)
  fun iff p q = conj (Imp (p, q)) (Imp (q, p))
  fun all x p = All (abstract x p)
  fun ex x p = neg (All (neg (abstract x p)))

  (* Abbreviations: a name, parameters and a formula whose free variables are the parameters. *)
  type abbreviation = {name : string, params : string list, body : form}
  fun abbreviate name params body : abbreviation =
    if well_formed body andalso only_names params body then {name = name, params = params, body = body}
    else raise NBGT ("abbreviation " ^ name)
  fun use_abbr ({name, params, body} : abbreviation) args =
    if List.length args = List.length params then rename (ListPair.zip (params, args)) body
    else raise NBGT ("arguments of " ^ name)

  val is_set = abbreviate "Set" ["x"] (ex "y" (mem "x" "y"))
  fun set x = use_abbr is_set [x]
  fun all_set x p = all x (Imp (set x, p))
  fun ex_set x p = ex x (conj (set x) p)
  fun all_in x a p = all x (Imp (mem x a, p))
  fun ex_in x a p = ex x (conj (mem x a) p)

  val subclass = abbreviate "Sub" ["a", "b"] (all_in "x" "a" (mem "x" "b"))
  fun sub a b = use_abbr subclass [a, b]
  val is_empty = abbreviate "Empty" ["a"] (all "x" (neg (mem "x" "a")))
  (* p = {x, y}. A proper class is an element of nothing, so this is false unless x, y are sets. *)
  val is_upair = abbreviate "UPair" ["p", "x", "y"]
    (all "z" (iff (mem "z" "p") (disj (eq "z" "x") (eq "z" "y"))))
  fun upair p x y = use_abbr is_upair [p, x, y]
  (* Kuratowski: p = (x, y) = {{x, x}, {x, y}} *)
  val is_pair = abbreviate "Pair" ["p", "x", "y"]
    (ex "u" (ex "v" (conj (upair "u" "x" "x") (conj (upair "v" "x" "y") (upair "p" "u" "v")))))
  fun pair p x y = use_abbr is_pair [p, x, y]
  val pair_in = abbreviate "PairIn" ["x", "y", "a"] (ex_in "p" "a" (pair "p" "x" "y"))
  fun pin x y a = use_abbr pair_in [x, y, a]
  (* ((x, y), z) is in a *)
  val triple_in = abbreviate "TripleIn" ["x", "y", "z", "a"]
    (ex "q" (conj (pair "q" "x" "y") (pin "q" "z" "a")))
  fun tin x y z a = use_abbr triple_in [x, y, z, a]
  val single_valued = abbreviate "SingleValued" ["f"]
    (all "x" (all "y" (all "z" (Imp (conj (pin "x" "y" "f") (pin "x" "z" "f"), eq "y" "z")))))

  (* notions used only in Tarski's axiom *)
  val is_successor = abbreviate "Successor" ["s", "x"]    (* s = x u {x} *)
    (all "z" (iff (mem "z" "s") (disj (mem "z" "x") (conj (set "z") (eq "z" "x")))))
  val inductive = abbreviate "Inductive" ["a"]
    (conj (ex_in "e" "a" (use_abbr is_empty ["e"]))
          (all_in "x" "a" (ex_in "s" "a" (use_abbr is_successor ["s", "x"]))))
  val is_omega = abbreviate "Omega" ["w"]
    (all "x" (iff (mem "x" "w")
                  (conj (set "x") (all "q" (Imp (use_abbr inductive ["q"], mem "x" "q"))))))
  (* some class is an injection of a into b *)
  val injects = abbreviate "Injects" ["a", "b"]
    (ex "g" (conj (use_abbr single_valued ["g"])
            (conj (all "x" (all "y" (all "z" (Imp (conj (pin "x" "z" "g") (pin "y" "z" "g"), eq "x" "y")))))
                  (all_in "x" "a" (ex_in "y" "b" (pin "x" "y" "g"))))))
  val transitive = abbreviate "Transitive" ["u"] (all_in "x" "u" (sub "x" "u"))
  val hereditary = abbreviate "Hereditary" ["u"] (all_in "x" "u" (all "y" (Imp (sub "y" "x", mem "y" "u"))))
  val powerful = abbreviate "Powerful" ["u"]
    (all_in "x" "u" (ex_in "p" "u" (all "y" (iff (mem "y" "p") (conj (set "y") (sub "y" "x"))))))
  val pairful = abbreviate "Pairful" ["u"]
    (all_in "x" "u" (all_in "y" "u" (ex_in "p" "u" (upair "p" "x" "y"))))
  val tight = abbreviate "Tight" ["u"]
    (all "b" (Imp (sub "b" "u", iff (neg (use_abbr injects ["u", "b"])) (mem "b" "u"))))
  val class_universe = abbreviate "ClassUniverse" ["u"]
    (conj (ex_in "w" "u" (use_abbr is_omega ["w"]))
    (conj (use_abbr transitive ["u"])
    (conj (use_abbr hereditary ["u"])
    (conj (use_abbr powerful ["u"])
    (conj (use_abbr tight ["u"]) (use_abbr pairful ["u"]))))))

  val abbreviations : abbreviation list =     (* in order of definition *)
    [is_set, subclass, is_empty, is_upair, is_pair, pair_in, triple_in, single_valued,
     is_successor, inductive, is_omega, injects, transitive, hereditary, powerful, pairful,
     tight, class_universe]

  (* The axioms: a finite list of closed formulas. Sources and choices: nbgt_kernel.ML.dev.md. *)
  val axioms : (string * form) list =
    [("extensionality",
      all "a" (all "b" (Imp (all "x" (iff (mem "x" "a") (mem "x" "b")), eq "a" "b")))),
     ("pairing",
      all_set "x" (all_set "y" (ex_set "p" (upair "p" "x" "y")))),
     (* class existence *)
     ("membership",
      ex "e" (all_set "x" (all_set "y" (iff (pin "x" "y" "e") (mem "x" "y"))))),
     ("intersection",
      all "a" (all "b" (ex "c" (all "x" (iff (mem "x" "c") (conj (mem "x" "a") (mem "x" "b"))))))),
     ("complement",
      all "a" (ex "b" (all_set "x" (iff (mem "x" "b") (neg (mem "x" "a")))))),
     ("domain",
      all "a" (ex "b" (all_set "x" (iff (mem "x" "b") (ex "y" (pin "x" "y" "a")))))),
     ("product_by_v",
      all "a" (ex "b" (all_set "u" (iff (mem "u" "b")
        (ex "x" (ex "y" (conj (pair "u" "x" "y") (mem "x" "a")))))))),
     ("circular_permutation",
      all "a" (ex "b" (all_set "x" (all_set "y" (all_set "z"
        (iff (tin "x" "y" "z" "b") (tin "y" "z" "x" "a"))))))),
     ("transposition",
      all "a" (ex "b" (all_set "x" (all_set "y" (all_set "z"
        (iff (tin "x" "y" "z" "b") (tin "x" "z" "y" "a"))))))),
     (* sets *)
     ("replacement",
      all "f" (all_set "a" (Imp (use_abbr single_valued ["f"],
        ex_set "b" (all "y" (iff (mem "y" "b") (ex_in "x" "a" (pin "x" "y" "f")))))))),
     ("union",
      all_set "a" (ex_set "b" (all "x" (Imp (ex_in "y" "a" (mem "x" "y"), mem "x" "b"))))),
     ("power_set",
      all_set "a" (ex_set "b" (all_set "x" (Imp (sub "x" "a", mem "x" "b"))))),
     ("infinity",
      ex_set "a" (conj (ex "u" (mem "u" "a"))
        (all_in "x" "a" (ex_in "y" "a" (conj (sub "x" "y") (neg (eq "x" "y"))))))),
     ("regularity",
      all_set "a" (Imp (ex "u" (mem "u" "a"),
        ex_in "u" "a" (neg (ex "x" (conj (mem "x" "u") (mem "x" "a"))))))),
     ("global_choice",
      ex "g" (conj (use_abbr single_valued ["g"])
        (all_set "x" (Imp (ex "u" (mem "u" "x"), ex_in "y" "x" (pin "x" "y" "g")))))),
     ("tarski",
      all_set "x" (ex_set "u" (conj (mem "x" "u") (use_abbr class_universe ["u"]))))]
end;

(* Hilbert style: a theorem has no hypotheses. Seven logical axiom schemas (each a function from
   formulas and names to an instance) and two rules, modus ponens and generalisation, after the
   axioms and rules of logic of the MKTD1 outline. *)
signature NBGT_KERNEL =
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
  val instantiation : string -> NBGTLanguage.form -> string -> thm
                                          (* x p y:   |- (all x. p) --> p[y/x] *)
  val quantified_implication : string -> NBGTLanguage.form -> NBGTLanguage.form -> thm
                                          (* x p q:   |- (all x. p --> q) --> (p --> all x. q), x not free in p *)
  val refl : string -> thm                (* x:       |- x = x *)
  val leibniz : string -> NBGTLanguage.form -> string -> string -> thm
                                          (* x p a b: |- a = b --> (p[a/x] --> p[b/x]) *)
  (* rules *)
  val mp : thm -> thm -> thm              (* |- p --> q  and  |- p   give   |- q *)
  val gen : string -> thm -> thm          (* |- p   gives   |- all x. p *)
end;

structure NBGTKernel :> NBGT_KERNEL =
struct
  open NBGTLanguage
  datatype thm = Thm of form

  fun concl (Thm p) = p
  (* a formula given by the user is checked before it enters a theorem *)
  fun checked rule p = if well_formed p then p else raise NBGT (rule ^ ": loose bound variable")

  fun axiom name =
    case List.find (fn (n, _) => n = name) axioms of
      SOME (_, p) => Thm p
    | NONE => raise NBGT ("axiom: no axiom " ^ name)
  fun weakening p q = Thm (Imp (checked "weakening" p, Imp (checked "weakening" q, p)))
  fun frege p q r =
    let val (p, q, r) = (checked "frege" p, checked "frege" q, checked "frege" r)
    in Thm (Imp (Imp (p, Imp (q, r)), Imp (Imp (p, q), Imp (p, r)))) end
  fun double_negation p = Thm (Imp (neg (neg (checked "double_negation" p)), p))
  (* [WHY] y is a name and bound variables are nameless, so p[y/x] captures nothing. *)
  fun instantiation x p y = Thm (Imp (all x (checked "instantiation" p), rename [(x, y)] p))
  fun quantified_implication x p q =
    if occurs x p then raise NBGT ("quantified_implication: " ^ x ^ " is free in the premise")
    else Thm (Imp (all x (Imp (checked "quantified_implication" p, checked "quantified_implication" q)),
                   Imp (p, all x q)))
  fun refl x = Thm (eq x x)
  fun leibniz x p a b =
    Thm (Imp (eq a b, Imp (rename [(x, a)] (checked "leibniz" p), rename [(x, b)] p)))

  fun mp (Thm (Imp (p, q))) (Thm r) = if p = r then Thm q else raise NBGT "mp: not the premise"
    | mp _ _ = raise NBGT "mp: not an implication"
  (* [WHY] A theorem has no hypotheses and holds for every value of its free names, so every
     name may be generalised. *)
  fun gen x (Thm p) = Thm (all x p)
end;
