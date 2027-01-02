(* program/base/base_pedestal.ML: the pedestal of BASE, a minimal LCF-style proof checker for MK
   (Morse-Kelley class theory) with global choice and Tarski's axiom.
   Design and axiom choices: base_pedestal.ML.dev.md.

   Minimal principles. There are no axiom schemas: every axiom, of logic and of the theory, is one
   formula, and what a schema would vary is a metavariable (P, Q, R of arity 0, F of arity 1).
   Four rules: modus ponens, generalisation, instantiation of a free name by a term, and
   instantiation of a metavariable by a formula.
   Terms are variables, class terms {x | p} (MK comprehension as a binder) and choice(a) (global
   choice). Every other notion is an abbreviation: an SML value that expands to a term or a
   formula, so a definition is notation and adds no principle.
   There is no antiquotation: formulas never quote formulas. Trusted: this whole file. It loads
   nothing. *)

structure BaseLanguage =
struct
  exception BASE of string

  (* Locally nameless: a bound variable is the number of binders between it and its own (both
     quantifiers and class terms bind), a free variable is a name. Alpha-equivalent formulas are
     equal, and putting a term without unbound bound variables in place of a name can never be
     captured. Meta applies a metavariable to terms. *)
  datatype term = Bound of int | Free of string | App of string * term list | Abs of form
  and form =
      Bot | In of term * term | Eq of term * term | Imp of form * form | All of form
    | Meta of string * term list

  (* the function symbols and their arities *)
  val functions : (string * int) list = [("choice", 1)]

  (* f is applied to the variables of a term; d is the number of binders above the term *)
  fun map_term f d t =
    case t of
      App (g, ts) => App (g, List.map (map_term f d) ts)
    | Abs p => Abs (map_terms f (d + 1) p)
    | _ => f d t
  and map_terms f d p =
    case p of
      Bot => Bot
    | In (s, t) => In (map_term f d s, map_term f d t)
    | Eq (s, t) => Eq (map_term f d s, map_term f d t)
    | Imp (a, b) => Imp (map_terms f d a, map_terms f d b)
    | All a => All (map_terms f (d + 1) a)
    | Meta (m, ts) => Meta (m, List.map (map_term f d) ts)

  (* ok is asked about every subterm *)
  fun all_term ok d t =
    ok d t andalso
    (case t of App (_, ts) => List.all (all_term ok d) ts | Abs p => all_terms ok (d + 1) p | _ => true)
  and all_terms ok d p =
    case p of
      Bot => true
    | In (s, t) => all_term ok d s andalso all_term ok d t
    | Eq (s, t) => all_term ok d s andalso all_term ok d t
    | Imp (a, b) => all_terms ok d a andalso all_terms ok d b
    | All a => all_terms ok (d + 1) a
    | Meta (_, ts) => List.all (all_term ok d) ts

  (* no bound variable without its binder, and every function symbol with its arity *)
  fun well_formed p =
    all_terms (fn d => fn Bound i => 0 <= i andalso i < d
                        | App (g, ts) => List.exists (fn s => s = (g, List.length ts)) functions
                        | _ => true) 0 p
  (* a term that may be put in place of a name; it may have free names *)
  fun well_formed_term t = well_formed (Eq (t, t))
  fun occurs x p = not (all_terms (fn _ => fn t => t <> Free x) 0 p)
  fun only_names xs p =
    all_terms (fn _ => fn Free y => List.exists (fn x => x = y) xs | _ => true) 0 p
  fun meta_free p =
    let
      fun t_ok t = case t of App (_, ts) => List.all t_ok ts | Abs q => meta_free q | _ => true
    in
      case p of
        In (s, t) => t_ok s andalso t_ok t | Eq (s, t) => t_ok s andalso t_ok t
      | Imp (a, b) => meta_free a andalso meta_free b | All a => meta_free a
      | Meta _ => false | Bot => true
    end
  fun distinct [] = true
    | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs

  fun abstract x p = map_terms (fn d => fn t => if t = Free x then Bound d else t) 0 p
  (* the body of a binder at the term t, which has no unbound bound variables *)
  fun instantiate t p = map_terms (fn d => fn s => if s = Bound d then t else s) 0 p
  fun put pairs (Free x) = (case List.find (fn (a, _) => a = x) pairs of SOME (_, t) => t | NONE => Free x)
    | put _ t = t
  fun subst pairs p = map_terms (fn _ => put pairs) 0 p
  fun subst_term pairs t = map_term (fn _ => put pairs) 0 t

  (* Metavariable instantiation: every Meta (m, ts) becomes body with the arguments for the
     params. An argument may refer to binders around the occurrence; inside body, under e more
     binders, those references are shifted by e.
     [HOW I KNOW] docs/reference/models/base_model.tex, "lem:subst"; tests/base_pedestal.ML, "inst_meta, an argument under a binder of the formula". *)
  fun shift e t = map_term (fn k => fn Bound i => if i >= k then Bound (i + e) else Bound i | s => s) 0 t
  fun inst_meta m params body p =
    let
      fun expand ts =
        map_terms (fn e => fn Free x =>
                              (case List.find (fn (y, _) => y = x) (ListPair.zip (params, ts)) of
                                 SOME (_, t) => shift e t
                               | NONE => Free x)
                          | s => s) 0 body
      fun go_t t = case t of App (g, ts) => App (g, List.map go_t ts) | Abs q => Abs (go q) | _ => t
      and go q =
        case q of
          In (s, t) => In (go_t s, go_t t)
        | Eq (s, t) => Eq (go_t s, go_t t)
        | Imp (a, b) => Imp (go a, go b)
        | All a => All (go a)
        | Meta (n, ts) =>
            let val ts' = List.map go_t ts in
              if n <> m then Meta (n, ts')
              else if List.length ts' = List.length params then expand ts'
              else raise BASE ("metavariable " ^ m ^ " with another arity")
            end
        | Bot => Bot
    in go p end

  (* connectives, quantifiers and class terms; a binder is a name *)
  val v = Free
  fun mem s t = In (s, t)
  fun eq s t = Eq (s, t)
  fun neg p = Imp (p, Bot)
  fun conj p q = neg (Imp (p, neg q))
  fun disj p q = Imp (neg p, q)
  fun iff p q = conj (Imp (p, q)) (Imp (q, p))
  fun all x p = All (abstract x p)
  fun ex x p = neg (All (neg (abstract x p)))
  fun class x p = Abs (abstract x p)              (* {x | p} *)
  fun choice t = App ("choice", [t])

  (* metavariables of the axioms *)
  val (mP, mQ, mR) = (Meta ("P", []), Meta ("Q", []), Meta ("R", []))
  fun mF t = Meta ("F", [t])

  (* Abbreviations: a name, parameters and a meta-free term or formula whose free names are the
     parameters. Applied to terms, they expand; they are not symbols of the language. *)
  type term_abbreviation = {name : string, params : string list, body : term}
  type abbreviation = {name : string, params : string list, body : form}
  fun abbreviate_term name params body : term_abbreviation =
    if well_formed_term body andalso meta_free (Eq (body, body)) andalso only_names params (Eq (body, body))
    then {name = name, params = params, body = body} else raise BASE ("abbreviation " ^ name)
  fun abbreviate name params body : abbreviation =
    if well_formed body andalso meta_free body andalso only_names params body
    then {name = name, params = params, body = body} else raise BASE ("abbreviation " ^ name)
  fun use_term ({name, params, body} : term_abbreviation) args =
    if List.length args = List.length params then subst_term (ListPair.zip (params, args)) body
    else raise BASE ("arguments of " ^ name)
  fun use_abbr ({name, params, body} : abbreviation) args =
    if List.length args = List.length params then subst (ListPair.zip (params, args)) body
    else raise BASE ("arguments of " ^ name)

  local
    val (a, b, f, g, q, u, x, y, z) = (v "a", v "b", v "f", v "g", v "q", v "u", v "x", v "y", v "z")
  in
    val is_set = abbreviate "isSet" ["x"] (ex "y" (mem x y))
    fun set t = use_abbr is_set [t]
    fun all_set x p = all x (Imp (set (v x), p))
    fun ex_set x p = ex x (conj (set (v x)) p)
    fun all_in x a p = all x (Imp (mem (v x) a, p))
    fun ex_in x a p = ex x (conj (mem (v x) a) p)
    val subclass = abbreviate "Subclass" ["a", "b"] (all_in "x" a (mem x b))
    fun sub s t = use_abbr subclass [s, t]

    (* term abbreviations; a proper class is an element of nothing, so {a, b} has only the
       arguments that are sets *)
    val empty_def = abbreviate_term "empty_class" [] (class "x" Bot)
    val empty = use_term empty_def []
    val universal_def = abbreviate_term "universal_class" [] (class "x" (neg Bot))
    val upair_def = abbreviate_term "upair" ["a", "b"] (class "x" (disj (eq x a) (eq x b)))
    fun upair s t = use_term upair_def [s, t]
    val singleton_def = abbreviate_term "singleton" ["a"] (upair a a)
    fun singleton t = use_term singleton_def [t]
    (* Kuratowski: (a, b) = {{a}, {a, b}} *)
    val pair_def = abbreviate_term "pair" ["a", "b"] (upair (singleton a) (upair a b))
    fun pair s t = use_term pair_def [s, t]
    val union_def = abbreviate_term "union" ["a"] (class "x" (ex_in "y" a (mem x y)))
    fun union t = use_term union_def [t]
    val power_def = abbreviate_term "power" ["a"] (class "x" (sub x a))
    fun power t = use_term power_def [t]
    val image_def = abbreviate_term "image" ["f", "a"] (class "y" (ex_in "x" a (mem (pair x y) f)))
    fun image s t = use_term image_def [s, t]
    val successor_def = abbreviate_term "successor" ["a"] (class "x" (disj (mem x a) (eq x a)))
    fun successor t = use_term successor_def [t]

    (* [WHY] The quantifiers range over sets: for a proper class y, {x, y} = {x}, so (x, y) is
       (x, x); over all classes, no f with some (x, x) in it would be single-valued. *)
    val single_valued = abbreviate "isSingleValued" ["f"]
      (all_set "x" (all_set "y" (all_set "z"
        (Imp (conj (mem (pair x y) f) (mem (pair x z) f), eq y z)))))
    val inductive = abbreviate "isIndClass" ["a"]
      (conj (mem empty a) (all_in "x" a (mem (successor x) a)))
    val omega_def = abbreviate_term "omega" [] (class "x" (all "q" (Imp (use_abbr inductive [q], mem x q))))
    val omega = use_term omega_def []
    val one_to_one = abbreviate "isOneToOne" ["g"]
      (all_set "x" (all_set "y" (all_set "z"
        (Imp (conj (mem (pair x z) g) (mem (pair y z) g), eq x y)))))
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

    val term_abbreviations : term_abbreviation list =     (* in order of definition *)
      [empty_def, universal_def, upair_def, singleton_def, pair_def, union_def, power_def,
       image_def, successor_def, omega_def]
    val abbreviations : abbreviation list =
      [is_set, subclass, single_valued, inductive, one_to_one, injects, transitive, hereditary, powerful,
       pairful, tight, class_universe]

    (* The axioms of logic: Hilbert style, after the MKTD1A outline. Their free names hold for
       every value; their metavariables for every formula. *)
    val logic_axioms : (string * form) list =
      [("weakening", Imp (mP, Imp (mQ, mP))),
       ("frege", Imp (Imp (mP, Imp (mQ, mR)), Imp (Imp (mP, mQ), Imp (mP, mR)))),
       ("double_negation", Imp (neg (neg mP), mP)),
       ("instantiation", Imp (all "x" (mF x), mF y)),
       (* P has no argument, so the bound x is not in it: the side condition of the schema.
          [HOW I KNOW] tests/base_pedestal.ML, "quantified_implication, P cannot contain the bound variable". *)
       ("quantified_implication", Imp (all "x" (Imp (mP, mF x)), Imp (mP, all "x" (mF x)))),
       ("refl", eq x x),
       ("leibniz", Imp (eq x y, Imp (mF x, mF y)))]

    (* The axioms of MK with global choice and Tarski's axiom. Sources and choices:
       base_pedestal.ML.dev.md. *)
    val axioms : (string * form) list =
      [("extensionality", all "a" (all "b" (Imp (all "x" (iff (mem x a) (mem x b)), eq a b)))),
       (* class comprehension: two axioms about the class term {y | F(y)}. That an element is a
          set is not an axiom: it is an element of something. *)
       ("comprehension_elim", all "x" (Imp (mem x (class "y" (mF y)), mF x))),
       ("comprehension_intro", all_set "x" (Imp (mF x, mem x (class "y" (mF y))))),
       ("set_exists", ex "x" (set x)),
       ("replacement", all "f" (Imp (use_abbr single_valued [f], all_set "a" (set (image f a))))),
       ("union_set", all_set "a" (set (union a))),
       ("regularity",
        all "a" (Imp (ex "u" (mem u a), ex_in "u" a (neg (ex "x" (conj (mem x u) (mem x a))))))),
       ("global_choice", all_set "x" (Imp (ex "y" (mem y x), mem (choice x) x))),
       ("tarski", all_set "x" (ex_set "u" (conj (mem x u) (use_abbr class_universe [u]))))]
  end
end;

(* [HOW I KNOW] Every theorem holds in the model, on paper: docs/reference/models/base_model.tex, "\section{Soundness}".
   Of a checker written as a theory file, not of this file, it is machine-checked that it reports only what the rules
   prove: program/obt/checkers/base_checker_correct.obt, "checker_correct".
   The theorems of the library are also checked by Rocq: tests/test_base_rocq.py. *)
signature BASE_PEDESTAL =
sig
  type thm
  val concl : thm -> BaseLanguage.form
  (* an axiom of logic or of the theory, by name *)
  val axiom : string -> thm
  (* |- p --> q  and  |- p   give   |- q *)
  val mp : thm -> thm -> thm
  (* |- p   gives   |- all x. p *)
  val gen : string -> thm -> thm
  (* inst_term x t:   |- p   gives   |- p[t/x] *)
  val inst_term : string -> BaseLanguage.term -> thm -> thm
  (* inst_meta m params body:   |- p   gives   p with each m(t1, ..., tn) replaced by body[ti/params] *)
  val inst_meta : string -> string list -> BaseLanguage.form -> thm -> thm
end;

structure BasePedestal :> BASE_PEDESTAL =
struct
  open BaseLanguage
  datatype thm = Thm of form
  fun concl (Thm p) = p

  fun axiom name =
    case List.find (fn (n, _) => n = name) (logic_axioms @ axioms) of
      SOME (_, p) => Thm p
    | NONE => raise BASE ("no axiom " ^ name)

  fun mp (Thm (Imp (p, q))) (Thm p') = if p = p' then Thm q else raise BASE "mp: the antecedent differs"
    | mp _ _ = raise BASE "mp: not an implication"

  fun gen x (Thm p) = Thm (all x p)

  fun inst_term x t (Thm p) =
    if well_formed_term t then Thm (subst [(x, t)] p)
    else raise BASE "inst_term: not a well-formed term"

  fun inst_meta m params body (Thm p) =
    if well_formed body andalso distinct params then Thm (BaseLanguage.inst_meta m params body p)
    else raise BASE "inst_meta: not a well-formed formula or repeated parameters"
end;
