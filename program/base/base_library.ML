(* program/base/base_library.ML: BASE for the proof search of class_prover.ML, and the list of proved theorems.
   Load after base_pairs.ML and class_prover.ML. Untrusted.

   Statements are written in the surface syntax of class_prover.ML, where defined notions stay
   folded. form_of expands them; a definition is notation and adds no principle. *)

structure BaseHilbert =
struct
  local
    open BaseLanguage
    structure K = BasePedestal
    structure D = BaseDeduction
  in
    type term = term
    type form = form
    type thm = K.thm
    exception HILBERT of string
    val (concl, mp, gen) = (K.concl, K.mp, K.gen)
    val bot = Bot
    val imp = Imp
    fun dest_imp (Imp pq) = SOME pq | dest_imp _ = NONE
    val (all, occurs) = (all, occurs)
    fun at (All b) t = instantiate t b | at _ _ = raise HILBERT "at: not a universal formula"
    fun equation s t = Eq (s, t)
    fun put x t p = subst [(x, t)] p

    fun tag t = case t of Bound _ => 0 | Free _ => 1 | App _ => 2 | Abs _ => 3
    fun ftag p = case p of Bot => 0 | In _ => 1 | Eq _ => 2 | Imp _ => 3 | All _ => 4 | Meta _ => 5
    fun compare_term (s, t) =
      case (s, t) of
        (Bound i, Bound j) => Int.compare (i, j)
      | (Free x, Free y) => String.compare (x, y)
      | (App (f, ss), App (g, ts)) => (case String.compare (f, g) of EQUAL => compare_terms (ss, ts) | o' => o')
      | (Abs p, Abs q) => compare (p, q)
      | _ => Int.compare (tag s, tag t)
    and compare_terms ([], []) = EQUAL
      | compare_terms ([], _) = LESS
      | compare_terms (_, []) = GREATER
      | compare_terms (s :: ss, t :: ts) = (case compare_term (s, t) of EQUAL => compare_terms (ss, ts) | o' => o')
    and compare (p, q) =
      case (p, q) of
        (Bot, Bot) => EQUAL
      | (In (a, b), In (c, d)) => (case compare_term (a, c) of EQUAL => compare_term (b, d) | o' => o')
      | (Eq (a, b), Eq (c, d)) => (case compare_term (a, c) of EQUAL => compare_term (b, d) | o' => o')
      | (Imp (a, b), Imp (c, d)) => (case compare (a, c) of EQUAL => compare (b, d) | o' => o')
      | (All a, All b) => compare (a, b)
      | (Meta (f, ss), Meta (g, ts)) => (case String.compare (f, g) of EQUAL => compare_terms (ss, ts) | o' => o')
      | _ => Int.compare (ftag p, ftag q)

    (* The axioms of logic with names that occur in no formula of a user ("!P"), so that the
       metavariables can be instantiated one after another. *)
    fun rename ps th = List.foldl (fn (m, th) => K.inst_meta m [] (Meta ("!" ^ m, [])) th) th ps
    fun rename_unary th = K.inst_meta "F" ["!z"] (Meta ("!F", [Free "!z"])) th
    fun names xs th = List.foldl (fn (x, th) => K.inst_term x (Free ("!" ^ x)) th) th xs
    fun fill pairs th = List.foldl (fn ((m, p), th) => K.inst_meta ("!" ^ m) [] p th) th pairs
    fun fill_unary x p th = K.inst_meta "!F" [x] p th
    val weakening_ax = rename ["P", "Q"] (K.axiom "weakening")
    val frege_ax = rename ["P", "Q", "R"] (K.axiom "frege")
    val dn_ax = rename ["P"] (K.axiom "double_negation")
    val inst_ax = names ["y"] (rename_unary (K.axiom "instantiation"))
    val qimp_ax = rename ["P"] (rename_unary (K.axiom "quantified_implication"))
    val refl_ax = names ["x"] (K.axiom "refl")
    val leibniz_ax = K.inst_term "y" (Free "!right") (K.inst_term "x" (Free "!left") (rename_unary (K.axiom "leibniz")))
    fun weakening p q = fill [("P", p), ("Q", q)] weakening_ax
    fun frege p q r = fill [("P", p), ("Q", q), ("R", r)] frege_ax
    fun double_negation p = fill [("P", p)] dn_ax
    fun instantiation (All b) t = K.inst_term "!y" t (fill_unary "!z" (instantiate (Free "!z") b) inst_ax)
      | instantiation _ _ = raise HILBERT "instantiation: not a universal formula"
    fun quantified_implication x p q = fill_unary x q (fill [("P", p)] qimp_ax)
    fun refl t = K.inst_term "!x" t refl_ax
    fun leibniz x p a b = K.inst_term "!right" b (K.inst_term "!left" a (fill_unary x p leibniz_ax))

    (* definitions of the surface syntax *)
    val terms : (string * (string list * tm)) list ref = ref []
    val preds : (string * (string list * fm)) list ref = ref []
    fun lookup table g = Option.map #2 (List.find (fn (h, _) => h = g) (!table))
    val predicate = lookup preds
    (* those of the axioms: a statement with one holds for every formula in its place *)
    fun metavariable a = List.exists (fn b => a = b) [("P", 0), ("Q", 0), ("R", 0), ("F", 1)]
    fun class_body g = case lookup terms g of SOME (ps, Cls p) => SOME (ps, p) | _ => NONE
    fun term_of t =
      case t of
        B i => Bound i
      | N (x, _) => Free x
      | V (_, _, r) => (case !r of SOME u => term_of u | NONE => raise HILBERT "an open unknown")
      | Cls p => Abs (form_of p)
      | Def (g, ts) =>
          if List.exists (fn (f, _) => f = g) functions then App (g, List.map term_of ts)
          else
            case lookup terms g of
              SOME (ps, b) =>
                if List.length ps <> List.length ts then raise HILBERT ("arguments of " ^ g)
                else (case ClassSurface.put_names (ListPair.zip (ps, ts)) (Mem (b, b)) of
                        Mem (b', _) => term_of b' | _ => raise HILBERT g)
            | NONE => raise HILBERT ("no definition of " ^ g)
    and form_of p =
      case p of
        Fals => Bot
      | Mem (s, t) => In (term_of s, term_of t)
      | Equ (s, t) => Eq (term_of s, term_of t)
      | To (a, b) => Imp (form_of a, form_of b)
      | Al a => All (form_of a)
      | Pred (g, ts) =>
          (case lookup preds g of
             SOME (ps, b) =>
               if List.length ps <> List.length ts then raise HILBERT ("arguments of " ^ g)
               else form_of (ClassSurface.put_names (ListPair.zip (ps, ts)) b)
           | NONE => if metavariable (g, List.length ts) then Meta (g, List.map term_of ts) else raise HILBERT ("no definition of " ^ g))

    (* comprehension at a class term, split into its two directions *)
    local
      val (p, q) = (Meta ("!P", []), Meta ("!Q", []))
      fun from part = D.theorem (D.impI (iff p q) (part (D.assume (iff p q))))
    in
      val iff_to = from D.conjE1
      val iff_from = from D.conjE2
    end
    fun comprehension (s, t, _ : fm) =
      case term_of t of
        Abs b =>
          let
            val th = K.inst_meta "F" ["!z"] (instantiate (Free "!z") b) BaseTheorems.comprehension
          in mp (instantiation (concl th) (term_of s)) th end
      | _ => raise HILBERT "comprehension: not a class term"
    fun direction lemma x =
      let val th = comprehension x in
        case concl th of
          Imp (Imp (Imp (p, q), _), Bot) => mp (fill [("P", p), ("Q", q)] lemma) th
        | _ => raise HILBERT "comprehension: not an equivalence"
      end
    val member_elim = direction iff_to
    val member_intro = direction iff_from
    val extensionality = K.axiom "extensionality"
    val default = Def ("empty_class", [])
  end
end;

structure BaseSearch = ClassProver (ClassSequents (BaseHilbert));

(* Notation for statements *)
infix 7 IN NOTIN == SUB
infixr 5 AND
infixr 4 OR
infixr 3 ==>
infix 2 <=>
structure BaseNotation =
struct
  open ClassSurface
  fun n x = N (x, 0)
  fun a IN b = Mem (a, b)
  fun a NOTIN b = non (Mem (a, b))
  fun a == b = Equ (a, b)
  fun a SUB b = Pred ("Subclass", [a, b])
  val op AND = fn (p, q) => both p q
  val op OR = fn (p, q) => either p q
  val op ==> = To
  val op <=> = fn (p, q) => equiv p q
  val words = String.tokens Char.isSpace
  fun all xs p = List.foldr (fn (x, q) => Al (abstracted x q)) p (words xs)
  fun ex xs p = List.foldr (fn (x, q) => non (Al (non (abstracted x q)))) p (words xs)
  fun set x p = all x (is_set (n x) ==> p)
  fun cls x p = Cls (abstracted x p)
  fun tm g ts = Def (g, ts)
  fun pr g ts = Pred (g, ts)
  val (empty, univ, omega) = (tm "empty_class" [], tm "universal_class" [], tm "omega" [])
  fun upair a b = tm "upair" [a, b]
  fun sing a = upair a a
  fun pair a b = tm "pair" [a, b]
  fun union a = tm "union" [a]
  fun power a = tm "power" [a]
  fun image f a = tm "image" [f, a]
  fun succ a = tm "successor" [a]
  val is_set = is_set
end;

structure BaseLibrary =
struct
  datatype outcome = Found of BasePedestal.thm option | Open of string
  local open BaseNotation in
    (* the abbreviations added to those of the pedestal, for display *)
    val new_terms : BaseLanguage.term_abbreviation list ref = ref []
    val new_preds : BaseLanguage.abbreviation list ref = ref []
    (* [WHY] The last definition of a name is the one that is read, so a second one would change what the statements before it say (#8570). *)
    fun new_name g =
      if List.exists (fn n => BaseHilbert.metavariable (g, n)) [0, 1] orelse List.exists (fn (h, _) => h = g) (!BaseHilbert.terms) orelse List.exists (fn (h, _) => h = g) (!BaseHilbert.preds)
      then raise BaseHilbert.HILBERT (g ^ ": the name is already used") else ()
    (* [WHY] A name of the pedestal is no name for a library: with singleton defined again as the union, the theorem that the
       union of the empty class is empty was shown as {0} = 0 (GitHub #352). The table below gives the abbreviations of the pedestal
       their surface syntax, so known_term and known_pred must take them. *)
    fun library_name g =
      if List.exists (fn (h, _) => h = g) BaseLanguage.functions
         orelse List.exists (fn a => #name a = g) BaseLanguage.term_abbreviations
         orelse List.exists (fn a => #name a = g) BaseLanguage.abbreviations
      then raise BaseHilbert.HILBERT (g ^ ": the name is already used") else ()
    fun known_term g ps b = (new_name g; BaseHilbert.terms := (g, (words ps, b)) :: !BaseHilbert.terms)
    fun known_pred g ps b = (new_name g; BaseHilbert.preds := (g, (words ps, b)) :: !BaseHilbert.preds)
    fun define_term g ps b =
      (library_name g; known_term g ps b;
       new_terms := !new_terms @ [BaseLanguage.abbreviate_term g (words ps) (BaseHilbert.term_of b)])
    fun define_pred g ps b =
      (library_name g; known_pred g ps b;
       new_preds := !new_preds @ [BaseLanguage.abbreviate g (words ps) (BaseHilbert.form_of b)])

    (* the pedestal's abbreviations in surface syntax *)
    val (a, b, f, g, q, u, x, y, z) = (n "a", n "b", n "f", n "g", n "q", n "u", n "x", n "y", n "z")
    fun all_in x a p = all x (n x IN a ==> p)
    fun ex_in x a p = ex x (n x IN a AND p)
    val _ =
      (known_pred "isSet" "x" (ex "y" (x IN y));
       known_pred "Subclass" "a b" (all_in "x" a (x IN b));
       known_term "empty_class" "" (cls "x" Fals);
       known_term "universal_class" "" (cls "x" (non Fals));
       known_term "upair" "a b" (cls "x" (x == a OR x == b));
       known_term "pair" "a b" (upair (sing a) (upair a b));
       known_term "union" "a" (cls "x" (ex_in "y" a (x IN y)));
       known_term "power" "a" (cls "x" (x SUB a));
       known_term "image" "f a" (cls "y" (ex_in "x" a (pair x y IN f)));
       known_term "successor" "a" (cls "x" (x IN a OR x == a));
       known_pred "isSingleValued" "f" (set "x" (set "y" (set "z" (pair x y IN f AND pair x z IN f ==> y == z))));
       known_pred "isIndClass" "a" (empty IN a AND all_in "x" a (succ x IN a));
       known_term "omega" "" (cls "x" (all "q" (pr "isIndClass" [q] ==> x IN q)));
       known_pred "isOneToOne" "g" (set "x" (set "y" (set "z" (pair x z IN g AND pair y z IN g ==> x == y))));
       known_pred "Injects" "a b"
         (ex "g" (pr "isSingleValued" [g] AND pr "isOneToOne" [g] AND all_in "x" a (ex_in "y" b (pair x y IN g))));
       known_pred "isTransClass" "u" (all_in "x" u (x SUB u));
       known_pred "isHereditary" "u" (all_in "x" u (all "y" (y SUB x ==> y IN u)));
       known_pred "isPowerful" "u" (all_in "x" u (power x IN u));
       known_pred "isPairful" "u" (all_in "x" u (all_in "y" u (upair x y IN u)));
       known_pred "isTight" "u" (all "b" (b SUB u ==> (non (pr "Injects" [u, b]) <=> b IN u)));
       known_pred "isClassUniverse" "u"
         (omega IN u AND pr "isTransClass" [u] AND pr "isHereditary" [u] AND pr "isPowerful" [u] AND
          pr "isTight" [u] AND pr "isPairful" [u]))
    (* they are the pedestal's: the same formulas after expansion *)
    val _ = List.app (fn {name, params, body} =>
              if BaseHilbert.term_of (if name = "singleton" then sing a else tm name (List.map n params)) = body then ()
              else raise BaseHilbert.HILBERT ("surface definition of " ^ name)) BaseLanguage.term_abbreviations
    val _ = List.app (fn {name, params, body} =>
              if BaseHilbert.form_of (pr name (List.map n params)) = body then ()
              else raise BaseHilbert.HILBERT ("surface definition of " ^ name)) BaseLanguage.abbreviations

    (* proved theorems: name, statement, pedestal theorem *)
    val table : (string * (fm * BasePedestal.thm option)) list ref = ref []
    (* the lemmas given to the proof of each theorem, for the test of the labels (tests/base_labels.ML) *)
    val citations : (string * string list) list ref = ref []
    val failures : string list ref = ref []
    (* while a library file is being written, a failed proof is reported and its users go on *)
    val developing = ref false
    val timing = ref 0.5
    fun get name = case List.find (fn (m, _) => m = name) (!table) of
                     SOME (_, x) => x | NONE => raise BaseHilbert.HILBERT ("no theorem " ^ name)
    fun add name statement th =
      if BasePedestal.concl th = BaseHilbert.form_of statement then table := (name, (statement, SOME th)) :: !table
      else raise BaseHilbert.HILBERT ("another statement: " ^ name)
    fun axiom name statement = add name statement (BasePedestal.axiom name)

    (* prove a statement from named lemmas. tries: searches tried in turn, each with the predicates
       it unfolds, the terms whose members it does not unfold ("*": all), the number of lemma
       instances on a branch and a limit of steps *)
    type search = {unfold : string, opaque : string, depth : int, steps : int, directed : bool}
    fun prove_with (tries : search list) name lemmas statement =
      let
        val used = List.map get (words lemmas)
        val _ = citations := (name, words lemmas) :: !citations
        val start = Time.now ()
        fun search {unfold, opaque, depth, steps, directed} =
          (BaseSearch.directed := directed; BaseSearch.unfolding := words unfold; BaseSearch.opaque := words opaque; BaseSearch.max_steps := steps;
           (if List.exists (fn (_, th) => not (Option.isSome th)) used
            then (if BaseSearch.provable statement (List.map #1 used) depth then Found NONE else Open "not found")
            else (case BaseSearch.prove statement (List.map (fn (p, th) => (p, Option.valOf th)) used) depth of
                    NONE => Open "not found" | th => Found th))
           handle BaseSearch.Limit => Open "step limit" | BaseHilbert.HILBERT m => Open ("replay: " ^ m))
        fun first why [] = Open why
          | first why (t :: r) = (case search t of Open w => first (why ^ " " ^ w) r | found => found)
        val result = first "" tries
        val seconds = Time.toReal (Time.- (Time.now (), start))
        val _ = if !developing andalso seconds > !timing
                then print (name ^ " " ^ Real.fmt (StringCvt.FIX (SOME 1)) seconds ^ " s\n") else ()
      in
        case result of
          Open why =>
            if !developing then
              (print ("@@FAIL " ^ name ^ ":" ^ why ^ "\n"); failures := name :: !failures;
               table := (name, (statement, NONE)) :: !table)
            else raise BaseHilbert.HILBERT (name ^ ":" ^ why)
        | Found (SOME th) => add name statement th
        | Found NONE => table := (name, (statement, NONE)) :: !table
      end
    (* folded: only the lemmas and first-order logic; open: class terms and the named predicates too *)
    fun folded d unfold = {unfold = unfold, opaque = "*", depth = 7, steps = 40000, directed = d}
    fun opened d unfold = {unfold = unfold, opaque = "pair", depth = 6, steps = 100000, directed = d}
    val prove = prove_with [folded true "", folded true "Subclass", opened true "Subclass", folded false "Subclass", opened false "Subclass"]
    fun unfold_all names = prove_with [folded true names, opened true names, folded false names, opened false names]
    (* a theorem of base_pairs.ML in surface syntax *)
    fun pairs_theorem name statement =
      case List.find (fn (m, _) => m = name) BasePairs.theorems of
        SOME (_, th) => add name statement th | NONE => raise BaseHilbert.HILBERT ("no theorem " ^ name)
    fun theorems () = List.rev (List.mapPartial (fn (name, (_, th)) => Option.map (fn t => (name, t)) th) (!table))
  end
end;
