(* program/base/base_rocq.ML: recorded proofs of BASE in the language of Rocq (Coq). Load after
   base_print.ML and base_recorder.ML. Untrusted: Rocq checks the proofs; a reader compares the definitions, the
   axioms and the stated theorems with BASE (base_rocq.ML.dev.md).

   Encoding, as in the logical framework LF. Classes and formulas are two types without
   constructors, a binder takes a function, and Prf p is the type of the proofs of p. A theorem
   with free names and metavariables is a function of them: a name is a class, and a metavariable
   of arity n is a function from n classes to formulas. A proof calls the functions of base_rules.v,
   one for each rule that it calls in BASE. *)

structure BaseRocq =
struct
  local
    open BaseLanguage
    structure R = BaseRecorder
  in
    fun words ws = "(" ^ String.concatWith " " ws ^ ")"
    (* a name of BASE as an identifier: one letter stays, other names get a prefix, and characters
       other than letters and digits become their code *)
    fun ident prefix x =
      if size x = 1 andalso Char.isAlpha (String.sub (x, 0)) then x
      else prefix ^ String.translate (fn c => if Char.isAlphaNum c then str c else "_" ^ Int.toString (ord c) ^ "_") x
    val name = ident "x_"
    val meta = ident "M_"
    fun bound i = "b" ^ Int.toString i
    fun function xs body = if xs = [] then body else "(fun " ^ String.concatWith " " xs ^ " => " ^ body ^ ")"
    fun arrows n result = String.concat (List.tabulate (n, fn _ => "Cls -> ")) ^ result

    (* the parameters of a formula, each once: names, and metavariables with their arity *)
    datatype parameter = Name of string | Metavariable of string * int
    fun parameters p =
      let
        fun add x acc = if List.exists (fn y => y = x) acc then acc else x :: acc
        fun in_term (t, acc) =
          case t of
            Bound _ => acc | Free x => add (Name x) acc
          | App (_, ts) => List.foldl in_term acc ts | Abs q => in_form (q, acc)
        and in_form (q, acc) =
          case q of
            Bot => acc
          | In (s, t) => in_term (t, in_term (s, acc))
          | Eq (s, t) => in_term (t, in_term (s, acc))
          | Imp (a, b) => in_form (b, in_form (a, acc))
          | All a => in_form (a, acc)
          | Meta (m, ts) => List.foldl in_term (add (Metavariable (m, List.length ts)) acc) ts
      in List.rev (in_form (p, [])) end
    fun ident_of (Name x) = name x | ident_of (Metavariable (m, _)) = meta m
    fun declare (Name x) = "(" ^ name x ^ " : Cls)"
      | declare (Metavariable (m, n)) = "(" ^ meta m ^ " : " ^ arrows n "Fm" ^ ")"

    (* The definitions of BASE, terms and formulas. A formula is written with them folded back, as on the pages
       (BasePrint.match). In Rocq they are definitions too, so a wrong folding in a proof is refused there. *)
    datatype definition = Term of term_abbreviation | Form of abbreviation
    fun name_of (Term {name, ...}) = name | name_of (Form {name, ...}) = name
    (* a definition whose name is a word of Rocq gets another name *)
    fun global f = if f = "forall" orelse f = "exists" then f ^ "_code" else f

    (* (term, form) with the definitions ds, the latest first. scope: the identifiers that may occur free. A proof can
       mention a name or a metavariable that its theorem does not have; any value will do, so it is written as a constant.
       d is the number of binders above. *)
    fun printer ds =
      let
        val terms = List.mapPartial (fn Term a => SOME a | _ => NONE) ds
        val forms = List.mapPartial (fn Form a => SOME a | _ => NONE) ds
        fun first _ [] = NONE
          | first f (a :: rest) = (case f a of NONE => first f rest | found => found)
        fun value binds x = case List.find (fn (y, _) => y = x) binds of SOME (_, u) => u | NONE => raise BASE "printer"
        fun known scope x = List.exists (fn y => y = x) scope
        fun term scope d t =
          let
            fun folded {name, params, body} =
              Option.map (fn binds => call scope d name (List.map (value binds) params))
                (BasePrint.match_term 0 (body, t) (SOME []))
          in
            case t of
              Bound i => bound (d - 1 - i)
            | Free x => if known scope (name x) then name x else "any_class"
            | App (f, ts) => call scope d f ts
            | Abs p => (case first folded terms of SOME s => s | NONE => words ["cls", binder scope d p])
          end
        and call scope d f [] = global f
          | call scope d f ts = words (global f :: List.map (term scope d) ts)
        and form scope d p =
          let
            fun folded {name, params, body} =
              Option.map (fn binds => call scope d name (List.map (value binds) params))
                (BasePrint.match 0 (body, p) (SOME []))
            val go = form scope d
          in
            case first folded forms of
              SOME s => s
            | NONE =>
          case p of
            Bot => "bot"
          | In (s, t) => words ["isin", term scope d s, term scope d t]
          | Eq (s, t) => words ["eq", term scope d s, term scope d t]
          | Imp (Imp (Imp (a, b), Imp (Imp (c, e), Bot)), Bot) =>
              if a = e andalso b = c then words ["iff", go a, go b] else words ["conj", go (Imp (a, b)), go (Imp (c, e))]
          | Imp (Imp (a, Imp (b, Bot)), Bot) => words ["conj", go a, go b]
          | Imp (All (Imp (a, Bot)), Bot) => words ["ex", binder scope d a]
          | Imp (a, Bot) => words ["neg", go a]
          | Imp (a, b) => words ["imp", go a, go b]
          | All a => words ["all", binder scope d a]
          | Meta (m, ts) =>
              if not (known scope (meta m)) then "bot"
              else if List.null ts then meta m else words (meta m :: List.map (term scope d) ts)
          end
        and binder scope d p = function [bound d] (form scope (d + 1) p)
      in (term, form) end

    fun statement ds p =
      let val ps = parameters p
      in (if ps = [] then "" else "forall " ^ String.concatWith " " (List.map declare ps) ^ ", ") ^
         "Prf " ^ #2 (printer ds) (List.map ident_of ps) 0 p end

    (* the text of the definitions, each after those that it uses *)
    fun definitions_text earlier ds =
      let
        fun mentions (Term a, d) = mentions_in (Eq (#body a, #body a), d)
          | mentions (Form a, d) = mentions_in (#body a, d)
        and mentions_in (p, d) =
          let
            val hit = ref false
            fun tm t = (case d of
                Term {body, ...} => if Option.isSome (BasePrint.match_term 0 (body, t) (SOME [])) then hit := true else () | _ => ();
                case t of App (_, ts) => List.app tm ts | Abs q => fm q | _ => ())
            and fm q = (case d of
                Form {body, ...} => if Option.isSome (BasePrint.match 0 (body, q) (SOME [])) then hit := true else () | _ => ();
                case q of
                  In (s, t) => (tm s; tm t) | Eq (s, t) => (tm s; tm t) | Imp (a, b) => (fm a; fm b)
                | All a => fm a | Meta (_, ts) => List.app tm ts | Bot => ())
          in fm p; !hit end
        fun same d e = name_of d = name_of e
        (* done: the latest first *)
        fun visit path (d, done) =
          if List.exists (same d) (done @ path) then done
          else d :: List.foldl (visit (d :: path)) done (List.filter (fn e => mentions (d, e)) ds)
        val order = List.foldl (visit []) earlier ds
        fun text (d :: rest) =
              if List.exists (same d) earlier then ""
              else
                let
                  val (term, form) = printer rest
                  fun line params result body =
                    "Definition " ^ global (name_of d) ^ String.concat (List.map (fn x => " (" ^ name x ^ " : Cls)") params) ^
                    " : " ^ result ^ " := " ^ body ^ ".\n"
                in
                  text rest ^
                  (case d of
                     Term {params, body, ...} => line params "Cls" (term (List.map name params) 0 body)
                   | Form {params, body, ...} => line params "Fm" (form (List.map name params) 0 body))
                end
          | text [] = ""
      in (order, text order) end

    val (pedestal_definitions, pedestal_text) =
      definitions_text [] (List.map Term term_abbreviations @ List.map Form abbreviations)

    (* base_axioms.v: the language, the definitions, the two rules and the axioms, from the pedestal's own lists *)
    val axioms_file =
      String.concat
        (["(* Generated from BASE by program/base/base_rocq.ML. *)\n\n",
          "Parameter Cls Fm : Set.\n",
          "Parameter bot : Fm.\n",
          "Parameter isin eq : Cls -> Cls -> Fm.\n",
          "Parameter imp : Fm -> Fm -> Fm.\n",
          "Parameter all : (Cls -> Fm) -> Fm.\n",
          "Parameter cls : (Cls -> Fm) -> Cls.\n"] @
         List.map (fn (f, n) => "Parameter " ^ f ^ " : " ^ arrows n "Cls" ^ ".\n") functions @
         ["\nDefinition neg p := imp p bot.\n",
          "Definition conj p q := neg (imp p (neg q)).\n",
          "Definition iff p q := conj (imp p q) (imp q p).\n",
          "Definition ex p := neg (all (fun x => neg (p x))).\n\n",
          pedestal_text,
          "\nParameter Prf : Fm -> Set.\n",
          "Axiom mp : forall p q : Fm, Prf (imp p q) -> Prf p -> Prf q.\n",
          "Axiom gen : forall p : Cls -> Fm, (forall x : Cls, Prf (p x)) -> Prf (all p).\n\n"] @
         List.map (fn (a, p) => "Axiom " ^ a ^ " : " ^ statement pedestal_definitions p ^ ".\n") (logic_axioms @ axioms))

    (* The value of a parameter of a theorem where it is used: a term, or a formula with the names of its arguments. Those
       names are new, so that no instance captures them. *)
    datatype value = Class of term | Formula of string list * form
    val fresh = let val n = ref 0 in fn () => (n := !n + 1; "arg" ^ Int.toString (!n) ^ "!") end
    fun itself (Name x) = Class (Free x)
      | itself (Metavariable (m, n)) =
          let val xs = List.tabulate (n, fn _ => fresh ()) in Formula (xs, Meta (m, List.map Free xs)) end
    fun put_in f (Class t) = (case f (Eq (t, t)) of Eq (u, _) => Class u | _ => raise BASE "put_in")
      | put_in f (Formula (xs, p)) = Formula (xs, f p)

    (* the parts of a derivation *)
    fun parts rule =
      case rule of
        R.ImpI (_, d) => [d] | R.ImpE (d, e) => [d, e] | R.Raa (_, d) => [d] | R.AllI (_, d) => [d] | R.AllE (_, d) => [d]
      | R.Subst (_, _, d, e) => [d, e] | R.ConjI (d, e) => [d, e] | R.ConjE1 d => [d] | R.ConjE2 d => [d]
      | R.ExI (_, _, _, d) => [d] | R.ExE (_, _, d, e) => [d, e]
      | _ => []

    (* the text of the theorems, with the lemmas that they use, and the names of all that is written. written: the
       names in the files that this one requires, by the numbers of the recorder. A lemma is a theorem without a name in BASE, or a
       derivation without hypotheses that is used more than once: it is written once, before the first use. *)
    fun theorems_text ds written theorems =
      let
        val (term, form) = printer ds
        val uses = Array.array (!R.counter + 1, 0)
        val names = Array.array (!R.counter + 1, "")
        val _ = List.app (fn (i, n) => Array.update (names, i, n)) written
        val out : string list ref = ref []

        fun count i more = let val n = Array.sub (uses, i) in Array.update (uses, i, n + 1); if n = 0 then more () else () end
        fun count_theorem (R.Theorem (i, origin, _)) =
          count i (fn () =>
            case origin of
              R.Axiom _ => ()
            | R.Mp (s, t) => (count_theorem s; count_theorem t)
            | R.Gen (_, t) => count_theorem t
            | R.Put_term (_, _, t) => count_theorem t
            | R.Put_formula (_, _, _, t) => count_theorem t
            | R.Proved d => count_derivation d)
        and count_derivation (R.Derivation (i, rule, _, _)) =
          count i (fn () => case rule of R.Of_thm t => count_theorem t | r => List.app count_derivation (parts r))
        val _ = List.app (count_theorem o #2) theorems

        fun write label p proof =
          let val ps = List.map ident_of (parameters p)
          in out := "Theorem " ^ label ^ " : " ^ statement ds p ^ ".\nProof.\n  intros" ^
                    String.concat (List.map (fn q => " " ^ q) ps) ^ ".\n  exact " ^ proof ps ^ ".\nQed.\n" :: !out end
        fun lemma i p proof =
          case Array.sub (names, i) of
            "" => let val label = "step_" ^ Int.toString i in (write label p proof; Array.update (names, i, label); label) end
          | label => label

        (* (label, conclusion, values) of a theorem where it is used *)
        fun origin_of (th as R.Theorem (i, origin, k)) =
          let
            fun named label =
              let val p = R.K.concl k in (label, List.map (fn q => itself q) (parameters p)) end
            fun put f t = let val (label, values) = origin_of t in (label, List.map (put_in f) values) end
          in
            case origin of
              R.Axiom a => named a
            | R.Put_term (x, u, t) => put (BaseLanguage.subst [(x, u)]) t
            | R.Put_formula (m, xs, p, t) => put (BaseLanguage.inst_meta m xs p) t
            | _ => named (lemma i (R.K.concl k) (fn scope => theorem_proof scope th))
          end
        and use scope th =
          let
            val (label, values) = origin_of th
            fun shown (Class t) = term scope 0 t
              | shown (Formula (xs, p)) = let val ys = List.map name xs in function ys (form (ys @ scope) 0 p) end
          in words (("@" ^ label) :: List.map shown values) end
        and theorem_proof scope (R.Theorem (_, origin, _)) =
          case origin of
            R.Mp (s, t) => words ["mp _ _", use scope s, use scope t]
          | R.Gen (x, t) => words ["gen _", function [name x] (use (name x :: scope) t)]
          | R.Proved d => words ["theorem", proof scope [] d]
          | _ => raise BASE "theorem_proof"

        (* hs: the hypotheses of the place where the proof stands, the latest first *)
        and proof scope hs (d as R.Derivation (i, rule, hyps, p)) =
          let
            val shared = List.null hyps andalso Array.sub (uses, i) > 1 andalso
                         (case rule of R.Of_thm _ => false | R.Refl _ => false | _ => true)
          in
            if shared then
              let val label = lemma i p (fn scope => words ["theorem", rule_proof scope [] rule])
              in words ["thm", words (("@" ^ label) :: List.map (fn q => (case q of
                   Name x => term scope 0 (Free x)
                 | Metavariable (m, n) =>
                     let val xs = List.tabulate (n, fn _ => fresh ()) val ys = List.map name xs
                     in function ys (form (ys @ scope) 0 (Meta (m, List.map Free xs))) end)) (parameters p))] end
            else rule_proof scope hs rule
          end
        and rule_proof scope hs rule =
          let
            val go = proof scope
            val show = form scope 0
            fun hypothesis [] _ = raise BASE "proof: a hypothesis is missing"
              | hypothesis (h :: rest) p = if h = p then "last" else words ["older", hypothesis rest p]
            fun predicate x p = function [name x] (form (name x :: scope) 0 p)
          in
            case rule of
              R.Of_thm th => words ["thm", use scope th]
            | R.Refl t => words ["thm", words ["refl", term scope 0 t]]
            | R.Assume p => hypothesis hs p
            | R.ImpI (p, s) => words ["impI", show p, go (p :: hs) s]
            | R.ImpE (s, t) => words ["impE", go hs s, go hs t]
            | R.Raa (p, s) => words ["raa", show p, go (neg p :: hs) s]
            | R.AllI (x, s) => words ["allI", function [name x] (proof (name x :: scope) hs s)]
            | R.AllE (t, s) => words ["allE", term scope 0 t, go hs s]
            | R.Subst (x, p, s, t) => words ["subst", predicate x p, go hs s, go hs t]
            | R.ConjI (s, t) => words ["conjI", go hs s, go hs t]
            | R.ConjE1 s => words ["conjE1", go hs s]
            | R.ConjE2 s => words ["conjE2", go hs s]
            | R.ExI (x, p, t, s) => words ["exI", predicate x p, term scope 0 t, go hs s]
            | R.ExE (x, p, s, t) => words ["exE", go hs s, function [name x] (proof (name x :: scope) (p :: hs) t)]
          end

        (* a list of theorems may hold axioms, and theorems of an earlier file again, under the names that they have *)
        fun named (n, th as R.Theorem (i, origin, k)) =
          case (origin, Array.sub (names, i)) of
            (R.Axiom a, _) => if a = n then () else raise BASE ("theorems_text: " ^ n ^ " is the axiom " ^ a)
          | (_, "") =>
              (write n (R.K.concl k) (fn scope => theorem_proof scope th);
               Array.update (names, i, n);
               out := "Print Assumptions " ^ n ^ ".\n\n" :: !out)
          | (_, m) =>       (* one theorem with two names *)
              if m = n then () else write n (R.K.concl k) (fn scope => words (("@" ^ m) :: scope))
      in
        List.app named theorems;
        (String.concat (List.rev (!out)),
         Array.foldri (fn (i, "", l) => l | (i, n, l) => (i, n) :: l) [] names)
      end

    (* A file of proofs: its name, the definitions that its theorems are about besides those of the pedestal, and the
       theorems. The first file is required by the others, which do not require each other: Rocq can check them at the
       same time. *)
    type proofs = {file : string, definitions : definition list, theorems : (string * R.theorem) list}

    fun write folder ([] : proofs list) = raise BASE "write: no proofs"
      | write folder (first :: others) =
          let
            fun put file text =
              let val out = TextIO.openOut (folder ^ "/" ^ file ^ ".v") in TextIO.output (out, text); TextIO.closeOut out end
            fun proofs required written ({file, definitions, theorems} : proofs) =
              let
                val (ds, definitions) = definitions_text pedestal_definitions definitions
                val (text, names) = theorems_text ds written theorems
              in
                put file ("(* Generated from BASE by program/base/base_rocq.ML. *)\n\nRequire Import " ^
                          String.concatWith " " (["base_axioms", "base_rules"] @ required) ^ ".\n\n" ^
                          definitions ^ (if definitions = "" then "" else "\n") ^ text);
                names
              end
            val written = proofs [] [] first
          in put "base_axioms" axioms_file; List.app (ignore o proofs [#file first] written) others end
  end
end;
