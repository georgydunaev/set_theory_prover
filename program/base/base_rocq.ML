(* program/base/base_rocq.ML: recorded proofs of BASE in the language of Rocq (Coq). Load after
   base_recorder.ML. Untrusted: Rocq checks the proofs; a reader compares the axioms and the stated
   theorems with BASE (base_rocq.ML.dev.md).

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
    structure K = BasePedestal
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

    (* d is the number of binders above. The abbreviations are definitions in Rocq, so a wrong
       folding here would be refused there. *)
    fun term d t =
      case t of
        Bound i => bound (d - 1 - i)
      | Free x => name x
      | App (f, ts) => words (f :: List.map (term d) ts)
      | Abs p => words ["cls", binder d p]
    and form d p =
      case p of
        Bot => "bot"
      | In (s, t) => words ["isin", term d s, term d t]
      | Eq (s, t) => words ["eq", term d s, term d t]
      | Imp (Imp (Imp (a, b), Imp (Imp (c, e), Bot)), Bot) =>
          if a = e andalso b = c then words ["iff", form d a, form d b]
          else words ["conj", form d (Imp (a, b)), form d (Imp (c, e))]
      | Imp (Imp (a, Imp (b, Bot)), Bot) => words ["conj", form d a, form d b]
      | Imp (All (Imp (a, Bot)), Bot) => words ["ex", binder d a]
      | Imp (a, Bot) => words ["neg", form d a]
      | Imp (a, b) => words ["imp", form d a, form d b]
      | All a => words ["all", binder d a]
      | Meta (m, []) => meta m
      | Meta (m, ts) => words (meta m :: List.map (term d) ts)
    and binder d p = function [bound d] (form (d + 1) p)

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
    fun arrows n result = String.concat (List.tabulate (n, fn _ => "Cls -> ")) ^ result
    fun declare (Name x) = "(" ^ name x ^ " : Cls)"
      | declare (Metavariable (m, n)) = "(" ^ meta m ^ " : " ^ arrows n "Fm" ^ ")"
    fun statement p =
      let val ps = parameters p
      in (if ps = [] then "" else "forall " ^ String.concatWith " " (List.map declare ps) ^ ", ") ^ "Prf " ^ form 0 p end

    (* base_axioms.v: the language, the two rules and the axioms, from the pedestal's own lists *)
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
          "Definition ex p := neg (all (fun x => neg (p x))).\n",
          "\nParameter Prf : Fm -> Set.\n",
          "Axiom mp : forall p q : Fm, Prf (imp p q) -> Prf p -> Prf q.\n",
          "Axiom gen : forall p : Cls -> Fm, (forall x : Cls, Prf (p x)) -> Prf (all p).\n\n"] @
         List.map (fn (a, p) => "Axiom " ^ a ^ " : " ^ statement p ^ ".\n") (logic_axioms @ axioms))

    (* a theorem where it is used, with the values of its metavariables; known gives the names *)
    fun use known th =
      let
        fun go values (R.Theorem (origin, k)) =
          case origin of
            R.Instance (m, xs, p, t) => go ((m, function (List.map name xs) (form 0 p)) :: values) t
          | _ =>
              let
                val p = R.K.concl k
                val label =
                  case origin of
                    R.Axiom a => a
                  | _ => (case List.find (fn (_, t) => K.concl t = p) known of
                            SOME (n, _) => n | NONE => raise BASE "use: an unnamed theorem")
                fun value (q as Metavariable (m, _)) =
                      (case List.find (fn (n, _) => n = m) values of SOME (_, s) => s | NONE => ident_of q)
                  | value q = ident_of q
              in words (("@" ^ label) :: List.map value (parameters p)) end
      in go [] th end

    (* hs: the hypotheses of the place where the proof stands, the latest first *)
    fun proof known hs (R.Sequent (rule, _)) =
      let
        val go = proof known
        fun hypothesis [] _ = raise BASE "proof: a hypothesis is missing"
          | hypothesis (h :: rest) p = if h = p then "last" else words ["older", hypothesis rest p]
        fun predicate x p = function [name x] (form 0 p)
      in
        case rule of
          R.Of_thm th => words ["thm", use known th]
        | R.Refl t => words ["thm", words ["refl", term 0 t]]
        | R.Assume p => hypothesis hs p
        | R.ImpI (p, s) => words ["impI", form 0 p, go (p :: hs) s]
        | R.ImpE (s, t) => words ["impE", go hs s, go hs t]
        | R.Raa (p, s) => words ["raa", form 0 p, go (neg p :: hs) s]
        | R.AllI (x, s) => words ["allI", function [name x] (go hs s)]
        | R.AllE (t, s) => words ["allE", term 0 t, go hs s]
        | R.Subst (x, p, s, t) => words ["subst", predicate x p, go hs s, go hs t]
        | R.ConjI (s, t) => words ["conjI", go hs s, go hs t]
        | R.ConjE1 s => words ["conjE1", go hs s]
        | R.ConjE2 s => words ["conjE2", go hs s]
        | R.ExI (x, p, t, s) => words ["exI", predicate x p, term 0 t, go hs s]
        | R.ExE (x, p, s, t) => words ["exE", go hs s, function [name x] (go (p :: hs) t)]
      end

    (* base_proofs.v: named theorems, each of which may use the earlier ones *)
    fun proofs_file theorems =
      let
        fun section (_, []) = []
          | section (known, (n, th) :: rest) =
              let
                val (p, s) = case th of
                    R.Theorem (R.Proved s, k) => (R.K.concl k, s)
                  | _ => raise BASE ("proofs_file: " ^ n ^ " has no recorded proof")
              in
                ("Theorem " ^ n ^ " : " ^ statement p ^ ".\nProof.\n  intros" ^
                 String.concat (List.map (fn q => " " ^ ident_of q) (parameters p)) ^ ". apply theorem.\n  exact " ^
                 proof known [] s ^ ".\nQed.\nPrint Assumptions " ^ n ^ ".\n\n")
                :: section ((n, th) :: known, rest)
              end
      in
        "(* Generated from BASE by program/base/base_rocq.ML. *)\n\nRequire Import base_axioms base_rules.\n\n" ^
        String.concat (section ([], theorems))
      end

    fun write folder theorems =
      let
        fun put file text =
          let val out = TextIO.openOut (folder ^ "/" ^ file) in TextIO.output (out, text); TextIO.closeOut out end
      in put "base_axioms.v" axioms_file; put "base_proofs.v" (proofs_file theorems) end
  end
end;
