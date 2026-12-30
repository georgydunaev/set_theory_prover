(* program/base/base_proof_words.ML: recorded proofs of BASE as text for the proof checker that is written as a theory file
   (program/obt/checkers/base_checker.obt, format: base_checker.obt.dev.md). Load after
   obt/checkers/proof_words.ML, base_recorder.ML, the files
   with the theorems, and base_deduction.ML once more. Untrusted: the checker checks the proofs, and
   tools/check_base_in_obt.py compares the theorems that it prints with those of BasePedestal.

   [WHY] base_deduction.ML again: BaseInstances then makes its instances of the axioms with the recorded pedestal, so an
   instance is known as steps of the pedestal and needs no second description here. *)

structure BaseProofWords =
struct
  local
    open BaseLanguage
    structure R = BaseRecorder
    structure I = BaseInstances
    val (number, name) = (ProofWords.number, ProofWords.name)
    fun digits n = ProofWords.digits (IntInf.fromInt n)
  in
    fun term t =
      case t of
        Bound n => number "bound" [digits n]
      | Free x => number "free" [name x]
      | App ("choice", [s]) => number "choice" [term s]
      | App (f, _) => raise BASE ("the checker does not know the function " ^ f)
      | Abs p => number "class" [form p]
    and form p =
      case p of
        Bot => number "bot" []
      | In (s, t) => number "in" [term s, term t]
      | Eq (s, t) => number "eq" [term s, term t]
      | Imp (a, b) => number "imp" [form a, form b]
      | All a => number "all" [form a]
      | Meta (m, ts) => number "meta" (List.map term ts @ [name m, digits (List.length ts)])

    (* the rules of the checker: a node with the formula that it proves *)
    fun assume p = (number "assume" [form p], p)
    fun impI p (s, q) = (number "impI" [form p, s], Imp (p, q))
    fun impE (s, Imp (_, q)) (t, _) = (number "impE" [s, t], q)
      | impE _ _ = raise BASE "BaseProofWords.impE"

    val done : int option array = Array.array (!R.counter + 1, NONE)
    fun once i f =
      if i >= Array.length done then f ()        (* an instance of an axiom, made below *)
      else case Array.sub (done, i) of
             SOME n => n
           | NONE => let val n = f () in Array.update (done, i, SOME n); n end

    fun theorem (R.Theorem (i, origin, _)) =
      once i (fn () =>
        case origin of
          R.Axiom a => number "axiom" [name a]
        | R.Mp (s, t) => number "impE" [theorem s, theorem t]
        | R.Gen (x, t) => number "allI" [theorem t, name x]
        | R.Put_term (x, u, t) => number "instTerm" [term u, theorem t, name x]
        | R.Put_formula (m, xs, p, t) => number "instMeta" ([form p, theorem t, name m] @ List.map name xs)
        | R.Proved d => #1 (derivation d))
    and instance th = (theorem th, R.K.concl (R.checked th))

    (* The rules of BaseDeduction that the checker does not have, by its rules; as in base_deduction.ML. *)
    and raa p s = impE (instance (I.double_negation p)) (impI (neg p) s)
    and allE t (s, All b) = impE (instance (I.instantiation b t)) (s, All b)
      | allE _ _ = raise BASE "BaseProofWords.allE"
    and derivation (R.Derivation (i, rule, _, p)) =
      (once i (fn () => #1 (
         case rule of
           R.Of_thm t => (theorem t, p)
         | R.Refl t => instance (I.refl t)
         | R.Assume q => assume q
         | R.ImpI (q, s) => impI q (derivation s)
         | R.ImpE (s, t) => impE (derivation s) (derivation t)
         | R.Raa (q, s) => raa q (derivation s)
         | R.AllI (x, s) => (number "allI" [#1 (derivation s), name x], p)
         | R.AllE (t, s) => allE t (derivation s)
         | R.Subst (x, q, s, t) =>
             (case derivation s of
                (e, Eq (a, b)) => impE (impE (instance (I.leibniz x q a b)) (e, Eq (a, b))) (derivation t)
              | _ => raise BASE "BaseProofWords: not an equation")
         | R.ConjI (s, t) =>
             let val (a, b) = (derivation s, derivation t)
                 val h = Imp (#2 a, neg (#2 b))
             in impI h (impE (impE (assume h) a) b) end
         | R.ConjE1 s =>
             let val th = derivation s val (a, b) = parts (#2 th)
             in raa a (impE th (impI a (raa (neg b) (impE (assume (neg a)) (assume a))))) end
         | R.ConjE2 s =>
             let val th = derivation s val (a, b) = parts (#2 th) in raa b (impE th (impI a (assume (neg b)))) end
         | R.ExI (x, q, t, s) => let val none = all x (neg q) in impI none (impE (allE t (assume none)) (derivation s)) end
         | R.ExE (x, q, s, t) =>
             let
               val body = derivation t
               val none = all x (neg q)
               val proof = (number "allI" [#1 (impI q (impE (assume (neg (#2 body))) body)), name x], none)
             in raa (#2 body) (impE (derivation s) proof) end)), p)
    and parts (Imp (Imp (p, Imp (q, Bot)), Bot)) = (p, q)
      | parts _ = raise BASE "BaseProofWords: not a conjunction"

    fun write out (theorems : (string * R.theorem) list) =
      let
        fun kind w =
          if List.exists (fn v => v = w) ["bound", "free", "choice", "class"] then ("keepTerm", "term")
          else if List.exists (fn v => v = w) ["bot", "in", "eq", "imp", "all", "meta"] then ("keepForm", "form")
          else ("keepProof", "proof")
      in ProofWords.write out kind (List.map (fn (n, t) => ([theorem t], "'" ^ n ^ " theorem")) theorems) end

    (* The lines that the checker has to print, from the pedestal: its axioms, then the theorems *)
    fun line (name, p) =
      let
        fun words ws = "(" ^ String.concatWith " " ws ^ ")"
        fun tm t =
          case t of
            Bound n => Int.toString n | Free x => "'" ^ x
          | App (f, ts) => words (f :: List.map tm ts) | Abs p => words ["class", fm p]
        and fm p =
          case p of
            Bot => "bot" | In (s, t) => words ["in", tm s, tm t] | Eq (s, t) => words ["eq", tm s, tm t]
          | Imp (a, b) => words ["imp", fm a, fm b] | All a => words ["all", fm a]
          | Meta (m, ts) => words ("meta" :: m :: List.map tm ts)
      in name ^ " : " ^ fm p ^ "\n" end

    fun export folder theorems =
      let
        fun file name f = let val out = TextIO.openOut (folder ^ "/" ^ name) in f out; TextIO.closeOut out end
        val axioms = BaseLanguage.logic_axioms @ BaseLanguage.axioms
        val all = List.map (fn (n, _) => (n, R.theorem (R.Axiom n) (R.K.axiom n))) axioms @ theorems
      in
        file "proofs.txt" (fn out => write out all);
        file "theorems.txt" (fn out =>
          (List.app (fn (n, t) => TextIO.output (out, line (n, R.K.concl (R.checked t)))) all; TextIO.output (out, "end\n")))
      end
  end
end;
