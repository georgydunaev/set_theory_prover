(* program/nbgt/nbgt_proof_words.ML: the recorded Hilbert proofs of NBGT as text for the proof checker that is written as a theory file
   (program/obt/checkers/nbgt_checker.obt, format: nbgt_checker.obt.dev.md). Load after nbgt_theorems.ML and obt/checkers/proof_words.ML.
   Untrusted: the checker checks the proofs, and tools/check_nbgt_in_obt.py compares the theorems that it prints with those of NBGTPedestal. *)

structure NBGTProofWords =
struct
  local
    open NBGTLanguage NBGTProof
    val (number, name) = (ProofWords.number, ProofWords.name)
    fun digits n = ProofWords.digits (IntInf.fromInt n)
  in
    fun term t =
      case t of
        Bound n => number "bound" [digits n]
      | Free x => number "free" [name x]
      | App (f, ts) => number "app" (List.map term ts @ [digits (List.length ts), name f])
    fun form p =
      case p of
        Bot => number "bot" []
      | In (s, t) => number "in" [term s, term t]
      | Eq (s, t) => number "eq" [term s, term t]
      | Imp (a, b) => number "imp" [form a, form b]
      | All a => number "all" [form a]

    (* one word for each rule of the pedestal; proof: what gives the node of a premise *)
    fun step proof st =
      case st of
        Axiom a => number "axiom" [name a]
      | Weakening (p, q) => number "weakening" [form p, form q]
      | Frege (p, q, r) => number "frege" [form p, form q, form r]
      | DoubleNeg p => number "double_negation" [form p]
      | Inst (x, p, t) => number "instantiation" [form p, term t, name x]
      | QuantImp (x, p, q) => number "quantified_implication" [form p, form q, name x]
      | Refl t => number "refl" [term t]
      | Leibniz (x, p, a, b) => number "leibniz" [form p, term a, term b, name x]
      | Mp (a, b) => number "mp" [proof a, proof b]
      | Gen (x, a) => number "gen" [proof a, name x]
    (* [WHY] The numbers of the proofs go on when a test makes new ones, so the table grows. *)
    val done : int option array ref = ref (Array.array (1024, NONE))
    fun proof (Proof (i, _, st)) =
      let
        val size = Array.length (!done)
        val _ = if i < size then ()
                else let val more = Array.array (2 * i, NONE) in Array.copy {src = !done, dst = more, di = 0}; done := more end
      in
        case Array.sub (!done, i) of
          SOME n => n
        | NONE => let val n = step proof st in Array.update (!done, i, SOME n); n end
      end

    (* the line that the checker has to print for a theorem *)
    fun line (n, p) =
      let
        fun words ws = "(" ^ String.concatWith " " ws ^ ")"
        fun tm t = case t of Bound n => Int.toString n | Free x => "'" ^ x | App (f, ts) => words (f :: List.map tm ts)
        fun fm p =
          case p of
            Bot => "(bot)" | In (s, t) => words ["in", tm s, tm t] | Eq (s, t) => words ["eq", tm s, tm t]
          | Imp (a, b) => words ["imp", fm a, fm b] | All a => words ["all", fm a]
      in n ^ " : " ^ fm p ^ "\n" end

    (* The axioms, each as a theorem, and the theorems *)
    fun export folder =
      let
        val all = List.map (fn (n, _) => (n, axiom n)) axioms @ NBGTTheorems.proofs
        fun file name f = let val out = TextIO.openOut (folder ^ "/" ^ name) in f out; TextIO.closeOut out end
      in
        file "proofs.txt" (fn out => ProofWords.write out (fn _ => ("keep", "ref")) (List.map (fn (n, p) => ([proof p], "'" ^ n ^ " theorem")) all));
        file "theorems.txt" (fn out => (List.app (fn (n, p) => TextIO.output (out, line (n, NBGTProof.concl p))) all; TextIO.output (out, "end\n")))
      end
  end
end;
