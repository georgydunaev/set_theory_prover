(* program/nbgt/nbgt_theorems.ML: the theorems of NBGT, read from theorems.nbgt. Load after nbgt_reader.ML and
   shared/libs/discouraged_usage.ML, in the folder program/. Untrusted: every thm comes from the axioms and rules of NBGTPedestal. *)

structure NBGTTheorems =
struct
  val proofs : (string * NBGTProof.proof) list = NBGTReader.read "nbgt/theorems.nbgt"
  val theorems : (string * NBGTPedestal.thm) list = List.map (fn (n, pr) => (n, NBGTProof.thm_of pr)) proofs
  (* the theorems whose use in new proofs is discouraged (decision systems/discouraged-usage); tests/nbgt_pedestal.ML *)
  val discouraged : (string * DiscouragedUsage.Advice) list =
    [("in_transitive_set", { reason = DiscouragedUsage.Weaker, use = ["tarski", "universe_contains"], allowed = [] })]
end;
