(* program/base/base_recorder.ML: BASE with a record of every rule that a proof calls. Load after base_deduction.ML,
   base_trees.ML and class_prover.ML, and before the theorems to be recorded, which need no change.
   Untrusted: BasePedestal still checks every proof, and the record is checked by the programs that read the
   exports: Rocq (base_rocq.ML) and the checker obt/checkers/base_checker.obt (base_proof_words.ML).

   Three structures build proofs in BASE: BaseDeduction, BaseTrees and ClassSequents (the proof search of the
   library). Each is replaced by one with the same functions, whose sequents carry a derivation; the
   derivations are of one type. *)

structure BaseRecorder =
struct
  structure K = BasePedestal
  type form = BaseLanguage.form
  type term = BaseLanguage.term
  (* the numbers tell the nodes apart: a node that is used twice is written once *)
  datatype theorem = Theorem of int * origin * K.thm
  and origin =
      Axiom of string
    | Mp of theorem * theorem
    | Gen of string * theorem
    | Put_term of string * term * theorem
    | Put_formula of string * string list * form * theorem
    | Proved of derivation
  and derivation = Derivation of int * rule * form list * form     (* the hypotheses and the conclusion *)
  and rule =
      Of_thm of theorem
    | Refl of term
    | Assume of form
    | ImpI of form * derivation
    | ImpE of derivation * derivation
    | Raa of form * derivation
    | AllI of string * derivation
    | AllE of term * derivation
    | Subst of string * form * derivation * derivation
    | ConjI of derivation * derivation
    | ConjE1 of derivation
    | ConjE2 of derivation
    | ExI of string * form * term * derivation
    | ExE of string * form * derivation * derivation

  val counter = ref 0
  fun next () = (counter := !counter + 1; !counter)
  fun theorem origin th = Theorem (next (), origin, th)
  fun derivation rule hyps concl = Derivation (next (), rule, hyps, concl)
  fun checked (Theorem (_, _, th)) = th
end;

signature BASE_DEDUCTION =
sig
  type sequent
  val hyps : sequent -> BaseLanguage.form list
  val concl : sequent -> BaseLanguage.form
  val of_thm : BasePedestal.thm -> sequent
  val refl : BaseLanguage.term -> sequent
  val assume : BaseLanguage.form -> sequent
  val impI : BaseLanguage.form -> sequent -> sequent
  val impE : sequent -> sequent -> sequent
  val raa : BaseLanguage.form -> sequent -> sequent
  val allI : string -> sequent -> sequent
  val allE : BaseLanguage.term -> sequent -> sequent
  val subst : string -> BaseLanguage.form -> sequent -> sequent -> sequent
  val conjI : sequent -> sequent -> sequent
  val conjE1 : sequent -> sequent
  val conjE2 : sequent -> sequent
  val exI : string -> BaseLanguage.form -> BaseLanguage.term -> sequent -> sequent
  val exE : string -> BaseLanguage.form -> sequent -> sequent -> sequent
  val theorem : sequent -> BasePedestal.thm
end;

functor RecordedDeduction (D : BASE_DEDUCTION) =
struct
  local
    open BaseRecorder
    fun made rule s = (derivation rule (D.hyps s) (D.concl s), s)
  in
    type sequent = derivation * D.sequent
    fun hyps (_, s) = D.hyps s
    fun concl (_, s) = D.concl s
    fun of_thm t = made (Of_thm t) (D.of_thm (checked t))
    fun axiom a = of_thm (theorem (Axiom a) (K.axiom a))
    fun refl t = made (Refl t) (D.refl t)
    fun assume p = made (Assume p) (D.assume p)
    fun impI p (d, s) = made (ImpI (p, d)) (D.impI p s)
    fun impE (d, s) (e, t) = made (ImpE (d, e)) (D.impE s t)
    fun raa p (d, s) = made (Raa (p, d)) (D.raa p s)
    fun allI x (d, s) = made (AllI (x, d)) (D.allI x s)
    fun allE t (d, s) = made (AllE (t, d)) (D.allE t s)
    fun subst x p (d, s) (e, t) = made (Subst (x, p, d, e)) (D.subst x p s t)
    fun conjI (d, s) (e, t) = made (ConjI (d, e)) (D.conjI s t)
    fun conjE1 (d, s) = made (ConjE1 d) (D.conjE1 s)
    fun conjE2 (d, s) = made (ConjE2 d) (D.conjE2 s)
    fun exI x p t (d, s) = made (ExI (x, p, t, d)) (D.exI x p t s)
    fun exE x p (d, s) (e, t) = made (ExE (x, p, d, e)) (D.exE x p s t)
    fun theorem (d, s) = BaseRecorder.theorem (Proved d) (D.theorem s)
  end
end;

structure RecordedNatural = RecordedDeduction (BaseDeduction);
structure RecordedTrees = RecordedDeduction (BaseTrees);
functor CheckedSequents (H : HILBERT) = ClassSequents (H);

structure BasePedestal =
struct
  local open BaseRecorder in
    type thm = theorem
    val concl = K.concl o checked
    fun axiom a = theorem (Axiom a) (K.axiom a)
    fun mp s t = theorem (Mp (s, t)) (K.mp (checked s) (checked t))
    fun gen x t = theorem (Gen (x, t)) (K.gen x (checked t))
    fun inst_term x u t = theorem (Put_term (x, u, t)) (K.inst_term x u (checked t))
    fun inst_meta m xs p t = theorem (Put_formula (m, xs, p, t)) (K.inst_meta m xs p (checked t))
  end
end;
structure BaseDeduction = RecordedNatural;
structure BaseTrees = RecordedTrees;

(* the same for the sequents of the proof search; theorem needs the type of the recorded theorems, so this
   functor takes only structures over the language of BASE *)
functor ClassSequents (H : HILBERT where type thm = BaseRecorder.theorem
                                   where type form = BaseLanguage.form where type term = BaseLanguage.term) =
struct
  local
    open BaseRecorder
    structure S = CheckedSequents (H)
    fun made rule s = (derivation rule (S.hyps s) (S.goal s), s)
  in
    structure H = H
    type seq = derivation * S.seq
    fun hyps (_, s) = S.hyps s
    fun goal (_, s) = S.goal s
    val member = S.member
    fun of_thm t = made (Of_thm t) (S.of_thm t)
    fun assume p = made (Assume p) (S.assume p)
    fun impE (d, s) (e, t) = made (ImpE (d, e)) (S.impE s t)
    fun impI p (d, s) = made (ImpI (p, d)) (S.impI p s)
    fun raa not_p p (d, s) = made (Raa (p, d)) (S.raa not_p p s)
    fun allI x (d, s) = made (AllI (x, d)) (S.allI x s)
    fun allE t (d, s) = made (AllE (t, d)) (S.allE t s)
    fun rewrite x p a b (d, s) (e, t) = made (Subst (x, p, d, e)) (S.rewrite x p a b s t)
    fun cut s r = if member (goal s) (hyps r) then impE (impI (goal s) r) s else r
    fun theorem (d, s) = BaseRecorder.theorem (Proved d) (checked (S.theorem s))
  end
end;
