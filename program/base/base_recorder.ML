(* program/base/base_recorder.ML: BaseDeduction with a record of every rule that a proof calls.
   Load between base_deduction.ML and the theorems to be recorded (base_theorems.ML), which need no
   change. Untrusted: BasePedestal still checks every proof, and the record is checked by the program
   that reads the export (base_rocq.ML). Nothing else in BASE uses this file. *)

structure BaseRecorder =
struct
  structure K = BasePedestal
  structure D = BaseDeduction
  type form = BaseLanguage.form
  type term = BaseLanguage.term
  datatype theorem = Theorem of origin * K.thm
  and origin =
      Axiom of string
    | Instance of string * string list * form * theorem
    | Proved of sequent
  and sequent = Sequent of rule * D.sequent
  and rule =
      Of_thm of theorem
    | Refl of term
    | Assume of form
    | ImpI of form * sequent
    | ImpE of sequent * sequent
    | Raa of form * sequent
    | AllI of string * sequent
    | AllE of term * sequent
    | Subst of string * form * sequent * sequent
    | ConjI of sequent * sequent
    | ConjE1 of sequent
    | ConjE2 of sequent
    | ExI of string * form * term * sequent
    | ExE of string * form * sequent * sequent
end;

structure BasePedestal =
struct
  local open BaseRecorder in
    type thm = theorem
    fun concl (Theorem (_, th)) = K.concl th
    fun axiom a = Theorem (Axiom a, K.axiom a)
    fun inst_meta m xs p (t as Theorem (_, th)) = Theorem (Instance (m, xs, p, t), K.inst_meta m xs p th)
  end
end;

structure BaseDeduction =
struct
  local
    open BaseRecorder
    fun checked (Sequent (_, s)) = s
  in
    fun hyps s = D.hyps (checked s)
    fun concl s = D.concl (checked s)
    fun of_thm (t as Theorem (_, th)) = Sequent (Of_thm t, D.of_thm th)
    fun axiom a = of_thm (BasePedestal.axiom a)
    fun refl t = Sequent (Refl t, D.refl t)
    fun assume p = Sequent (Assume p, D.assume p)
    fun impI p s = Sequent (ImpI (p, s), D.impI p (checked s))
    fun impE s t = Sequent (ImpE (s, t), D.impE (checked s) (checked t))
    fun raa p s = Sequent (Raa (p, s), D.raa p (checked s))
    fun allI x s = Sequent (AllI (x, s), D.allI x (checked s))
    fun allE t s = Sequent (AllE (t, s), D.allE t (checked s))
    fun subst x p s t = Sequent (Subst (x, p, s, t), D.subst x p (checked s) (checked t))
    fun conjI s t = Sequent (ConjI (s, t), D.conjI (checked s) (checked t))
    fun conjE1 s = Sequent (ConjE1 s, D.conjE1 (checked s))
    fun conjE2 s = Sequent (ConjE2 s, D.conjE2 (checked s))
    fun exI x p t s = Sequent (ExI (x, p, t, s), D.exI x p t (checked s))
    fun exE x p s t = Sequent (ExE (x, p, s, t), D.exE x p (checked s) (checked t))
    fun theorem s = Theorem (Proved s, D.theorem (checked s))
  end
end;
