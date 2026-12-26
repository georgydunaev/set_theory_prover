(* program/mktds/mktds_base_recorder.ML: BasePedestal with a record of how each theorem was made. Load after
   base/base_pedestal.ML and before base/base_deduction.ML, which needs no change. Untrusted: MKTDSFromBase
   (mktds_from_base.ML) reads the record, and the pedestal of MKTDS checks each step again. *)

structure MKTDSBaseRecorder =
struct
  structure K = BasePedestal
  datatype theorem = Theorem of origin * K.thm
  and origin =
      Axiom of string
    | Mp of theorem * theorem
    | Gen of string * theorem
    | Term of string * BaseLanguage.term * theorem
    | Meta of string * string list * BaseLanguage.form * theorem
end;

structure BasePedestal =
struct
  local open MKTDSBaseRecorder in
    type thm = theorem
    fun concl (Theorem (_, th)) = K.concl th
    fun axiom a = Theorem (Axiom a, K.axiom a)
    fun mp (s as Theorem (_, a)) (t as Theorem (_, b)) = Theorem (Mp (s, t), K.mp a b)
    fun gen x (t as Theorem (_, a)) = Theorem (Gen (x, t), K.gen x a)
    fun inst_term x u (t as Theorem (_, a)) = Theorem (Term (x, u, t), K.inst_term x u a)
    fun inst_meta m xs p (t as Theorem (_, a)) = Theorem (Meta (m, xs, p, t), K.inst_meta m xs p a)
  end
end;
