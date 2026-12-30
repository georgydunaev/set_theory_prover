(* program/base/base_axioms_used.ML: BasePedestal with a record of the axioms that each theorem depends on. For the pages: load
   after base_pedestal.ML and before base_deduction.ML, which needs no change. Untrusted: the pedestal inside makes each theorem. *)
PolyML.use "shared/libs/axiom_sets.ML";

structure BasePedestal :> sig include BASE_PEDESTAL val axioms_used : thm -> string list end =
struct
  structure K = BasePedestal
  datatype thm = Thm of AxiomSets.set * K.thm
  val all = List.map #1 (BaseLanguage.logic_axioms @ BaseLanguage.axioms)
  fun axioms_used (Thm (s, _)) = AxiomSets.names all s
  fun concl (Thm (_, th)) = K.concl th
  fun axiom name = let val th = K.axiom name in Thm (AxiomSets.only all name, th) end
  fun mp (Thm (s, a)) (Thm (t, b)) = Thm (AxiomSets.union (s, t), K.mp a b)
  fun gen x (Thm (s, a)) = Thm (s, K.gen x a)
  fun inst_term x t (Thm (s, a)) = Thm (s, K.inst_term x t a)
  fun inst_meta m xs p (Thm (s, a)) = Thm (s, K.inst_meta m xs p a)
end;
