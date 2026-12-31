(* program/mktds/mktds_axioms_used.ML: MKTDSPedestal with a record of the axioms that each theorem depends on. For the pages: load
   after mktds_pedestal.ML and before every other library, which needs no change. Untrusted: the pedestal inside makes each theorem. *)
PolyML.use "shared/libs/axiom_sets.ML";

structure MKTDSPedestal :> sig include MKTDS_PEDESTAL val axioms_used : thm -> string list end =
struct
  structure K = MKTDSPedestal
  datatype thm = Thm of AxiomSets.set * K.thm
  val (definitions, definition_of, axioms, sort_of, define, statement) = (K.definitions, K.definition_of, K.axioms, K.sort_of, K.define, K.statement)
  val all = List.map #1 axioms
  fun axioms_used (Thm (s, _)) = AxiomSets.names all s
  fun of_none th = Thm (AxiomSets.empty, th)
  fun inner (Thm (_, th)) = th
  fun together ths = AxiomSets.unions (List.map (fn Thm (s, _) => s) ths)
  val (conds, hyps, concl, is_theorem) = (K.conds o inner, K.hyps o inner, K.concl o inner, K.is_theorem o inner)
  fun axiom name a = let val th = K.axiom name a in Thm (AxiomSets.only all name, th) end
  fun definition name xs = of_none (K.definition name xs)
  fun assume p = of_none (K.assume p)
  fun andI ths = Thm (together ths, K.andI (List.map inner ths))
  fun orE r th cases = Thm (together (th :: cases), K.orE r (inner th) (List.map inner cases))
  (* in the other rules: first the arguments that are no theorems, then the theorems *)
  fun impI x (Thm (s, s')) = Thm (s, K.impI x s')
  fun impE (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.impE s' t')
  fun allI x (Thm (s, s')) = Thm (s, K.allI x s')
  fun allE x (Thm (s, s')) = Thm (s, K.allE x s')
  fun notI x (Thm (s, s')) = Thm (s, K.notI x s')
  fun notE (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.notE s' t')
  fun andE x (Thm (s, s')) = Thm (s, K.andE x s')
  fun orI x y (Thm (s, s')) = Thm (s, K.orI x y s')
  fun iffI (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.iffI s' t')
  fun iffE1 (Thm (s, s')) = Thm (s, K.iffE1 s')
  fun iffE2 (Thm (s, s')) = Thm (s, K.iffE2 s')
  fun exI x y z (Thm (s, s')) = Thm (s, K.exI x y z s')
  fun exE (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.exE s' t')
  fun exUniqueI x y z (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.exUniqueI x y z s' t')
  fun exUniqueE1 (Thm (s, s')) = Thm (s, K.exUniqueE1 s')
  fun exUniqueE2 x y (Thm (s, s')) (Thm (t, t')) (Thm (u, u')) = Thm (AxiomSets.unions [s, t, u], K.exUniqueE2 x y s' t' u')
  fun allSetI x (Thm (s, s')) = Thm (s, K.allSetI x s')
  fun allSetE (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.allSetE s' t')
  fun allInI x y (Thm (s, s')) = Thm (s, K.allInI x y s')
  fun allInE (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.allInE s' t')
  fun exInI x y (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.exInI x y s' t')
  fun exInE (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.exInE s' t')
  fun with_conditions x (Thm (s, s')) = Thm (s, K.with_conditions x s')
  fun instantiate x (Thm (s, s')) = Thm (s, K.instantiate x s')
  fun discharge (Thm (s, s')) (Thm (t, t')) = Thm (AxiomSets.union (s, t), K.discharge s' t')
end;
