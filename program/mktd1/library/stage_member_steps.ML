(* Steps for the SML files about members of the stages VStageGraph(a); the laws are in stage_members.mktd1. *)
use "mktd1/theories/stage_members.mktd1";
use "mktd1/library/von_neumann_stages.ML";
use "mktd1/library/size_steps.ML";
use "mktd1/library/ordinal_arithmetic_steps.ML";
structure StageMemberKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit
  val V = eVStageGraph
  val subject = OrdinalArithmeticKit.subject
in
  fun stage a = app V a
  fun stageLaw m = lawAt V (at (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws") m) (ordOf m)
  fun stageSet m = use (allE (Mktd1Reader.theorem "lem_von_neumann_stage_set") [subject m]) m
  (* bIn : b in a,  onA : a in ON,  sub : x c= V(b),  setX  ==>  x in V(a) *)
  fun enter onA bIn sub setX =
    citeLaw (Mktd1Reader.theorem "thm_subclass_of_earlier_stage") [subject onA,subject bIn,#1 (dest_sub (concl sub))] [onA,bIn,sub,setX]
  fun leave onA m k = stageElim (stageLaw (at onA m)) m (fn b => fn bIn => fn xP => fn _ => k b bIn (powSub xP))
  (* onA, onB, sub : a c= b  ==>  V(a) c= V(b) *)
  fun monotone onA onB sub = citeLaw (Mktd1Reader.theorem "thm_von_neumann_stage_monotone") [subject onA,subject onB] [onA,onB,sub]
end
end;
