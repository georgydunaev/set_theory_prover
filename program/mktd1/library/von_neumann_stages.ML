(* Steps on ordinals and class functions, for the library files written in SML. The theorems behind them are in
   mktd1/theories/ordinal_unions.mktd1 and class_function_values.mktd1. *)
use "mktd1/library/stage_laws.ML";
use "mktd1/theories/ordinal_comparison.mktd1";
use "mktd1/library/stage_and_rank_graphs.ML";
use "mktd1/theories/ordinal_unions.mktd1";
use "mktd1/theories/ordinals_inductive.mktd1";
use "mktd1/theories/class_function_values.mktd1";
use "mktd1/theories/stage_equations.mktd1";
structure VonNeumannStageKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
in
  open SeqKit.Steps
  fun app f x = EInject (CHValOf (f,x))
  fun dom f = EInject (CHDom f)
  (* sub : A c= B,  m : t in A  ==>  t in B  in the context of m *)
  fun into sub m = subE (lift (gl_of m) sub) m
  (* m : a in b,  n : b in ON  ==>  a c= b;  a in ON *)
  fun inside m n = use (use (allE (Mktd1Reader.theorem "lem_ordinal_member_is_subclass") [#1 (dest_in (concl n)), #1 (dest_in (concl m))]) n) m
  (* m : a in a  ==>  Bot *)
  fun absurdSelf m = negE (lift (gl_of m) (allE (Mktd1Reader.theorem "thm_not_in_self") [#1 (dest_in (concl m))])) m
  (* m : x in succ a  ==>  x in a \/ x = a *)
  fun succCases a m left equal =
    let val either = citeLaw (Mktd1Reader.theorem "thm_successor_member_cases") [a,#1 (dest_in (concl m))] [m]
        val g = gl_of m
        val (l,r) = dest_or (concl either)
    in orE either (left (hyp (l :: g) l)) (equal (hyp (r :: g) r)) end

  (* m : t in Dom F  ==>  (t,F(t)) in F *)
  fun pairIn F cf m = citeLaw (Mktd1Reader.theorem "thm_class_function_graph_pair") [F,#1 (dest_in (concl m))] [cf,m]
end
end;
