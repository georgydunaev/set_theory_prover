(* Laws with a name and quantified variables, and steps with inclusions, for the library files written in SML. *)
use "mktd1/library/seq_kit.ML";
structure CardinalKit = struct
local
  open GlobVar ThmWithPrf SeqKit
in
  open SeqKit.Steps
  (* Prove P(X1,..,Xn) at fresh variables, then quantify under the given names: the names may
     be spelled like binders of the definitions unfolded in the proof. *)
  fun law name names prove =
    let
      val fresh = map (fn _ => DefGen.fresh_var ()) names
      val th = List.foldr (fn (v,t) => allI v t) (prove (map EVar fresh)) fresh
    in DefGen.verify name (renamed names th) end
  fun law1 name v prove = law name [v] (fn [a] => prove a | _ => err "law1")
  fun law2 name (v,w) prove = law name [v,w] (fn [a,b] => prove a b | _ => err "law2")
  fun law3 name (v,w,u) prove = law name [v,w,u] (fn [a,b,c] => prove a b c | _ => err "law3")
  fun suppose gl h k = impI (k (hyp (h :: gl) h))
  fun at th m = lift (gl_of m) th
  fun into sub m = subE (at sub m) m
  fun subRefl gl a =
    let val v = DefGen.fresh_var () in subI a a v (hyp (In (EVar v) a :: gl) (In (EVar v) a)) end
end
end;
