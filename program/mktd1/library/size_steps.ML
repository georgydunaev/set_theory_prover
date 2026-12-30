(* Steps for the SML files about sizes of classes: X <~ Y, sets and proper classes, injections given by a term.
   The laws themselves are in cardinal_order.mktd1 and size_induction.mktd1. *)
use "mktd1/library/set_images.ML";
use "mktd1/theories/size_induction.mktd1";
structure CardinalKit = struct
local
  open GlobVar ThmWithPrf SeqKit
in
  open SeqKit.Steps
  fun le a b = EInject (HPLessEq (a,b))
  fun lt a b = EInject (HPLess (a,b))
  fun isCard a = EInject (HPCard a)
  fun eSuccCard X = EInject (HC (CpSymbol ("SuccCard",false,[lo X])))   (* def_successor_cardinal, cardinal_successor.mktd1 *)
  fun proper a = EInject (HPProper a)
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
  (* setY : Y set,  sub : A c= Y  ==>  A set *)
  fun subsetSet sub setY =
    let val (A,Y) = dest_sub (concl sub)
    in use (allE (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A,Y])
           (both sub setY) end
  (* case K set, case K proper *)
  fun bySize gl K whenSet whenProper =
    let val s = Set K and p = proper K
        val rule = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [K]
        val g = Neg s :: gl
    in cases gl s (whenSet (hyp (s :: gl) s))
         (cut (bwd (lift g rule) (hyp g (Neg s))) whenProper) end
  and cut th k = use (suppose (gl_of th) (concl th) k) th
  fun leRefl gl a = use (allE (lift [] (Mktd1Reader.theorem "thm_subclass_implies_card_less_eq")) [a,a])
    (let val v = DefGen.fresh_var () in subI a a v (hyp (In (EVar v) a :: gl) (In (EVar v) a)) end)
  fun subRefl gl a =
    let val v = DefGen.fresh_var () in subI a a v (hyp (In (EVar v) a :: gl) (In (EVar v) a)) end
  fun subTrans ab bc =
    let val (a,_) = dest_sub (concl ab) and (_,c) = dest_sub (concl bc)
        val v = DefGen.fresh_var ()
        val g = In (EVar v) a :: gl_of (both ab bc)
        val m = hyp g (In (EVar v) a)
    in subI a c v (subE (lift g bc) (subE (lift g ab) m)) end
  fun leParts th = case concl th of
      EInject h => (case destHPSymClass2 "CardLessEq" h of SOME p => p | NONE => err "leParts")
    | _ => err "leParts"
  fun leTrans ab bc =
    let val (a,b) = leParts ab and (_,c) = leParts bc
        val g = gl_of (both ab bc)
    in use (use (allE (Mktd1Reader.theorem "thm_card_less_eq_transitive") [a,b,c]) (lift g ab)) (lift g bc) end
  fun leSub sub = let val (a,b) = dest_sub (concl sub)
    in use (allE (Mktd1Reader.theorem "thm_subclass_implies_card_less_eq") [a,b]) sub end
end
end;

structure CardinalMaps = struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  (* Injection of D into C given by a term, from
       range   : fn u => fn m => ..   with m : u in D          |- term u in C
       cancel  : fn u => fn v => fn mu => fn mv => fn same => ..       |- u = v *)
  fun injection base D C term range cancel =
    let fun name m = #1 (dest_in (concl m))
    in classInjectionGraph base D C term (fn m => range (name m) m)
         (fn mu => fn mv => fn same => cancel (name mu) (name mv) mu mv same) end
  (* setA : A set  ==>  {A} set *)
  fun singletonSet setA = use (allE (Mktd1Reader.theorem "thm_singleton_is_set") [(valOf (setPart (concl setA)))]) setA
end
end;
