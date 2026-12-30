(* program/mktds/mktds_set_induction.ML: members of classes, and induction on the elements of sets. Untrusted: every theorem is a value
   of MKTDSPedestal.thm. *)
use "mktds/mktds_proof_steps.ML";
structure MKTDSSetInduction =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    val w = V "w" val vw = Var w
  in
    (* ---- membership ---- *)
    (* t is a defined class {w | p}: from u in t to p[u/w], and back; back: prove gets the formula p[u/w] *)
    fun class_of t = let val def = unfold (body_variables t) t
                     in case definiens def of Node ("Class", [w], [p]) => (def, w, p) | _ => raise MKTDS "class_of" end
    fun out_of th = case concl th of
        Node ("In", _, [u, t]) => let val (def, w, p) = class_of t val v = fresh ()
                                  in impE (class_elim w p u) (swap (mem u (Var v)) v def th) end
      | _ => raise MKTDS "out_of"
    fun into_class (u, t) su prove = let val (def, w, p) = class_of t val v = fresh ()
                                     in swap (mem u (Var v)) v (sym def) (impEs (class_intro w p u) [su, prove (put [] u w p)]) end
    fun member_set th = case concl th of Node ("In", _, [u, t]) => impE (at [u, t] member_is_set) th | _ => raise MKTDS "member_set"
    fun element th = case concl th of Node (_, _, [u, _]) => u | _ => raise MKTDS "element"
    (* u in {w | p}, the class given by itself or by the name that a definition gives it *)
    fun out th = case concl th of
        Node ("In", _, [u, Node ("Class", [w], [p])]) => impE (class_elim w p u) th | _ => out_of th
    fun into (u, t) su prove = case t of
        Node ("Class", [w], [p]) => impEs (class_intro w p u) [su, prove (put [] u w p)] | _ => into_class (u, t) su prove
    fun below t u f = let val z = fresh () in close_def_with [z] (sub t u) (allInI z t (f (assume (mem (Var z) t)))) end
    fun by_sub hs h = allInE (open_def hs) h
    (* k is transitive: from c in k and d in c, d in k *)
    fun by_trans hk hc hd = by_sub (allInE (open_def hk) hc) hd
    fun transitive t f = let val z = fresh () in close_def_with [z] (trans_class t) (allInI z t (below (Var z) t (f (assume (mem (Var z) t))))) end

    (* ---- induction on the elements of sets ---- *)
    (* If a set is in c whenever all its elements are, then every set is in c: by regularity. *)
    val element_induction =
      let
        val step = all_set x (imp (sub vx vc) (mem vx vc))
        val (hs, sx, no) = (assume step, assume (set vx), assume (neg (mem vx vc)))
        val bad = class z (neg (mem vz vc))
        val x_bad = into (vx, bad) sx (fn _ => no)
        val minimal = impE (allE bad (axiom "regularity" none)) (exI (V "u") (mem (Var (V "u")) bad) vx x_bad)
        val absurd = obtain minimal (fn (u, hu) =>
          let
            val u = Var u
            val none_in = andE2 hu
            val v = fresh ()
            val inside = close_def_with [v] (sub u vc) (allInI v u
              (let val hv = assume (mem (Var v) u)
               in raa_not (mem (Var v) vc) (notE none_in (exI x (conj (mem vx u) (mem vx bad)) (Var v)
                    (andI2 hv (into (Var v, bad) (member_set hv) assume)))) end))
          in notE (out (andE1 hu)) (impE (allSetE hs (member_set (andE1 hu))) inside) end)
      in allI c (impI step (allSetI x (raa_not (mem vx vc) absurd))) end
    (* The same, where the parts of a set may lie deeper: x is in c if it is included in a transitive class w that is included in c. *)
    val part_induction =
      let
        val step = all_set x (all w (imps [trans_class vw, sub vx vw, sub vw vc] (mem vx vc)))
        val hs = assume step
        fun body z = ex w (conjs [trans_class vw, sub vw vc, mem z vw])
        val good = class z (body vz)
        fun enter h1 h2 h3 = case (concl h1, concl h3) of
            (Node (_, _, [u]), Node (_, _, [z, _])) => into (z, good) (member_set h3) (fn _ => exI w (conjs [trans_class vw, sub vw vc, mem z vw]) u (andIs [h1, h2, h3]))
          | _ => raise MKTDS "enter"
        fun used h f = obtain (out h) (fn (_, h) => let val [h1, h2, h3] = parts 3 h in f (h1, h2, h3) end)
        val good_trans = transitive good (fn hz => fn hy => used hz (fn (h1, h2, h3) => enter h1 h2 (by_trans h1 h3 hy)))
        val good_in = below good vc (fn hz => used hz (fn (_, h2, h3) => by_sub h2 h3))
        val sx = assume (set vx)
        val hx = assume (sub vx good)
        val x_in = impEs (at_with [sx] [vx, good] hs) [good_trans, hx, good_in]
        val larger = class z (disj (mem vz good) (eq vz vx))
        fun in_larger h = into (element h, larger) (member_set h) (by [h])
        val larger_trans = transitive larger (fn hz => fn hy => orE2 (out hz)
          (in_larger (by_trans good_trans (assume (mem (element hz) good)) hy))
          (in_larger (by_sub hx (move (mem (element hy)) (assume (eq (element hz) vx)) hy))))
        val larger_in = below larger vc (fn hz => orE2 (out hz) (by_sub good_in (assume (mem (element hz) good)))
          (move (fn u => mem u vc) (sym (assume (eq (element hz) vx))) x_in))
        val own = into (vx, larger) sx (by [refl vx])
        val every = impE (allE good element_induction) (allSetI x (impI (sub vx good) (enter larger_trans larger_in own)))
      in allI c (impI step (allSetI x (by_sub good_in (allSetE every sx)))) end
  end
end;
