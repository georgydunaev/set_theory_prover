(* program/mktds/mktds_proof_steps.ML: the proof steps and the terms that many libraries of coded theories use. Untrusted: every theorem is a
   value of MKTDSPedestal.thm.

   A step that a second library needs is moved here, not copied. The steps are grouped by what they are about: Terms builds terms and formulas,
   Rewriting replaces equals by equals, Cases takes "or", "some" and "and" apart. MKTDSSteps opens all groups. *)
use "mktds/mktds_proof_codes.ML";
structure MKTDSSteps =
struct
  local open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes in
    structure Terms =
    struct
      fun not_free x c = sy "NotFreeIn" [x, c]
      fun value f a = sy "value" [f, a]
      fun instance e c t = sy "isInstance" [e, c, t]
      fun trans_class k = sy "isTransClass" [k]
      fun bit0 t = sy "bit0" [t]
      fun bit1 t = sy "bit1" [t]
      fun code_const y = sy "code_const" [y]
      (* these two are defined in mktds_arithmetic_truth.ML *)
      fun holds c s = sy "holds" [c, s]
      fun decided c s = sy "decided" [c, s]
      fun ors ps = Node ("Or", [], ps)
      fun exs xs p = List.foldr (fn (x, p) => ex x p) p xs
      (* the least class r with closed(r), and that u is in r *)
      fun least closed = class x (all r (imp (sy closed [vr]) (mem vx vr)))
      fun inr u = mem u vr
      (* the members of p1 and (p2 and ... pn) *)
      fun conjuncts p = case p of Node ("And", _, [p, q]) => p :: conjuncts q | _ => [p]
      (* t and s of s = t, also q and p of p --> q and of p <-> q *)
      fun right_side th = case concl th of Node (_, _, [_, t]) => t | _ => raise MKTDS "right_side"
      fun left_side th = case concl th of Node (_, _, [s, _]) => s | _ => raise MKTDS "left_side"
      fun set_name th = case concl th of Node (_, _, [u]) => u | _ => raise MKTDS "set_name"         (* u of |- isSet u *)
    end

    structure Rewriting =
    struct
      (* e: |- s = t.  From p[s/z] to p[t/z], for a formula p with the variable z *)
      fun swap p z e th = impE (replace z p e) th
      (* the same for a function f from terms to formulas: from f s to f t *)
      fun move f e th = let val z = fresh () in swap (f (Var z)) z e th end
      (* |- f s = f t *)
      fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
      (* |- t = u from  h: z in t |- z in u  and the converse *)
      fun same_class t u f g =
        let
          val b = V "@e"
          fun way (t, u, f) = let val z = fresh () val h = mem (Var z) t in allI b (allE (Var b) (allI z (impI h (f (assume h))))) end
        in impEs (at [t, u] extensional) [way (t, u, f), way (u, t, g)] end
      fun symmetric_iff i = iffI (iffE2 i) (iffE1 i)
    end

    structure Cases =
    struct
      val set_ = assume o set
      fun prove xs hs th = allIs xs (impIs hs th)
      fun two_cases p yes no = orE2 (by [] (disj p (neg p))) (yes (assume p)) (no (assume (neg p)))
      (* from "some x. p and q" or "some x in t. p": k gets the two facts about x *)
      fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
      (* |- goal, a disjunction, from a proof of its member i *)
      fun choose i prove goal = case goal of
          Node ("Or", _, ps) => into i ps (prove (List.nth (ps, i - 1))) | _ => raise MKTDS "choose"
      (* |- goal from facts, with the witnesses ws of its outer quantifiers "for some" *)
      fun give facts ws goal = case (goal, ws) of
          (Node ("Ex", [y], [p]), w :: ws) => exI y p w (give facts ws (put [] w y p))
        | (Node ("ExIn", [y], [t, p]), w :: ws) => exInI y p (by facts (mem w t)) (give facts ws (put [] w y p))
        | _ => by facts goal
    end
    open Terms Rewriting Cases
  end
end;
