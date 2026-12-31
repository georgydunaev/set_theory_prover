(* program/mktds/mktds_schemes.ML: a theorem scheme that uses a theorem scheme, with the side conditions of the used one derived
   from its own. Untrusted: a result is a theorem of the pedestal of MKTDS.

   [WHY] The pedestal removes a condition from a theorem only if the condition has no metavariable (discharge). But its
   rules add no condition that follows from those already there. So the instance is not made from the finished theorem:
   the proof of the used scheme is run again, for the instance, with the conditions of the using scheme given from the start. *)
use "mktds/mktds_print.ML";
use "mktds/mktds_reasons.ML";
structure MKTDSSchemes =
struct
  local
    open MKTDSLanguage
    structure K = MKTDSPedestal
    structure D = MKTDSDeduction
  in
    (* the conditions given and the assignment of a new run; NONE: the proof as it was written *)
    type run = (cond list * assignment) option
    (* a theorem and its proof, which can be run again *)
    datatype proof = Proof of K.thm * (run -> K.thm)
    fun theorem (Proof (th, _)) = th
    local
      fun step f = Proof (f NONE, f)
      fun th NONE (Proof (t, _)) = t | th r (Proof (_, f)) = f r
      fun ex NONE e = e | ex (SOME (known, a)) e = evaluate known (assign a e)
      fun vr NONE x = x | vr (SOME (_, a)) x = assign_var a x
      fun given NONE t = t | given (SOME (known, _)) t = K.with_conditions known t
      fun one rule p = step (fn r => rule (th r p))
      fun two rule p q = step (fn r => rule (th r p) (th r q))
      (* first a then b *)
      fun compose (a : assignment) (b : assignment) : assignment =
        {vars = List.map (fn (m, x) => (m, assign_var b x)) (#vars a) @ #vars b,
         exprs = List.map (fn (m, e) => (m, evaluate [] (assign b e))) (#exprs a) @ #exprs b}
      (* [WHY] axiom decides its condition, t free for x in p, without the conditions given. For t = x it holds, and allE
         puts t under the conditions given. *)
      fun comprehension name x p t r =
        case r of
          NONE => K.axiom name {vars = [("x", x)], exprs = [("P", p), ("T", t)]}
        | SOME _ =>
            let
              val (x, p, t) = (vr r x, ex r p, ex r t)
            in K.allE t (K.allI x (given r (K.axiom name {vars = [("x", x)], exprs = [("P", p), ("T", Var x)]}))) end
      (* the parts of conditions, by which the pedestal decides others *)
      fun parts cs =
        let
          val (apart, others) = List.partition (fn Distinct _ => true | _ => false) cs
          fun add (c, ds) = ds @ List.filter (fn d => not (member d ds)) (rest ds c)
        in List.foldl add (List.foldl add [] apart) others end
      (* the theorem, if its conditions are among those given *)
      fun only known t =
        case List.filter (fn c => not (member c known)) (K.conds t) of
          [] => t
        | cs => raise MKTDS ("not derived from the conditions given: " ^
                  String.concatWith "; " (List.map MKTDSPrint.condition cs))
    in
      (* ---- the rules of the pedestal, for proofs ---- *)
      fun assume p = step (fn r => given r (K.assume (ex r p)))
      fun impI p q = step (fn r => K.impI (ex r p) (th r q))
      fun notI p q = step (fn r => K.notI (ex r p) (th r q))
      fun andI ps = step (fn r => K.andI (List.map (th r) ps))
      fun andE i = one (K.andE i)
      fun orI i others p = step (fn r => K.orI i (List.map (ex r) others) (th r p))
      fun orE c p cases = step (fn r => K.orE (ex r c) (th r p) (List.map (th r) cases))
      (* for two members, as in MKTDSDeduction *)
      fun andI2 p q = andI [p, q]
      val (andE1, andE2) = (andE 1, andE 2)
      fun orI1 q p = orI 1 [q] p
      fun orI2 p q = orI 2 [p] q
      fun allI x p = step (fn r => K.allI (vr r x) (th r p))
      fun allSetI x p = step (fn r => K.allSetI (vr r x) (th r p))
      fun allE t p = step (fn r => K.allE (ex r t) (th r p))
      fun allInI x a p = step (fn r => K.allInI (vr r x) (ex r a) (th r p))
      fun exI x p t q = step (fn r => K.exI (vr r x) (ex r p) (ex r t) (th r q))
      fun exInI x p q s = step (fn r => K.exInI (vr r x) (ex r p) (th r q) (th r s))
      fun exUniqueI x p t q s = step (fn r => K.exUniqueI (vr r x) (ex r p) (ex r t) (th r q) (th r s))
      fun exUniqueE2 s t p q u = step (fn r => K.exUniqueE2 (ex r s) (ex r t) (th r p) (th r q) (th r u))
      val (impE, notE, iffI, exE, allSetE, allInE, exInE) =
        (two K.impE, two K.notE, two K.iffI, two K.exE, two K.allSetE, two K.allInE, two K.exInE)
      val (iffE1, iffE2, exUniqueE1) = (one K.iffE1, one K.iffE2, one K.exUniqueE1)
      fun definition s xs = step (fn r => given r (K.definition s (List.map (vr r) xs)))
      fun axiom s a = step (fn r => given r (K.axiom s (case r of NONE => a | SOME (_, b) => compose a b)))
      fun class_elim x p t = step (comprehension "comprehension_elim" x p t)
      fun class_intro x p t = step (comprehension "comprehension_intro" x p t)
      fun impEs p qs = List.foldl (fn (q, p) => impE p q) p qs
      (* a theorem of the pedestal without a proof here; the conditions of its instances stay *)
      fun known_theorem t = step (fn r => case r of NONE => t | SOME (_, a) => given r (K.instantiate a t))
      (* what MKTDSReasons finds; a new run searches again, for the instance. known: the conditions of the proof itself *)
      fun conditions_of known r = case r of NONE => known | SOME (now, _) => now
      (* the goal from the facts ps, by a search such as MKTDSReasons.by; it gets the conditions too *)
      fun searched search known opening ps goal =
        step (fn r => search {known = conditions_of known r, opening = opening} (List.map (th r) ps) (ex r goal))
      val reason = searched MKTDSReasons.by
      fun specialize known ts p =
        step (fn r => MKTDSReasons.specialize (K.with_conditions (conditions_of known r)) (List.map (Option.map (ex r)) ts) (th r p))
      (* a condition of the proof itself; in a new run it must follow from those given *)
      fun with_conditions cs p = step (fn r => case r of
          NONE => K.with_conditions cs (th r p)
        | SOME (known, a) => K.with_conditions (List.concat (List.map (rest known o assign_cond a) cs)) (th r p))

      (* ---- the use of a scheme in a scheme ----
         instance known a s: the instance a of the scheme s under the conditions known, those of the using scheme. The result has
         these conditions, in their parts, and no other. MKTDS is raised if a condition of the proof does not follow. *)
      fun instance known a s =
        let
          fun run given_now b =
            let
              val cs = parts (List.map (assign_cond b) known)
              val all = given_now @ List.concat (List.map (fn c => if member c given_now then [] else rest given_now c) cs)
            in only all (th (SOME (all, compose a b)) s) end
        in Proof (run [] D.none, fn NONE => run [] D.none | SOME (now, b) => run now b) end
    end
  end
end;
