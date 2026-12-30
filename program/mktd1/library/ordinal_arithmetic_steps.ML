(* Steps about ordinals for the library files that are written in SML: laws with premises x in ON, the order of ON, induction
   on omega. The laws themselves are in the theory files named below. *)
use "mktd1/library/ordinal_operations.ML";
use "mktd1/theories/omega_ordinal.mktd1";
use "mktd1/theories/ordinal_order.mktd1";
use "mktd1/theories/ordinal_products.mktd1";
structure OrdinalArithmeticKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  fun inOnF t = In t on
  fun subject m = #1 (dest_in (concl m))
  fun longest ths = List.foldl (fn (t,g) => if length (gl_of t) > length g then gl_of t else g) [] ths
  (* Conjunction of facts whose contexts are suffixes of one another, nested to the left. *)
  fun conjAll [] = err "no facts"
    | conjAll ths =
        let val g = longest ths
            val (t::ts) = map (lift g) ths
        in List.foldl (fn (x,acc) => andI acc x) t ts end
  fun conjFm [] = err "no hypotheses"
    | conjFm (f::fs) = List.foldl (fn (x,acc) => And acc x) f fs
  (* lawIf names extra proof:  forall names. (x1 in ON /\ ... ) --> extra1 --> ... --> goal,
     proof receives the variables, the facts xi in ON and the extra facts. *)
  fun lawOver domain names extra proof =
    let
      val vs = map (fn _ => DefGen.fresh_var ()) names
      val xs = map EVar vs
      val h = conjFm (map (fn x => In x domain) xs)
      val extras = extra xs
      val g = List.foldl (op ::) [h] extras
      fun split 1 th = [th]
        | split n th = split (n-1) (andE1 th) @ [andE2 th]
      val facts = split (length xs) (hyp g h)
      val th = proof xs facts (map (hyp g) extras)
      val closed = List.foldl (fn (_,t) => impI t) (impI th) extras
    in renamed names (List.foldr (fn (v,t) => allI v t) closed vs) end
  fun lawIf names extra proof = lawOver on names extra proof
  fun law names proof = lawIf names (fn _ => []) (fn xs => fn ms => fn _ => proof xs ms)
  (* Use such a law: ms are the facts xi in ON, extras the further premises. *)
  fun by th ms extras =
    let val g = longest (ms @ extras)
        val start = use (allE th (map subject ms)) (lift g (conjAll ms))
    in List.foldl (fn (e,t) => use t (lift g e)) start extras end

  fun emptyMember m goal = botE (negE (lift (gl_of m) (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [subject m])) m) goal
  val zeroOn = andE1 (fwd (unf def_inductive_class_cert [on]) (Mktd1Reader.theorem "thm_ordinals_inductive"))
  val zeroSet = in_set zeroOn
  (* sub : a c= b, m : b in c, with a in ON, c in ON  ==>  a in c *)
  fun subIn onA onC sub m =
    let val g = longest [sub,m,onA,onC]
    in by (Mktd1Reader.theorem "thm_ordinal_subclass_of_member") [onA,inOn (lift g m) onC,onC] [sub,m] end
  (* onA, onB, sub : a c= b  ==>  a in b \/ a = b, by cases *)
  fun subCases onA onB sub less equal =
    let val split = by (Mktd1Reader.theorem "thm_ordinal_subclass_cases") [onA,onB] [sub]
        val g = gl_of split val (l,e) = dest_or (concl split)
    in orE split (less (hyp (l :: g) l)) (equal (hyp (e :: g) e)) end
  (* Induction on omega: zero : base |- phi(0),  step m ih : phi(succ n) from m : n in omega, ih : phi(n). *)
  fun omegaInduction base resultVar property zero step =
    let
      val qv = DefGen.fresh_var ()
      val Q = CKappa (ClassBound qv (And (In (EVar qv) om) (property (EVar qv))))
      val omInd = fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")
      val zeroOm = andE1 omInd and succOm = andE2 omInd
      val zeroQ = lift base (in_set zeroOm)
      val start = bwd (kappa_iff Q emp) (andI zeroQ (andI (lift base zeroOm) zero))
      val ind = unf def_inductive_class_cert [Q]
      val (nv,_) = dest_fora (#2 (dest_and (rhsOf ind)))
      val next = generalize nv (fn n =>
        let val g = In n Q :: base
            val parts = andE2 (fwd (kappa_iff Q n) (hyp g (In n Q)))
            val sOm = use (allE succOm [n]) (andE1 parts)
        in impI (bwd (kappa_iff Q (succ n)) (andI (in_set sOm) (andI sOm (step (andE1 parts) (andE2 parts))))) end)
      val inductive = bwd ind (andI start next)
      val t = EVar resultVar
      val g = In t om :: base
      val all = fwd (unf def_omega_cert [t]) (hyp g (In t om))
      val inQ = use (allE all [Q]) (lift g inductive)
    in allI resultVar (impI (andE2 (andE2 (fwd (kappa_iff Q t) inQ)))) end
  val omInductive = fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")
  val zeroOm = andE1 omInductive
  fun succOm m = use (allE (andE2 omInductive) [subject m]) m
  val omOn = (Mktd1Reader.theorem "thm_omega_in_ordinals")
  fun omToOn m = inOn m (lift (gl_of m) omOn)
  fun omIn m n = into (inside (lift (gl_of m) n) (lift (gl_of m) omOn)) m  (* m : c in n, n : n in omega *)
  (* m : b in c, onC ==> succ b c= c, so succ b in ON *)
  fun succSub m onC = by (Mktd1Reader.theorem "thm_ordinal_successor_subclass") [inOn m (lift (gl_of m) onC),onC] [m]
  val one = succ emp
  (* cIn : c in b, rIn : r in a ==> (a * c) + r in a * b *)
  fun prodMember ma mb cIn rIn =
    let val g = longest [ma,mb,cIn,rIn] val cIn = lift g cIn and rIn = lift g rIn
    in by (Mktd1Reader.theorem "thm_ordinal_product_member")
         [ma,mb,inOn cIn (lift g mb),inOn rIn (lift g ma)] [cIn,rIn] end
end
end;
