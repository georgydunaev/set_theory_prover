(* Ordinal sums.  a + b = OrdIteration(successor map, a)(b), so
     a + b = a U U{Succ(a + c) | c in b},
   and every law below follows from the membership form
     z in a + b  <->  z in a \/ exists c. c in b /\ z = a + c
   by induction on ON, without a split into zero, successor and limit cases. *)
use "mktd1/library/ordinal_arithmetic_iteration.ML";
use "mktd1/theories/omega_ordinal.mktd1";
use "mktd1/theories/ordinal_iteration.mktd1";
structure OrdinalArithmeticKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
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

  fun contradiction bot goal = botE bot goal
  fun emptyMember m goal = botE (negE (lift (gl_of m) (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [subject m])) m) goal
  val zeroOn = andE1 (fwd (unf def_inductive_class_cert [on]) (Mktd1Reader.theorem "thm_ordinals_inductive"))
  val zeroSet = in_set zeroOn
  val thm_ordinal_subclass_of_member = DefGen.verify "thm_ordinal_subclass_of_member"
    (lawIf [va,vb,vc] (fn [a,b,c] => [Sub a b,In b c] | _ => err "law")
      (fn [a,b,c] => (fn [onA,onB,onC] => (fn [sub,m] =>
          byCases (trichotomy onA onB)
            (fn lt => into (inside (lift (gl_of lt) m) (lift (gl_of lt) onC)) lt)
            (fn eq => rw (eqSym eq) (In a c) (lift (gl_of eq) m))
            (fn gt => botE (absurdSelf (into (lift (gl_of gt) sub) gt)) (In a c))
        | _ => err "law") | _ => err "law") | _ => err "law"))
  val thm_ordinal_subclass_cases = DefGen.verify "thm_ordinal_subclass_cases"
    (lawIf [va,vb] (fn [a,b] => [Sub a b] | _ => err "law")
      (fn [a,b] => (fn [onA,onB] => (fn [sub] =>
          byCases (trichotomy onA onB)
            (fn lt => orI1 (Eq a b) lt)
            (fn eq => orI2 (In a b) eq)
            (fn gt => botE (absurdSelf (into (lift (gl_of gt) sub) gt)) (Or (In a b) (Eq a b)))
        | _ => err "law") | _ => err "law") | _ => err "law"))
  (* sub : a c= b, m : b in c, with a in ON, c in ON  ==>  a in c *)
  fun subIn onA onC sub m =
    let val g = longest [sub,m,onA,onC]
    in by thm_ordinal_subclass_of_member [onA,inOn (lift g m) onC,onC] [sub,m] end
  (* onA, onB, sub : a c= b  ==>  a in b \/ a = b, by cases *)
  fun subCases onA onB sub less equal =
    let val split = by thm_ordinal_subclass_cases [onA,onB] [sub]
        val g = gl_of split val (l,e) = dest_or (concl split)
    in orE split (less (hyp (l :: g) l)) (equal (hyp (e :: g) e)) end
  (* m : c in b, n : b in ON ==> c in ON; trans : c in d, d in b ==> c in b *)
  fun transIn m n onB = into (inside (lift (gl_of m) n) (lift (gl_of m) onB)) m
  fun comprehensive g A B there back = extensional g A B there back

  (* A definition {p | exists x. x in ON /\ p = (x, term x)} has the value term x at x. *)
  fun mapValue base cert args term setAt =
    let
      val (symbol,_) = dest_eq (concl (unf cert args))
      val {graph,value,...} = classFunctionGraph base on term setAt
      fun move (toMember,fromMember) m =
        let val p = subject m
            val parts = andE2 (fwd (fromMember p) m)
            val rule = toMember p
            val ex = #2 (dest_and (rhsOf rule))
        in choose parts (fn x => fn info => bwd rule (andI (lift (gl_of info) (in_set m)) (exI ex x info))) end
      val inSymbol = elem cert args and inGraph = kappa_iff graph
      val same = extensional base symbol graph (move (inGraph,inSymbol)) (move (inSymbol,inGraph))
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      val m = hyp (In x on :: base) (In x on)
    in allI xv (impI (rw (lift (In x on :: base) (eqSym same)) (Eq (app symbol x) (term x)) (value m))) end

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
  val thm_ordinal_successor_subclass = DefGen.verify "thm_ordinal_successor_subclass"
    (lawIf [vb,vc] (fn [b,c] => [In b c] | _ => err "law")
      (fn [b,c] => (fn [_,onC] => (fn [m] =>
          let val v = DefGen.fresh_var () val x = EVar v
              val g = In x (succ b) :: gl_of m
          in subI (succ b) c v (succCases b (hyp g (In x (succ b)))
               (fn l => transIn l m onC) (fn eq => rw (eqSym eq) (In x c) (lift (gl_of eq) m))) end
        | _ => err "law") | _ => err "law") | _ => err "law"))
  val thm_ordinal_successor_injective = DefGen.verify "thm_ordinal_successor_injective"
    (lawIf [va,vb] (fn [a,b] => [Eq (succ a) (succ b)] | _ => err "law")
      (fn [a,b] => (fn [onA,onB] => (fn [eq] =>
          let
            fun less onB lt eq = (* lt : a in b, eq : succ b = succ a ==> Bot *)
              let val (a,b) = dest_in (concl lt)
                  val m = rw (lift (gl_of lt) eq) (In b (succ a)) (selfInSucc (in_set (lift (gl_of lt) onB)))
              in succCases a m (fn l => absurdSelf (transIn l lt onB))
                               (fn e => absurdSelf (rw e (In a a) (lift (gl_of e) lt))) end
          in byCases (trichotomy onA onB) (fn lt => botE (less onB lt (eqSym eq)) (Eq a b)) (fn e => e)
               (fn gt => botE (less onA gt eq) (Eq a b)) end
        | _ => err "law") | _ => err "law") | _ => err "law"))
  (* m : b in c, onC ==> succ b c= c, so succ b in ON *)
  fun succSub m onC = by thm_ordinal_successor_subclass [inOn m (lift (gl_of m) onC),onC] [m]
  (* a in ON, b in ON, a in b ==> succ a in succ b *)
  fun succCongruence eq =   (* a = b ==> succ a = succ b *)
    let val (a,b) = dest_eq (concl eq) in rw eq (Eq (succ a) (succ b)) (eqRefl (gl_of eq) (succ a)) end
end
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  open OrdinalArithmeticKit
in
  val eOrdinalSuccessorMap = classSymbol ("OrdSuccessorMap",[])
  fun ordSum (a,b) = classSymbol ("OrdSum",[a,b])
  val def_ordinal_successor_map_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_successor_map", params = [], extra_bound = [vx,vp],
    lhs = fn [] => eOrdinalSuccessorMap | _ => raise (excErr "OrdSuccessorMap arity"),
    rhs = fn [] => (fn [x,p] => CKappa (ClassBound p (Ex x (And (In (EVar x) on)
        (Eq (EVar p) (pr (EVar x,ord_succ_of (EVar x)))))))
      | _ => raise (excErr "OrdSuccessorMap binders"))
      | _ => raise (excErr "OrdSuccessorMap arguments") }
  val _ = EqSubst.expand_on_unfold def_ordinal_successor_map_cert
  val def_ordinal_sum_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_sum", params = [va,vb], extra_bound = [],
    lhs = fn [a,b] => ordSum (a,b) | _ => raise (excErr "OrdSum arity"),
    rhs = fn [a,b] => (fn [] => app (iteration (eOrdinalSuccessorMap,a)) b
      | _ => raise (excErr "OrdSum binders")) | _ => raise (excErr "OrdSum arguments") }
end;

(* Values of any iteration: closure in ON, and the membership form. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  open OrdinalArithmeticKit
  val sv = DefGen.fresh_var () and av = DefGen.fresh_var ()
  val S = EVar sv and a = EVar av
  val xv = vx
  val closedS = Fa xv (Impl (In (EVar xv) on) (In (app S (EVar xv)) on))
  val J = iteration (S,a)
  val gA = [In a on]
  val g = closedS :: gA
  val onA = hyp g (In a on)
  val core = solutionFacts (use (allE (Mktd1Reader.theorem "thm_ordinal_iteration_solution") [S,a]) (in_set onA))
  fun sOn m = use (allE (lift (gl_of m) (hyp g closedS)) [subject m]) m
  val tv = DefGen.fresh_var ()
  fun step onB earlier =
    let val eq = equationAt core onB
        val gb = gl_of onB
        val (b,_) = dest_in (concl onB)
        val K = familyOf eq
        val kv = DefGen.fresh_var ()
        val k = EVar kv
        val mk = hyp (In k K :: gb) (In k K)
        val inOnK = subI K on kv (choose (andE2 (fwd (kappa_iff K k) mk)) (fn c => fn info =>
          rw (eqSym (andE2 info)) (In k on) (sOn (earlier (andE1 info)))))
        val setK = famSet K (S,J) b (in_set onB)
        val unionOn = use (allE (Mktd1Reader.theorem "lem_union_of_ordinal_set_in_on") [K]) (andI setK inOnK)
        val total = use (allE (Mktd1Reader.theorem "lem_ordinal_binary_union") [a,cup K]) (both onA unionOn)
    in rw (eqSym eq) (In (app J b) on) total end
  val closed = ordinalInduction g tv (fn t => In (app J t) on) step
in
  (* forall S a. a in ON --> (forall x. x in ON --> S(x) in ON) --> forall b. b in ON --> OrdIteration(S,a)(b) in ON *)
  val thm_ordinal_iteration_in_on = DefGen.verify "thm_ordinal_iteration_in_on"
    (renamed [vS,va] (allI sv (allI av (impI (impI (allI vb (allE closed [EVar vb])))))))
end;

(* The sum: closure in ON and its members. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalIterationLaws
  open OrdinalArithmeticKit
  val mapValueAt = mapValue [] def_ordinal_successor_map_cert [] succ (fn m => in_set (succOn m))
  val S = eOrdinalSuccessorMap
  val value = DefGen.verify "lem_ordinal_successor_map_value" (renamed [vx] mapValueAt)
  fun valueAt m = use (allE value [subject m]) m
  val mapOn =
    let val xv = DefGen.fresh_var () val x = EVar xv val m = hyp [In x on] (In x on)
    in renamed [vx] (allI xv (impI (rw (eqSym (valueAt m)) (In (app S x) on) (succOn m)))) end
  fun sumDef a b = unf def_ordinal_sum_cert [a,b]
  val sumOn = law [va,vb] (fn [a,b] => fn [ma,mb] =>
    let val closed = use (use (allE thm_ordinal_iteration_in_on [S,a]) ma) (lift (gl_of ma) mapOn)
    in rw (eqSym (lift (gl_of ma) (sumDef a b))) (In (ordSum (a,b)) on) (use (allE closed [b]) mb) end | _ => err "law" | _ => err "law")
  val thm_ordinal_sum_in_on = DefGen.verify "thm_ordinal_sum_in_on" sumOn
  fun sumIn ma mb = by thm_ordinal_sum_in_on [ma,mb] []

  fun recursion ma mb =   (* a + b = a U U{OrdSuccessorMap(J(c)) | c in b} *)
    let val a = subject ma and b = subject mb
        val core = solutionFacts (use (allE (Mktd1Reader.theorem "thm_ordinal_iteration_solution") [S,a]) (in_set ma))
    in equationAt core mb end
  (* z in J(b) --> z in a \/ exists c. c in b /\ z = a + c *)
  fun claim a b z cv = Or (In z a) (Ex cv (And (In (EVar cv) b) (Eq z (ordSum (a,EVar cv)))))
  val members = law [va,vb] (fn [a,b] => fn [ma,mb] =>
    let
      val g = gl_of ma
      val J = iteration (S,a)
      fun asSum t = lift g (sumDef a t)
      val bv = DefGen.fresh_var ()
      fun wantedAt t = Fa vz (Impl (In (EVar vz) (ordSum (a,t))) (claim a t (EVar vz) vc))
      fun step onB earlier =
        let val (t,_) = dest_in (concl onB)
            val gb = gl_of onB
            val eq = recursion (lift gb ma) onB
            val K = familyOf eq
        in generalize vz (fn z =>
          let val gz = In z (ordSum (a,t)) :: gb
              val m = hyp gz (In z (ordSum (a,t)))
              val m' = rw (lift gz eq) (In z (binCup (a,cup K))) (rw (lift gz (asSum t)) (In z (app J t)) m)
              val goal = claim a t z vc
              val (za,ex) = dest_or goal
          in impI (binCases (a,cup K) m' (fn l => orI1 ex l) (fn r =>
               famElim K (S,J) r (fn c => fn cIn => fn zIn => fn _ =>
                 let val gg = gl_of zIn
                     val cIn = lift gg cIn
                     val cOn = transIn cIn (lift gg onB) (lift gg onB) handle _ => inOn cIn (lift gg onB)
                     val sOn = sumIn (lift gg ma) cOn
                     val z2 = rw (lift gg (eqSym (asSum c))) (In z (app S (ordSum (a,c)))) zIn
                     val z3 = rw (valueAt sOn) (In z (succ (ordSum (a,c)))) z2
                 in succCases (ordSum (a,c)) z3
                      (fn old =>
                        let val go = gl_of old
                            val ih = use (allE (earlier (lift go cIn)) [z]) old
                            val (l,e) = dest_or (concl ih)
                        in orE ih (orI1 ex (hyp (l::go) l))
                             (choose (hyp (e::go) e) (fn d => fn info =>
                               orI2 za (exI ex d (andI (transIn (andE1 info) (lift (gl_of info) cIn) (lift (gl_of info) onB))
                                                       (andE2 info))))) end)
                      (fn same => orI2 za (exI ex c (andI (lift (gl_of same) cIn) same))) end))) end) end
      val all = ordinalInduction g bv wantedAt step
      val there = allE (use (allE all [b]) mb) []
      val eq = recursion ma mb
      val K = familyOf eq
    in generalize vz (fn z =>
      let
        val goal = claim a b z vc
        val sum = ordSum (a,b)
        fun back m = rw (lift (gl_of m) (eqSym (asSum b))) (In z sum)
                        (rw (lift (gl_of m) (eqSym eq)) (In z (app J b)) m)
        val gg = goal :: g
        val h = hyp gg goal
        val (za,ex) = dest_or goal
        val right = choose (hyp (ex::gg) ex) (fn c => fn info =>
          let val gi = gl_of info
              val cIn = andE1 info
              val sOn = sumIn (lift gi ma) (inOn cIn (lift gi mb))
              val t = ordSum (a,c)
              val z1 = selfInSucc (in_set sOn)
              val z2 = rw (eqSym (valueAt sOn)) (In t (app S t)) z1
              val z3 = rw (lift gi (asSum c)) (In t (app S (app J c))) z2
              val st = rw (lift gi (asSum c)) (Set (app S (app J c)))
                          (rw (eqSym (valueAt sOn)) (Set (app S t)) (in_set (succOn sOn)))
              val z4 = inRight a (famIntro K (S,J) cIn z3 st)
          in back (rw (eqSym (andE2 info)) (In z (binCup (a,cup K))) z4) end)
        val from = orE h (back (inLeft (cup K) (hyp (za::gg) za))) right
      in DefGen.iff_intro (allE there [z]) (impI from) end) end | _ => err "law" | _ => err "law")
in
  val lem_ordinal_successor_map_value = value
  val thm_ordinal_sum_in_on = thm_ordinal_sum_in_on
  (* z in a + b <-> z in a \/ exists c. c in b /\ z = a + c *)
  val thm_ordinal_sum_members = DefGen.verify "thm_ordinal_sum_members" members
end;
