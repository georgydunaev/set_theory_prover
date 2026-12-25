(* Derivations on codes, GitLab #8264 (plan 10, step 3).

   ContextMemberPairs       the pairs <p,g> with the formula code p in the list g,
   ContextInclusion(g,h)    every formula code in the list g is in the list h.
   [WHY] Contexts are lists, and the structural rules of the kernel may add, repeat and reorder their formulas. One rule of
   Prf_T by ContextInclusion covers them all, so no rule speaks of the place of a formula in its context. *)
structure SyntaxDerivationKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit
in
  val contextMemberPairs = classConstant "ContextMemberPairs"
  fun contextMemberClosed W = EInject (HP (TpSymbol ("ContextMemberClosed",false,[lo W])))
  fun contextInclusion (g,h) = EInject (HP (TpSymbol ("ContextInclusion",false,[lo g,lo h])))
  fun inContext p g = In (kpair (p,g)) contextMemberPairs
  val contextMemberRules : rule list =
    [{letters = 2,
      premises = fn ts => [Fact (In (hd ts) formulaCodes),Fact (In (List.nth (ts,1)) contextCodes)],
      result = fn ts => kpair (hd ts,kpair (hd ts,List.nth (ts,1)))},
     {letters = 3,
      premises = fn ts => [Fact (In (hd ts) formulaCodes),Fact (In (List.nth (ts,1)) formulaCodes),
                           Fact (In (List.nth (ts,2)) contextCodes),Member (kpair (hd ts,List.nth (ts,2)))],
      result = fn ts => kpair (hd ts,kpair (List.nth (ts,1),List.nth (ts,2)))}]
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val vR = vari "R" and vz = vari "z" and vp = vari "p" and vg = vari "g" and vh = vari "h"
in
  val def_context_member_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_context_member_closed", params = [vR], extra_bound = List.take (letterNames,3),
    lhs = fn [W] => contextMemberClosed W | _ => err "ContextMemberClosed arity",
    rhs = fn [W] => (fn names => closedFormula names contextMemberRules W) | _ => err "ContextMemberClosed argument"
  }
  val def_context_member_pairs_cert = KernelDefinitions.new_class_definition {
    name = "def_context_member_pairs", params = [], extra_bound = [vz,vR],
    lhs = fn [] => contextMemberPairs | _ => err "ContextMemberPairs arity",
    rhs = fn [] => (fn [z,W] => CKappa (ClassBound z (Fa W (Impl (contextMemberClosed (EVar W)) (In (EVar z) (EVar W)))))
                     | _ => err "ContextMemberPairs binders") | _ => err "ContextMemberPairs argument"
  }
  val def_context_inclusion_cert = KernelDefinitions.new_pred_definition {
    name = "def_context_inclusion", params = [vg,vh], extra_bound = [vp],
    lhs = fn [g,h] => contextInclusion (g,h) | _ => err "ContextInclusion arity",
    rhs = fn [g,h] => (fn [p] => Fa p (Impl (And (In (EVar p) formulaCodes) (inContext (EVar p) g)) (inContext (EVar p) h))
                        | _ => err "ContextInclusion binder") | _ => err "ContextInclusion arguments"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val vR = vari "R" and vg = vari "g" and vh = vari "h" and vk = vari "k" and vq = vari "q"
  val pairSet = EqSubst.freshen lem_kuratowski_pair_set
  fun pairOf sa sb = use (allE pairSet [valOf (setPart (concl sa)),valOf (setPart (concl sb))]) (both sa sb)
  fun closedIff W = unf def_context_member_closed_cert [W]
  val elemIff = elem def_context_member_pairs_cert []
  fun inclusion (g,h) = unf def_context_inclusion_cert [g,h]
  (* the inclusion from: for each p, from "p is a formula code in g", p is in h *)
  fun inclusionI gl (g,h) prove =
    let val v = DefGen.fresh_var () val p = EVar v
        val body = suppose gl (And (In p formulaCodes) (inContext p g)) prove
        val (x,_) = dest_fora (rhsOf (inclusion (g,h)))
    in bwd (inclusion (g,h)) (allI x (allE (allI v body) [EVar x])) end
  (* m : p a formula code in g ==> p in h *)
  fun included i m =
    let val p = #1 (dest_in (concl (andE1 m))) in use (allE (at i m) [p]) m end
in
  val thm_context_member_pairs_closed = DefGen.verify "thm_context_member_pairs_closed"
    (leastClosed (List.take (letterNames,3)) contextMemberRules (contextMemberClosed,closedIff,elemIff,contextMemberPairs,vR)
      (fn i => fn _ => fn facts =>
        let fun s k = in_set (List.nth (facts,k))
        in if i = 0 then pairOf (s 0) (pairOf (s 0) (s 1)) else pairOf (s 0) (pairOf (s 1) (s 2)) end))

  val thm_context_member_pairs_induction = law1 "thm_context_member_pairs_induction" vR (fn W =>
    suppose [] (contextMemberClosed W) (leastInduction elemIff contextMemberPairs W))

  val thm_context_inclusion_reflexive = law1 "thm_context_inclusion_reflexive" vg (fn g =>
    inclusionI [] (g,g) andE2)

  val thm_context_inclusion_transitive = law3 "thm_context_inclusion_transitive" (vg,vh,vk) (fn g => fn h => fn k =>
    suppose [] (And (contextInclusion (g,h)) (contextInclusion (h,k))) (fn a =>
      inclusionI (gl_of a) (g,k) (fn m =>
        included (fwd (inclusion (h,k)) (andE2 a)) (andI (andE1 m) (included (fwd (inclusion (g,h)) (andE1 a)) m)))))

  (* adding a formula in front *)
  val thm_context_inclusion_cons = law2 "thm_context_inclusion_cons" (vq,vg) (fn q => fn g =>
    suppose [] (And (In q formulaCodes) (In g contextCodes)) (fn a =>
      inclusionI (gl_of a) (g,kpair (q,g)) (fn m =>
        apply contextMemberRules closedIff thm_context_member_pairs_closed contextMemberPairs 1
          [#1 (dest_in (concl (andE1 m))),q,g] [andE1 m,at (andE1 a) m,at (andE2 a) m,andE2 m])))
end;

(* [WHY] As in syntax_codes.ML: Prov_T is to be a formula of T, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_context_member_pairs_closed,thm_context_member_pairs_induction,thm_context_inclusion_reflexive,
   thm_context_inclusion_transitive,thm_context_inclusion_cons];

fun context_member_closed_def_entry_fm () = KernelDefinitions.def_formula def_context_member_closed_cert;
fun context_member_pairs_def_entry_fm () = KernelDefinitions.def_formula def_context_member_pairs_cert;
fun context_inclusion_def_entry_fm () = KernelDefinitions.def_formula def_context_inclusion_cert;
