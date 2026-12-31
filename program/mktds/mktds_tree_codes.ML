(* program/mktds/mktds_tree_codes.ML: a term of PA for the number of a tree. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   For a function f of trees, such as code_imp, number_f is the same function of numbers, as a term of PA: if c and d are numbers of a and b,
   number_code_imp(c, d) is a number of code_imp(a, b). *)
use "mktds/mktds_arithmetic_formulas.ML";
use "mktds/mktds_tree_order.ML";
structure MKTDSTreeCodes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure F = MKTDSArithmeticFormulas
    structure W = MKTDSArithmeticValues
    val [k, t] = List.map V ["k", "t"]
    val [vk, vt] = List.map Var [k, t]
    open E.Numbers
    val (trees, has) = (M.trees, M.has)
  in
    (* isNumberOf(c, t): the closed term c has the number of the tree t as its value *)
    val () = define_form ("isNumberOf", ["c", "t"], conjs [mem vt trees, mem vc closed_terms, ex_in k numerals (conj (has vt vk) (is vc vk))])
    fun is_number c t = sy "isNumberOf" [c, t]
    fun number_parts h = let val [ht, hc, th] = parts 3 (open_def_with [fresh ()] h) in (ht, hc, th) end
    (* from |- t in trees, |- c in closed_terms, |- k in numerals, |- has t k and |- PA proves c = k *)
    fun number_by (ht, hc, hk, h, e) = let val (c, t, k) = (A.element hc, A.element ht, fresh ()) val vk = Var k
      in close_def_with [k] (is_number c t) (andIs [ht, hc, exInI k (conj (has t vk) (is c vk)) hk (andI2 h e)]) end
    (* use gets |- k in numerals, |- has t k and |- PA proves c = k *)
    fun with_value h use = members (#3 (number_parts h), fn (hk, th) => use (hk, andE1 th, andE2 th))
    (* a numeral that is the number of a tree *)
    fun numeral_number (hk, h, ht) = let val hc = E.closed_numeral hk in number_by (ht, hc, hk, h, L.reflexive [hc] (A.element hk)) end
    val equal_terms_number =          (* a closed term d that PA proves equal to a number c of t is a number of t *)
      let val (h, hd_) = (assume (is_number vc vt), assume (mem vd closed_terms))
          val e = assume (is vd vc)
      in allIs [c, d, t] (impIs [concl h, concl hd_, concl e] (with_value h (fn (hk, h1, e1) =>
           number_by (#1 (number_parts h), hd_, hk, h1, L.chain [hd_, #2 (number_parts h), E.closed_numeral hk] [e, e1])))) end
    fun moved_number hd_ e h = case concl h of
        Node (_, _, [c, t]) => impEs (at_with [] [c, A.element hd_, t] equal_terms_number) [h, hd_, e] | _ => raise MKTDS "moved_number"
    val number_zero = numeral_number O.number_0
    val number_one = numeral_number O.number_1
    val number_pair =
      let
        val (h1, h2) = (assume (is_number vc va), assume (is_number vd vb))
        val ((ta, cc, _), (tb, cd, _)) = (number_parts h1, number_parts h2)
      in allIs [c, d, a, b] (impIs [concl h1, concl h2] (with_value h1 (fn (hk, k1, e1) => with_value h2 (fn (hl, k2, e2) => O.with_pair ((hk, k1, ta), (hl, k2, tb)) (fn ((hr, h, ht), e) =>
           let
             val hs = [cc, cd, E.closed_numeral hk, E.closed_numeral hl, E.closed_numeral hr]
             val u = M.code_pair vc vd
             val own = F.closed_of [cc, cd] (F.pa_pair vc vd)
             val e' = L.chain hs [L.rewritten hs [e1, e2] u, e]
           in number_by (ht, own, hr, h, up_to [F.pa_pair_name] (is (F.pa_pair vc vd) (A.element hr)) e') end))))) end

    (* ---- the terms ---- *)
    val number_lemmas = ref [] : (string * thm) list ref
    fun known f = List.find (fn (g, _) => g = f) (!number_lemmas)
    (* the term for a tree; leaf gives it for a variable *)
    fun tree_code leaf u =
      case u of
        Var _ => leaf u
      | Node ("empty_class", _, _) => A.pa_zero
      | Node ("singleton", _, [Node ("empty_class", _, _)]) => A.succ A.pa_zero
      | Node ("singleton", _, [Node ("singleton", _, [t])]) => tree_code leaf (pair t t)
      | Node ("pair", _, [s, t]) => F.pa_pair (tree_code leaf s) (tree_code leaf t)
      | Node (f, [], us) => (if isSome (known f) then () else add f (length us); sy ("number_" ^ f) (List.map (tree_code leaf) us))
      | _ => raise MKTDS "tree_code"
    (* |- isNumberOf(tree_code u, u), from such theorems hs for the variables *)
    and number_of hs u =
      case List.find (fn h => case concl h of Node (_, _, [_, t]) => t = u | _ => false) hs of
        SOME h => h
      | NONE =>
          let
            fun code h = case concl h of Node (_, _, [c, _]) => c | _ => raise MKTDS "number_of"
            fun use th us = let val ths = List.map (number_of hs) us in impEs (at_with [] (List.map code ths @ us) th) ths end
          in case u of
              Node ("empty_class", _, _) => number_zero
            | Node ("singleton", _, [Node ("empty_class", _, _)]) => number_one
            | Node ("singleton", _, [Node ("singleton", _, [t])]) =>
                let val h = number_of hs (pair t t) in move (is_number (code h)) (M.doubled t) h end
            | Node ("pair", _, [s, t]) => use number_pair [s, t]
            | Node (f, [], us) => (if isSome (known f) then () else add f (length us); use (#2 (valOf (known f))) us)
            | _ => raise MKTDS "number_of" end
    and add f n =
      let
        val xs = List.take ([a, b, c, d], n)
        val us = List.map Var xs
        val u = sy f us
        val def = unfold (body_variables u) u
        val name = "number_" ^ f
        val body = tree_code (fn u => u) (definiens def)
        val () = define_term (name, List.map (fn V x => x | _ => raise MKTDS "add") xs, body)
        val () = constructors := !constructors @ [name]
        val () = W.add_function (name, n)
        fun by_definition p prove u = let val e = unfold (body_variables u) u in move p (sym e) (prove (definiens e)) end
        val () = F.add_symbol (fn hs => by_definition (fn w => mem w MKTDSMetalemmaVerifier.codes) (F.code_of hs),
                               fn sets => fn no => by_definition (fn w => sy "NotFreeIn" [vz, w]) (F.absent_of sets no vz)) (name, n)
        (* closed terms, and the number *)
        val ps = F.arguments n
        val ds = List.map (fn p => assume (mem p closed_terms)) ps
        val c = sy name ps
        val closed_ = by_definition (fn w => mem w closed_terms) (F.closed_of ds) c
        val () = F.closed_lemmas := (name, List.foldr (fn (Var x, th) => allInI x closed_terms th | (_, th) => th) closed_ ps) :: !F.closed_lemmas
        val hs = List.map (fn (p, u) => assume (is_number p u)) (ListPair.zip (ps, us))
        val th = number_of hs (definiens def)
        val th = move (fn w => is_number w u) (sym (unfold (body_variables c) c)) (move (is_number (case concl th of Node (_, _, [c, _]) => c | _ => c)) (sym def) th)
      in number_lemmas := (f, allIs (List.map (fn Var x => x | _ => a) ps @ xs) (impIs (List.map concl hs) th)) :: !number_lemmas end
  end
end;
