(* program/mktds/mktds_code_recursion_cases.ML: what a code of a tree looks like, for each kind of the tree. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_code_recursion.ML.dev.md.

   A code of ∅ has two leaves as parts, or is a leaf; a code of {∅} is a leaf and a pair; a code of (a, b) is a pair of a code of a and a code of b, where
   the code of a is no leaf. So the left part of a code says if the tree is a pair, and the right part tells ∅ from {∅}. *)
use "mktds/mktds_tree_encodings.ML";
structure MKTDSCodeCases =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure C = MKTDSTreeEncodings
    val (element, member_set, trees) = (A.element, A.member_set, M.trees)
    fun wrong s = raise MKTDS ("code_cases: " ^ s)
    val renamed = MKTDSArithmeticLaws.renamed
    val [l_, s1, s2, t_, c1, c2] = List.map V ["l", "s1", "s2", "t", "c1", "c2"]
    val [vl, vs1, vs2, vt, vc1, vc2] = List.map Var [l_, s1, s2, t_, c1, c2]
    val (h0, h1) = (M.tree [] zero, M.tree [] (one zero))
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    fun ex_trees xs q = List.foldr (fn (x, q) => ex_in x trees q) q xs
  in
    val (left_, right_) = (T.program 2 [], T.program 3 [])
    val left_is = computes (T.form 2 [])
    val right_is = computes (T.form 3 [])
    val decodes = C.decodes
    (* |- some x1 ... xn in trees. q, from the members hs of trees and |- q at them *)
    fun some_trees xs q hs th = case (xs, hs) of
        ([], []) => th
      | (x :: xs, h :: hs) => exInI x (ex_trees xs q) h (some_trees xs (put [] (element h) x q) hs th)
      | _ => wrong "some_trees"
    fun with_trees 0 th use = use [] th
      | with_trees n th use = members (th, fn (h, th) => with_trees (n - 1) th (fn hs => use (h :: hs)))

    val zero_parts_ = fn z => ex_trees [l_, r] (conjs [left_is z vl, T.leaf vl, right_is z vr, T.leaf vr])
    val one_parts_ = fn z => ex_trees [l_, a, b] (conjs [left_is z vl, T.leaf vl, right_is z (pair va vb)])
    val pair_body = fn z => conjs [eq z (pair (pair vs1 vs2) vt), decodes (pair vs1 vs2) vc1, decodes vt vc2]
    val parts_text = fn z => ex_trees [c1, c2, s1, s2, t_] (conj (decodes z (pair vc1 vc2)) (pair_body z))
    fun cases_text z = Node ("Or", [], [conj (decodes z zero) (zero_parts_ z), conj (decodes z (one zero)) (one_parts_ z), parts_text z])
    fun left_of (hs, ht) = T.compute 3 (T.form 2 [], pair (element hs) (element ht), element hs) (List.map member_set [hs, ht]) [element hs,
        element ht] [hs, ht]
    fun right_of (hs, ht) = T.compute 5 (T.form 3 [], pair (element hs) (element ht), element ht) (List.map member_set [hs, ht]) [element hs,
        element ht] [hs, ht]
    val code_cases =
      let
        val hz = assume (is_tree vz)
        fun leaf_result hx l = (h0, C.leaf_decoded hx l)
        fun of_leaf i (hx, l) = T.compute i (T.form (i div 2 + 1) [], element hx, element hx) [member_set hx] [element hx] [l]
        val [text1, text2, text3] = [fn z => conj (decodes z zero) (zero_parts_ z), fn z => conj (decodes z (one zero)) (one_parts_ z), parts_text]
        fun first z th = into 1 (List.map (fn f => f z) [text1, text2, text3]) th
        fun second z th = into 2 (List.map (fn f => f z) [text1, text2, text3]) th
        fun third z th = into 3 (List.map (fn f => f z) [text1, text2, text3]) th
        fun at_leaf hx l =
          let val z = element hx
          in first z (andI2 (C.decoded (C.leaf_decoded hx l)) (some_trees [l_, r] (conjs [left_is z vl, T.leaf vl, right_is z vr, T.leaf vr]) [hx, hx]
                 (andIs [of_leaf 2 (hx, l), l, of_leaf 4 (hx, l), l]))) end
        fun leaf_first (hs, l) ht = T.by_tree_cases (fn t => cases_text (pair (element hs) t)) ht
          (fn l' => let val z = pair (element hs) (element ht)
                        val d = C.decode_pair (hs, ht) (leaf_result hs l, leaf_result ht l') (Leaf l, Leaf l')
                    in first z (andI2 (C.decoded (#computes d)) (some_trees [l_, r] (conjs [left_is z vl, T.leaf vl, right_is z vr, T.leaf vr]) [hs, ht]
                          (andIs [left_of (hs, ht), l, right_of (hs, ht), l']))) end)
          (fn (ha, hb) =>
            let val ht = two (ha, hb) val z = pair (element hs) (element ht)
            in with_total C.decoder_is_program (two (h0, ht)) (fn (hd2, k2) =>
                 let val d = C.decode_pair (hs, ht) (leaf_result hs l, (hd2, C.raw k2)) (Leaf l, Pair (ha, hb))
                 in second z (andI2 (C.decoded (#computes d)) (some_trees [l_, a, b] (conjs [left_is z vl, T.leaf vl, right_is z (pair va vb)]) [hs, ha, hb]
                          (andIs [left_of (hs, ht), l, right_of (hs, ht)]))) end) end)
        fun pair_first (ha, hb) ht =
          let val hs = two (ha, hb) val z = pair (element hs) (element ht)
          in with_total C.decoder_is_program (two (h0, hs)) (fn (hd1, k1) => with_total C.decoder_is_program (two (h0, ht)) (fn (hd2, k2) =>
               let val d = C.decode_pair (hs, ht) ((hd1, C.raw k1), (hd2, C.raw k2)) (Pair (ha, hb), Leaf (assume (T.leaf (element ht))))
               in third z (some_trees [c1, c2, s1, s2, t_] (conj (decodes z (pair vc1 vc2)) (pair_body z)) [hd1, hd2, ha, hb, ht]
                    (andIs [C.decoded (#computes d), refl z, k1, k2])) end)) end
      in allInI z trees (T.by_tree_cases cases_text hz (at_leaf hz)
           (fn (hs, ht) => T.by_tree_cases (fn s => cases_text (pair s (element ht))) hs (fn l => leaf_first (hs, l) ht) (fn (ha, hb) => pair_first (ha,
               hb) ht))) end

    (* ---- a code of a known tree ---- *)
    val decoded_once =       (* one code has one tree *)
      let val hs = List.map (assume o is_tree) [vz, va, vb]
          val (h, k) = (assume (decodes vz va), assume (decodes vz vb))
      in allInI z trees (allInI a trees (allInI b trees (impIs [concl h, concl k]
           (unique (List.map member_set (C.decoder_is_program :: two (h0, hd hs) :: tl hs)) (h, k))))) end
    fun same_decoded (hz, ha, hb) (h, k) = impEs (at_typed decoded_once [hz, ha, hb]) [h, k]
    fun not_pair (hc, hd_) e =     (* |- Bot from |- (c, d) = ∅ or {∅} *)
      let val sets = List.map member_set [hc, hd_] in (if right_side e = zero then T.not_empty else T.not_one) sets (element hc, element hd_) e end
    fun by_kinds hz on_zero on_one on_pair =
      let val th = allInE (renamed code_cases) hz
      in case concl th of
          Node (_, _, [p, q, r]) => orE (concl (on_zero (assume p))) th
            [on_zero (assume p), on_one (assume q), with_trees 5 (assume r) (fn hs => fn th => on_pair hs th)]
        | _ => wrong "by_kinds" end
    val [hz, hc1, hc2] = List.map (assume o is_tree) [vz, vc1, vc2]
    val code_of_zero =       (* z in trees. if z decodes to ∅, its parts are leaves *)
      let val h = assume (decodes vz zero) val goal = zero_parts_ vz
      in allInI z trees (impI (concl h) (by_kinds hz andE2
           (fn k => raa goal (notE zero_is_not_one (same_decoded (hz, h0, h1) (h, andE1 k))))
           (fn (hc :: hd_ :: _) => (fn k => raa goal (not_pair (hc, hd_) (same_decoded (hz, two (hc, hd_), h0) (andE1 k, h)))) | _ => wrong "zero"))) end
    val code_of_one =
      let val h = assume (decodes vz (one zero)) val goal = one_parts_ vz
      in allInI z trees (impI (concl h) (by_kinds hz (fn k => raa goal (notE zero_is_not_one (same_decoded (hz, h0, h1) (andE1 k, h)))) andE2
           (fn (hc :: hd_ :: _) => (fn k => raa goal (not_pair (hc, hd_) (same_decoded (hz, two (hc, hd_), h1) (andE1 k, h)))) | _ => wrong "one"))) end
    val code_of_pair =       (* z, c1, c2 in trees. if z decodes to (c1, c2), then z = ((s1, s2), t), where (s1, s2) decodes to c1 and t to c2 *)
      let val h = assume (decodes vz (pair vc1 vc2)) val whole = two (hc1, hc2)
          val goal = ex_trees [s1, s2, t_] (pair_body vz)
      in allInI z trees (allInI c1 trees (allInI c2 trees (impI (concl h) (by_kinds hz
           (fn k => raa goal (not_pair (hc1, hc2) (same_decoded (hz, whole, h0) (h, andE1 k))))
           (fn k => raa goal (not_pair (hc1, hc2) (same_decoded (hz, whole, h1) (h, andE1 k))))
           (fn hs as [hc, hd_, a1, a2, a3] => (fn k => 
              let val (k0, e, k1, k2) = case parts 4 k of [k0, e, k1, k2] => (k0, e, k1, k2) | _ => wrong "parts"
                  val (e1, e2) = pair_parts (List.map member_set [hc, hd_, hc1, hc2]) (same_decoded (hz, two (hc, hd_), whole) (k0, h))
              in some_trees [s1, s2, t_] (pair_body vz) [a1, a2, a3] (andIs [e, move (decodes (pair (element a1) (element a2))) e1 k1, move (decodes
                  (element a3)) e2 k2]) end)
             | _ => wrong "pair"))))) end
  end
end;
