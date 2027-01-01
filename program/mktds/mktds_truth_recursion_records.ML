(* program/mktds/mktds_truth_recursion_records.ML: what the recursion along a formula keeps for each part, and when this is right. Untrusted: every theorem is
   a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_claim.ML.dev.md.

   The parameter of the recursion is u = ((x, g), s): x a code of a list l of names, g the formula "the list e gives each name in l its value", s a table of
   the length n + 1. The record of c is (t, (b, (s, i))): a proof about the value of c, a proof that decides c, the table of c, and the input i that the
   recursion had for c: for each part of c its reading (code, tree, quotation) with its record. So the records of deeper parts are found in i.
   [WHY] "For some y, d" is ((for all y, (d --> bot)) --> bot), so the step for an implication needs the record of a part of a part of a part. *)
use "mktds/mktds_truth_recursion_statements.ML";
use "mktds/mktds_code_recursion_expressions.ML";
use "mktds/mktds_code_recursion_names.ML";
structure MKTDSTruthRecords =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTruthProgramStatements
    structure W = MKTDSTheoryTowers
    val (element, set_of, trees, expressions) = (A.element, A.member_set, M.trees, T.expressions)
    fun wrong s = raise MKTDS ("truth_records: " ^ s)
    val names_ = List.map (V o str) (String.explode "abcdgiklnpqstuvwxyz")
    val [a, b, c, d, g, i, k, l, n, p, q, s, t, u, v, w, x, y, z] = names_
    val [va, vb, vc, vd, vg, vi, vk, vl, vn, vp, vq, vs, vt, vu, vv, vw, vx, vy, vz] = List.map Var names_
    val qs as [q1, q2, q3, q4, q5, q6] = List.map (fn i => V ("q" ^ Int.toString i)) [1, 2, 3, 4, 5, 6]
    val [vq1, vq2, vq3, vq4, vq5, vq6] = List.map Var qs
    fun tuple us = MKTDSProgramSteps.tuple us
  in
    fun some_trees xs p = List.foldr (fn (x, p) => ex_in x trees p) p xs
    (* ---- the definitions ---- *)
    val () = define_term ("listed_expressions", ["l"], class c (conj (mem vc expressions) (T.uses_only (vc, vl))))
    val () = List.app define_form
      [("isProofSetting", ["u", "l", "g", "n"], conjs [mem vl T.name_lists, mem vg trees, mem vn W.omega, some_trees [x, s] (conjs
          [eq vu (pair (pair vx vg) vs), T.decodes vx vl, T.knows T.list_ (vl, vg), RS.table vn vs RS.numbered])]),
       ("isRecordWithInput", ["w", "i"], some_trees [t, b, s] (eq vw (tuple [vt, vb, vs, vi]))),
       ("isProofRecord", ["g", "n", "c", "w"], some_trees [t, b, s, q] (conjs [eq vw (tuple [vt, vb, vs, vq]), imp (mem vc A.terms) (RS.value_proof vg vc vt),
          RS.if_bounded vg vc vb, RS.table vn vs (RS.levels_of vg vc)])),
       ("isRecordedPart", ["g", "n", "c", "q"], some_trees [x, v] (conjs [eq vq (pair (T.reading (vx, vc)) vv), T.decodes vx vc,
          sy "isProofRecord" [vg, vn, vc, vv]])),
       ("isPartWithInput", ["q", "i"], some_trees [k, w] (conj (eq vq (pair vk vw)) (sy "isRecordWithInput" [vw, vi])))]
    fun listed l = sy "listed_expressions" [l]
    fun setting (u, l, g, n) = sy "isProofSetting" [u, l, g, n]
    fun has_input w i = sy "isRecordWithInput" [w, i]
    fun record (g, n, c, w) = sy "isProofRecord" [g, n, c, w]
    fun recorded (g, n, c, q) = sy "isRecordedPart" [g, n, c, q]
    fun inside q i = sy "isPartWithInput" [q, i]
    (* the deeper parts: i is the input for c = (for some y, d), or for c = (for all y, for all z, (y + z = u --> a)) *)
    val () = List.app define_form
      [("isInputAfterSome", ["g", "n", "i", "y", "d"], some_trees [z, q1, q2, q3, q4, q5] (conjs [eq vi (pair vq1 vq5), T.decodes vz vy,
          inside vq1 (pair (T.reading (vz, vy)) vq2), inside vq2 (pair vq3 vq4), recorded (vg, vn, vd, vq3)])),
       ("isInputAfterBound", ["g", "n", "i", "z", "u", "a"], some_trees [x, q1, q2, q3, q4, q5] (some_trees [q6, w] (conjs [eq vi (pair vw vq1),
          T.decodes vx vz, inside vq1 (pair (T.reading (vx, vz)) vq2), inside vq2 (pair vq3 vq4), recorded (vg, vn, va, vq4),
          inside vq3 (pair vq5 vq6), recorded (vg, vn, vu, vq6)])))]
    fun after_some (g, n, i, y, d) = sy "isInputAfterSome" [g, n, i, y, d]
    fun after_bound (g, n, i, z, u, a) = sy "isInputAfterBound" [g, n, i, z, u, a]
    fun bounded_all (y, z, u, a) = sy F.bounded_all [y, z, u, a]

    (* ---- the input i for c, one definition for each symbol ---- *)
    fun of_two f more = some_trees [q1, q2] (ex_in a expressions (ex_in b expressions (conjs ([eq vc (sy f [va, vb]), eq vi (pair vq1 vq2),
          recorded (vg, vn, va, vq1), recorded (vg, vn, vb, vq2)] @ more))))
    val two_names = List.map (fn (s, f) => ("is" ^ s ^ "Input", f)) T.two_symbols
    val () = List.app define_form
      [("isVariableInput", ["c", "i"], some_trees [z] (ex_in y T.object_names (conjs [eq vc (A.variable vy), eq vi (T.reading (vz, vy)), T.decodes vz vy]))),
       ("isNextInput", ["g", "n", "c", "i"], ex_in a expressions (conj (eq vc (A.succ va)) (recorded (vg, vn, va, vi)))),
       ("isForAllInput", ["g", "n", "c", "i"], some_trees [z, q] (ex_in y T.object_names (ex_in a expressions (conjs [eq vc (A.forall vy va),
          eq vi (pair (T.reading (vz, vy)) vq), T.decodes vz vy, recorded (vg, vn, va, vq),
          all_sets [x, u, b] (imp (eq vc (bounded_all (vy, vx, vu, vb))) (after_bound (vg, vn, vi, vx, vu, vb)))]))))]
    val () = List.app (fn (name, f) => define_form (name, ["g", "n", "c", "i"], of_two f (if f = "code_imp" then
          [all_sets [y, d] (imp (eq vc (R.exists vy vd)) (after_some (vg, vn, vi, vy, vd)))] else []))) two_names
    val zero_input = fn (_, _, c, i) => conj (eq c T.zero_) (eq i zero)
    val falsity_input = fn (_, _, c, i) => conj (eq c code_bot) (eq i zero)
    fun variable_input (_, _, c, i) = sy "isVariableInput" [c, i]
    fun input_form name (g, n, c, i) = sy name [g, n, c, i]

    (* ---- what a step of the recursion must do ----
       For each parameter u and each input i the program gives a record with this input; the record is right, if u and i are right for an expression c.
       at: the input of the program: (u, i), or u for a symbol without parts. *)
    fun step_result input_ (u, i) w = conj (has_input w i) (all l (all g (all n (all c (imps [setting (u, vl, vg, vn), mem vc (listed vl),
          input_ (vg, vn, vc, i)] (record (vg, vn, vc, w)))))))
    fun gives_record input_ (at, i) k = MKTDSProofContexts.gives_w k at (step_result input_ (vu, i))
    fun step_law input_ k = all_in u trees (all_in i trees (gives_record input_ (pair vu vi, vi) k))
    fun constant_law input_ k = all_in u trees (gives_record input_ (vu, zero) k)
  end
end;
