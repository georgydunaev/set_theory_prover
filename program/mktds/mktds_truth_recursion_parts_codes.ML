(* program/mktds/mktds_truth_recursion_parts_codes.ML: for each symbol of terms and formulas one program makes a code of f(a, b) from codes of a and b.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_parts.ML.dev.md. *)
use "mktds/mktds_truth_recursion_statements.ML";
use "mktds/mktds_code_recursion_names.ML";
structure MKTDSTruthRecursionCodes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSDecisionPrograms
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeEncodings
    structure T = MKTDSTruthProgramStatements
  in
    (* the variables xs, and xs' for their codes; |- they are trees; the input (xs') *)
    fun with_variables xs use =
      let val codes = List.map (fn V s => V (s ^ "'") | x => x) xs
          fun trees_of ys = List.map (assume o is_tree o Var) ys
      in use (ListPair.zip (xs, codes), trees_of xs, trees_of codes, if null xs then zero else tuple (List.map Var codes)) end
    (* |- some k in programs. for all trees xs and codes xs' of them that are pairs, k gives for (xs') a code of f.
       [WHY] The codes of the parts of f without variables are constants of the program, so they are chosen before the program. *)
    fun maker_from_pairs xs f = with_variables xs (fn (pairs, ts, cs, input_) =>
      let val facts = List.map (fn (x, x') => assume (C.encodes (Var x') (Var x))) pairs
      in C.with_codes ts facts [f] (fn code => fn constants =>
         exists_program (ts @ cs) (List.map concl facts) input_ (fn w => C.decodes w f) (fn (hi, rs) => fn done =>
           let val made = code f in done (run_for hi (if null xs then [] else rs) constants (C.code_of made), C.decodes_to made) end)) end)
    (* the same for all codes xs'.
       [WHY] A pair of codes is a code of the pair only if the first code is a pair, and a given code may be a leaf. So encoding_program comes first. *)
    fun code_maker xs f = members (MKTDSCodeNames.encoding_program, fn (hq, law) => members (maker_from_pairs xs f, fn maker =>
      with_variables xs (fn (pairs, ts, cs, input_) =>
      let
        val law = MKTDSArithmeticLaws.renamed law
        val facts = List.map (fn (x, x') => assume (C.decodes (Var x') (Var x))) pairs
        fun encoded hi [] use = use []
          | encoded hi ((r, h, d) :: more) use =
              MKTDSCodeNames.with_encoding hi (hq, law) r (h, d) (fn p => encoded hi more (fn ps => use (p :: ps)))
        fun triples (r :: rs) (h :: hs) (d :: ds) = (r, h, d) :: triples rs hs ds | triples _ _ _ = []
      in exists_program (ts @ cs) (List.map concl facts) input_ (fn w => C.decodes w f) (fn (hi, rs) => fn done =>
           encoded hi (triples rs ts facts) (fn ps =>
             run_program hi maker (if null xs then input hi else tuple_run hi (List.map #1 ps)) (ts @ List.map (C.code_tree o #2) ps)
               (List.map #2 ps) done)) end)))
    (* in the order of the nine symbols: variable, 0, S, +, *, =, falsity, implication, for all *)
    val makers as [make_variable, make_zero, make_next, make_sum, make_product, make_equation, make_falsity, make_implication, make_for_all] =
      List.map (fn (xs, f) => code_maker xs f)
        [([y], A.variable vy), ([], T.zero_), ([a], A.succ va), ([a, b], A.plus va vb), ([a, b], A.times va vb), ([a, b], A.equal va vb), ([], code_bot),
         ([a, b], oimp va vb), ([y, a], A.forall vy va)]
  end
end;
