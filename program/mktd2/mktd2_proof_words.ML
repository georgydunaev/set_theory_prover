(* program/mktd2/mktd2_proof_words.ML: the entries of the MKTD3 library that belong to MKTD2, as text for the proof checker that is written
   as a theory file (program/obt/checkers/mktd2_checker.obt, format: mktd2_checker.obt.dev.md). Load after mktd3/mktd3_proof_words.ML and
   mktd2/mktd2_classification.ML. Untrusted, as mktd3_proof_words.ML. *)

structure Mktd2ProofWords =
struct
  local
    open MKTD2Classification
    structure W = Mktd3ProofWords

    (* the first reason why an entry is outside MKTD2 *)
    fun outsideReason name =
      case membershipOf name of
        SOME (MKTD3Only v) => SOME v
      | SOME _ => NONE
      | NONE => constantFault name

    (* A data type made from W, or a function on it, that is in MKTD2 only by the exception for these definitions *)
    val excepted = List.mapPartial (fn d => if ownDataTerm d andalso not (null (bodyViolations d)) then SOME (DependentEval.definitionHead d) else NONE)
                     (DependentEval.definitionTable ())
    fun marked (e : W.entry) : W.entry =
      if #instruction e = "define" andalso List.exists (fn c => c = #name e) excepted
      then {instruction = "dataTerm", name = #name e, statement = #statement e, body = #body e} else e

    val (inside, outside) = List.partition (fn e : W.entry => not (isSome (outsideReason (#name e)))) (List.map marked (W.library ()))
  in
    fun library () : W.entry list = inside

    (* The entries that MKTD2 refuses, each with the reason of the prover and the text of what it names in MKTD2 and of itself *)
    fun refused file =
      let
        val out = TextIO.openOut file
        val given = W.builtIn @ List.map #name (List.filter W.isFirst inside)
        fun one (e : W.entry) =
          (TextIO.output (out, "=== " ^ #name e ^ "\t" ^ valOf (outsideReason (#name e)) ^ "\n");
           W.write out (W.closure inside given (W.named e) @ [e]))
      in List.app one outside; TextIO.closeOut out end
  end
end;
