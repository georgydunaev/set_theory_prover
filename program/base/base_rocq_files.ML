(* program/base/base_rocq_files.ML: the theorems of BASE that are checked in Rocq, all those of its pages. Load after
   base_rocq.ML and the files with the theorems. *)

structure BaseRocqFiles =
struct
  local open BaseRocq in
    fun all () : proofs list =
      [{file = "base_proofs", definitions = [],
        theorems = ("comprehension", BaseTheorems.comprehension) :: BaseTheorems.theorems @ BasePairs.theorems},
       {file = "base_library_proofs",
        definitions = List.map Term (!BaseLibrary.new_terms) @ List.map Form (!BaseLibrary.new_preds),
        theorems = BaseLibrary.theorems ()},
       {file = "base_inference_proofs",
        definitions = List.map Term BaseInference.term_definitions @
                      List.map Form (BaseInference.scheme_definitions @ BaseInference.definitions),
        theorems = BaseInference.theorems}]
  end
end;
