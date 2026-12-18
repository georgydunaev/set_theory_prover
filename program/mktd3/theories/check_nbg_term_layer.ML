(**
  set_theory_prover/program/mktd3/theories/check_nbg_term_layer.ML
  PLAN 11 step 4 (#8422): reads a .nbg file of the term layer ($OBELISK_NBG, from program/), checks
  it with the MKTD3 kernel (NbgTermLayer.checkEntries) and compares each theorem with the SML record
  of the same name: the same statement up to the names of bound variables. A proof may differ from
  the record's (it may cite a lemma the record inlines); the counts of both are printed. Prints TERM_LAYER_OK n, or TERM_LAYER_DIFF lines and TERM_LAYER_FAIL.
  [WHY] While both sources exist, the .nbg file must give exactly the records it replaces; the
  context of the check is that of the first replaced record (VerifiedTheorems.citationContext).
**)

val _ = use "shared/libs/unicodedefs.ML";
val _ = use "shared/libs/system_names.ML";
val _ = use "shared/libs/check_selection.ML";
val _ = use "mktd3/kernel/dependent_syntax.ML";
val _ = use "mktd3/kernel/dependent_eval.ML";
val _ = use "mktd3/kernel/dependent_typechecker.ML";
val _ = use "mktd3/library/verified_theorems.ML";
val _ = use "mktd3/theories/theory_reader.ML";
val _ = use "mktd3/theories/nbg_term_layer.ML";

structure CheckNbgTermLayer =
struct
  fun run (path : string) : unit =
    let
      val entries = NbgTermLayer.readEntries path
      val names = List.mapPartial (fn NbgTermLayer.Theorem { name, ... } => SOME name | _ => NONE) entries
      val start =
        case names of
            first :: _ =>
              (case VerifiedTheorems.recordNamed first of
                   SOME r => VerifiedTheorems.citationContext r
                 | NONE => LibraryBase.globalTheoremContext)
          | [] => LibraryBase.globalTheoremContext
      val checked = NbgTermLayer.checkEntries start entries
      val renamed = ref 0 and otherProof = ref 0
      fun diff { name, statement, proof, file = _ } =
        case VerifiedTheorems.recordNamed name of
            NONE => SOME (name ^ ": no SML record of this name")
          | SOME r =>
              if #statement r <> statement andalso not (DependentEval.alphaEq (#statement r) statement) then
                SOME (name ^ ": statement differs\n  sml: " ^ DependentSyntax.termToString (#statement r) ^
                      "\n  nbg: " ^ DependentSyntax.termToString statement)
              else
                ((if #statement r <> statement then renamed := !renamed + 1 else ());
                 (if #proofProgram r <> proof andalso not (DependentEval.alphaEq (#proofProgram r) proof)
                  then otherProof := !otherProof + 1 else ());
                 NONE)
      val diffs = List.mapPartial diff checked
    in
      if List.null diffs then
        print ("TERM_LAYER_OK " ^ Int.toString (List.length checked) ^
               " (statements differing only in bound names: " ^ Int.toString (!renamed) ^
               "; other proof terms, checked: " ^ Int.toString (!otherProof) ^ ")\n")
      else (List.app (fn d => print ("TERM_LAYER_DIFF " ^ d ^ "\n")) diffs; print "TERM_LAYER_FAIL\n")
    end
    handle NbgTermLayer.TermLayerError m => print ("TERM_LAYER_FAIL " ^ m ^ "\n")
end;

val _ = CheckNbgTermLayer.run (valOf (OS.Process.getEnv "OBELISK_NBG"));
