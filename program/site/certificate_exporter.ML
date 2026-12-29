(* ========================================================================= *)
(* set_theory_prover/program/site/certificate_exporter.ML                         *)
(*                                                                           *)
(* The JSON check report of the arithmetic and induction theorems of         *)
(* peano_inductive_recursion.ML (generated/certificates/                     *)
(* mktd3_arithmetic.json). The other exports (Lean export,          *)
(* unfolded SML bundle, README) are rendered and written by                  *)
(* export_certificates_and_bundles.ML, which loads this file.                *)
(* ========================================================================= *)

signature CERTIFICATE_EXPORTER =
sig
  val renderArithmeticReport : unit -> string
end;

structure CertificateExporter :> CERTIFICATE_EXPORTER =
struct

  fun jsonString text = "\"" ^ String.translate
    (fn #"\"" => "\\\"" | #"\\" => "\\\\" | #"\n" => "\\n" | #"\r" => "\\r" | #"\t" => "\\t"
      | c => if Char.ord c < 32 then "\\u" ^ StringCvt.padLeft #"0" 4 (Int.fmt StringCvt.HEX (Char.ord c))
             else String.str c) text ^ "\""

  fun renderArithmeticReport () : string =
    let
      val _ = PeanoInductiveRecursion.runVerification ()
      val records = PeanoInductiveRecursion.theorems
      val signatureContext = PeanoInductiveRecursion.verificationContext
      fun array values = "[" ^ String.concatWith "," values ^ "]"
      fun render (name, statement, proof) =
        "{\"name\":" ^ jsonString name ^
        ",\"statement\":" ^ jsonString (DependentSyntax.termToString statement) ^
        ",\"proof_program\":" ^ jsonString (DependentSyntax.termToString proof) ^ "}"
      fun declaration (name, ty) = "{\"name\":" ^ jsonString name ^
        ",\"type\":" ^ jsonString (DependentSyntax.termToString ty) ^ "}"
    in
      "{\n" ^
      "  \"_provenance\": \"AUTO-GENERATED FILE - DO NOT EDIT BY HAND.\",\n" ^
      "  \"source\": \"set_theory_prover/program/mktd3/library/peano_inductive_recursion.ML\",\n" ^
      "  \"generator\": \"set_theory_prover/program/site/certificate_exporter.ML\",\n" ^
      "  \"version\": \"3.0\",\n" ^
      "  \"certificate_kind\": \"pedestal_check_report\",\n" ^
      ("  \"theory\": \"" ^ nameMKTD3 ^ " arithmetic and induction\",\n") ^
      "  \"theorem_count\": " ^ Int.toString (List.length records) ^ ",\n" ^
      "  \"context\": " ^ array (List.map declaration signatureContext) ^ ",\n" ^
      "  \"theorems\": " ^ array (List.map render records) ^ "\n}\n"
    end


end;
