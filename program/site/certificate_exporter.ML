(* ========================================================================= *)
(* set_theory_prover/program/site/certificate_exporter.ML                         *)
(*                                                                           *)
(* The JSON check report of the arithmetic and induction theorems of         *)
(* peano_inductive_recursion.ML (generated/certificates/                     *)
(* recursion_theorem_zf.cert.json). The other exports (Lean export,          *)
(* unfolded SML bundle, README) are rendered and written by                  *)
(* export_certificates_and_bundles.ML, which loads this file.                *)
(* Pure SML'97: no compiler pragmas, no non-ASCII bytes.                     *)
(* ========================================================================= *)

signature CERTIFICATE_EXPORTER =
sig
  val renderRecursionTheoremCertJson : unit -> string
end;

structure CertificateExporter :> CERTIFICATE_EXPORTER =
struct

  fun jsonString text = "\"" ^ String.translate
    (fn #"\"" => "\\\"" | #"\\" => "\\\\" | #"\n" => "\\n" | #"\r" => "\\r" | #"\t" => "\\t"
      | c => if Char.ord c < 32 then "\\u" ^ StringCvt.padLeft #"0" 4 (Int.fmt StringCvt.HEX (Char.ord c))
             else String.str c) text ^ "\""

  fun proofConstants term =
    let
      open DependentSyntax
      fun walk (Const name) = [name]
        | walk (Succ a) = walk a
        | walk (Pi (_, a, b)) = walk a @ walk b
        | walk (Sigma (_, a, b)) = walk a @ walk b
        | walk (Lam (_, a, b)) = walk a @ walk b
        | walk (Id (a, b, c)) = walk a @ walk b @ walk c
        | walk (App (a, b)) = walk a @ walk b
        | walk (Pair (a, b)) = walk a @ walk b
        | walk (Fst a) = walk a
        | walk (Snd a) = walk a
        | walk (Transport (a, p, x, y, e, px)) = List.concat (List.map walk [a, p, x, y, e, px])
        | walk (TSum (a, b)) = List.concat (List.map walk [a, b])
        | walk (InL (a, b, x)) = List.concat (List.map walk [a, b, x])
        | walk (InR (a, b, x)) = List.concat (List.map walk [a, b, x])
        | walk (SumRec (a, b, p, l, r, v)) = List.concat (List.map walk [a, b, p, l, r, v])
        | walk (TW (a, b)) = List.concat (List.map walk [a, b])
        | walk (Sup (a, b, x, s)) = List.concat (List.map walk [a, b, x, s])
        | walk (WRec (a, b, p, e, t)) = List.concat (List.map walk [a, b, p, e, t])
        | walk (TTree a) = List.concat (List.map walk [a])
        | walk (Leaf (a, x)) = List.concat (List.map walk [a, x])
        | walk (Branch (a, l, r)) = List.concat (List.map walk [a, l, r])
        | walk (TreeRec (a, p, l, b, t)) = List.concat (List.map walk [a, p, l, b, t])
        | walk (TList a) = walk a
        | walk (Nil a) = walk a
        | walk (Cons (a, h, t)) = List.concat (List.map walk [a, h, t])
        | walk (ListRec (a, p, b, s, t)) = List.concat (List.map walk [a, p, b, s, t])
        | walk (Refl a) = walk a
        | walk (NatRec (a, b, c, d)) = walk a @ walk b @ walk c @ walk d
        | walk (Let (_, a, b, c)) = walk a @ walk b @ walk c
        | walk (Universe _) = [] | walk TProp = [] | walk TSet = []
        | walk TClass = [] | walk TNat = [] | walk (Var _) = [] | walk (NatLit _) = []
    in walk term end

  fun renderRecursionTheoremCertJson () : string =
    let
      val _ = PeanoInductiveRecursion.runVerification ()
      val records = PeanoInductiveRecursion.theorems
      val signatureContext = PeanoInductiveRecursion.verificationContext
      fun array values = "[" ^ String.concatWith "," values ^ "]"
      fun assumptions names = List.map (jsonString o #1)
        (List.filter (fn (name, _) => (String.isPrefix "pst_" name orelse String.isPrefix "axm_" name) andalso
          List.exists (fn used => used = name) names) signatureContext)
      fun render (name, statement, proof) =
        "{\"name\":" ^ jsonString name ^
        ",\"statement\":" ^ jsonString (DependentSyntax.termToString statement) ^
        ",\"proof_program\":" ^ jsonString (DependentSyntax.termToString proof) ^
        ",\"axioms_used\":" ^ array (assumptions (proofConstants proof)) ^ "}"
      fun declaration (name, ty) = "{\"name\":" ^ jsonString name ^
        ",\"type\":" ^ jsonString (DependentSyntax.termToString ty) ^ "}"
    in
      "{\n" ^
      "  \"_provenance\": \"AUTO-GENERATED FILE - DO NOT EDIT BY HAND.\",\n" ^
      "  \"source\": \"set_theory_prover/program/mktd3/peano_inductive_recursion.ML\",\n" ^
      "  \"generator\": \"set_theory_prover/program/site/certificate_exporter.ML\",\n" ^
      "  \"version\": \"2.0\",\n" ^
      "  \"certificate_kind\": \"kernel_check_report\",\n" ^
      ("  \"theory\": \"" ^ nameMKTD3 ^ " arithmetic and induction under explicit helper assumptions\",\n") ^
      "  \"general_zf_recursion_theorem_verified\": false,\n" ^
      "  \"verified_peano_theorems_count\": " ^ Int.toString (List.length records) ^ ",\n" ^
      "  \"axioms_used\": " ^ array (assumptions (List.concat (List.map (fn (_, _, proof) => proofConstants proof) records))) ^ ",\n" ^
      "  \"assumed_signature\": " ^ array (List.map declaration signatureContext) ^ ",\n" ^
      "  \"theorems\": " ^ array (List.map render records) ^ "\n}\n"
    end


end;
