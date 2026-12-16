(**
  set_theory_prover/program/mktd3/theories/check_theory_roundtrip.ML
  PLAN 11 step 2 (#8420): parse . print = id over the whole MKTD3 library. Writes the step-1 export
  to $OBELISK_THEORY_EXPORT (export_theory_file.ML), reads that file back with TheoryReader and
  compares each block with its record: the same name, statement and proof term, in the same order.
  Run by tools/mktd3_theory_export.sh --check (from program/). Prints ROUNDTRIP_OK n, or one
  ROUNDTRIP_DIFF line per record that does not come back and ROUNDTRIP_FAIL.
**)

val _ = use "mktd3/theories/export_theory_file.ML";
val _ = use "mktd3/theories/theory_reader.ML";

structure TheoryRoundtrip =
struct
  fun readFile (path : string) : string =
    let val is = TextIO.openIn path
    in (TextIO.inputAll is before TextIO.closeIn is) end

  fun check (path : string) : unit =
    let
      val blocks = TheoryReader.readTheory (readFile path)
      val records = VerifiedTheorems.allTheorems
      fun diff (r : VerifiedTheorems.TheoremRecord, (n, st, pr)) =
        if n <> #name r then SOME (#name r ^ ": block named " ^ n)
        else if st <> #statement r then SOME (n ^ ": statement differs")
        else if pr <> #proofProgram r then SOME (n ^ ": proof differs")
        else NONE
      val diffs =
        if length blocks <> length records
        then [Int.toString (length records) ^ " records, " ^ Int.toString (length blocks) ^ " blocks"]
        else List.mapPartial diff (ListPair.zip (records, blocks))
    in
      if null diffs then print ("ROUNDTRIP_OK " ^ Int.toString (length blocks) ^ "\n")
      else (List.app (fn d => print ("ROUNDTRIP_DIFF " ^ d ^ "\n")) diffs;
            print "ROUNDTRIP_FAIL\n")
    end
    handle TheoryReader.TheoryReadError m => print ("ROUNDTRIP_DIFF read error: " ^ m ^ "\nROUNDTRIP_FAIL\n")
end;

val _ =
  case OS.Process.getEnv "OBELISK_THEORY_EXPORT" of
      SOME path => TheoryRoundtrip.check path
    | NONE => print "OBELISK_THEORY_EXPORT is not set\n";
