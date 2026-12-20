(**
  program/mktd3/theories/theory_source.ML

  Where the .mktd3 files of the library come from: the folder program/mktd3/theories.
  [WHY] (#8438) The downloadable SML bundle has no such folder. site/export_certificates_and_bundles.ML
  writes this structure there with the texts of the files in it; nothing else of the reader differs.
**)

structure TheorySource =
struct
  (* the file that uses all others *)
  val library : string = mktd3Path "theories" "library.mktd3"

  (* the text of a file; IO.Io if there is none *)
  fun read (path : string) : string =
    let val is = TextIO.openIn path
    in TextIO.inputAll is before TextIO.closeIn is end
end;
