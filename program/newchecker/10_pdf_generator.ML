(**
  program/newchecker/10_pdf_generator.ML
  Component lines 13939..13966 of newchecker architecture.
**)

fun copyContentBetweenMarkers inputFileName =
  let
    val inFile = TextIO.openIn inputFileName
    val outFile = TextIO.openOut "CONTENT.ML"

    (* Helper to process lines *)
    fun loop (inStream, foundStart) =
      case TextIO.inputLine inStream of
          NONE => ()  (* End of file *)
        | SOME line =>
            if String.isPrefix "(*** TO PDF PART END ***)" line then
              (if foundStart then TextIO.output(outFile, line) else ();
               ())  (* Stop after END *)
            else if String.isPrefix "(*** TO PDF PART BEGIN ***)" line then
              (TextIO.output(outFile, line); loop (inStream, true))
            else if foundStart then
              (TextIO.output(outFile, line); loop (inStream, true))
            else
              loop (inStream, false)

  in
    loop (inFile, false);
    TextIO.closeIn inFile;
    TextIO.closeOut outFile
  end



