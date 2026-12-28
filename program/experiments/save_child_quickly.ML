(* Load this immediately before PolyML.SaveState.saveChild: then a large state is saved in seconds instead of many minutes.

   [WHY] CopyScan::initialise in Poly/ML 5.7.1 (libpolyml/exporter.cpp) sets the block size for immutable data to 4096 words when the code that is
   new since the last state takes less than 8192 words (it should set the block size for code there). The state is then copied into some ten
   thousand small blocks, and the program looks through them for each object. So here a function of more than 8192 words of code is compiled, which does nothing. *)
val codeForSaving = ref (fn () => ());
val () =
  let
    val calls = String.concat (List.tabulate (3000,fn _ => "ignore (!codeForSaving); (!codeForSaving) (); "))
    val text = ref (String.explode ("val () = codeForSaving := (fn () => (" ^ calls ^ "()));"))
    fun next () = case !text of [] => NONE | c :: cs => (text := cs; SOME c)
  in while not (null (!text)) do PolyML.compiler (next,[]) () end;
