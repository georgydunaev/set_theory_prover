(** rlwrap poly --use ./libs/devhelpers.ML **)
(*
PolyML.Compiler.reportUnreferencedIds := true;
*)
PolyML.Compiler.reportDiscardFunction := true;
PolyML.Compiler.reportDiscardNonUnit  := true;

val show_tests  = false;
(* [WHY] #8261: Poly/ML echoes every value it declares. With a depth of 1000 the exports printed the
   whole library, most of their time and a log of 40 MB; tools/export_site.sh sets OBELISK_PRINT_DEPTH=0. *)
val default_depth =
  case Option.mapPartial Int.fromString (OS.Process.getEnv "OBELISK_PRINT_DEPTH") of
      SOME depth => depth | NONE => 1000;

fun   mute () = PolyML.print_depth 1;
fun unmute () = PolyML.print_depth default_depth;
val _ = unmute ();

fun print_endl s = print (s^"\n");
(*******************************)

(***** The following can be deleted  *****)
val current_namespace = ref PolyML.globalNameSpace;

fun goto_glob () = (current_namespace:=PolyML.globalNameSpace);

fun diveinto s = (
let
  val li = (Option.valOf ((#lookupStruct (!current_namespace)) s));
  val nestedns = PolyML.NameSpace.Structures.contents li;
in
  (current_namespace:=nestedns);
  ()
end
);

fun mysigprint s = (
let
 val LI = (Option.valOf ((#lookupSig (!current_namespace)) s));
 val PP = PolyML.NameSpace.Signatures.print (LI,40,NONE);
in
 PolyML.prettyPrint (print, 40) PP
end
);

fun mystructprint s = (
let
 val li = (Option.valOf ((#lookupStruct (!current_namespace)) s));
 val pp = PolyML.NameSpace.Structures.print (li,40,NONE);
in
 PolyML.prettyPrint (print, 40) pp
end
);


fun mytypeprint s = (
let
 val LI = (Option.valOf ((#lookupType (!current_namespace)) s));
 val PP = PolyML.NameSpace.TypeConstrs.print (LI,40,NONE);
in
 PolyML.prettyPrint (print, 40) PP
end
);


(*
https://www.polyml.org/documentation/Reference/PolyMLNameSpace.html
PolyML.print_depth 1000;
PolyML.globalNameSpace;
*)
(*
NEW

(#lookupType PolyML.globalNameSpace);
*)

(* Examples:

(#allStruct PolyML.globalNameSpace) ();

mystructprint "PolyML";


(#allSig PolyML.globalNameSpace) ();

mysigprint "CHAR";
mysigprint "LIST";
mysigprint "STRING";


mytypeprint "list";

*)


