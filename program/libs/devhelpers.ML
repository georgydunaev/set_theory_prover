(** rlwrap poly --use devhelpers **)
fun mysigprint s = (
let
 val LI = (Option.valOf ((#lookupSig PolyML.globalNameSpace) s));
 val PP = PolyML.NameSpace.Signatures.print (LI,40,NONE);
in
 PolyML.prettyPrint (print, 40) PP
end
);

fun mystructprint s = (
let
 val li = (Option.valOf ((#lookupStruct PolyML.globalNameSpace) s));
 val pp = PolyML.NameSpace.Structures.print (li,40,NONE);
in
 PolyML.prettyPrint (print, 40) pp
end
);

(* Examples:

mysigprint "LIST";
mysigprint "STRING";
*)

(*
val savedOut = !PolyML.Compiler.printOut;
PolyML.Compiler.printOut := (fn _ => ());
(* --- code that produces output --- *)
PolyML.Compiler.printOut := savedOut;

*)

(*
PolyML.print_depth 0;
(* run noisy code *)
PolyML.print_depth 1000;  (* restore *)
*)

(*
This makes sound:
print_endl ("qqq"^(str (Char.chr 7))^"www");

print_endl (str #"\^D");

https://en.wikipedia.org/wiki/ASCII#Character_set

let val s = ("a"^(str (Char.chr 0))) in print_endl ("|"^s^"|"); (String.size s) end;
|a|
val it = 2: int
let val s = ("a") in print_endl ("|"^s^"|"); (String.size s) end;
|a|
val it = 1: int

*)

