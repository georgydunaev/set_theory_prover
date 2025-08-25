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
