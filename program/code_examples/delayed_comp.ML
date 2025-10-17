PolyML.use "nat";
PolyML.use "main";

datatype re = 
  rc of (string * (unit -> re))
;


fun U (n:nat) : re = 
  rc ("U_"^(nat_toString n), (fn () => U (su n) ))
; 

fun typeof (r:re) : re = case r of rc (_,f) => (f ());

val U0 = U ze;
val U1 = typeof U0;
val U2 = typeof U1;

