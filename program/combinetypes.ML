(** Working example of combining different datatypes: **)

structure FmImp =
struct
datatype 'b t =
  CAtom of string
| Neg1 of 'b
end;
structure FmAnd =
struct
datatype 'c t =
  Neg2 of 'c
end;


datatype collect = 
  Imp of collect FmImp.t
| And of collect FmAnd.t
;

fun atom s = Imp( FmImp.CAtom s);
fun neg1 x = Imp( FmImp.Neg1 (x));
fun neg2 x = And( FmAnd.Neg2 (x));

val rr = (neg1 o neg2 o neg1 o neg2 o neg2) (atom "q");

fun prn (x:collect) : string = 
case x of
  Imp (FmImp.CAtom s) => s
| Imp (FmImp.Neg1 x) => ("neg1(" ^ (prn x) ^")")
| And (FmAnd.Neg2 x) => ("neg2(" ^ (prn x) ^")")
;

prn rr;

