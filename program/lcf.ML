(**
such implementation is quite useless:
it needs and advanced compiler, and also, usually, the busy beaver's number of steps to derive that something is true about a non-finite type.
**)
PolyML.print_depth 1000;
(*structure st = 
struct*)
exception Exc;
exception Err of string;
exception Info of string;

type prop = bool;
(* meaning:
val valid = true;
val other = false;
*)

(*
datatype 'a finite =
 AllEl of 'a list
; 

datatype 'a infinite = 
  Start of 'a
| Next of 'a -> 'a


datatype 'a Type =
  Finite of 'a finite
| Infinite of 'a infinite
*)
datatype num = 
  Zero 
| Succ of num
;

datatype 'a Type =
  Fin   of 'a list
| Infin of num -> 'a
;


fun default() = raise Exc;
fun toType (d:'a) : 'a Type = raise (Info "This function probably needs compiler's alteration.");
fun get_type x = toType (default x);

(*
fun get_type() = raise (Info "This function probably needs compiler's alteration.");
*)



fun en (x:num) = raise Exc;

(** for each type 'a, it is assumed that
1)  (en x = en y) <=> (x = y)
2)  for each a:'a, exists n, such that ((en n) = a)
**)

(*
fun en (x:int) = raise EXC;
*)

(*val en : num -> 'a = raise EXC;*)

(** AKA bool, 
datatype Prop =
  valid      (*true*)
| unknown    (*false*)
;
**)

fun FORALL_list (f:'a->prop) (l:'a list) : prop =
  case l of 
    [] => true
  | he::ta => ((f he) orelse (FORALL_list f ta))
;
fun FORALL_num_hlp (f:'a->bool) (e:num -> 'a) (n:num): prop = if (f (e n)) then (FORALL_num_hlp f e (Succ n)) else false;
fun FORALL_num (f:'a->bool) (e:num -> 'a) : prop = (FORALL_num_hlp f e Zero);

fun FORALL (f:'a->prop) : prop =
  case get_type() of
    Fin l => FORALL_list f l
  | Infin e => FORALL_num f e
;
(*
fun EQ (x:'a) (y:'a) : bool = (x=y); (* only ''a, since require equality type *)
fun EQ (x:'a) (y:'a) : bool = raise (Info "Requires equality type.");
*)
fun EQ (x:'a) (y:'a) : prop = raise (Info "Requires equality type.");

(*
Löwenheim-Skolem:
Any first-order theory has a countable model. 
We call such model a "domain".
*)
type Domain = string ; (* just random definition *)

type Var = string;

datatype Term =
  Var of Var


(*type assignment = num -> Term;*)
type assignment = Var -> Domain;

fun IN (x:Domain) (y:Domain) : bool =
  raise (Info "not implemented");

datatype Fm =
  Bot
| Top
| In of Term * Term
;


fun Term_interp (a:assignment) (f:Term) : Domain = (
  case f of
    Var v => (a v)
);


fun Fm_interp (a:assignment) (f:Fm) : bool = (
  case f of
    Bot => false
  | Top => true
  | In (x,y) => IN (Term_interp a x) (Term_interp a y)
);
 
fun trueprop (f:Fm) : prop = FORALL (fn a => Fm_interp a f);





(*( if FORALL (fn a => interp a f) then true else false  ) *)

(*
fun refl = 
*)


fun main() = (
  ()
);
