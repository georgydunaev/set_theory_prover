(*datatype Var =
 V of int*)
type Var = int

datatype Term = 
  var of Var
and Fm =
  CIn of (Term * Term)
| CBot
| CImpl of (Fm * Fm)
| CFora of (Var * Fm)

(* prttyprinting*)
fun ppFm (x:Fm)= 
case x of
  CIn (t1,t2) => "."^" in "^"."
| CBot => "Bot"
| CImpl (x1, x2) => (ppFm x1)^"-->"^(ppFm x2)
| CFora (v, x2) => "(forall x"^(Int.toString v)^". "^(ppFm x2)^")"

val Bot = CBot;
fun In t1 t2 = CIn (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun Fora v t = CFora (v, t)

datatype Thm =
  PROVED of Fm
| ERROR of string


infix -->
val op --> = CImpl

fun A1 (A:Fm)(B:Fm) : Thm =
  PROVED (A-->(B-->A));

fun A2 (A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED ((A-->(B-->C))-->((A-->B)-->(A-->C)));

fun Gen (x:Var) (phi:Fm) : Thm 
  = (PROVED (Fora x phi));

(*
fun A1 (A:Fm)(B:Fm) : Thm =
  PROVED (Impl A (Impl B A));

fun A2 (A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED (Impl (Impl A (Impl B C)) );
*)
(* thm to fm *)
fun t2f (A : Thm) (f:Fm -> Thm) : Thm =
  case A of
    ERROR s => ERROR s
  | PROVED FA => (f FA)

fun ppThm (A:Thm) : string =
  case A of
    ERROR s => "ERROR: " ^ s
  | PROVED F => "PROVED: "^(ppFm F)

fun MP (A:Thm)(AtoB:Thm) : Thm =
  t2f A    (fn FA1 =>
  t2f AtoB (fn FAtoB =>
  case FAtoB of
    CImpl (FA2,B) =>
  if (FA1 = FA2) then PROVED B else ERROR "MP2" 
  | _ => ERROR "MP1"
  ))

(* instead of
fun MP (A:Thm)(AtoB:Thm) : Thm =
  case A of
    ERROR s => ERROR s
  | PROVED FA1 =>
  case AtoB of
    ERROR s => ERROR s
  | PROVED FAtoB =>
  case FAtoB of
    CImpl (FA2,B) =>
  if (FA1 = FA2) then PROVED B else ERROR "MP2" 
  | _ => ERROR "MP1"
*)

fun AtoA (A:Fm): Thm = MP (A1 A A) (MP (A1 A (A-->A)) (A2 A (A-->A) A))


fun print_endl s = print (s^"\n")

(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)

fun main () =
  let val te=(AtoA Bot) in
  (*print_endl (PolyML.makestring te);*)
  print_endl (ppThm te)
  end;
