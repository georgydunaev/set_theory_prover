(* polyc Checker.ML & ./a.out  *)
(*
type Var = string
val Var_toString = Int.toString
*)
datatype Var = 
  var of string
fun Var_toString (v:Var) : string = 
  case v of
  var s => s

datatype Term = 
  CV of Var
and Fm =
  CIn of (Term * Term)
| CBot
| CNeg of Fm
| CImpl of (Fm * Fm)
| CFora of (Var * Fm)
| CExis of (Var * Fm)
| CCF of Var (*closed formulas*)

(* ansi pretty printing*)
fun appFm (x:Fm) = 
  case x of
    CIn (t1,t2) => "."^" in "^"."
  | CBot => "Bot"
  | CNeg f => "(not "^(appFm f)^")"
  | CImpl (f1, f2) => "("^(appFm f1)^"-->"^(appFm f2)^")"
  | CFora (v, f) => "(forall "^(Var_toString v)^". "^(appFm f)^")"
  | CExis (v, f) => "(exists "^(Var_toString v)^". "^(appFm f)^")"
  | CCF v => (Var_toString v)
(*
val ppFm = ref appFm;
*)
(* unicode pretty printing (UTF-8)
https://unicode-table.com/en/2200/
*)

val sBot = "\226\138\165"
val sNot = "\194\172"
val sForall = "\226\136\128"
val sExists = "\226\136\131"
val sImpl = "\226\134\146 "
val sSub1 = "\226\130\129"

fun uppFm (x:Fm) = 
  case x of
    CIn (t1,t2) => "."^" in "^"."
  | CBot => sBot
  | CNeg f => ""^sNot^" "^(uppFm f)^""
  | CImpl (f1, f2) => "("^(uppFm f1)^sImpl^(uppFm f2)^")"
  | CFora (v, f) => ""^sForall^" "^(Var_toString v)^" "^(uppFm f)^""
  | CExis (v, f) => ""^sExists^" "^(Var_toString v)^" "^(uppFm f)^""
  | CCF v => (Var_toString v)

val ppFm = ref uppFm;

val Bot = CBot;
val Neg = CNeg;
fun In t1 t2 = CIn (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun Fora v t = CFora (v, t)
fun Exis v t = CExis (v, t)
val CF = CCF;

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

fun FreeInTerm (x:Var)(t:Term): bool =
  case t of
    CV v => (x=v)

fun FreeInFm (x:Var)(A:Fm): bool =
  case A of
    CIn (t1,t2) => ((FreeInTerm x t1) orelse (FreeInTerm x t2))
  | CBot => false
  | CNeg f => (FreeInFm x f)
  | CImpl (f1, f2) => ((FreeInFm x f1) orelse (FreeInFm x f2))
  | CFora (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CExis (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CCF f => false

fun B1(x:Var)(A:Fm)(B:Fm):Thm =
  if (FreeInFm x A) then
    ERROR ("Bernay's rule 1: "^(Var_toString x)^" is a free variable in A:="^(!ppFm A))
  else
    PROVED ((A-->B)-->(A-->(Fora x B)))

fun B2(x:Var)(A:Fm)(B:Fm):Thm =
  if (FreeInFm x B) then
    ERROR ("Bernay's rule 2: "^(Var_toString x)^" is a free variable in B:="^(!ppFm B))
  else
    PROVED ((A-->B)-->((Exis x A)-->B))

fun substT (t:Term) (x:Var) (A:Term) : Term =
  case A of
    CV v => if (v=x) then t else (CV v)

fun substF (t:Term) (x:Var) (A:Fm) : Fm =
  case A of
    CIn (t1,t2) => (In (substT t x t1) (substT t x t1))
  | CBot => Bot
  | CNeg f => Neg (substF t x f)  
  | CImpl (f1, f2) => Impl (substF t x f1) (substF t x f2)
  | CFora (v, f) => Fora v (if (x=v) then f else (substF t x f))
  | CExis (v, f) => Exis v (if (x=v) then f else (substF t x f))
  | CCF f => CF f

fun A12 (x:Var)(t:Term)(A:Fm):Thm = 
    PROVED ((Fora x A)-->(substF t x A))

fun A13 (x:Var)(t:Term)(A:Fm):Thm = 
    PROVED ((substF t x A)-->(Exis x A))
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

fun ppThm (*ppFm:Fm->string*)(A:Thm) : string =
  case A of
    ERROR s => "ERROR: " ^ s
  | PROVED F => "PROVED: " ^ (!ppFm F)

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


fun nan2e (x:Var)(P:Fm): Thm 
  = PROVED ((Neg (Fora x (Neg P))) --> Exis x P)

(* Drinker paradox *)
(* Exis x (In x D --> Fora y (In y D)) *)
(*

*)

fun print_endl s = print (s^"\n")

fun show te = print_endl (ppThm te)
(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)

fun main () =
  let
    val x = var "x"
    val A = var "A"
    val te = (AtoA (CF A))
  in
  (*print_endl (PolyML.makestring te);*)
    show te;
    show (nan2e x (CF A))
  end;
