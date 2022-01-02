(*
polyc Checker.ML & ./a.out
polyc Checker.ML && (./a.out | xargs echo -e)
*)
(*
https://stackoverflow.com/questions/5947742/how-to-change-the-output-color-of-echo-in-linux
https://askubuntu.com/questions/1190003/convert-string-to-utf-8-with-terminal-only
Example:
echo "\\\\033[31m RED \\\\033[0m NORMAL \\\\n" | xargs echo -e
*)

val USUAL=ref ""
val SETVAR=ref ""
val FMVAR=ref ""
val ENDL=ref "\\\\n"

val NORMAL="\\\\033[0m"
val RED="\\\\033[31m"
val GREEN="\\033[0;32m"
val LGREEN="\\\\033[1;32m"
val BLUE="\\\\033[0;34m"
val LBLUE="\\\\033[1;34m"
val YELLOW="\\\\033[0;33m"

val ColoredOutput = false;
(*if ColoredOutput then*)

fun configgg () =
  (*ENDL:="\n";
  USUAL:=NORMAL;
  SETVAR:=RED;
  FMVAR:=LBLUE;*)
  ();

(*else
  ()*)

(*
print "\e[33;1m\u@\h: \e[31m\W\e[0m\$ ";
print "\n"
print "\033[38;5;004m";
print "\n"
*)
(*print "\\033[0;33;42mI am a Banana.\\033[0m\n";
print "ertyuio\n";
print "\033[31m RED \033[0m NORMAL \n";
print "\\e[31m RED \\e[0m NORMAL \n";
print "wew\n";
print '\\u2200';
*)


(*
type Var = string
val Var_toString = Int.toString
*)
datatype Var = 
  var of string

fun Var_toString (v:Var) : string =
  case v of
  var s => s

fun SetVar_toString (v:Var) : string =
  case v of
  var s => (!SETVAR)^s^(!USUAL)

fun FmVar_toString (v:Var) : string =
  case v of
  var s => (!FMVAR)^s^(!USUAL)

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
val sImpl = "\226\134\146 "(*the space is needed*)
val sSub1 = "\226\130\129"
(*
"\226\138\165 \194\172 \226\136\128 \226\136\131 \226\134\146 \226\130\129";
*)
fun uppFm (x:Fm) =
  case x of
    CIn (t1,t2) => "."^" in "^"."
  | CBot => sBot
  | CNeg f => ""^sNot^" "^(uppFm f)^""
  | CImpl (f1, f2) => "("^(uppFm f1)^sImpl^(uppFm f2)^")"
  | CFora (v, f) => ""^sForall^" "^(SetVar_toString v)^" "^(uppFm f)^""
  | CExis (v, f) => ""^sExists^" "^(SetVar_toString v)^" "^(uppFm f)^""
  | CCF v => (FmVar_toString v)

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

(*ToDo:
1) ( _ /\ _ /\ _ ... _ /\ _ )
2) ommit outer parethesis
3) right associativity of -->
*)

fun AtoA (A:Fm): Thm = MP (A1 A A) (MP (A1 A (A-->A)) (A2 A (A-->A) A))


fun nan2e (x:Var)(P:Fm): Thm 
  = PROVED ((Neg (Fora x (Neg P))) --> Exis x P)

(* Drinker paradox *)
(* Exis x (In x D --> Fora y (In y D)) *)
(*

*)

fun print_endl s = print (s^"\\\\n")

fun show te = print_endl (ppThm te)
(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)
(* https://github.com/polyml/polyml/blob/master/basis/TextIO.sml *)
open IO
open TextIO
(*open TextStreamIO*)

fun main () =
  configgg();
  let
    val x = var "x"
    val A = var "A"
    val B = var "B"
    val C = var "C"
    val te = (AtoA (CF A))
    val AA = (CF A)
    val BB = (CF B)
    val CC = (CF C)
  in
    (*print_endl (PolyML.makestring te);*)
    (*print "\\\\033[31m RED \\\\033[0m NORMAL \\\\n";*)
    show (A1 AA BB);
    (let
      val s = input stdIn
    in
      (print (s^"\\\\n"))
    end);
    show (A2 AA BB CC);
    show te;
    show (nan2e x (CF A))
  end;

(*
print "\033[0m";

*)
