(*
polyc Checker.ML & ./a.out
polyc Checker.ML && (./a.out | xargs echo -e)
*)
(*ToDo:
1) ( _ /\ _ /\ _ ... _ /\ _ )
2) ommit outer parethesis
3) right associativity of --> and \/, /\
4) closed formula -- yellow
   any formula -- blue
   formula with fixed parameters A(x1, ... , xn)
5) AXIOM: A→ (B→ A)
6) !!! Implement equality of Formulas "UP TO POINTERS"
7) ! How to rename substituted definitions?
   P(x,y,z) ---> P(x, t(a,b,c), z)
   only if substitution is successful
   listfv = get_free_vars(Definition)
   nl = map substT listfv
   P(nl_0, ... ,nl_k)
*)

(*
type Var = string
val Var_toString = Int.toString
*)
type AnsiName = string
type UtfName = string

datatype Name =
  CAU of AnsiName * UtfName (**)

fun AnsiName x =
  case x of
  CAU (a,u) => a

fun UtfName x =
  case x of
  CAU (a,u) => u

datatype Var = 
  var of string

(*
datatype FuncSymb =
  CFS of (Var * (Var list))(*name of functional symbol and names of variables*)

datatype PredSymb =
  CPS of (Var * (Var list))
*)
datatype Term = 
  CV of Var
(*| CFS of (Var * (Term list))*)
| CTRef of (Name * Term ref)
and (*!*)
Fm =
  CIn of (Term * Term)
| CBot
| CNeg of Fm
| CImpl of (Fm * Fm)
| CFora of (Var * Fm)
| CExis of (Var * Fm)
| CCF of Var (*closed formulas*)
(*| CPS of (Var * (Term list))*)
| CFRef of (Name * Fm ref)

val Bot = CBot;
val Neg = CNeg;
fun In t1 t2 = CIn (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun Fora v t = CFora (v, t)
fun Exis v t = CExis (v, t)
val CF = CCF
fun FRef n r = CFRef (n, r)
fun AU s1 s2 = CAU (s1, s2)

infix -->
val op --> = CImpl

datatype Thm =
(*  AXIOM of Fm *)
  PROVED of Fm
| ERROR of string

(**** EXTENSION BY DEFINITIONS ****)
(** definitions of terms **)
(*
fun define_term (t:NewTerm) (u:Term) =
PROVED (Fora x (In x t <--> In x u))
*)
(** definitions of formulas **)

(**** PRETTY PRINTERS ****)
(*
https://stackoverflow.com/questions/5947742/how-to-change-the-output-color-of-echo-in-linux
https://askubuntu.com/questions/1190003/convert-string-to-utf-8-with-terminal-only
Example:
echo "\\\\033[31m RED \\\\033[0m NORMAL \\\\n" | xargs echo -e
print "\027[33;1m\u@\h: \027[31m\W\e[0m\$ ";
print "\n"
print "\027[38;5;004m";
print "\n"
print "\027[0;33;42mI am a Banana.\027[0m\n";
print '\\u2200';
*)
(** common functions **)
(* ANSI-UTF function *)
val USE_UTF=ref false

fun AU_GetName() = if (!USE_UTF) then UtfName else AnsiName

(* coloring constants *)
val USUAL=ref ""
val SETVAR=ref ""
val FMVAR=ref ""
val ENDL=ref "\n"

fun print_endl s = print (s^(!ENDL))

fun paren s = "("^s^")" 
fun parenf s flag = if flag then paren s else s

fun Var_toString (v:Var) : string =
  case v of
  var s => s

(** ansi pretty printer **)
fun appTerm (x:Term) =
  case x of
    CV v => (Var_toString v)
  | CTRef (n,r) => (AU_GetName() n)

fun appFm (x:Fm) =
  case x of
    CIn (t1,t2) => paren((appTerm t1)^" in "^(appTerm t2))
  | CBot => "Bot"
  | CNeg f => paren("not "^(appFm f))
  | CImpl (f1, f2) => paren((appFm f1)^"-->"^(appFm f2))
  | CFora (v, f) => paren("forall "^(Var_toString v)^". "^(appFm f))
  | CExis (v, f) => paren("exists "^(Var_toString v)^". "^(appFm f))
  | CCF v => (Var_toString v)
  | CFRef (n,r) => (AnsiName n)
;

(** unicode pretty printer (UTF-8) **)

val NORMAL="\027[0m"
val RED="\027[31m"
val GREEN="\027[0;32m"
val LGREEN="\027[1;32m"
val BLUE="\027[0;34m"
val LBLUE="\027[1;34m"
val YELLOW="\027[0;33m"

fun SetVar_toString (v:Var) : string =
  case v of
  var s => (!SETVAR)^s^(!USUAL)

fun FmVar_toString (v:Var) : string =
  case v of
  var s => (!FMVAR)^s^(!USUAL)

(* https://unicode-table.com/en/2200/ *)

val sIn = "\226\136\136 "(*the space is intentional*)
val sBot = "\226\138\165 "(*the space is intentional*)
val sTop = "\226\138\164 "(*the space is intentional*)
val sNot = "\194\172"
val sForall = "\226\136\128"
val sExists = "\226\136\131"
val sImpl = "\226\134\146 "(*the space is intentional*)
val sSub1 = "\226\130\129"
val sDefEqv = "\226\137\161 "(*the space is intentional*)
val sDefEq = "\226\137\148 "(*the space is intentional*)

fun uppTerm (x:Term) =
  case x of
    CV v => (SetVar_toString v)
  | CTRef (n,r) => (AU_GetName() n)

fun uppFm_hlp (x:Fm) (flag:bool)=
  case x of
    CIn (t1,t2) => (uppTerm t1)^sIn^(uppTerm t2)
  | CBot => sBot
  | CNeg f => ""^sNot^" "^(uppFm_hlp f true)^""
  | CImpl (f1, f2) => parenf ((uppFm_hlp f1 true)^sImpl^(uppFm_hlp f2 true)) flag
  | CFora (v, f) => sForall^" "^(SetVar_toString v)^" "^(uppFm_hlp f true)
  | CExis (v, f) => sExists^" "^(SetVar_toString v)^" "^(uppFm_hlp f true)
  | CCF v => (FmVar_toString v)
  | CFRef (n,r) => (UtfName n)
;

fun uppFm (x:Fm) = uppFm_hlp (x:Fm) false

(** standard pretty printer **)
val ColoredOutput = true;
(*if ColoredOutput then*)
val ppTerm = ref uppTerm;
val ppFm = ref uppFm;
(*
val ppFm = ref appFm;
*)
fun use_utf () =
  USE_UTF:=true;
  ENDL:="\n";
  ();

fun use_color () =
  USUAL:=NORMAL;
  SETVAR:=RED;
  FMVAR:=LBLUE;
  ();

(** functions depending on pretty printer **)
fun AU_DefEqv() = if (!USE_UTF) then sDefEqv else "<===>"
fun AU_DefEq() = if (!USE_UTF) then sDefEq else ":="

fun ppThm (*ppFm:Fm->string*)(A:Thm) : string =
  case A of
    ERROR s => "ERROR: " ^ s
  | PROVED F => "PROVED: " ^ (!ppFm F)

fun showf (f:Fm) = print_endl (!ppFm f)
fun show te = print_endl (ppThm te)

fun showdt (t:Term) =
  print_endl ("DEFINITION: "^
  (case t of
   CTRef (n, r) => ((AU_GetName() n)^(AU_DefEq())^((!ppTerm) (!r)))
  | _ => "ERROR: Not a definition."))
fun showdf (f:Fm) =
  print_endl ("DEFINITION: "^
  (case f of
   CFRef (n, r) => ((AU_GetName() n)^(AU_DefEqv())^((!ppFm) (!r)))
  | _ => "ERROR: Not a definition."))


(**** AXIOMS & BASIC DEFINITIONS ****)

val Top = FRef (AU "Top" sTop) (ref (Bot-->Bot))

fun A0 (x:Var) : Thm =
  PROVED (Exis x Top);

fun A1 (A:Fm)(B:Fm) : Thm =
  PROVED (A-->(B-->A));

fun A2 (A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED ((A-->(B-->C))-->((A-->B)-->(A-->C)));

fun Gen (x:Var) (phi:Fm) : Thm
  = (PROVED (Fora x phi));

fun FreeInTerm (x:Var)(t:Term): bool =
  case t of
    CV v => (x=v)
  | CTRef (n, r) => (FreeInTerm x (!r))

fun FreeInFm (x:Var)(A:Fm): bool =
  case A of
    CIn (t1,t2) => ((FreeInTerm x t1) orelse (FreeInTerm x t2))
  | CBot => false
  | CNeg f => (FreeInFm x f)
  | CImpl (f1, f2) => ((FreeInFm x f1) orelse (FreeInFm x f2))
  | CFora (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CExis (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CCF f => false
  | CFRef (n,r) => (FreeInFm x (!r))
;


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

fun term_eq (t1:Term) (t2:Term) = (t1=t2)

fun substT (t:Term) (x:Var) (A:Term) : Term =
  case A of
    CV v => if (v=x) then t else (CV v)
  | CTRef (n, r) =>
    (let
      val st = (!r)
      val nt = substT t x st
    in
      if (term_eq nt st) then
        CTRef (n,r)
      else
        CTRef (
        AU ((AnsiName n)^"["^(Var_toString x)^"/"^"."^"]")
           ( (UtfName n)^"["^(Var_toString x)^"/"^"."^"]")
        ,ref nt)
    end);

fun substF (t:Term) (x:Var) (A:Fm) : Fm =
  case A of
    CIn (t1,t2) => (In (substT t x t1) (substT t x t1))
  | CBot => Bot
  | CNeg f => Neg (substF t x f)  
  | CImpl (f1, f2) => Impl (substF t x f1) (substF t x f2)
  | CFora (v, f) => Fora v (if (x=v) then f else (substF t x f))
  | CExis (v, f) => Exis v (if (x=v) then f else (substF t x f))
  | CCF f => CF f
  | CFRef (n,r) =>
    (let
      val sf = (!r)
      val nf = substF t x sf
    in
      if nf=sf then CFRef (n,r) else CFRef (n,ref nf)
    end)
;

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
fun DP_fm (x:Var) (y:Var) (D:Term) =
  Exis x ((In (CV x) D) --> (Fora y (In (CV y) D)))


(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)
(* https://github.com/polyml/polyml/blob/master/basis/TextIO.sml *)

open IO
open TextIO
(*open TextStreamIO*)
fun main() = (
  use_color();
  use_utf();
  let
    val x = var "x"
    val y = var "y"
    val m = var "m"
    val A = var "A"
    val B = var "B"
    val C = var "C"
    val te = (AtoA (CF A))
    val AA = (CF A)
    val BB = (CF B)
    val CC = (CF C)
  in
    showdf Top;
    show (A0 x);
    show (A1 AA BB);
    show (A2 AA BB CC);
    (*let
      val s = input stdIn
    in
      (print (s^"\n"))
    end*)
    show te;
    show (nan2e x (CF A));
    showf (DP_fm x y (CV m));
    ()
  end);

