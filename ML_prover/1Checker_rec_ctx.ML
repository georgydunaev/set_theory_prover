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
8) Printing:
   P instead of P(). Done.
   P(tA/x, y, tB/z) instead of P(tA/x, y/y, tB/z)
9) ToDo:
https://de.wikipedia.org/wiki/Systeme_nat%C3%BCrlichen_Schlie%C3%9Fens
10) "Theorems-as-trees" approach gives more flexibility:
no constant moving to Ctx and backward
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
| CAnd of (Fm * Fm)
| COr of (Fm * Fm)
| CFora of (Var * Fm)
| CExis of (Var * Fm)
| CCF of Var (*closed formulas*) (*deprecated*)
| CPS of (Var * (Term list)) (*Predicate Symbols for
 formulas with fixed finite amount of variables*)
(*| CAF of Var (* "any formulas" - for formulas with any variables *)*)
| CFRef of (Name * Fm ref)

val Bot = CBot;
val Neg = CNeg;
fun In t1 t2 = CIn (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun And t1 t2 = CAnd (t1, t2)
fun Or t1 t2 = COr (t1, t2)
fun Fora v t = CFora (v, t)
fun Exis v t = CExis (v, t)
val CF = CCF
fun PS s1 s2 = CPS (s1, s2)
(*val AF = CAF *)
fun FRef n r = CFRef (n, r)

fun AU s1 s2 = CAU (s1, s2)

infix -->
val op --> = CImpl

infix /\
val op /\ = CAnd

infix \/
val op \/ = COr

type Ctx = Fm list (* Context *)
(*
type Stmt = Ctx * Fm (* Statement *)
*)
datatype Stmnt
  CEmpty of Fm
| CVdash of Fm * 

type Goal = Stmt

datatype Thm =
(*  AXIOM of Fm *)
(*  CCHEATED
|*) CPROVED of Stmt * Prf (*Ctx * Fm*)
| CERROR of string
and Prf =
  Ccheat_prf
| CA0_prf of Ctx
| CA1_prf of Ctx * Fm * Fm
| CA2_prf of Ctx * Fm * Fm * Fm
| CMP_prf of Prf * Prf

(*val CHEATED = CCHEATED*)
val cheat_prf = Ccheat_prf

exception NoProof

(* getter *)
fun proof (t:Thm): Prf =
  case t of
  (*  CCHEATED => Ccheat_prf
  | *) CPROVED (S, P) => P
  | _ => raise NoProof

fun A0_prf l = CA0_prf l
fun A1_prf l a b = CA1_prf (l,a,b)
fun A2_prf l a b c = CA2_prf (l,a,b,c)
fun MP_prf a b = CMP_prf (a,b)


(*
Write a proof
*)
(** Tactics **)
(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)
type Goal         = Stmt (*Fm list * Fm*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

(* 
e : Tactic -> Proof
*)

(**
(A |- B) : Goal
[|- A->B] : Goal list

(|- A->B) : Goal
[ A |- B] : Goal list

(fun va (x:Thm list) : Thm =
case x of
  [t0] => Ded t0
| _ => ERROR "validation error"
) : Validation === (Thm list -> Thm)
**)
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
  | CAnd (f1, f2) => paren((appFm f1)^"/\\"^(appFm f2))
  | COr (f1, f2) => paren((appFm f1)^"\\/"^(appFm f2))
  | CFora (v, f) => paren("forall "^(Var_toString v)^", "^(appFm f))
  | CExis (v, f) => paren("exists "^(Var_toString v)^", "^(appFm f))
  | CCF v => (Var_toString v)
  | CPS (v, l) => (Var_toString v)^
  (case l of [] => "" | _ => "("^(String.concatWith "," (map appTerm l))^")")
  (*| CAF v => (Var_toString v)*)
  | CFRef (n,r) => (AnsiName n)
;


(** terminal codes **)
val NORMAL="\027[0m"
val RED="\027[31m"
val GREEN="\027[0;32m"
val LGREEN="\027[1;32m"
val BLUE="\027[0;34m"
val LBLUE="\027[1;34m"
val YELLOW="\027[0;33m"

val s48="\027(0\106\027(B"
val s24="\027(0\107\027(B"
val s68="\027(0\108\027(B"
val s26="\027(0\109\027(B"
val s2468="\027(0\110\027(B"
val s46="\027(0\113\027(B"
val s268="\027(0\116\027(B"
val s248="\027(0\117\027(B"
val s468="\027(0\118\027(B"
val s246="\027(0\119\027(B"
val s28="\027(0\120\027(B"

(* (* https://en.wikipedia.org/wiki/Box-drawing_character#Unix,_CP/M,_BBS *)
    print_endl s48;
    print_endl s24;
    print_endl s68;
    print_endl s26;
    print_endl s2468;
    print_endl s46;
    print_endl s268;
    print_endl s248;
    print_endl s468;
    print_endl s246;
    print_endl s28;
*)
fun SetVar_toString (v:Var) : string =
  case v of
  var s => (!SETVAR)^s^(!USUAL)

fun FmVar_toString (v:Var) : string =
  case v of
  var s => (!FMVAR)^s^(!USUAL)

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(*the space bars below are intentional*)
val sIn = "\226\136\136 "
val sBot = "\226\138\165 "
val sTop = "\226\138\164 "
val sNot = "\194\172"
val sForall = "\226\136\128"
val sExists = "\226\136\131"
val sImpl = "\226\134\146 "
val sAnd = "\226\136\167 "
val sOr = "\226\136\168 "
val sSub1 = "\226\130\129"
val sDefEqv = "\226\137\161 "
val sDefEq = "\226\137\148 "
val sEmptySet = "\226\136\133"
val sDerives = "\226\138\162 "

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
  | CAnd (f1, f2) => parenf ((uppFm_hlp f1 true)^sAnd^(uppFm_hlp f2 true)) flag
  | COr (f1, f2) => parenf ((uppFm_hlp f1 true)^sOr^(uppFm_hlp f2 true)) flag
  | CFora (v, f) => sForall^" "^(SetVar_toString v)^" "^(uppFm_hlp f true)
  | CExis (v, f) => sExists^" "^(SetVar_toString v)^" "^(uppFm_hlp f true)
  | CCF v => (FmVar_toString v)
  | CPS (v, l) => (FmVar_toString v)^
  (case l of [] => "" | _ => "("^(String.concatWith "," (map uppTerm l))^")")
  (*| CAF v => (FmVar_toString v)*)
  | CFRef (n,r) => (UtfName n)
;

fun uppFm (x:Fm) = uppFm_hlp (x:Fm) false

(*
fun ppThm (*ppFm:Fm->string*)(A:Thm) : string =
  case A of
    CERROR s => "ERROR: " ^ s
  | CPROVED (C,F) => "PROVED: " ^ (!ppFm F)
*)

fun appStmt (A:Stmt) : string =
  case A of
    (C,F) => (String.concatWith ";" (map (appFm) C) ) ^ "|-" ^ (appFm F)

fun uppStmt (A:Stmt) : string =
  case A of
    (C,F) => (String.concatWith ";" (map (uppFm) C) ) ^ sDerives ^ (uppFm F)


fun appThm (A:Thm) : string =
  case A of
    CERROR s => "ERROR: " ^ s
  | CPROVED (S,_) => appStmt S

fun uppThm (A:Thm) : string =
  case A of
    CERROR s => "ERROR: " ^ s
  | CPROVED (S,_) => uppStmt S

(** standard pretty printer **)
(*if ColoredOutput then*)
val ppTerm = ref uppTerm;
val ppFm = ref uppFm;
val ppThm = ref uppThm;
val ppStmt = ref uppStmt;
(*
val ppFm = ref appFm;
*)
val UnicodeOutput = ref true;
fun use_utf () =
  USE_UTF:=true;
  ENDL:="\n";
  ();

val ColoredOutput = ref true;
fun use_color () =
  USUAL:=NORMAL;
  SETVAR:=RED;
  FMVAR:=LBLUE;
  ();

(** functions depending on pretty printer **)
fun AU_DefEqv() = if (!USE_UTF) then sDefEqv else "<===>"
fun AU_DefEq() = if (!USE_UTF) then sDefEq else ":="


val ERROR = CERROR
fun PROVED C F p = CPROVED ((C, F),p)

(* show term *)
fun showTerm (f:Term) = print_endl (!ppTerm f)
(* show formula *)
fun showFm (f:Fm) = print_endl (!ppFm f)
(* show statement *)
fun showStmt (st:Stmt) = print_endl (!ppStmt st)
(* show theorem *)
fun showThm (te:Thm) = print_endl (!ppThm te)
(*fun apply (F:Fm) (T:Thm) = *)


fun showDefTerm (t:Term) =
  print_endl ("DEFINITION: "^
  (case t of
   CTRef (n, r) => ((AU_GetName() n)^(AU_DefEq())^((!ppTerm) (!r)))
  | _ => "ERROR: Not a definition."))

fun showDefFm (f:Fm) =
  print_endl ("DEFINITION: "^
  (case f of
   CFRef (n, r) => ((AU_GetName() n)^(AU_DefEqv())^((!ppFm) (!r)))
  | _ => "ERROR: Not a definition."))


(**** AXIOMS & BASIC DEFINITIONS ****)

val Top = FRef (AU "Top" sTop) (ref (Bot-->Bot))

fun A0 (l:Ctx)(x:Var) : Thm =
  PROVED l (Exis x Top) (A0_prf l);

fun A1 (l:Ctx)(A:Fm)(B:Fm) : Thm =
  PROVED l (A-->(B-->A)) (A1_prf l A B);

fun A2 (l:Ctx)(A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED l ((A-->(B-->C))-->((A-->B)-->(A-->C))) (A2_prf l A B C);

fun ANegE (l:Ctx)(A:Fm) : Thm =
  PROVED l ((Neg A)-->(A-->Bot)) cheat_prf;

fun ANegI (l:Ctx)(A:Fm) : Thm =
  PROVED l ((A-->Bot)-->(Neg A)) cheat_prf;

fun NegI (l:Ctx)(d:Thm) : Thm =
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,(CImpl (A, Bot))),p) =>
    PROVED l (Neg A) cheat_prf
  | _ => ERROR "Not an imp to bot."
;

fun Gen (l:Ctx)(x:Var) (phi:Fm) : Thm
  = PROVED l (Fora x phi) cheat_prf;

fun FreeInTerm (x:Var)(t:Term): bool =
  case t of
    CV v => (x=v)
  | CTRef (n, r) => (FreeInTerm x (!r))

val conj_list : bool list -> bool =
 foldr (fn (x,y) => x andalso y) true

fun FreeInFm (x:Var)(A:Fm): bool =
  case A of
    CIn (t1,t2) => ((FreeInTerm x t1) orelse (FreeInTerm x t2))
  | CBot => false
  | CNeg f => (FreeInFm x f)
  | CImpl (f1, f2) => ((FreeInFm x f1) orelse (FreeInFm x f2))
  | CAnd (f1, f2) => ((FreeInFm x f1) orelse (FreeInFm x f2))
  | COr (f1, f2) => ((FreeInFm x f1) orelse (FreeInFm x f2))
  | CFora (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CExis (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CCF f => false
  | CPS (v, l) => conj_list (map (FreeInTerm x) l)
  (*| CAF v => true*)
  | CFRef (n,r) => (FreeInFm x (!r))
;


fun B1(l:Ctx)(x:Var)(A:Fm)(B:Fm):Thm =
  if (FreeInFm x A) andalso (conj_list (map (FreeInFm x) l)) then
    ERROR ("Bernay's rule 1: "^(Var_toString x)^" is a free variable in A:="^(!ppFm A))
  else
    PROVED l ((A-->B)-->(A-->(Fora x B))) cheat_prf

fun B2(l:Ctx)(x:Var)(A:Fm)(B:Fm):Thm =
  if (FreeInFm x B) andalso (conj_list (map (FreeInFm x) l)) then
    ERROR ("Bernay's rule 2: "^(Var_toString x)^" is a free variable in B:="^(!ppFm B))
  else
    PROVED l ((A-->B)-->((Exis x A)-->B)) cheat_prf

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
  | CAnd (f1, f2) => And (substF t x f1) (substF t x f2)
  | COr (f1, f2) => Or (substF t x f1) (substF t x f2)
  | CFora (v, f) => Fora v (if (x=v) then f else (substF t x f))
  | CExis (v, f) => Exis v (if (x=v) then f else (substF t x f))
  | CCF f => CF f
  | CPS (v, l) => PS v (map (substT t x) l)
 (* | CAF v => CAF v ???*)
  | CFRef (n,r) =>
    (let
      val sf = (!r)
      val nf = substF t x sf
    in
      if nf=sf then CFRef (n,r) else CFRef (n,ref nf)
    end)
;

fun A12 (l:Ctx)(x:Var)(t:Term)(A:Fm):Thm = 
    PROVED l ((Fora x A)-->(substF t x A)) cheat_prf

fun A13 (l:Ctx)(x:Var)(t:Term)(A:Fm):Thm = 
    PROVED l ((substF t x A)-->(Exis x A)) cheat_prf
(*
fun A1 (A:Fm)(B:Fm) : Thm =
  PROVED (Impl A (Impl B A));

fun A2 (A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED (Impl (Impl A (Impl B C)) );
*)
(* thm to fm *)
(*
fun t2f (A : Thm) (f:Fm -> Thm) : Thm =
  case A of
    ERROR s => ERROR s
  | PROVED l FA => (f FA)


fun MP (l:Ctx)(A:Thm)(AtoB:Thm) : Thm =
  t2f A    (fn FA1 =>
  t2f AtoB (fn FAtoB =>
  case FAtoB of
    CImpl (FA2,B) =>
  if (FA1 = FA2) then PROVED l B else ERROR "MP2"
  | _ => ERROR "MP1"
  ))
*)

(* ToDo:  NOOO! it is already available by just "f1=f2"*)
(* almost useless
fun Term_eq (t1:Term)(t2:Term) = 
  case (t1, t2) of
    (_, _) => false

fun Fm_eq (f1:Fm)(f2:Fm) = 
  case (f1, f2) of
    (CIn (t1,t2),CIn (t1',t2')) => (Term_eq t1 t1') andalso (Term_eq t1 t1')
  | (CBot,CBot) => true
  | (CNeg f,CNeg f') => (Fm_eq f f')
  | (CImpl (f1, f2), CImpl (f1', f2')) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | CAnd (f1, f2) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | COr (f1, f2) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | CFora (v, f) => (not(x=v) orelse (FreeInFm x f))
  | CExis (v, f) => (not(x=v) orelse (FreeInFm x f))
  | (CCF f,CCF f') => f=f'
  | CFRef (n,r) => (FreeInFm x (!r))
  |  (_, _) => false
*)

fun Fm_eq (F1:Fm) (F2:Fm) : bool = (F1 = F2) 

fun merge_contexts (l1:Ctx) (l2:Ctx) : Ctx * bool =
  if (l1 = l2) then (l1, true) else ([], false)

(* instead of*)
fun MP (A:Thm)(AtoB:Thm) : Thm =
  case A of
    CERROR s => ERROR s
  | CPROVED ((l1, FA1), p1) =>
  case AtoB of
    CERROR s => ERROR s
  | CPROVED ((l2, FAtoB), p2) =>
  case FAtoB of
    CImpl (FA2,B) =>
    let
      val (l, flag) = merge_contexts l1 l2
    in 
      if (Fm_eq FA1 FA2) andalso flag then
        PROVED l B (MP_prf (proof A) (proof AtoB))
      else
        ERROR "MP2"
    end
  | _ => ERROR "MP1"


fun Ded (T:Thm): Thm =
  case T of
    CERROR s => ERROR s
  | CPROVED ((l, FT), p) =>
  case l of
    [] => ERROR "There are no assumptions in the Ctx."
  | h :: t => PROVED t (Impl h FT) cheat_prf

fun CHEAT1 (w:Var)(x:Var)(y:Var)(P:Term)(m:Var) =
  PROVED [Exis w (In (CV w) P)] 
    (Exis x (And (In (CV x) P) ((In (CV x) P) --> (Fora y (In (CV y) P))))) cheat_prf

exception WIP
fun check (p:Prf) : Thm =
  case p of
    Ccheat_prf => raise WIP
  | CA0_prf l => raise WIP
  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx * Fm * Fm*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx * Fm * Fm * Fm*)
  | CMP_prf (t1,t2) => MP (check t1) (check t2)(*Thm * Thm*)

fun AtoA (l:Ctx)(A:Fm): Thm
  = MP (A1 l A A) (MP (A1 l A (A-->A)) (A2 l A (A-->A) A))

fun AtoA_prf (l:Ctx)(A:Fm):Prf
  = MP_prf (A1_prf l A A) (MP_prf (A1_prf l A (A-->A)) (A2_prf l A (A-->A) A))



fun nan2e (l:Ctx)(x:Var)(P:Fm): Thm 
  = PROVED l ((Neg (Fora x (Neg P))) --> Exis x P) cheat_prf

(* Drinker paradox *)
(* Exis x (In x D --> Fora y (In y D)) *)
(*
*)
fun DP_fm (x:Var) (y:Var) (P:Term) =
  Exis x ((In (CV x) P) --> (Fora y (In (CV y) P)))

fun a001 (x:Var) (y:Var) (P:Term) =
  Neg (Fora x(Neg ((In (CV x) P) --> (Fora y (In (CV y) P)))))

fun a002 (x:Var) (y:Var) (D:Term) =
  Fora x(Neg ((In (CV x) D) --> (Fora y (In (CV y) D))))

fun a003 (x:Var) (y:Var) (D:Term) =
  (Neg ((In (CV x) D) --> (Fora y (In (CV y) D))))

fun a004 (x:Var) (y:Var) (D:Term) =
  ((In (CV x) D) /\ Neg (Fora y (In (CV y) D)))
(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)
(* https://github.com/polyml/polyml/blob/master/basis/TextIO.sml *)

open IO
open TextIO
(*open TextStreamIO*)
    val x = var "x"
    val y = var "y"
    val v = var "v"
    val w = var "w"
    val m = var "m"
    val A = var "A"
    val B = var "B"
    val C = var "C"
    val P = var "P"
    val tP = CV P

(*
fun B2i (TAtoB:Thm) : Thm =
case TAtoB of
  CERROR s => CERROR s
| CPROVED SAtoB =>
case SAtoB of
  (l, FAtoB) =>
case FAtoB of
| CImpl (A, B) =>
  MP 
*)

fun drinker() = (
  let
    val ctx1 = [Exis w (In (CV w) tP)]
    val longprop = (And (In (CV x) tP) ((In (CV x) tP) --> (Fora y (In (CV y) tP))))


    val s03 = PROVED [Exis w (In (CV w) tP)] 
    (Impl (Fora x (Neg longprop)) Bot) cheat_prf
    (*val s02' = PROVED [Exis w (In (CV w) tP)] 
    (Neg (Fora x (Neg longprop)))*)
    val s02 = NegI ctx1 s03
    (* val s01' = (CHEAT1 w x y tP m) *)
    val imp = nan2e ctx1 x longprop
    val s01 = MP s02 imp
    val s00 = Ded s01
    val goal00 = ([], Impl (Exis w (In (CV w) tP)) (Exis x longprop))
  in
    (* Forward reasoning *)
    showThm s00;
    showThm s01;
    showThm imp;
    showThm s02;
    showThm s03; (*cheat*)
    (* Backward reasoning *)
    print "Goal00: "; showStmt goal00;
    ()
  end
)

fun applyTac (tac:Tactic) (goal:Goal) : Goal list = []

fun main() = (
  use_color();
  use_utf();
  let
    val AA = (CF A)
    val BB = (CF B)
    val CC = (CF C)
    val te_prf = (AtoA_prf [] AA)
    val te = (AtoA [] AA) (* closed formula just for being able to print
    the statement of AtoA . Also (check te_prf) = te . *)
  in
    showDefFm Top;
    print "Axiom A0 (for any variable x): ";
    showThm (A0 [] x);
    print "Axiom scheme A1 (for any formulas A, B): ";
    showThm (A1 [] AA BB);
    print "Axiom scheme A2 (for any formulas A, B, C): ";
    showThm (A2 [] AA BB CC);
    (*let
      val s = input stdIn
    in
      (print (s^"\n"))
    end*)
    print "Theorem 1 (for any formula A): "; showThm (check te_prf); (* AtoA *)
(*    show (nan2e [] x (CF A));
    showFm (DP_fm x y (CV m));
    showFm (a001 x y (CV m));
    showFm (a002 x y (CV m));
    showFm (a003 x y (CV m));
    showFm (a004 x y (CV m));*)
    (*showThm (CHEAT1 w x y (CV P) m);*)
    print "Drinker paradox: "; drinker();
    (*
    print_endl "\124 \120  "; (*\x1b(0\x$i\x1b(B*)
    print_endl "\124 \120";
    print_endl "\226\143\144";
    print_endl "\226\143\144";*)
    ()
  end);

