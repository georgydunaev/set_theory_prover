(* Use first:
polyc 0Checker_simp_ctx.ML && ./a.out

polyc Checker.ML & ./a.out
rlwrap poly --use 0Checker_simp_ctx.ML
polyc Checker.ML && (./a.out | xargs echo -e)
*)
(*ToDo:
самое важное:
оставить только юникод, чтобы быстрее было
реализовать определения
остальное убрать
подстановки в синтаксис не вводить
F1 & F2 => \exists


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
   nl = map Term_subst listfv
   P(nl_0, ... ,nl_k)
8) Printing:
   P instead of P(). Done.
   P(tA/x, y, tB/z) instead of P(tA/x, y/y, tB/z)
9) ToDo:
https://de.wikipedia.org/wiki/Systeme_nat%C3%BCrlichen_Schlie%C3%9Fens
10) "Theorems-as-trees" approach gives more flexibility:
no constant moving to Ctx and backward
11) e : Tactic -> Proof
12) Add all inference rules
13) Add all corresponding basic tactics
14) Neg (Fora x( Neg A))--> Exis x A
15) Add formulas with arbitrary variables.
Each of them has a list of delayed substitutions.
And list of variables, which should not be free in it.
16) Verified tactics
17) Prove A|-A B|-B ==> A,B|-(A/\B) using THENL
*)
(*
Why I have to restrict myself with the 1st order logic?
In order to escape definition of simple typed lambda calculus.
But types there are cool.
Exists : ('a -> bool) -> bool.
Why escape it?
Afraid of ??? .
Exists : (set -> bool) -> bool.
(Forall W, (A -> B -> W) -> W) <-> (A/\B)
(Forall W, (A -> W) -> (B -> W) -> W) <-> (A\/B)
->
(notA)\/B

((A->Bot)->B) <-> (A\/B)
чтобы точно знать какие типы исполььзуются, не иметь подстановок и т.д.

Тогда придётся вручную добавлять

<-> (A/\B)
Forall f. f a =
*)
open IO
open TextIO
(*open TextStreamIO*)

exception WIP
exception NoProof
exception excErr of string

(** Error strings **)
val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution."
(** Datatypes **)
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
  
(*** FORMATION ***)
(*
datatype Name = 
  name of string
*)

(*type Name = string*)



datatype Var =
  var of string (*any variable*)

(*maybe also add a valence to Var type:

datatype Var =
  var of string * int
  
*)


(*
datatype BVar =
  bvar of Var

datatype FVar =
  fvar of Var

datatype GVar = (*generic variable *)
  fgv of FVar
| bgv of BVar
*)

(*
datatype BVar =
  bvar of string (*bound variable*)

datatype FVar =
  fvar of string (*free variable*)
*)
(*
datatype FuncSymb =
  CFS of (Var * (Var list))(*name of functional symbol and names of variables*)

datatype PredSymb =
  CPS of (Var * (Var list))
*)
(* Restrictions *)
datatype Occurence =
 CFree | CBound

(*
variable for a functional symbol also can be either

переменные -- это функциональные символы нулевой валентности
замкнутые формулы -- это предикатные символы нулевой валентности

и те и те могут быть в подстановке
подстановка это терм и имя
*)

datatype Term =
  CVO of (Var * Occurence)
 | Cc  (*just arbitrary constant from the signature
 -- may serve as f(c/x) = f#x = "x is not FV of f"*)
 | CIota of FmRestr
 | CFS of (Var * Occurence * (TermRestr list))
 (* here "Occurence" mean whether a function symbol is free or bounded. (arbitrary or fixed) *)
(*| CTRef of (Name * Term ref)  (* deprecated: delete it! *)*)
and (*!*)
(*TermRestr = ((Var * Term) list) * (Var list)
and*)
TermRestr = (*todo rename to TSubst*)
  (*CNotIn of Var
|*) CTermSubst of Var * Term (* here there is no need for VALENCE of Var,
since it should always be 0 

Maybe implement like this:


datatype Valence = 
  val of int

Then
CTermSubst of Name * Term

а что если подстановку вместо ФУНКЦИОНАЛЬНОГО СИМВОЛА реализовывать?

*)
and
FmRestr = CFmSubst of Var * Fm (* насколько такого рода обобщения обоснованы? *)
and
Fm =
  CIn of (Term * Term)
| CEq of (Term * Term)
| CBot
| CNeg of Fm
| CImpl of (Fm * Fm)
| CAnd of (Fm * Fm)
| COr of (Fm * Fm)
| COFora of (Var * Fm) (* idea: rename to COFora , and
 define CFora with binding of variables. So it will always be really Free or Bound *)
| COExis of (Var * Fm)
| CCF of Var (*closed formulas*) (*deprecated, since CCF v === CPS v [] *)
| CPS of (Var * Occurence * (TermRestr list)) (*Predicate Symbols for
 formulas with fixed finite amount of variables*)
 (*ALSO DEPRECATED! not really...*)
(*| CAF of Var (* "any formulas" - for formulas with any variables *)*)
| CRF of Var * (TermRestr list) (* restricted by substitutions formulas *) (** это нужно только для аксиом.
И то, аксиомы заменены на дедуктивные правила вывода.
Для обычной математики не требуются утверждения с произвольным колическвом переменных.
Все сущности, которые будут требовать необычные требования -- будут определены специальным образом, как термы.
Квантификация по формулам будет недоступна.
{x in X :  phi(x,y,z, ...)}
Спецификация не требует никаких проверок формулы, т.к. задана в виде терма, а не получена консервативным расширением теории.
Консервативное расширение позволяет вводить новый функциональный символ, который является связанным.
Это отдельный механизм, который будет разработан (после?).

С одной стороны, не хочется увеличивать количество конструкторв. Но это проще.
С другой, написать достаточно гибкую систему введения новых аксиом -- сложно. И непонятно, как проверять... Как проверить?

Если вводить аксиомы теории множеств, то система теряет гибкость.
Перечислим какие требования бывают в аксиомах:
Только одно: не быть свободной переменной формулы для регулярности и сепарации.
Intro and elim of separation:
t \in {x in X :  phi(x,y,z, ...)} <=> x[t/x] in X  /\ (phi[t/x] )
Что если такая подстановка терма t вместо x внутри phi невозможна? (для фиксированной формулы phi и фиксированного терма t)

Можно написать функцию, которая показывает по формуле и переменной, те переменные, которые нельзя свободно использовать в терме, чтобы получилась подстановка.
Идеально было бы заменять связанные переменные в phi: имена изменяются на такие, которые не встречались ни в t, ни в остальной части формулы.
Но тогда доказательство становится специфичным для конкретного метода замены переменных! (труднее хранить и использовать!)

1)Что если вместе с подстановкой явно требовать список пар-переименований?
2)Что если подставлять терм со СВОБОДНЫМИ переменными? (Может быть это путь к безошибочной подстановке?)
Во-первых то не предполагалось.
exists y : x noteq y
Пометим связанные переменные апосстрофом, для очевидности:
exists x' : x' noteq y
Пусть успешно произошла подстановка [x/y]:
exists x' : x' noteq x
Когда это может вызвать ошибку? - Когда подставляется терм вместо x' (например, ExisL): нельзя подставлять то, что уже есть в свободных переменных внутри квантора.
Проверим ExisL...




https://en.wikipedia.org/wiki/Sequent_calculus

Гипотеза:
Подстановка терма со свободными переменными -- всегда возможна.
(т.е. теперь различаем связанное вхождение x и несвязанное x как разные переменные)


3)Одновременная подстановка (simsubst) не используется в правилах! (там используется isFree и subst, оба устарели)

**)
(*Var *
  (Var * Term) list * Var list  (*Restrictions*)
*) (* ToDo: get rid of it. Or add Occurence? *)
| CFRef of (Name * Fm ref)

fun Var_eq (v1:Var) (v2:Var) : bool = (v1=v2)
fun Term_eq (t1:Term) (t2:Term) : bool = (t1=t2)
fun Fm_eq (F1:Fm) (F2:Fm) : bool = (F1 = F2)

fun CV v = CVO (v,CFree);

fun TermRestr_toTerm r = case r of CTermSubst (v,t) => t;
fun   FmRestr_toFm   r = case r of   CFmSubst (v,f) => f;

val Bot = CBot;
fun Neg f = CNeg f;
fun In t1 t2 = CIn (t1, t2)
fun Eq t1 t2 = CEq (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun And t1 t2 = CAnd (t1, t2)
fun Or t1 t2 = COr (t1, t2)

(*
Обрабатывает терм, заменяя связанность переменных на требуемую.
 FmSubst должен связывать переменную автоматически!
*)
fun Term_mk_var (octy:Occurence) (w:Var) (t:Term) : Term =
 (case t of
    CVO (v,oc) => if (Var_eq w v) then CVO (w,octy) else CVO (v,oc)
  | Cc => Cc
  | CIota fmre => CIota (FmRestr_mk_var octy w fmre) 
  | CFS (v, oc, teli) => CFS (v,oc, map (TermRestr_mk_var octy w) teli)
(*  | CTRef (p1,p2) => CTRef (p1,p2)*)
 )
and TermRestr_mk_var (octy:Occurence) (w:Var) (r:TermRestr) : TermRestr =
  case r of
    CTermSubst (v, t) => CTermSubst (v, Term_mk_var octy w t)
and FmRestr_mk_var (octy:Occurence) (w:Var) (r:FmRestr) : FmRestr =
  case r of
    CFmSubst (v, f) => 
    if (Var_eq w v) then
      r (* nothing is changed, since Iota binds variable *)
    else
      CFmSubst (v, Fm_mk_var octy w f)
and Fm_mk_var (octy:Occurence) (w:Var) (f:Fm) : Fm =
 (case f of
    CEq (t1, t2) => Eq (Term_mk_var octy w t1) (Term_mk_var octy w t2)
  | CIn (t1, t2) => In (Term_mk_var octy w t1) (Term_mk_var octy w t2)
  | CBot => Bot
  | CNeg f => Neg (Fm_mk_var octy w f)
  | CImpl (f1,f2) => Impl (Fm_mk_var octy w f1) (Fm_mk_var octy w f2)
  | CAnd (f1,f2) => And (Fm_mk_var octy w f1) (Fm_mk_var octy w f2)
  | COr (f1,f2) => Or (Fm_mk_var octy w f1) (Fm_mk_var octy w f2)
  | COFora (v, f) => if (Var_eq v w) then COFora (v, f) else COFora (v, (Fm_mk_var octy w f))
  | COExis (v, f) => if (Var_eq v w) then COExis (v, f) else COExis (v, (Fm_mk_var octy w f))

  | CCF v => CCF v
  | CPS (v,oc,teli) => CPS (v,oc, map (TermRestr_mk_var octy w) teli)

  | CRF (v,reli) => CRF (v,reli)
  | CFRef (na,fre) => CFRef (na,fre)
 )


fun Fora v t = COFora (v, Fm_mk_var CBound v t)
fun Exis v t = COExis (v, Fm_mk_var CBound v t)

fun CF v = CCF v
fun FS s1 s2 s3 = CFS (s1, s2, s3)
fun PS s1 s2 s3 = CPS (s1, s2, s3)
(*val AF = CAF *)
(*fun RF v l1 l2 = CRF (v,l1,l2)*)
fun RF v l = CRF (v,l)
fun FRef n r = CFRef (n, r)


fun AU s1 s2 = CAU (s1, s2)

infix -->
val op --> = CImpl

infix /\
val op /\ = CAnd

infix \/
val op \/ = COr

(** Substitution of symbols **)
(* Non-logical symbol are of two kinds:
1) substitutable ("free from signature"): f, g, h, ... , P1, P2, P3, ...
2) non-substitutable ("bound by signature"): +, *, =, \in,\mathbb{P}, \bigcup, ...
(all with fixed precise meaning)
*)

datatype TermRestrType = 
 Infinite of (Var -> Term) 
| Finite of TermRestr list

(* idea: TermRestr*)
(*
fun Term_fs_subst () (:Term) =
*)

(*** DERIVATION ***)

type Ctx = Fm list (* Context *)
type Stmt = Ctx * Fm (* Statement *)
type Goal = Stmt

val ctx_map = List.map (*Vector.map*)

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
| CIdent_prf of Fm
| CCut_prf of Prf * Prf

| CAnd1L_prf of Prf * Fm
| CAnd2L_prf of Prf * Fm
| CAndR_prf of Prf * Prf

| COr1R_prf of Prf * Fm
| COr2R_prf of Prf * Fm
| COrL_prf of Prf * Prf

| CImplL_prf of Prf * Prf
| CImplR_prf of Prf

| CNegL_prf of Prf * Fm
| CNegR_prf of Prf

| CForaL_prf of Prf * Fm * Term * Var
| CExisR_prf of Prf * Fm * Term * Var
| CForaR_prf of Prf * Fm * Var * Var
| CExisL_prf of Prf * Fm * Var * Var
(*
| CWSelect_prf of Prf * Fm
| CDouble_prf of Prf
| CReduct_prf of Prf
*)
;

(*val CHEATED = CCHEATED*)
val cheat_prf = Ccheat_prf;

(* getter *)
fun proof (t:Thm): Prf =
  case t of
  (*  CCHEATED => Ccheat_prf
  | *) CPROVED (S, P) => P
  | _ => raise NoProof

fun A0_prf l = CA0_prf l;
fun A1_prf l a b = CA1_prf (l,a,b);
fun A2_prf l a b c = CA2_prf (l,a,b,c);
fun MP_prf a b = CMP_prf (a,b);
fun Ident_prf f = CIdent_prf f;
fun Cut_prf p1 p2 = CCut_prf (p1, p2);
fun ImplL_prf p1 p2 = CImplL_prf (p1, p2);
fun ImplR_prf p = CImplR_prf p;

fun And1L_prf p f = CAnd1L_prf (p,f);
fun And2L_prf p f = CAnd2L_prf (p,f);
fun AndR_prf p1 p2 = CAndR_prf (p1,p2);

fun Or1R_prf p f = COr1R_prf (p,f);
fun Or2R_prf p f = COr2R_prf (p,f);
fun OrL_prf p1 p2 = COrL_prf (p1,p2);

fun NegR_prf p = CNegR_prf p; (*Delta = Bot*)
fun NegL_prf p f = CNegL_prf (p,f); (*Delta = (Any Fm)*)

fun ForaL_prf p A t x = CForaL_prf (p,A,t,x);
fun ExisR_prf p A t x = CExisR_prf (p,A,t,x);
fun ForaR_prf p A y x = CForaR_prf (p,A,y,x);
fun ExisL_prf p A y x = CExisL_prf (p,A,y,x);

(*
fun WSelect_prf p f = CWSelect_prf (p,f);
fun Double_prf p = CDouble_prf p;
fun Reduct_prf p = CReduct_prf p;
*)

(*
Write a proof
*)
(** Tactics **)
(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)
type Goal         = Stmt (*Fm list * Fm*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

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
val fst = (fn (x,_)=>x)
val snd = (fn (_,y)=>y)

(* ANSI-UTF function *)
val USE_UTF = ref false

fun AU_GetName() = if (!USE_UTF) then UtfName else AnsiName

(* coloring constants *)
val USUAL_COLOR = ref ""
val BOUND_OBJ_VAR_COLOR = ref ""
val FREE_OBJ_VAR_COLOR = ref ""
val FM_VAR_COLOR = ref ""
val ENDL=ref "\n"

fun print_endl s = print (s^(!ENDL))

fun paren s = "("^s^")"
fun parenf s flag = if flag then paren s else s

fun Var_toString (v:Var) : string =
  case v of
  var s => s

(*fun Var_toOccurence (v:Var) : Occurence =
  case v of
  var (s,oc) => occ  BAD*)

(** Default variables **)
val a = var "a"
val b = var "b"
val c = var "c"
val d = var "d"
val e = var "e"
val f = var "f"
(*val  = var ""
val  = var ""*)
val x = var "x"
val y = var "y"
val z = var "z"
val v = var "v"
val w = var "w"
val m = var "m"
val A = var "A"
val B = var "B"
val C = var "C"
val D = var "D"
val P = var "P"
val R = var "R"

val AA : Fm = (RF A [])
val BB : Fm = (RF B [])
val CC : Fm = (RF C [])
val DD : Fm = (RF D [])

val tP : Term = CV P


(** ansi pretty printer **)
fun Term_app (x:Term) : string =
  case x of
    CVO (v,oc) => (Var_toString v)
  | Cc => ("Cc") (*! don't make variables named "Cc"*)
  | CIota fr=> paren ("I"^(FmRestr_app fr))
  | CFS (v, oc, l) => (Var_toString v)^
  (case l of [] => "" | _ => paren (String.concatWith "," (map TermRestr_app l)))
(*  | CTRef (n,r) => (AU_GetName() n)*)
and
 TermRestr_app (x:TermRestr) : string =
  case x of
    (*CNotIn v => "#"^(Var_toString v)
  |*) CTermSubst (v,t) => paren ((Term_app t)^"/"^(Var_toString v))
and
 FmRestr_app (x:FmRestr) : string =
  case x of
    CFmSubst (v,f) => ((Var_toString v)^":"^(Fm_app f))
and Fm_app (x:Fm) : string =
  case x of
    CIn (t1,t2) => paren((Term_app t1)^" in "^(Term_app t2))
  | CEq (t1,t2) => paren((Term_app t1)^"="^(Term_app t2))
  | CBot => "Bot"
  | CNeg f => paren("not "^(Fm_app f))
  | CImpl (f1, f2) => paren((Fm_app f1)^"-->"^(Fm_app f2))
  | CAnd (f1, f2) => paren((Fm_app f1)^"/\\"^(Fm_app f2))
  | COr (f1, f2) => paren((Fm_app f1)^"\\/"^(Fm_app f2))
  | COFora (v, f) => paren("forall "^(Var_toString v)^", "^(Fm_app f))
  | COExis (v, f) => paren("exists "^(Var_toString v)^", "^(Fm_app f))
  | CCF v => (Var_toString v)
  | CPS (v, oc, l) => (Var_toString v)^
  (case l of [] => "" | _ => "("^(String.concatWith "," (map TermRestr_app l))^")")
  | CRF (v,l) =>(Var_toString v)^(String.concat (map TermRestr_app l))
(*  | CRF (v,l1,l2) =>
  (Var_toString v)^"("^
  (String.concatWith "," (map (Term_app o snd) l1))
  ^"/"^
  (String.concatWith "," (map (Term_app o CV o fst) l1))
  ^";"^
  (String.concatWith "," (map (Term_app o CV) l2))
  ^")"  *)
  (*| CAF v => (Var_toString v)*)
  | CFRef (n,r) => (AnsiName n)
;


(** terminal codes **)
(* https://github.com/torch/sys/blob/master/colors.lua *)

val NORMAL="\027[0m"
val RED="\027[31m"
val GREEN="\027[0;32m"
val LGREEN="\027[1;32m"
val BLUE="\027[0;34m"
val LBLUE="\027[1;34m" (*! something wrong with coloring! *)
val YELLOW="\027[0;33m"
(*val GRAY=? *)

val BACKwhite = "\027[47m"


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

fun Var_toColoredString (v:Var) (COLOR:string ref): string =
  case v of
  var s => (!COLOR)^s^(!USUAL_COLOR)

fun FmVar_toString (v:Var) : string = Var_toColoredString v FM_VAR_COLOR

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

fun Term_to_Var (t:Term) : Var option =
  case t of
    CVO (v,oc) => SOME v
  | _ => NONE

fun Option_map2 (f:'a->'b->'c) (a:'a option) (b:'b option) : 'c option =
  case (a,b) of
    (SOME a, SOME b) => SOME (f a b)
  | _ => NONE
;

fun opt_lift (f:'a->'b->bool) (a:'a option) (b:'b option) : bool =
  let
    val q = (Option_map2 f a b)
  in
    (isSome q) andalso (valOf q)
  end
;

fun curry f x y = f (x, y);
(* ???
val www = opt_lift (curry (<)) (SOME 0) (SOME 0);
val _ = print_endl (Bool.toString www)
*)
(*
fun opt_lift (f:'a->'b->bool) (a:'a option) (b:'b option) : bool =
  case (a,b) of
    (SOME a, SOME b) => f a b
  | _ => false
*)

val SetVarOc_toString =
  fn (v, oc) =>
  (
    Var_toColoredString v
     (case oc of CFree => FREE_OBJ_VAR_COLOR | CBound => BOUND_OBJ_VAR_COLOR)
    (*^(case oc of CFree => "" | CBound => "$")*)
  )

fun Term_upp (x:Term) : string =
  case x of
    CVO voc => SetVarOc_toString voc
  | Cc => ("c") (* white letter means constant *)
  | CIota fr=> paren ("I"^(FmRestr_upp fr))
  | CFS (v, oc, l) => (FmVar_toString v)^
  (case l of [] => "" | _ => paren (String.concatWith "," (map TermRestr_upp l)))
and (*  | CTRef (n,r) => (AU_GetName() n)*)
 TermRestr_upp (x:TermRestr) : string =
  case x of
    (*CNotIn v => "#"^(SetVar_toString v)
  |*) CTermSubst (v,t) =>
  let val ts = (Term_upp t) in
  let val vs = (Term_upp (CVO (v,CFree))) in
  if opt_lift Var_eq (Term_to_Var t) (SOME v) then ts else ts^"/"^vs
  end
  end
(*(Term_to_Var t)=(SOME v)*)
(*todo: распечатка доказательства *)
and
 FmRestr_upp (x:FmRestr) : string =
  case x of
    CFmSubst (v,f) => ((Var_toString v)^":"^(Fm_upp f))
and Fm_upp_hlp (x:Fm) (flag:bool) : string =
  case x of
    CIn (t1,t2) => (Term_upp t1)^sIn^(Term_upp t2)
  | CEq (t1,t2) => (Term_upp t1)^"="^(Term_upp t2)
  | CBot => sBot
  | CNeg f => ""^sNot^" "^(Fm_upp_hlp f true)^""
  | CImpl (f1, f2) => parenf ((Fm_upp_hlp f1 true)^sImpl^(Fm_upp_hlp f2 true)) flag
  | CAnd (f1, f2) => parenf ((Fm_upp_hlp f1 true)^sAnd^(Fm_upp_hlp f2 true)) flag
  | COr (f1, f2) => parenf ((Fm_upp_hlp f1 true)^sOr^(Fm_upp_hlp f2 true)) flag
  | COFora (v, f) => sForall^""^(Term_upp (CVO (v,CBound)))^""^(Fm_upp_hlp f true)
  | COExis (v, f) => sExists^""^(Term_upp (CVO (v,CBound)))^""^(Fm_upp_hlp f true)
  | CCF v => (FmVar_toString v)
  | CPS (v, oc, l) => (FmVar_toString v)^
  (case l of [] => "" | _ => paren (String.concatWith "," (map TermRestr_upp l)))
  (*| CAF v => (FmVar_toString v)*)
  | CRF (v,l) =>(FmVar_toString v)^(String.concat (map TermRestr_upp l))
(*  | CRF (v,l1,l2) => (Var_toString v)^"("^
  (String.concatWith "," (map (Term_upp o snd) l1))
  ^"/"^
  (String.concatWith "," (map (Term_upp o CV o fst) l1))
  ^";"^
  (String.concatWith "," (map (Term_upp o CV) l2))
  ^")"*)
  | CFRef (n,r) => (UtfName n)
and
 Fm_upp (x:Fm) = Fm_upp_hlp (x:Fm) false

(*
fun Thm_pp (*Fm_pp:Fm->string*)(A:Thm) : string =
  case A of
    CERROR s => "ERROR: " ^ s
  | CPROVED (C,F) => "PROVED: " ^ (!Fm_pp F)
*)

fun Stmt_app (A:Stmt) : string =
  case A of
    (C,F) => (String.concatWith ";" (ctx_map (Fm_app) C) ) ^ "|-" ^ (Fm_app F)

fun Stmt_upp (A:Stmt) : string =
  case A of
    (C,F) => (String.concatWith ";" (ctx_map (Fm_upp) C) ) ^ sDerives ^ (Fm_upp F)


fun Thm_app (A:Thm) : string =
  case A of
    CERROR s => "ERROR: " ^ s
  | CPROVED (S,_) => Stmt_app S

fun Thm_upp (A:Thm) : string =
  case A of
    CERROR s => "ERROR: " ^ s
  | CPROVED (S,_) => Stmt_upp S

(** standard pretty printer **)
(*if ColoredOutput then*)
val Term_pp = ref Term_upp;
val Fm_pp = ref Fm_upp;
val Thm_pp = ref Thm_upp;
val Stmt_pp = ref Stmt_upp;
(*
val Fm_pp = ref Fm_app;
*)
val UnicodeOutput = ref true;
fun use_utf () =
  USE_UTF:=true;
  ENDL:="\n";
  ();

val ColoredOutput = ref true;

fun use_color () =
  USUAL_COLOR:=NORMAL;
  BOUND_OBJ_VAR_COLOR:=YELLOW;
  FREE_OBJ_VAR_COLOR:=RED;
  FM_VAR_COLOR:=LBLUE;
  ();

use_color ();

(** functions depending on pretty printer **)
fun AU_DefEqv() = if (!USE_UTF) then sDefEqv else "<===>"
fun AU_DefEq() = if (!USE_UTF) then sDefEq else ":="


val ERROR = CERROR
fun PROVED C F p = CPROVED ((C, F),p)

(* show term *)
fun Term_show (f:Term) = print_endl (!Term_pp f)
(* show formula *)
fun Fm_show (f:Fm) = print_endl (!Fm_pp f)
(* show statement *)
fun Stmt_show (st:Stmt) = print_endl (!Stmt_pp st);
val Goal_show = Stmt_show;
(* show theorem *)
fun Thm_show (te:Thm) = print_endl (!Thm_pp te)


(*fun apply (F:Fm) (T:Thm) = *)

fun Term_showDef (t:Term) =
  print_endl ("DEFINITION: "^ (
    case t of
    (*CTRef (n, r) => ((AU_GetName() n)^(AU_DefEq())^((!Term_pp) (!r)))
    |*)_ => "ERROR: Not a definition.")
  )

fun Fm_showDef (f:Fm) =
  print_endl ("DEFINITION: "^ (
    case f of
      CFRef (n, r) => ((AU_GetName() n)^(AU_DefEqv())^((!Fm_pp) (!r)))
    | _ => "ERROR: Not a definition."
  )
);


(** Definitions with tags for common functions **)
val tag_Var : Var Universal.tag = Universal.tag ();
val tag_Term : Term Universal.tag = Universal.tag ();
val tag_Fm : Fm Universal.tag = Universal.tag ();

val tvar = Universal.tagInject tag_Var;
val term = Universal.tagInject tag_Term;
val fm = Universal.tagInject tag_Fm;

fun locf (ta:'a Universal.tag) (Ta_f:'a->'b) (u:Universal.universal) (els: 'b option): 'b option =
  if (Universal.tagIs ta u) then (SOME (Ta_f (Universal.tagProject ta u))) else els
;

fun proce
  (
    (Var_f:Var->'b),
    (Term_f:Term->'b),
    (Fm_f:Fm->'b)
  )
(f:'a->Universal.universal) (t:'a) : 'b option =
  let
    val u:Universal.universal = f t
  in
    (
      (locf tag_Var Var_f u) o
      (locf tag_Term Term_f u) o
      (locf tag_Fm Fm_f u) o
      (* (locf tag_Stmt Stmt_f u) o *)
      (* (locf tag_Thm Thm_f u) o *)
      (* (locf tag_Prf Prf_f u) o *)
      (* (locf tag_Theory Theory_f u) o *)
      (fn x => x)
    )
    NONE
  end
;

fun show (f:'a->Universal.universal) (t:'a) : unit option =
  proce (Term_show o CV,Term_show,Fm_show) f t
;

val _ = show tvar x;
val _ = show term (CV x);
val _ = show fm (In (CV a) (CV b));



(**** Parafernalia ****)  (** TODO: control the use of isFree **)
val conj_list : bool list -> bool =
 foldr (fn (x,y) => x andalso y) true

val disj_list : bool list -> bool =
 foldr (fn (x,y) => x orelse y) false

fun Var_isFree (x:Var)(v:Var):bool = (Var_eq x v)

fun Term_isFree (x:Var)(t:Term):bool =
  case t of
    CVO (v,oc) => (case oc of
                    CFree => Var_isFree x v
                  | CBound => false)
  | Cc => false
  | CIota fr => FmRestr_isFree x fr
  | CFS (v, oc, l) => disj_list (map ((Term_isFree x) o TermRestr_toTerm) l)
(*  | CTRef (n, r) => (Term_isFree x (!r))*)

(*fun TermRestr_isFree (x:Var)(r:TermRestr) : bool =
case r of
  CNotIn v => false
| CTermSubst (v,t) => (
    let
      val A = not (Var_eq x v)
      val B = Term_isFree x t
    in
        (if (A andalso B) then (RL_isFree v ta) else false)
      orelse
        (if (A orelse  B) then (RL_isFree x ta) else false)
    end
  )*)
and FmRestr_isFree (x:Var)(fr:FmRestr):bool =
  case fr of
    CFmSubst (v,f) => if Var_eq x v then false else Fm_isFree x f
and
 RL_isFree (x:Var)(rl:TermRestr list):bool = (*todo! make it simpler with TermRestr_isFree. It doesn't look like simultaneous! later substitutions depend on previous!*)
  case rl of
    [] => true
  (*| (CNotIn v)::ta => *)
  | (CTermSubst (v,t))::ta => (
    let
      val A = not (Var_eq x v)
      val B = Term_isFree x t
    in
        (if (A andalso B) then (RL_isFree v ta) else false)
      orelse
        (if (A orelse  B) then (RL_isFree x ta) else false)
    end
  )

(*(fn x => if x>0 then (x-1))*)

and
 Fm_isFree (x:Var)(A:Fm): bool =
  case A of
    CIn (t1,t2) => (Term_isFree x t1) orelse (Term_isFree x t2)
  | CEq (t1,t2) => (Term_isFree x t1) orelse (Term_isFree x t2)
  | CBot => false
  | CNeg f => Fm_isFree x f
  | CImpl (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | CAnd (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | COr (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | COFora (v, f) => (not (Var_eq x v)) andalso (Fm_isFree x f)
  | COExis (v, f) => (not (Var_eq x v)) andalso (Fm_isFree x f)
  | CCF f => false
  | CPS (v, oc, l) => disj_list (map ((Term_isFree x)o TermRestr_toTerm) l)
  (*| CAF v => true*)
  | CRF (v,l) => RL_isFree x l

(*  | CRF (v,l1,l2) =>
    (disj_list (map ((Term_isFree x) o snd) l1))
  andalso (not(disj_list (map (Var_eq x) l2))) (* this check will be unnecessary *)
*)
  | CFRef (n,r) => (Fm_isFree x (!r))
;

fun TermRestr_isFree (v:Var) (r:TermRestr) : bool =
  case r of
    CTermSubst (w,t) => Term_isFree v t
;

fun TermRestrList_isFree (v:Var) (rl:TermRestr list) : bool =
  case rl of
    [] => true
  | he::ta => (if (TermRestr_isFree v he) then (TermRestrList_isFree v ta) else false)
;


fun merge_contexts (l1:Ctx) (l2:Ctx) : Ctx * bool =
  if (l1 = l2) then (l1, true) else ([], false)

(*
fun Term_subst (t:Term) (x:Var) (A:Term) : Term =

(*    if (Var_eq v x) then t else (CV v)*)
fun Term_subst (t:Term) (x:Var) (A:Term) : Term =
  case A of
    CVO (v,oc) =>
    (case (oc, (Var_eq v x)) of
       (CFree, true) => t
     | _ =>(CVO (v,oc))
    )
  | Cc => Cc
(*  | CTRef (n, r) =>
    (let
      val st = (!r)
      val nt = Term_subst t x st
    in
      if (Term_eq nt st) then
        CTRef (n,r)
      else
        CTRef (
        AU ((AnsiName n)^"["^(Var_toString x)^"/"^"."^"]")
           ( (UtfName n)^"["^(Var_toString x)^"/"^"."^"]")
        ,ref nt)
    end)
*)
;

fun TermRestr_subst (t:Term) (x:Var) (r:TermRestr) : TermRestr =
  case r of
    CTermSubst (v, u) => CTermSubst (v, Term_subst t x u)


fun Fm_subst_hlp (t:Term) (x:Var) (A:Fm) : Fm option =
  case A of
    CIn (t1,t2) => SOME (In (Term_subst t x t1) (Term_subst t x t2))
  | CBot => SOME Bot
  | CNeg f =>
    (case (Fm_subst_hlp t x f) of
      SOME g => SOME (Neg g)
    | _ => NONE)
  | CImpl (f1, f2) =>
    (case ((Fm_subst_hlp t x f1), (Fm_subst_hlp t x f2)) of
      (SOME g1,SOME g2) => SOME (Impl g1 g2)
    | _ => NONE)
  | CAnd (f1, f2) =>
    (case ((Fm_subst_hlp t x f1), (Fm_subst_hlp t x f2)) of
      (SOME g1,SOME g2) => SOME (And g1 g2)
    | _ => NONE)
  | COr (f1, f2) =>
    (case ((Fm_subst_hlp t x f1), (Fm_subst_hlp t x f2)) of
      (SOME g1,SOME g2) => SOME (Or g1 g2)
    | _ => NONE)
  | COFora (v, f) =>
    (if (Var_eq x v) then
      SOME (Fora v f)
    else
      (if Term_isFree v t then NONE else
      case (Fm_subst_hlp t x f) of
        SOME g => SOME (Fora v g)
      | _ => NONE
      )
    )
  | COExis (v, f) =>
    (if (Var_eq x v) then
      SOME (Exis v f)
    else
      (if Term_isFree v t then NONE else
      case (Fm_subst_hlp t x f) of
        SOME g => SOME (Exis v g)
      | _ => NONE
      )
    )
  | CCF f => SOME (CF f)
  | CPS (v, oc, l) => SOME (PS v (map (TermRestr_subst t x) l))
 (* | CAF v => CAF v ???*)
  | CRF (v, l) => SOME (
CRF (v, (CTermSubst (x,t))::l)  (* simplest variant. ToDo: add checks of substs*)
)

(*  | CRF (v, l1, l2) =>
  (if disj_list (map (Var_eq x) l2) then CRF (v, l1, l2) else
RF v (

) (

) )*)
  | CFRef (n,r) =>
    (let
      val sf = (!r)
      val nfo = Fm_subst_hlp t x sf
    in
      case nfo of
        SOME nf => SOME (if nf=sf then CFRef (n,r) else CFRef (n,ref nf))
      | _ => NONE
    end)
;

(* маленькая оптимизация: излишняя!
если переменная меняется на себя(только терм), то не надо ничего делать.*)
fun Fm_subst (t:Term) (x:Var) (A:Fm) : Fm option =
  if (Term_eq t (CV x)) then SOME A else Fm_subst_hlp t x A

*)


(* не нужно:
fun Var_TermRestr (h:TermRestr) (x:Var) : Term =
  case h of
    (v,t) => if (Var_eq v x) then t else x
*)

fun List_in (x:Var) (l : Var list) : bool =
  case l of
    [] => false
  | he::ta => if (Var_eq he x) then true else (List_in x ta)
;

fun without e = (List.filter (fn x => Var_eq x e))

(** acc_check (for simsubst)**)
(*fun Vars_of_term (t:Term) : Var list.*)
(* checks that term has free vars only from acc
false by default
*)
fun Term_acc_check (acc : Var list) (t : Term) : bool =
  case t of
    CVO (v, oc) => (if oc = CFree then (List_in v acc) else false)
    (*may leave just (List_in v acc) if necessary *)
(* bound variables of a term(if we implement such), should not be considered dangerous.
Also it means that Term should be constructed only with a set of specific functions, otherwise
it is easy to put wrongly bound variables inside. The same argument is ihe reason of using Fora
instead of COFora.
*)
  | Cc => false
  | CIota fr => FmRestr_acc_check acc fr
  | CFS (v, oc, l) => (disj_list (map ((Term_acc_check acc) o TermRestr_toTerm) l))
and FmRestr_acc_check (acc : Var list) (fr : FmRestr) : bool =
  case fr of
    CFmSubst (v, f) => Fm_acc_check (without v acc) f
and Fm_acc_check (acc : Var list) (f : Fm) : bool =
  case f of
    CIn (t1,t2) => (Term_acc_check acc t1) andalso (Term_acc_check acc t2)
  | CEq (t1,t2) => (Term_acc_check acc t1) andalso (Term_acc_check acc t2)
  | CBot => false
  | CNeg f => Fm_acc_check acc f
  | CImpl (f1, f2) => ((Fm_acc_check acc f1) andalso (Fm_acc_check acc f2))
  | CAnd (f1, f2) => ((Fm_acc_check acc f1) andalso (Fm_acc_check acc f2))
  | COr (f1, f2) => ((Fm_acc_check acc f1) andalso (Fm_acc_check acc f2))

  | COFora (v, f) => (Fm_acc_check (without v acc) f)
  | COExis (v, f) => (Fm_acc_check (without v acc) f)

  | CCF f => true
  | CPS (v, oc, l) => conj_list (map ((Term_acc_check acc) o TermRestr_toTerm) l)
  (*| CAF v => true*)
  | CRF (v,l) => false (*todo!!! or depricated? RL_acc_check acc l*)

(*  | CRF (v,l1,l2) =>
    (disj_list (map ((Term_acc_check acc) o snd) l1))
  andalso (not(disj_list (map (Var_eq x) l2))) (* this check will be unnecessary *)
*)
  | CFRef (n,r) => Fm_acc_check acc (!r)
;


(** simultaneous substitution of variables with terms **)
(*
у терма много переменных, у аккумулятора тоже
если пересекаются листы, то подстановка невозможна.
*)


fun Var_simsubst (acc : Var list) (rl:TermRestr list) (x:Var) : Term =
  case rl of
    [] => CVO (x, CFree) (* если бы не был CFree, тогда бы не заменяли *)
  | he::ta =>
    (
      case he of
        CTermSubst (v,t) =>
        (
          if (Var_eq v x) then
            if (Term_acc_check acc t) then
              (raise (excErr eBadSimSubst))
            else
              t
          else
            (Var_simsubst acc ta x)  (* TODO: this kind of recursive call is not good if we will use epsilon/iota operator!!  there should be rl2 probably *)
        )
    )
;


fun Term_simsubst (acc : Var list) (rl:TermRestr list) (u:Term) : Term =
  case u of
    CVO (v,oc) =>
    (
      if oc = CFree then
        (Var_simsubst acc rl v)
      else
        u
    )
  | Cc => Cc
  | CIota fr => CIota fr (*!!!! TODO!!! *)
  | CFS (v, oc, l) => (FS v oc (map (TermRestr_simsubst acc rl) l))
and TermRestr_simsubst (acc : Var list) (rl:TermRestr list) (r:TermRestr) : TermRestr =
  case r of
    CTermSubst (v, u) => CTermSubst (v, Term_simsubst acc rl u)
;

fun va1 unary_f acc rl f =
  Option.map unary_f (Fm_simsubst_hlp acc rl f)
and va2 binary_f acc rl f1 f2 =
  Option_map2 binary_f (Fm_simsubst_hlp acc rl f1) (Fm_simsubst_hlp acc rl f2)
and Fm_simsubst_hlp (acc : Var list) (rl:TermRestr list) (A:Fm) : Fm option =
  case A of
    CIn (t1,t2) => SOME (In (Term_simsubst acc rl t1) (Term_simsubst acc rl t2))
  | CEq (t1,t2) => SOME (Eq (Term_simsubst acc rl t1) (Term_simsubst acc rl t2))
  | CBot => SOME Bot
  | CNeg f => va1 Neg acc rl f
  | CImpl (f1, f2) => va2 Impl acc rl f1 f2
  | CAnd (f1, f2) => va2 And acc rl f1 f2
  | COr (f1, f2) => va2 Or acc rl f1 f2
  | COFora (v, f) => va1 (Fora v) (v::acc) rl f
  | COExis (v, f) => va1 (Exis v) (v::acc) rl f
  | CCF f => SOME (CF f)
  | CPS (v, oc, l) => SOME (PS v oc (map (TermRestr_simsubst acc rl) l))
 (* | CAF v => CAF v ???*)
  | CRF (v, l) => SOME (CRF (v, l)) (*delete it later! *)
  (*SOME (
  CRF (v, (CTermSubst (x,t))::l)  (* simplest variant. ToDo: add checks of substs*)
  )*)
  | CFRef (n,r) => SOME (CFRef (n,r))
;

fun Fm_simsubst (rl:TermRestr list) (A:Fm) : Fm option =
  Fm_simsubst_hlp [] rl A

fun Fm_subst (t:Term) (x:Var) (A:Fm) : Fm option =
  Fm_simsubst [CTermSubst (x,t)] A


(** non-simultaneous substitution of non-logical symbols with terms **)

(* Term_acc_check: *)
(*fun check_free_vars acc (t:Term) : bool =
  case u of
    CVO (v,oc) => C
  | Cc => 
  | CFS (v, oc, l) =>*)

(**
ВИДИМО, ПОДСТАНОВКА ФУНКЦИОНАЛЬНЫХ СИМВОЛОВ.
ДОДЕЛАТЬ МОЖНО ПОЗДНЕЕ, КОГДА АДАПТАЦИЯ К ЧАСТИЧНЫМ ФУНКЦИЯМ БУДЕТ ГОТОВА.
1) восстановить работу
2) имлементировать йота функцию
3) эпсилон функция тоже может пригодиться

Что делать с тем, что 
Необходимо имплментирвать частичные функции
f(x) = I y : <x, y> in f

**)

(** SYMBOL SUBSTITUTION: TODO
fun Term_symb_subst (x:Var (*FuncSymb*)) (t:Term) (u:Term) : Term =
  case u of
    CVO (v,oc) => CVO (v,oc)
  | Cc => Cc
  | CFS (v, oc, l) =>
    (
      if (oc = CFree) andalso (Var_eq x v) then
        if (Term_acc_check acc t u) then
          raise (excErr "") 
        (FS ??? oc (map (TermRestr_symb_subst acc rl) l))
      else
        (CFS (v, oc, l))
    )
  
and
TermRestr_symb_subst (acc : Var list) (rl:TermRestr list) (r:TermRestr) : TermRestr =
  case r of
    CTermSubst (v, u) => CTermSubst (v, Term_symb_subst acc rl u)
;
**)

(**** AXIOMS & BASIC DEFINITIONS ****)

(**
Here Sequent calculus system LK restricted to
the consequents of length 1 is used.
https://en.wikipedia.org/wiki/Sequent_calculus
**)

(* todo: rewrite with accumulator and helper*)
(*
fun replaceFirst (A:Fm)(B:Fm)(c:Ctx) : Ctx =
  case c of
    [] => []
  | F::t =>
     (if (Fm_eq A F) then (B::t) else (F::(replaceFirst A B t)))
*)

(*new fucntion:*)
fun replaceOne (A:Fm)(B:Fm)(c:Ctx) : Ctx option =
  case c of
    [] => NONE
  | F::t =>
    (
      if (Fm_eq A F) then
        SOME (B::t)
      else
        (Option.map (fn l => F::l) (replaceOne A B t))
    )
(*** Direct rules: ***)


(** Identity A|-A **)
fun Ident (A:Fm):Thm =
  PROVED [A] A (Ident_prf A)
(*
fun newIdent (C1 C2:Ctx) (A:Fm):Thm =
  PROVED (C1 @ [A] @ C2) A (newIdent_prf A)

How is better to specify whicch formula is required?
By the formula itself? But formula may be big. And also you need to check that formulas are the same.
By its number in the context?

fun v2Ident (C:Ctx) (n:int) :Thm =
  if n<List.length C then
    PROVED (C) (List.nth (C,n)) (v2Ident_prf C n)
  else
    ERROR "Context length is too small."

Definition:
(A \subseteq B <=> \forall x. x\in A -> x\in B)
А что если A={0,1,2,3} и B={x}? Такой случай надо избегать.
Что же делать? Варианты:

1) тупо и брутально запретить подстановку определение таких термов в такие определения.
Т.е. по сути нельзя будет использовать эту переменную в том терме, который
подставляется вместо A.
Тогда терм будет озависеть от формулы и переменной, т.е. не нужно
Опасаюсь того, что тогда надо будет много доказывать эквивалентностей у формул.
м

2) Разделить переменные на связанные и несвязанные.
Хорошо, допустим имплементировал я связанные и несвязанные переменные.
Тогда можно просто подставлять формулы с несвязанными переменными.
Тогда надо отделять цветом связанные (красные, значение true, решётка в конце)
и несвязанные (зелёные, значение false, доллар в конце).

Терм может зависеть от формулы и фиксированной переменной.
Например, {x \in Nat: x**3 < 100}.



Определения бывают разные.
Это было определение формулы.
Определение терма также бывает.
Чем плохо определение терма?
Тем, что иногда оно параметризуется формулами, переменными.
выход: нумеровать переменные вместо названий для них.

Не стоит увлекаться разными контекстами.
У хорошего доказательства контекст увеличивается только в случае крайней необходимости.
И закрывается он в том же порядке в котором окрылся.
На нулевом этапе он просто содержит набор предположений теоремы.
T topology, x\in T |- (U\in N(T,x)) <-> (x\in int(T,U))
Если не используются все предположения, и при этом контекст был расширен зафиксированной переменной, то это повод вывести это доказательство как отдельную лемму. Т.к. она может пригодиться в другом месте.



Если использовать
https://en.wikipedia.org/wiki/Extension_by_definitions
то тогда возникает проблема "а как делать подстановки в символы термов и отношений?"
Это ещё один аргумент в пользу разделения переменных на связанные и свободные.

Почему нужно заменять связанные переменные на числа?(как такая нумерация называется?)
1. облегает унификацию похожих формул
2. (главное) позволяет избежать проблемы когда связывается переменная, в неё добавляется пометка "true", а при этом такая связанная переменная уже есть и нужно переименовывать ппеременную, а не только метку.



Существует функция isFree, которая определяет, является ли переменная свободной в формулеили терме.

Кстати, для переименования переменных можно создать функцию, которая генерирует новое(следующее) имя. (например просто путём добавления апострофа)
Функция проверяющая, свободная ли переменная в том,ч то для нас важно -- уже есть.
Значит можно написать третью функцию, енеририрующу новые переменные до тех пор пока не найдётся хорошее, а оно обязательно найдётся т.к. апострофы можно добавлять бесконечно, а фрмула содержит конечное число переменных.

При добавлении предикатного символа можно поставить, чтобы обязательно было определение.

Предикатные символы будут 2х типов: с перечисление свободных или связанных переменных.
Либо сразу оба списка! (но тогда как isFree будет! Нужен чёткй ответ свободна или нет.)

Или даже нет, лучше так: (но рисковано!) предикаты хранят подстановки. Но тогда тяжело реализовывать. isfree непонятно как будет работать.

Тогда можно подойти более традиционно: хранить все свободные переменные.
Как проверить подход:
1) должна работать проверка переменных свободна или нет
2) должна работать подстановка термов вместо переменных
3) Не должно получиться так, что после дополнительной подстановки терма
каким-то образом окажется так, что нельзя было делать подстановки, но система "не заметила".

Решение1:  Pr: (Var*Term) list -> Fm
1) Свободные переменные предикатного символа это объединение свободных переменных термов.
2)
3) (\forall x. y\in z)    C(y,z)
C(x, x)  -- это по сути C(x/y, x/z), краткая запись.

Одновременная подстановка? Тогда надо добавять спецсимвол в начало переменной.
Или в дальнейшем добавить метку в тип Var "не для подстановки".
Далее определить функцию, которая в терме определяет
 для всех переменных выставляет либо убирает эту метку.
Причём неважнопо какой переменной был/не был квантор, можно заменять всё не разбирая.
Пример: t[u1/x1, u2/x2]
Сначала запретили постановку в терме u1, подставили вместо x1.
запретили постановку в терме u2, подставили вместо x2.
В полученном терме разрешили подстановку.

Добавление метки "не для подстановки" потребует
осознать как изменить Var_eq. А также код подстановки.
Фактически, связывание переменной квантором -- одно и то же, что выставление
"не для подстановки" для всех вхождений данной переменной в терме.
Но это не улучшит процедуру подстановки, т.к. она не идёт дальше квантора с соответствующей переменной.

Идея: вставлять метку не в переменную, а в конструктор терма, который назвать Occurence.
(типа свободное или связанное вхождение). Done.

Идея: тащить замены переменных списком. И лишь дойдя до переменной проверять 1 раз
на который терм надо заменить переменную.
Тогда действительно пригождаются связанные кванторами переменные, т.к. неизвестно
которая из нескольких переменных будет заменена.
При этом одинарная замена -- это просто одновременная замена листа из подстановок,
длинной в 1 элемент.

""
*)

(** Cut Rule T1:(C1|-A) & T2:(A,C2|-B) ==> (Cut T1 T2):(C1,C2|-B) **)
fun Cut (T1:Thm) (T2:Thm) : Thm =
  (case T1 of
    CERROR s1 => ERROR s1
  | CPROVED ((C1, A), p1) =>
  (case T2 of
    CERROR s2 => ERROR s2
  | CPROVED ((l2, B), p2) =>
  (case l2 of
    [] => ERROR "There are no assumptions in the Ctx of T2."
  | A' :: C2 =>
  (if not(Fm_eq A A') then
    ERROR "Formulas A and A' are different."
  else
    PROVED (C1 @ C2) B (Cut_prf p1 p2)
  ))))
;

(** Implication Left T1:(C1|-A) & T2:(B,C2|-C) ==> (ImplL T1 T2):(A-->B,C1,C2|-C) **)
fun ImplL (T1:Thm) (T2:Thm) : Thm =
  (case T1 of
    CERROR s1 => ERROR s1
  | CPROVED ((C1, A), p1) =>
  (case T2 of
    CERROR s2 => ERROR s2
  | CPROVED ((l2, C), p2) =>
  (case l2 of
    [] => ERROR "ImplL: There are no assumptions in the Ctx of T2."
  | B :: C2 =>
    PROVED ((Impl A B)::(C1 @ C2)) C (ImplL_prf p1 p2)
  )))
;

(** Implication Right:


Input: proved statement of form A|-B
Output: proved statement of form |-(A->B) **)
fun ImplR (T:Thm): Thm =
  case T of
    CERROR s => ERROR s
  | CPROVED ((l, FT), p) =>
  case l of
    [] => ERROR "ImplR: There are no assumptions in the Ctx."
  | h :: t => PROVED t (Impl h FT) (ImplR_prf p)
;

val Ded = ImplR;

(** Or Right **)
fun Or1R (T:Thm)(B:Fm): Thm =
  case T of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
    PROVED Ant (Or Kon B) (Or1R_prf p B)
;

fun Or2R (T:Thm)(A:Fm): Thm =
  case T of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
    PROVED Ant (Or A Kon) (Or2R_prf p A)
;

(** Or Left **)
fun OrL (T1:Thm)(T2:Thm): Thm =
  (case T1 of
    CERROR s1 => ERROR s1
  | CPROVED ((Ant1, Kon1), p1) =>
  (case T2 of
    CERROR s2 => ERROR s2
  | CPROVED ((Ant2, Kon2), p2) =>
  (case Ant1 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | h1 :: t1 =>
  (case Ant2 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | h2 :: t2 =>
  (if not(Fm_eq Kon1 Kon2) then
    ERROR "OrL: Different consequents! "
  else
    PROVED ((Or h1 h2)::(Ant1 @ Ant2)) Kon1 (OrL_prf p1 p2)
  )))))
;

(** And Left **)
fun And1L (T:Thm)(B:Fm): Thm =
  (case T of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
  (case Ant of
    [] => ERROR "And1L: There are no assumptions in the Ctx."
  | h :: t =>
    PROVED ((And h B)::Ant) Kon (And1L_prf p B)
  ))
;

fun And2L (T:Thm)(A:Fm): Thm =
  (case T of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
  (case Ant of
    [] => ERROR "And2L: There are no assumptions in the Ctx."
  | h :: t =>
    PROVED ((And A h)::Ant) Kon (And2L_prf p A)
  ))
;

(** And Right **)
fun AndR (T1:Thm)(T2:Thm): Thm =
  (case T1 of
    CERROR s1 => ERROR s1
  | CPROVED ((Ant1, Kon1), p1) =>
  (case T2 of
    CERROR s2 => ERROR s2
  | CPROVED ((Ant2, Kon2), p2) =>
  (if not(conj_list (map (fn (x,y) => Fm_eq x y) (ListPair.zip (Ant1, Ant2)))) then
    ERROR "AndR: contexts are different."
  else
    PROVED Ant1 (And Kon1 Kon2) (AndR_prf p1 p2)
  )))
;
(*    PROVED (Ant1 @ Ant2) (And Kon1 Kon2) (AndR_prf p1 p2) *)

(** Neg Left **)

fun NegL (T:Thm)(f:Fm): Thm = (
  case T of
    CERROR s => ERROR s
  | CPROVED ((Ant, A), p) =>
      PROVED ((Neg A)::Ant) f (NegL_prf p f)
);

(** Neg Right **)
(*

*)
fun NegR (T:Thm): Thm =
  (case T of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
  (case Ant of
    [] => ERROR "NegR: empty context!"
  | A::t =>
  (case Kon of
    CBot => PROVED t (Neg A) (NegR_prf p)
  | _ => ERROR "NegR: not a contradiction!"
  )));

(* todo: make these 4 rules process the boundness *)
(* also error: ForaL using replaceFirst doesn't give an error if there is no
such quantified formula in the context. replaceFirst needs an option monad. *)
(** Forall Left **)
fun ForaL (*i:int*) (d:Thm) (A:Fm) (t:Term) (x:Var) : Thm =
  let val A = (Fm_mk_var CFree x A) in
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,f),p) =>
    (case Fm_subst t x A of
      NONE => ERROR eTermSubst
    | SOME Atx =>
      (
        case (replaceOne Atx (Fora x A) l) of
          NONE => ERROR ("ForaL: " ^ eFmNotFound)
        | SOME res =>
          (PROVED res f (ForaL_prf p A t x))
      )
    )
  end
;

(** Exists Right **)
(*
fixed "if-then"
"(if (Fm_eq f Atx) then (Exis x A) else f)"
*)
fun ExisR (d:Thm) (A:Fm) (t:Term) (x:Var) : Thm =
  let
    val A = (Fm_mk_var CFree x A)
  in
    case d of
      CERROR s => ERROR s
    | CPROVED ((l,f),p) => (
      case Fm_subst t x A of
        NONE => ERROR ("ExisR: " ^ eTermSubst)
      | SOME Atx =>
        if (Fm_eq f Atx) then
          (PROVED l (Exis x A) (ExisR_prf p A t x))
        else
          ERROR "ExisR: Formula is different!"
    )
  end
;

(** Forall Right **)
(* constructor *)
(*
*)
(* "^(Var_toString y)^" in A:="^(!Fm_pp A)" *)
fun ForaR (d:Thm) (A:Fm) (y:Var) (x:Var) : Thm =
  let val A = (Fm_mk_var CFree x A) in
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,f),p) =>
  let val rhs = (Fora x A) in
  (if (Fm_isFree y rhs) orelse (disj_list (map (Fm_isFree y) l)) then
    ERROR ("ForaR: " ^ "a free variable chosen.")
  else
    (case Fm_subst (CV y) x A of  (* по сути проверка, что все вхождения х свободны от y *)
      NONE => ERROR ("ForaR: " ^ eTermSubst) (*eVarSubst*)
    | SOME Atx =>
      (PROVED l (if (Fm_eq f Atx) then rhs else f) (ForaR_prf p A y x))
      (*(PROVED l (if (Fm_eq f Atx) then rhs else f) (ForaR_prf p A y x))*)
    ) (* if .. then .. else is dangerous! *)
  )
  end
  end
;

(** Exists Left **)
fun ExisL (d:Thm) (A:Fm) (y:Var) (x:Var) : Thm =
  let
    val A = (Fm_mk_var CFree x A)
  in
    case d of
      CERROR s => ERROR s
    | CPROVED ((l,f),p) => (
      case Fm_subst (CV y) x A of
        NONE => ERROR ("ExisL: " ^ eTermSubst) (*eVarSubst*)
      | SOME Atx => (
        (*let val newctx = (replaceFirst Atx (Exis x A) l) in*)
        case (replaceOne Atx (Exis x A) l) of
          NONE => ERROR ("ExisL: " ^ eFmNotFound)
        | SOME newctx => (
          if
            (Fm_isFree y (Exis x A))
              orelse
            (disj_list (map (Fm_isFree y) newctx))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            PROVED newctx f (ExisL_prf p A y x)
        )
        (*end*)
      )
    )
  end
;

(**********
(** WSelect **)
(* works both as a selector & weakening if a formula A is not found in antecedent *)

fun removeFirstOcc (A:Fm) (c:Ctx) : Ctx =
  case c of
    [] => []
  | h::t =>
  (if Fm_eq h A then
    t
  else
    h::(removeFirstOcc A t))
;

fun CTX_WSelect (A:Fm) (c:Ctx) : Ctx =
  A::(removeFirstOcc A c)
;

fun WSelect (A:Fm) (th:Thm) : Thm =
  case th of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
    PROVED (CTX_WSelect A Ant) Kon (WSelect_prf p A)
;

(** Double **)
(* doubles the first position *)
fun doubleFirstPos (c:Ctx) : Ctx =
  case c of
    [] => raise (excErr "There is nothing to double!")
  | h::t => h::h::t
;

(*fun Goal_Double (g:Goal) : Goal =
((doubleFirstPos Ant), Kon)*)

fun Double (c:Thm) : Thm =
  case c of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) =>
    PROVED (doubleFirstPos Ant) Kon (Double_prf p)
;

fun Double_val (l : Thm list) : Thm = (
  case l of
    [t0] => (Double t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

(* double rule is useful for direct proofs
double tac is not very useful*)
fun Double_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h1::h2::l => (
      if Fm_eq h1 h2 then
        ([(h2::l, Kon)], Double_val)
      else
        raise (excErr "Double_tac: First two formulas are not equal!")
    )
  | _ => raise (excErr "Double_tac: Ctx must contain two formulas!")
  )
);

(* reduct rule is not very useful
reduct tac is useful for backwards proofs *)

fun Reduct (th:Thm) : Thm = (
  case th of
    CERROR s => ERROR s
  | CPROVED ((Ant, Kon), p) => (
    case Ant of
      h1::h2::l => (
      if (Fm_eq h1 h2) then
        PROVED (h2::l) Kon (Reduct_prf p)
      else
        ERROR "Reduct: First two formulas are not equal!"
      )
    | _ => ERROR "Reduct: Ctx must have two formulas!"
  )
);

fun Reduct_tac_val (l:Thm list):Thm = (
  case l of
    [t0] => (Reduct t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

fun Reduct_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h::l => ([(h::h::l, Kon)], Reduct_tac_val)
    | [] => raise (excErr "Reduct_tac: Context is empty!")
  )
);

*********)

(*
fun B1(l:Ctx)(x:Var)(A:Fm)(B:Fm):Thm =
  if (Fm_isFree x A) orelse (disj_list (map (Fm_isFree x) l)) then
    ERROR ("Bernay's rule 1: "^(Var_toString x)^" is a free variable in A:="^(!Fm_pp A))
  else
    PROVED l ((A-->B)-->(A-->(Fora x B))) cheat_prf
*)

(*** Backward rules (aka Tactics) ***)
(** Basic tactics **)
(*
type Goal         = Stmt (*Fm list * Fm*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation
*)
(* e : Tactic -> Proof *)

fun err_tac_result (s:string) : Goal list * Validation =
  ([], fn x => ERROR s)

(** Cheat_tac **)
val cheat : Tactic = (fn (g:Goal) => ([], fn x => PROVED (fst g) (snd g) cheat_prf))

(** Exact_tac **)
fun exact (th:Thm)(g:Goal) : Goal list * Validation = (
  case th of
    CPROVED (stmt,prf) => ([], (fn tl => th) )
  | CERROR s => (raise (excErr "Exact_tac?: Erroneous theorem cannot be applied."))
);

(*  case g of
    (Ant, Kon) => (
    case Kon of
      CImpl (X,Y) => ([(X::Ant,Y)], ImplR_tac_val)
    | _ => (err_tac_result "ImplR_tac: Formula is not an implication!")
  )*)

(** Ident_tac **)
(*
fun Ident_tac_va (x:Thm list) : Thm =
  case x of
    [] => ImplR t0
  | _ => ERROR "validation error"
*)

fun Ident_tac (g:Goal) : Goal list * Validation =
  if Fm_eq (snd g) (hd (fst g)) then
    ([],
      (
        fn (l:Thm list) =>
          case l of
            [] => (Ident (snd g))
          | _  => (ERROR "validation error")
      )
    )
  else
    (err_tac_result "Ident_tac: Goal !")

(** Cut_tac A n**)
val Cut_tac_val : Validation = (
  fn (l:Thm list) => (
   case l of
     [t1,t2] => Cut t1 t2
   | _       => (ERROR "validation error")
  )
);

fun Cut_tac (A:Fm) (n:int) (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    ([(List.take (Ant,n),A),(List.drop (Ant,n), Kon)], Cut_tac_val)
  )
);

(** ImplR_tac **)
val ImplR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ImplR t0
    | _    => (ERROR "validation error")
  )
);

fun ImplR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      CImpl (X,Y) => ([(X::Ant,Y)], ImplR_tac_val)
    | _ => raise (excErr "ImplR_tac: Formula is not an implication!")
  )
);
(** NegL_tac **)
fun NegL_tac_val (Kon:Fm): Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegL t0 Kon
    | _    => (ERROR "validation error")
  )
);

fun NegL_tac (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      []   => raise (excErr "NegL_tac: Ctx is empty!")
    | h::t => (
      case h of
        CNeg (X) => ([(t,X)], NegL_tac_val Kon)
      | _        => raise (excErr "NegL_tac: Formula is not a negation!")
    )
  )
);

(** NegR_tac **)
val NegR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegR t0
    | _    => (ERROR "validation error")
  )
);

fun NegR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      CNeg (X) => ([(X::Ant,Bot)], NegR_tac_val)
    | _ => raise (excErr "NegR_tac: Formula is not a negation!")
  )
);

(** ForaR_tac **)
(* "intro y." *)
(*fun ForaR (d:Thm) (A:Fm) (y:Var) (x:Var) : Thm =
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,f),p) =>
  (if (Fm_isFree y (Fora x A)) orelse (disj_list (map (Fm_isFree y) l)) then
    ERROR ("ForaR: a free variable chosen.")
  else
    (case Fm_subst (CV y) x A of
      NONE => ERROR eTermSubst (*eVarSubst*)
    | SOME Atx =>
      (PROVED l (if (Fm_eq f Atx) then (Fora x A) else f) (ForaR_prf p A y x))
    )
  )*)
fun ForaR_tac_val (A:Fm)(y:Var)(x:Var) : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ForaR t0 A y x
    | _ => (ERROR "validation error")
  )
);

(*
Ant |- Kon
Kon = Fora (x, A)

*)

fun ForaR_tac (y:Var)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      COFora (x,A) => (
  let
    val A = (Fm_mk_var CFree x A) in
  if (disj_list (map (Fm_isFree y) ((Fora x A)(*is it necessary?yes*)::Ant))) then
    raise (excErr "ForaR_tac: a free variable chosen.")
  else
    case (Fm_subst (CV y) x A) of
      NONE => (raise (excErr "ForaR_tac: such substitution is not possible!"))
    | SOME Atx => ([(Ant, Atx)], (ForaR_tac_val A y x))
  end
      )
    | _ => (raise (excErr "ForaR_tac: Formula is not a quantification!"))
  )
);

(** ExisL_tac **)
(*
fun ExisL (d:Thm) (A:Fm) (y:Var) (x:Var) : Thm =
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,f),p) =>
  (if (Fm_isFree y (Exis x A)) orelse (disj_list (map (Fm_isFree y) l)) then
    ERROR ("ExisL: a free variable chosen.")
  else
    (case Fm_subst (CV y) x A of
      NONE => ERROR eTermSubst (*eVarSubst*)
    | SOME Atx =>
      (PROVED (replaceFirst Atx (Exis x A) l) f (ExisL_prf p A y x))
    )
  )
*)

fun findFirstExis (c:Ctx) : (Var * Fm) option =
  case c of
    [] => NONE
  | (COExis Y)::t => SOME Y
  | F::t =>
     (findFirstExis t)
;


fun ExisL_tac_val (A:Fm)(y:Var)(x:Var) : Validation = (
      fn (l:Thm list) =>
   (case l of
     [t0] => ExisL t0 A y x
   | _ => (ERROR "validation error"))
);

fun ExisL_tac (y:Var)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstExis Ant) of
    NONE => raise (excErr "ExisL_tac: quantifier not found")
  | SOME (x,A) =>
(
  let val A = (Fm_mk_var CFree x A) in
  if (disj_list (map (Fm_isFree y) ((Exis x A)::Ant))) then
    raise (excErr "ExisL_tac: a free variable chosen.")
  else
      case (Fm_subst (CV y) x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Exis x A) Atx Ant) of
          NONE => raise (excErr "ExisL_tac: Formula not found")
          (*WIP*) (*ERROR eFmNotFound*) (*this will never be raised*)
        | SOME newctx =>
      ([(newctx, Kon)], (ExisL_tac_val A y x))
      )
  end
)
  )
);

(** ForaL_tac **)
fun findFirstFora (c:Ctx) : (Var * Fm) option =
  case c of
    [] => NONE
  | (COFora Y)::t => SOME Y
  | F::t =>
     (findFirstFora t);

fun ForaL_tac_val (A:Fm)(t:Term)(x:Var) : Validation = (
  fn (l:Thm list) =>
   (case l of
     [t0] => ForaL t0 A t x
   | _ => (ERROR "validation error"))
  );

fun ForaL_tac (t:Term)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstFora Ant) of
    NONE => raise WIP
  | SOME (x,A) =>
(
  let val A = (Fm_mk_var CFree x A) in
      case (Fm_subst t x A) of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Fora x A) Atx Ant) of
          NONE => raise WIP (*ERROR eFmNotFound*) (*this will never be raised*)
        | SOME newctx =>
          ([(newctx, Kon)], (ForaL_tac_val A t x))
      )
  end
)
  )
);


(** ExisR_tac **)
fun ExisR_tac_val (A:Fm)(t:Term)(x:Var) : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ExisR t0 A t x
    | _ => (ERROR "validation error")
  )
);

fun ExisR_tac (t:Term)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      COExis (x,A) => (
  let val A = (Fm_mk_var CFree x A) in
      case (Fm_subst t x A) of
        NONE => (raise (excErr "ForaR_tac: such substitution is not possible!"))
      | SOME Atx => ([(Ant, Atx)], (ExisR_tac_val A t x))
  end
      )
    | _ => (raise (excErr "ExisR_tac: Formula is not a quantification!"))
  )
);

(** AndR_tac **)
val AndR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t1, t2] => AndR t1 t2
    | _ => (ERROR "validation error")
  )
);

fun AndR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      CAnd (A,B) => (
        ([(Ant, A),(Ant, B)], (AndR_tac_val))
      )
    | _ => (raise (excErr "AndR_tac: Formula is not a conjunction!"))
  )
);

(*err_tac_result exception excErr string*)
(*** Tacticals ***)

(**
fun tac1 THEN tac2 = tac1 THEN_LT ALLGOALS tac2 ;
val op >> = op THEN
**)

fun flatten l = foldr (op @) [] l;

(** THENL **)
fun THENL_construct_validation_hlp
  (w: Validation)
  (accum : Thm list)
  (gls : Goal list list)
  (vs : Validation list)
  : Validation = (* Thm list -> Thm*)
  (fn l:Thm list =>
  case (gls,vs) of
    ([],[]) => w (List.rev accum)
  | (h::t, v::r) =>
     (let
       val le = (length h)
       val leadThmList = (List.take (l, le))
       val restThmList = (List.drop (l, le))
       val newthm = (v leadThmList)
     in
       THENL_construct_validation_hlp w (newthm::accum) t r restThmList
     end)
  | (_,_) => raise WIP
);

fun THENL_construct_validation w gls vs =
  THENL_construct_validation_hlp w [] gls vs;


fun THENL (t1:Tactic)(tali:Tactic list) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val resl : (Goal list * Validation) list =
      map (fn (x,y)=> (x y)) (ListPair.zipEq (tali,gl))
    val gls : Goal list list = map fst resl
    val vs : Validation list = map snd resl
    val retgl : Goal list = flatten gls
    val retva : Validation = THENL_construct_validation va gls vs
  in
    (retgl, retva) (* Goal list * (Thm list -> Thm)*)
  end
);

fun THEN (t1:Tactic)(t2:Tactic) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val tali = List.tabulate ((length gl), fn _ => t2)
  in
    (THENL t1 tali) g
  end
);

val op >| = (fn (x,y) => THENL x y);
infix >|

val op >> = (fn (x,y) => THEN x y);
infix >>



(** Other tacticals **)
fun Tac_apply (tac:Tactic) (goal:Goal) : Goal list = [];


fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));

(** Examples **)


val g1:Goal = ([AA], AA);
val fin1 = (Ident_tac g1);
val q1:Thm = (snd fin1) [];
Thm_show q1;

print_endl "(((---------";

val B_g1:Goal = ([], AA --> AA);

print "Step1:"; Goal_show B_g1;

val B_tac1_res = (ImplR_tac B_g1);

val B_g2 = (hd (fst B_tac1_res));

print "Step2:"; Goal_show B_g2;

val B_tac2_res = (Ident_tac B_g2);

val q2:Thm = (snd B_tac2_res) [];
Thm_show q2;
print_endl "---------)))";



(**)
(*
val fin2 = (Ident_tac (hd step2_1));
val q2:Thm = (snd fin2) [];
Thm_show q2;
*)

fun ImplR_tac_va (x:Thm list) : Thm =
  case x of
    [t0] => ImplR t0
  | _ => ERROR "validation error"
;

val aim : Thm = ImplR (Ident (AA));

Thm_show aim;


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

(*  let
    val nl = map (fun f => if Fm_eq f  ) l (*no!*)
  in
*)
(*  let
    val f =  (List.nth l i)
    val v = Vector.from_list l
    val nv = Vector.mapi (fn (n,y) => if (n=i) then y else y);
  in

    PROVED
  end *)
(**
Other rules
**)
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
  = PROVED l (Fora x phi) cheat_prf
;

fun B1(l:Ctx)(x:Var)(A:Fm)(B:Fm):Thm =
  if (Fm_isFree x A) orelse (disj_list (map (Fm_isFree x) l)) then
    ERROR ("Bernay's rule 1: "^(Var_toString x)^" is a free variable in A:="^(!Fm_pp A))
  else
    PROVED l ((A-->B)-->(A-->(Fora x B))) cheat_prf
;

fun B2(l:Ctx)(x:Var)(A:Fm)(B:Fm):Thm =
  if (Fm_isFree x B) orelse (disj_list (map (Fm_isFree x) l)) then
    ERROR ("Bernay's rule 2: "^(Var_toString x)^" is a free variable in B:="^(!Fm_pp B))
  else
    PROVED l ((A-->B)-->((Exis x A)-->B)) cheat_prf
;

fun A12 (l:Ctx)(x:Var)(t:Term)(A:Fm):Thm =
  case (Fm_subst t x A) of
    SOME A' => PROVED l ((Fora x A)-->A') cheat_prf
  | NONE => ERROR eTermSubst
;

fun A13 (l:Ctx)(x:Var)(t:Term)(A:Fm):Thm =
  case (Fm_subst t x A) of
   SOME A' => PROVED l (A'-->(Exis x A)) cheat_prf
  | NONE => ERROR eTermSubst
;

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
comment
fun Fm_eq (f1:Fm)(f2:Fm) =
  case (f1, f2) of
    (CIn (t1,t2),CIn (t1',t2')) => (Term_eq t1 t1') andalso (Term_eq t1 t1')
  | (CBot,CBot) => true
  | (CNeg f,CNeg f') => (Fm_eq f f')
  | (CImpl (f1, f2), CImpl (f1', f2')) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | CAnd (f1, f2) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | COr (f1, f2) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | CFora (v, f) => (not(x=v) orelse (Fm_isFree x f))
  | CExis (v, f) => (not(x=v) orelse (Fm_isFree x f))
  | (CCF f,CCF f') => f=f'
  | CFRef (n,r) => (Fm_isFree x (!r))
  |  (_, _) => false
*)

(* instead of*)
fun MP (A:Thm)(AtoB:Thm) : Thm =
  case A of
    CERROR s => ERROR (*"MP:"*)s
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
;

fun check (p:Prf) : Thm =
  case p of
    Ccheat_prf => raise WIP
  | CA0_prf l => raise WIP
  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx * Fm * Fm*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx * Fm * Fm * Fm*)
  | CMP_prf (t1,t2) => MP (check t1) (check t2)(*Thm * Thm*)
  | CIdent_prf a => Ident a
  | CCut_prf (p1, p2) => Cut (check p1) (check p2)
  | CImplL_prf (p1, p2) => ImplL (check p1) (check p2)
  | CImplR_prf p => ImplR (check p)

  | CAnd1L_prf (p,f) => raise WIP
  | CAnd2L_prf (p,f) => raise WIP
  | CAndR_prf (p1,p2) => raise WIP

  | COr1R_prf (p,f) => raise WIP
  | COr2R_prf (p,f) => raise WIP
  | COrL_prf (p1,p2) => raise WIP

  | CNegR_prf p => raise WIP
  | CNegL_prf (p,f) => raise WIP

  | CForaL_prf (p,A,t,x) => ForaL (check p) A t x
  | CExisR_prf (p,A,t,x) => ExisR (check p) A t x
  | CForaR_prf (p,A,y,x) => ForaR (check p) A y x
  | CExisL_prf (p,A,y,x) => ExisL (check p) A y x
;


(** Everything connected with various printings of Theorems & Proofs **)

fun calcPlusT (acc:int) (p:Prf) (ln:int)
  (ForaL_f:Thm -> Fm -> Term -> Var -> Thm) A (t:Term) x =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaL_f oldthm A t x)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
and calcPlusV (acc:int) (p:Prf) (ln:int)
  (ForaL_f:Thm -> Fm -> Var -> Var -> Thm) A (t:Var) x =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaL_f oldthm A t x)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
and checkPlus (acc:int) (p:Prf) (ln:int): Thm * ((int * Thm * int) list) =
  case p of
    Ccheat_prf => raise WIP
(*  | CA0_prf l => raise WIP
  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx * Fm * Fm*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx * Fm * Fm * Fm*)
  | CMP_prf (t1,t2) => MP (checkPlus (acc+1) t1) (checkPlus (acc+1) t2)(*Thm * Thm*)
*)
  | CIdent_prf a => (Ident a, [])
(*
  | CCut_prf (p1, p2) => Cut (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
  | CImplL_prf (p1, p2) => ImplL (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
*)
  | CImplR_prf p =>
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = ImplR oldthm
    in (newthm, (acc,oldthm, oldln+ln+1)::h) end
  | CAnd1L_prf (p,f) => raise WIP
  | CAnd2L_prf (p,f) => raise WIP
  | CAndR_prf (p1,p2) => raise WIP

  | COr1R_prf (p,f) => raise WIP
  | COr2R_prf (p,f) => raise WIP
  | COrL_prf (p1,p2) => raise WIP

  | CNegR_prf p => raise WIP
  | CNegL_prf (p,f) => raise WIP

  | CForaL_prf (p,A,t,x) => (calcPlusT acc p ln ForaL A t x)
  | CExisR_prf (p,A,t,x) => (calcPlusT acc p ln ExisR A t x)
  | CForaR_prf (p,A,y,x) => (calcPlusV acc p ln ForaR A y x)
  | CExisL_prf (p,A,y,x) => (calcPlusV acc p ln ExisL A y x)
  | _ => raise WIP
;

(*List.last ((0,oldthm,0)::h)*)
      (*List.hd (List.concat [h, [(0,oldthm,0)]])*)
(* CPROVED of Stmt * Prf *)
(* for printing purposes *)
datatype PrePrint =
  CStage of int * Stmt (* уровень сложенности и выражение*)
;

fun repeat f n x =
  case n of
    0 => x
  | n => repeat f (n-1) (f x)
;

fun Thm_toPrf (thm:Thm) : Prf =
  case thm of
    CERROR s => raise WIP
  | CPROVED (st,pr) => pr
;


fun show_proof shen_test_thm : unit =
  let
    val shen_prf:Prf = (Thm_toPrf shen_test_thm);
    val (tmp_th, li) = (checkPlus 0 shen_prf 0);
    val li = (0,tmp_th, (length li)+1)::li; (* List.concat [li , [(0,tmp_th)]];*)
    val li = List.rev li;
    val m = (map (fn (i,t,ln) =>
      let
        val _ = print ((Int.toString ln)^(repeat (fn y => y^"|") (i+1) "\t"))
      in
        Thm_show t
      end
    ) li) in
  ()
  end
;
(*мигает "\027[33;6m" *)

(*old:
fun show_proof () : unit = ps shen_tac shen_goal;
*)
(* fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g)); *)


(*
fun Prf_toString_hlp (p:Prf) : string =

;

fun Prf_toString (p:Prf) : string =
  Prf_toString_hlp [] p
;
*)

(** Proof manager **)
datatype GoalTree =
  CLeaf of Goal (* open goal *)
| CBranch of Goal * Tactic * ((GoalTree ref) list)
; (*includes closed goals *)

val p_AtoA_goal : Goal = ([], AA --> AA);
val current_goal : Goal ref = ref p_AtoA_goal;
val goal_tree:GoalTree ref = ref (CLeaf p_AtoA_goal);

val Goal_show = Stmt_show;
val Goals_show = map Goal_show;

fun firstSome (aol :('a option) list): 'a option = (
  case aol of
    [] => NONE
  | h::t => (
    case h of
      NONE => firstSome t
    | SOME a => SOME a
  )
);



fun top_goalTree (t:GoalTree ref) : (GoalTree ref) option =
  case !t of
    CLeaf g => SOME t
  | CBranch (g, ta, gtrl) => firstSome (map top_goalTree gtrl)
;


fun get_tactic (gt:GoalTree ref) : Tactic =
  case !gt of
    CLeaf g => (raise (excErr "Proof is not ready!"))
  | CBranch (g, ta, gtrl) =>
    (ta >| (map get_tactic gtrl))
;

fun get_goal (gt:GoalTree) : Goal =
  case gt of
    CLeaf g => g
  | CBranch (g, ta, gtrl) => g
;

fun get_thm () = prove (get_tactic goal_tree) (get_goal (!goal_tree));

fun ss () =
  (case (top_goalTree goal_tree) of
    SOME gt =>
    (case (!gt) of
       CLeaf g => (Goal_show g)
     | _ => (raise (excErr "Anomaly!"))
    )
  | NONE => (print_endl "Proof is ready!"; Thm_show (get_thm ()))
  )
;

fun set_goal (g:Goal) = (
  goal_tree := (CLeaf g);
  ss()
);


fun ee (ta:Tactic) : unit =
  case (top_goalTree goal_tree) of
    NONE => (raise (excErr "No goal to apply!"))
  | SOME gt =>
    (case (!gt) of
       CLeaf g =>
       (case (ta g) of
         (goli, va) =>
         (gt:= (CBranch (g, ta, (map (ref o CLeaf) goli)
         ));
         ss())
       )
     | _ => (raise (excErr "Anomaly!"))
    )
;

(*
fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));
*)

(* Proof manager *)
(*   case gtl of
     [] =>  NONE
   | h::t => top_goalTree(h)*)

(*val stack : Goal list = ref [];*)
(*fun e()*)


(** different examples **)

fun CHEAT1 (w:Var)(x:Var)(y:Var)(P:Term)(m:Var) =
  PROVED [Exis w (In (CV w) P)]
    (Exis x (And (In (CV x) P) ((In (CV x) P) --> (Fora y (In (CV y) P))))) cheat_prf
;

fun AtoA (l:Ctx)(A:Fm): Thm
  = MP (A1 l A A) (MP (A1 l A (A-->A)) (A2 l A (A-->A) A))
;

fun AtoA_prf (l:Ctx)(A:Fm):Prf
  = MP_prf (A1_prf l A A) (MP_prf (A1_prf l A (A-->A)) (A2_prf l A (A-->A) A))
;


fun nan2e (l:Ctx)(x:Var)(P:Fm): Thm
  = PROVED l ((Neg (Fora x (Neg P))) --> Exis x P) cheat_prf
;

(** Drinker paradox **)
(* Exis x (In x D --> Fora y (In y D)) *)

fun DP_fm (x:Var) (y:Var) (P:Term) =
  Exis x ((In (CV x) P) --> (Fora y (In (CV y) P)))
;

fun a001 (x:Var) (y:Var) (P:Term) =
  Neg (Fora x(Neg ((In (CV x) P) --> (Fora y (In (CV y) P)))))
;

fun a002 (x:Var) (y:Var) (D:Term) =
  Fora x(Neg ((In (CV x) D) --> (Fora y (In (CV y) D))))
;

fun a003 (x:Var) (y:Var) (D:Term) =
  (Neg ((In (CV x) D) --> (Fora y (In (CV y) D))))
;

fun a004 (x:Var) (y:Var) (D:Term) =
  ((In (CV x) D) /\ Neg (Fora y (In (CV y) D)))
;

(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)
(* https://github.com/polyml/polyml/blob/master/basis/TextIO.sml *)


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

val longprop = (And (In (CV x) tP) ((In (CV x) tP) --> (Fora y (In (CV y) tP))));
val drinker_goal : Goal = ([], Impl (Exis w (In (CV w) tP)) (Exis x longprop));

val step1 = hd (fst (ImplR_tac drinker_goal)); val _ = Goal_show step1;
val step2 = hd (fst (ExisL_tac y step1)); val _ = Goal_show step2;

val InXY = In (CV x) (CV y);
(*
val new_shen_goal:Goal = ([], (Exis y (Fora x (AA)))-->(Fora x (Exis y (AA))) );
fun new_show_proof () : unit = ps (
 ImplR_tac >>
 ForaR_tac x >>
 ExisL_tac y >>
 ExisR_tac (CV y) >>
 ForaL_tac (CV x) >>
 Ident_tac
) new_shen_goal;
*)
print "??? start\n";
val shen_goal:Goal = ([], (Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY))) );
val shen_tac_variant1:Tactic = (
  ImplR_tac >>
  ForaR_tac x >>
  ExisL_tac y >>
  ExisR_tac (CV y) >>
  ForaL_tac (CV x) >>
  Ident_tac
);

val shen_tac_variant2:Tactic = (
  ImplR_tac >>
  ExisL_tac y >>
  ForaR_tac x >>
  ExisR_tac (CV y) >>
  ForaL_tac (CV x) >>
  Ident_tac
);

val shen_tac_variant3:Tactic = (
  ImplR_tac >>
  ExisL_tac y >>
  ForaR_tac x >>
  ForaL_tac (CV x) >>
  ExisR_tac (CV y) >>
  Ident_tac
);

val shen_tac_variant4:Tactic = (
  ImplR_tac >>
  ForaR_tac x >>
  ExisL_tac y >>
  ForaL_tac (CV x) >>
  ExisR_tac (CV y) >>
  Ident_tac
);

val shen_tac = shen_tac_variant4;

val shen_test_thm = (prove shen_tac shen_goal);

val _ = show_proof shen_test_thm;
print "??? end\n";


fun smf1 t1 = FS f CFree [(CTermSubst (a,t1))];

fun smf t1 t2 = FS f CFree [(CTermSubst (a,t1)), (CTermSubst (b,t2))];

val somef = FS f CFree [(CTermSubst (a,CV a)), (CTermSubst (b,CV b))];
val somef1 = FS f CFree [(CTermSubst (a,CV w)), (CTermSubst (b,CV w))];

val assosF = (Fora x (Fora y (Fora z (
  Eq
    (smf (smf (CV x) (CV y)) (CV z))
    (smf (CV x)(smf (CV y) (CV z))
)))));

val H1 = (Fora x (Exis y (Eq (smf (smf (CV x) (CV y)) (CV x)) (CV x))))

val gelly_goal:Goal = ([assosF, H1], (Exis w ( Eq (somef1) (CV w))) );
val _ = Goal_show gelly_goal;

val gelly_goal2:Goal = (
 [(Fora y (Fora x( Eq (smf1 (CV x)) (smf1 (CV y)))) )  ],
 (Exis y (Fora x( Eq (smf1 (CV x)) (CV y))) )
);

print "??? start\n";
val gelly_tac2 =
  ForaL_tac (CV c) >>
  ExisR_tac (smf1 (CV c)) >>
  ForaR_tac d >>
  ForaL_tac (CV d) >>
  Ident_tac
;

val gelly_thm2 = (prove gelly_tac2 gelly_goal2);
val _ = show_proof gelly_thm2;
print "??? end\n";

(*
val _ = Goal_show gelly_goal2;

val step1 = hd (fst (
((*ImplR_tac >>*)
 ForaL_tac (CV c) >>
 ExisR_tac (smf1 (CV c)) >>
 ForaR_tac d >>
 ForaL_tac (CV d) (*>>
 Ident_tac*)
) gelly_goal2
));

val _ = Goal_show step1; (*Good!*)
*)


print "??? start\n";
val someR = PS R CFree [(CTermSubst (x,CV x)), (CTermSubst (y,CV y))] (*CV x) (CV y*);
val shen_goal2:Goal = ([], (Exis y (Fora x (someR)))-->(Fora x (Exis y (someR))) );
fun shen_test2 () : unit = ps (
  ImplR_tac >>
  ForaR_tac x >>
  ExisL_tac y >>
  ExisR_tac (CV y) >>
  ForaL_tac (CV x) >>
  Ident_tac
) shen_goal2;
val _ = shen_test2 ();
print "??? end\n";

val step1 = hd (fst (
  (
    ImplR_tac >>
    ForaR_tac a >>
    ExisL_tac b >>
    ExisR_tac (CV b) (*>>
    ForaL_tac (CV a) >>
    Ident_tac*)
  ) shen_goal2
));

val _ = Goal_show step1; (*Good!*)

val step1 = hd (fst (
  (
    ImplR_tac >>
    ForaR_tac x >>
    ExisL_tac y >>
    ExisR_tac (CV y) >>
    ForaL_tac (CV x)
  ) shen_goal2
));
val _ = Goal_show step1; (* Also good! *)

val and_goal:Goal = ([], AA --> (AA /\ AA));
fun and_test () : unit = ps (
 ImplR_tac >>
 AndR_tac >|
 [
   Ident_tac,
   Ident_tac
 ]
) and_goal;
val _ = and_test ();

val nf2en_goal :Goal = ([], Neg (Fora x AA)--> Exis x (Neg AA));
val ne2fn_goal :Goal = ([], Neg (Exis x AA)--> Fora x (Neg AA));
val en2nf_goal :Goal = ([], Exis x (Neg AA)--> Neg (Fora x AA));
val fn2ne_goal :Goal = ([], Fora x (Neg AA)--> Neg (Exis x AA));

val nfn2e_goal :Goal = ([], Neg (Fora x(Neg AA)) --> Exis x AA);
val nen2f_goal :Goal = ([], Neg (Exis x(Neg AA)) --> Fora x AA);
val e2nfn_goal :Goal = ([], (Exis x AA) --> (Neg (Fora x(Neg AA))));
val f2nen_goal :Goal = ([], (Fora x AA) --> (Neg (Exis x(Neg AA))));
fun drinker() = (
  let
    val ctx1 = [Exis w (In (CV w) tP)]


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
    Thm_show s00;
    Thm_show s01;
    Thm_show imp;
    Thm_show s02;
    Thm_show s03; (*cheat*)
    (* Backward reasoning *)
    print "Goal00: "; Stmt_show goal00;
    ()
  end
)

(** Examples **)
(* to put them in one structure is better *)

(* We use closed formula AA just for being able to print
the statement of AtoA . Also (check te_prf) = te . *)

val p_AtoA_thm_old : Thm = (AtoA [] AA);
val p_AtoA_prf : Prf = (AtoA_prf [] AA);
val p_AtoA_thm : Thm = (check p_AtoA_prf);

fun p_exact_test () : unit = ps (exact p_AtoA_thm) p_AtoA_goal;

(*fun p_THEN_test () : unit = ps (THEN ImplR_tac Ident_tac) p_AtoA_goal;*)
fun p_THEN_test () : unit = ps (ImplR_tac >> Ident_tac) p_AtoA_goal;

val p_qqq1_goal : Goal = ([], Fora x (AA --> AA));
fun p_qqq1_test () : unit = ps ((ForaR_tac x) >> (ImplR_tac >> Ident_tac)) p_qqq1_goal;
val _ = p_qqq1_test ();




(*case  of
NONE => NONE
| SOME q =>

fun fu (ar:((GoalTree ref) option)*((GoalTree ref) option)) : (GoalTree ref) option =
(case ar of
(prev, cur) =>
(

)
)
;

foldr fu NONE gtrl*)



fun main() = (
  use_color();
  use_utf();
  let
    val u = ()
    val IA0 = Bot --> (In (CV y) (CIota (CFmSubst (x,AA))))
  in
    print "Indefinite description's axioms: ";
    Fm_show (IA0);
    Fm_showDef Top;
    print "Axiom A0 (for any variable x): ";
    Thm_show (A0 [] x);
    print "Axiom scheme A1 (for any formulas A, B): ";
    Thm_show (A1 [] AA BB);
    print "Axiom scheme A2 (for any formulas A, B, C): ";
    Thm_show (A2 [] AA BB CC);
    (*let
      val s = input stdIn
    in
      (print (s^"\n"))
    end*)
    print "Theorem 1 (for any formula A): ";
    Thm_show p_AtoA_thm; (* AtoA *)
(*    show (nan2e [] x (CF A));
    Fm_show (DP_fm x y (CV m));
    Fm_show (a001 x y (CV m));
    Fm_show (a002 x y (CV m));
    Fm_show (a003 x y (CV m));
    Fm_show (a004 x y (CV m));*)
    (*Thm_show (CHEAT1 w x y (CV P) m);*)
    print "Drinker paradox: "; drinker();
    (*
    print_endl "\124 \120  "; (*\x1b(0\x$i\x1b(B*)
    print_endl "\124 \120";
    print_endl "\226\143\144";
    print_endl "\226\143\144";*)
    ()
  end
);


