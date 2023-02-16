(*https://de.wikipedia.org/wiki/Systeme_nat%C3%BCrlichen_Schlie%C3%9Fens*)
exception wip
exception err of string
fun ERR x = raise (err x)

datatype Var =
  var of string 

fun Var_toString (v:Var) : string =
  case v of
  var s => s

datatype Occurence =
 CFree | CBound
 
datatype Term = 
  CVO of (Var * Occurence)
(* | Cc
 | CIota of FmRestr
 | CFS of (Var * Occurence * (TermRestr list))*)
and
Fm =
  CIn of (Term * Term)
| CBot
| CNeg of Fm
| CImpl of (Fm * Fm)
| CAnd of (Fm * Fm)
| COr of (Fm * Fm)
| COFora of (Var * Fm)
| COExis of (Var * Fm)
| CCF of Var
and
TermRestr = CTermSubst of Var * Term
and
FmRestr = CFmSubst of Var * Fm

fun Var_eq (x:Var) (y:Var) = x=y;
fun Term_eq (x:Term) (y:Term) = x=y;
fun Fm_eq (x:Fm) (y:Fm) = x=y;

val Bot = CBot;
fun Neg f = CNeg f;
fun In t1 t2 = CIn (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun And t1 t2 = CAnd (t1, t2)
fun Or t1 t2 = COr (t1, t2)
fun CF f = CCF f;

(** (un?)binding **)

fun Term_mk_var (octy:Occurence) (w:Var) (t:Term) : Term =
 (case t of
    CVO (v,oc) => if (Var_eq w v) then CVO (w,octy) else CVO (v,oc)
(*  | Cc => Cc
  | CIota fmre => CIota (FmRestr_mk_var octy w fmre) 
  | CFS (v, oc, teli) => CFS (v,oc, map (TermRestr_mk_var octy w) teli)*)
 )
and Fm_mk_var (octy:Occurence) (w:Var) (f:Fm) : Fm =
 (case f of
    CIn (t1, t2) => In (Term_mk_var octy w t1) (Term_mk_var octy w t2)
  | CBot => Bot
  | CNeg f => Neg (Fm_mk_var octy w f)
  | CImpl (f1,f2) => Impl (Fm_mk_var octy w f1) (Fm_mk_var octy w f2)
  | CAnd (f1,f2) => And (Fm_mk_var octy w f1) (Fm_mk_var octy w f2)
  | COr (f1,f2) => Or (Fm_mk_var octy w f1) (Fm_mk_var octy w f2)
  | COFora (v, f) => if (Var_eq v w) then COFora (v, f) else COFora (v, (Fm_mk_var octy w f))
  | COExis (v, f) => if (Var_eq v w) then COExis (v, f) else COExis (v, (Fm_mk_var octy w f))
  | CCF v => CCF v
(*  | CPS (v,oc,teli) => CPS (v,oc, map (TermRestr_mk_var octy w) teli)*)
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


fun Fora v t = COFora (v, Fm_mk_var CBound v t)
fun Exis v t = COExis (v, Fm_mk_var CBound v t)


datatype Prf =
  CHEAT of Fm
| ASSUME of Fm
| IAND of Prf * Prf
| EANDL of Prf
| EANDR of Prf
| IORL of Prf * Fm
| IORR of Prf * Fm
| EOR of Prf * Prf * Prf
| IIMP of Prf * Fm
| EIMP of Prf * Prf
| INEG of Prf * Prf * Fm
| ENEG of Prf
| IFORA of Prf * Fm * Var * Var
| EFORA of Prf * Term 
| IEXIS of Prf * Term
| EEXIS of Prf * Prf * Var
| CUT of Prf * Prf
| WEAK of Prf * Fm


type Ctx  = Fm list (* Context *)
type Stmt = Ctx * Fm (* Statement *)
type Goal = Stmt
val ctx_map = List.map


(** terminal codes **)
(* https://github.com/torch/sys/blob/master/colors.lua *)

val NORMAL="\027[0m"
val RED="\027[31m"
val GREEN="\027[0;32m"
val LGREEN="\027[1;32m"
val BLUE="\027[0;34m"
val LBLUE="\027[1;34m" (*! something wrong with coloring! *)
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

(* coloring constants *)
val USUAL_COLOR = ref ""
val BOUND_OBJ_VAR_COLOR = ref ""
val FREE_OBJ_VAR_COLOR = ref ""
val FM_VAR_COLOR = ref ""
val ENDL=ref "\n"

fun print_endl s = print (s^(!ENDL))

fun paren s = "("^s^")"
fun parenf s flag = if flag then paren s else s

val ColoredOutput = ref true;

fun use_color () =
  USUAL_COLOR:=NORMAL;
  BOUND_OBJ_VAR_COLOR:=YELLOW;
  FREE_OBJ_VAR_COLOR:=RED;
  FM_VAR_COLOR:=LBLUE;
  ();

use_color ();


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
(*  | _ => NONE*)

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
(*  | Cc => ("c") (* white letter means constant *)
  | CIota fr=> paren ("I"^(FmRestr_upp fr))
  | CFS (v, oc, l) => (FmVar_toString v)^
  (case l of [] => "" | _ => paren (String.concatWith "," (map TermRestr_upp l)))
*)
and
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
  | CBot => sBot
  | CNeg f => ""^sNot^" "^(Fm_upp_hlp f true)^""
  | CImpl (f1, f2) => parenf ((Fm_upp_hlp f1 true)^sImpl^(Fm_upp_hlp f2 true)) flag
  | CAnd (f1, f2) => parenf ((Fm_upp_hlp f1 true)^sAnd^(Fm_upp_hlp f2 true)) flag
  | COr (f1, f2) => parenf ((Fm_upp_hlp f1 true)^sOr^(Fm_upp_hlp f2 true)) flag
  | COFora (v, f) => sForall^""^(Term_upp (CVO (v,CBound)))^""^(Fm_upp_hlp f true)
  | COExis (v, f) => sExists^""^(Term_upp (CVO (v,CBound)))^""^(Fm_upp_hlp f true)
  | CCF v => (FmVar_toString v)
(*  | CPS (v, oc, l) => (FmVar_toString v)^
  (case l of [] => "" | _ => paren (String.concatWith "," (map TermRestr_upp l)))
  (*| CAF v => (FmVar_toString v)*)
  | CRF (v,l) =>(FmVar_toString v)^(String.concat (map TermRestr_upp l)) *)
and
 Fm_upp (x:Fm) = Fm_upp_hlp (x:Fm) false

fun Stmt_upp (A:Stmt) : string =
  case A of
    (C,F) => (String.concatWith ";" (ctx_map (Fm_upp) C) ) ^ sDerives ^ (Fm_upp F)


(*
fun Var_toString (v:Var) : string = case v of var x  => x

fun Term_toString (t:Term) : string = 
  case t of
    (CVO (v, oc)) => "(CV "^Var_toString v^")"
;

fun Fm_toString (f:Fm) : string =
  case f of
  CIn (t1,t2) => "(In"^(Term_toString t1)^" "^(Term_toString t2)^")"
| CBot => "Bot"
| CNeg f => "(Neg "^(Fm_toString f)^")"
| CImpl (f1,f2) => "(Impl "^(Fm_toString f1)^" "^(Fm_toString f2)^")"
| CAnd (f1,f2) => "(And "^(Fm_toString f1)^" "^(Fm_toString f2)^")"
| COr (f1,f2) => "(Or "^(Fm_toString f1)^" "^(Fm_toString f2)^")"
| COFora (v,f) => "(Fora "^(Var_toString v)^" "^(Fm_toString f)^")"
| COExis (v,f) => "(Exis "^(Var_toString v)^" "^(Fm_toString f)^")"
| CCF v => "(CF "^(Var_toString v)^")"
*)

val Term_toString = Term_upp
val Fm_toString = Fm_upp
val Stmt_toString = Stmt_upp

(*
fun Stmt_toString ((l,f):Stmt) : string =
 "(["^(String.concatWith "," (map Fm_toString l))^"],"^(Fm_toString f)^")"
;
*)


fun Term_isFree (x:Var)(t:Term):bool =
  case t of
    CVO (v,oc) => (case oc of
                    CFree => Var_eq x v
                  | CBound => false)
(*  | Cc => false
  | CIota fr => FmRestr_isFree x fr
  | CFS (v, oc, l) => disj_list (map ((Term_isFree x) o TermRestr_toTerm) l)*)
and
 Fm_isFree (x:Var)(A:Fm): bool =
  case A of
    CIn (t1,t2) => (Term_isFree x t1) orelse (Term_isFree x t2)
  | CBot => false
  | CNeg f => Fm_isFree x f
  | CImpl (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | CAnd (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | COr (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | COFora (v, f) => (not (Var_eq x v)) andalso (Fm_isFree x f)
  | COExis (v, f) => (not (Var_eq x v)) andalso (Fm_isFree x f)
  | CCF f => false



(** acc_check **)

fun List_in (x:Var) (l : Var list) : bool =
  case l of
    [] => false
  | he::ta => if (Var_eq he x) then true else (List_in x ta)
;

fun without e = (List.filter (fn x => Var_eq x e))

(** acc_check (for simsubst)**)
(* checks that term has free vars only from acc
false by default
*)
fun Term_acc_check (acc : Var list) (t : Term) : bool =
  case t of
    CVO (v, oc) => (if oc = CFree then (List_in v acc) else false)
(*  | Cc => false
  | CIota fr => FmRestr_acc_check acc fr
  | CFS (v, oc, l) => (disj_list (map ((Term_acc_check acc) o TermRestr_toTerm) l))
*)
and Fm_acc_check (acc : Var list) (f : Fm) : bool =
  case f of
    CIn (t1,t2) => (Term_acc_check acc t1) andalso (Term_acc_check acc t2)
  | CBot => false
  | CNeg f => Fm_acc_check acc f
  | CImpl (f1, f2) => ((Fm_acc_check acc f1) andalso (Fm_acc_check acc f2))
  | CAnd (f1, f2) => ((Fm_acc_check acc f1) andalso (Fm_acc_check acc f2))
  | COr (f1, f2) => ((Fm_acc_check acc f1) andalso (Fm_acc_check acc f2))

  | COFora (v, f) => (Fm_acc_check (without v acc) f)
  | COExis (v, f) => (Fm_acc_check (without v acc) f)

  | CCF f => true
(*  | CPS (v, oc, l) => List.all ((Term_acc_check acc) o TermRestr_toTerm) l*)

and FmRestr_acc_check (acc : Var list) (fr : FmRestr) : bool =
  case fr of
    CFmSubst (v, f) => Fm_acc_check (without v acc) f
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
              ERR "eBadSimSubst"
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
(*  | Cc => Cc
  | CIota fr => CIota fr (*!!!! TODO!!! *)
  | CFS (v, oc, l) => (FS v oc (map (TermRestr_simsubst acc rl) l))*)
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
  | CBot => SOME Bot
  | CNeg f => va1 Neg acc rl f
  | CImpl (f1, f2) => va2 Impl acc rl f1 f2
  | CAnd (f1, f2) => va2 And acc rl f1 f2
  | COr (f1, f2) => va2 Or acc rl f1 f2
  | COFora (v, f) => va1 (Fora v) (v::acc) rl f
  | COExis (v, f) => va1 (Exis v) (v::acc) rl f
  | CCF f => SOME (CF f)
(*  | CPS (v, oc, l) => SOME (PS v oc (map (TermRestr_simsubst acc rl) l))*)
;

fun Fm_simsubst (rl:TermRestr list) (A:Fm) : Fm option =
  Fm_simsubst_hlp [] rl A

fun Fm_subst (t:Term) (x:Var) (A:Fm) : Fm option =
  Fm_simsubst [CTermSubst (x,t)] A







fun removeFirstOcc (A:Fm) (c:Ctx) : Ctx =
  case c of
    [] => raise (err "removeFirst")
  | h::t =>
  (if h = A then
    t
  else
    h::(removeFirstOcc A t))
;

fun fu x y = (y=x);

fun IN (x:Fm) (ys:Fm list) = List.exists (fu x) ys;

fun union(xs : Fm list) (ys : Fm list) : Fm list =
    case xs of
        [] => ys
      | x::xs' => if IN x ys then union xs' ys
                  else x :: union xs' ys
;

fun FCHEAT (f:Fm) = ([], f)
fun FASSUME (f:Fm) = ([f], f)
fun FIAND (l1, A) (l2, B) = (union l1 l2, CAnd (A,B))
fun FEANDL (l, AandB) =
  case AandB of
    CAnd (A,B) => (l, A)
  | _ => raise (err "EANDL")
fun FEANDR (l, AandB) =
  case AandB of
    CAnd (A,B) => (l, B)
  | _ => raise (err "EANDR")
fun FIORL (l, A) B = (l, COr (A,B))
fun FIORR (l, A) B = (l, COr (B,A))
fun FEOR (l, AorB) (lA,C1) (lB,C2) =
  case AorB of
    CAnd (A,B) =>
      if C1 = C2 then
        let
          val lA' = removeFirstOcc A lA
          val lB' = removeFirstOcc B lB
        in
          (union lA' lB', C1)
        end
      else
        ERR "EOR: different conclusions"
  | _ => ERR "EOR: not a disjunction"

fun FIFORA (l, f) A y x =
  (*let val A = (Fm_mk_var CFree x A) in ?*)
  let
    val rhs = Fora x A
    val _ = if (Fm_isFree y rhs) orelse (List.exists (Fm_isFree y) l) then
        ERR "IFORA: a free variable chosen." else ()
    val Ayx =  Option.valOf ( Fm_subst (CVO (y,CFree)) x A )
    val _ = if not (Fm_eq f Ayx) then ERR "IFORA: " else ()
    val rhs = (Fora x A)
  in
    (l, rhs)
  end
(*  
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
    | SOME Ayx =>
      (PROVED l (if (Fm_eq f Ayx) then rhs else f) (ForaR_prf p A y x))
      (*(PROVED l (if (Fm_eq f Atx) then rhs else f) (ForaR_prf p A y x))*)
    ) (* if .. then .. else is dangerous! *)
  )
  end
  end
;*)
  
;

(** создаём утверждение по шагам доказательства **)

fun mk (p:Prf) : Stmt =
  case p of
    CHEAT (f:Fm) => FCHEAT f
  | ASSUME (f:Fm) => FASSUME f
  | IAND (p1,p2) => FIAND (mk p1) (mk p2)
  | EANDL p => FEANDL (mk p)
  | EANDR p => FEANDR (mk p)  
  | IORL (p,B) => FIORL (mk p) B
  | IORR (p,B) => FIORR (mk p) B
  | EOR (p1,p2,p3) => FEOR (mk p1) (mk p2) (mk p3)
(*
| IIMP (p,f) => FIIMP (mk p) f
*)
(*
| EIMP (p1,p2) => FEIMP (mk p1, mk p2) 
| INEG (p1,p2,f) => FINEG (mk p1, mk p2, f)
| ENEG p => FENEG (mk p)
*)
| IFORA (p,A,y,x) => FIFORA (mk p) A y x
(*
| EFORA (p,t) => FEFORA (mk p, t)
| IEXIS (p,t) => FIEXIS (mk p, t)
| EEXIS (p1,p2,v) => FIFORA (mk p1) (mk p2) v
*)
(*
| CUT (p1,p2) => FCUT (mk p1, mk p2)
| WEAK (p, f) => FWEAK (mk p, f)
*)
  | _ => raise wip
;

(*
 ([], (Exis y (Fora x (someR)))-->(Fora x (Exis y (someR))) );
*)
fun CV s = CVO (s, CFree)

val vx = var "x";
val vy = var "y";
val vz = var "z";
val vk = var "k";
val vR = var "R";

val tx = CV vx;
val ty = CV vy;
val tz = CV vz;

val p =
  let
    val H = (Exis vy (Fora vx (CCF vR)))
    val s1 = ASSUME H
    val s1' = ASSUME (Fora vx (CCF vR))
(*    val s = EEXIS (s1, s1', vk)
    val s = EFORA (s,z)
    val s = IEXIS (s,z)
    val s = IFORA (s,"x")
    val s = IIMP  (s,H)
*)
  in
    s1
  end
;
(*
val p = (ASSUME (CCF "A"));
val p = IAND (p,p);
*)
val st = mk p;
val s = Stmt_toString st;
val _ = print (s^"\n");



fun main () = ()


(*

fun print (p:Prf) =
case p of
*)
