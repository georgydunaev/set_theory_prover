(*https://de.wikipedia.org/wiki/Systeme_nat%C3%BCrlichen_Schlie%C3%9Fens*)
exception wip
exception err of string

(*datatype Var = 
  var of string*)
type Var = string

datatype Term = 
  CV of Var
(*| CFS of (Var * (Term list))*)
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
| CCF of Var

val Bot = CBot;

fun Neg f = CNeg f;
fun In t1 t2 = CIn (t1, t2)
fun Impl t1 t2 = CImpl (t1, t2)
fun And t1 t2 = CAnd (t1, t2)
fun Or t1 t2 = COr (t1, t2)

fun Fora v t = CFora (v, t)
fun Exis v t = CExis (v, t)
fun CF f = CCF f;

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
| IFORA of Prf * Var
| EFORA of Prf * Term 
| IEXIS of Prf * Term
| EEXIS of Prf * Prf * Var
| CUT of Prf * Prf
| WEAK of Prf * Fm


type Ctx  = Fm list (* Context *)
type Stmt = Ctx * Fm (* Statement *)
type Goal = Stmt


fun Term_toString (t:Term) : string = 
  case t of
    (CV x) => "(CV "^x^")"
;

fun   Fm_toString (f:  Fm) : string =
  case f of
  CIn (t1,t2) => "(In"^(Term_toString t1)^" "^(Term_toString t2)^")"
| CBot => "Bot"
| CNeg f => "(Neg "^(Fm_toString f)^")"
| CImpl (f1,f2) => "(Impl "^(Fm_toString f1)^" "^(Fm_toString f2)^")"
| CAnd (f1,f2) => "(And "^(Fm_toString f1)^" "^(Fm_toString f2)^")"
| COr (f1,f2) => "(Or "^(Fm_toString f1)^" "^(Fm_toString f2)^")"
| CFora (v,f) => "(Fora "^(v)^" "^(Fm_toString f)^")"
| CExis (v,f) => "(Exis "^(v)^" "^(Fm_toString f)^")"
| CCF v => "(CF "^(v)^")"

fun Stmt_toString ((l,f):Stmt) : string =
 "(["^(String.concatWith "," (map Fm_toString l))^"],"^(Fm_toString f)^")"
;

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
        raise (err "EOR: different conclusions")
  | _ => raise (err "EOR: not a disjunction")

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
(*
| IFORA (p,v) => FIFORA (mk p, v)
| EFORA (p,t) => FEFORA (mk p, t)
| IEXIS (p,t) => FIEXIS (mk p, t)
*)
| EEXIS (p1,p2,v) => FIFORA (mk p1, mk p2, v)
(*
| CUT (p1,p2) => FCUT (mk p1, mk p2)
| WEAK (p, f) => FWEAK (mk p, f)
*)
  | _ => raise wip
;

(*
 ([], (Exis y (Fora x (someR)))-->(Fora x (Exis y (someR))) );
*)

val x = CV "x";
val y = CV "y";
val z = CV "z";

val p =
  let
    val H = (Exis "y" (Fora "x" (CCF "R")))
    val s1 = ASSUME H
    val s1' = ASSUME (Fora "x" (CCF "R"))
    val s = EEXIS (s1,s1',"k")
(*    val s = EFORA (s,z)
    val s = IEXIS (s,z)
    val s = IFORA (s,"x")
    val s = IIMP  (s,H)
*)
  in
    s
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
