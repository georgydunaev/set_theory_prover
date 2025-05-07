(** rlwrap poly --use newchecker.ML **)
PolyML.use "fun";
PolyML.use "errorhandling";
PolyML.use "unicodedefs";
PolyML.use "nat";
PolyML.use "main";
PolyML.use "devhelpers";

val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution."

val show_tests = false;
PolyML.print_depth 1000;
fun print_endl s = print (s^"\n")


datatype Exp = 
  Var of nat  (*todo: Nat.t*)
| Lam of Exp
| CApp of Exp * Exp
;

fun App x y = CApp (x,y);

val zero = ze;
val one = su zero;
val two = su one;

val id  = Lam (Var zero);
val fst = Lam (Lam (Var one));
val snd = Lam (Lam (Var zero));


val tst = App id fst;


fun pred (n:nat) : nat =
  case n of
    ze => raise (excErr "Nat: zero minus one?")
  | su y => y
;

fun apply_hlp (M:Exp) (N:Exp) (mem:nat) : Exp =
  case M of
    Var n => if (n=mem) then N else (if (Nat.toInt n)>(Nat.toInt mem) then (Var (pred n)) else (Var n))
  | Lam M2 => apply_hlp M2 N (su mem)
  | CApp (e1,e2) =>  (App (apply_hlp e1 N mem) (apply_hlp e2 N mem))
;

(* The first time, without the optimisation. *)
fun apply (LM:Exp) (N:Exp) : Exp =
  case LM of
    Var n => (App LM N)
  | Lam M => apply_hlp M N zero
  | CApp (e1,e2) =>  (App LM N)
;

val q = apply id fst;

(* The first time, without the optimisation. *)
fun normalize (e:Exp) : Exp = 
  case e of
    Var n => Var n
  | Lam M => Lam (normalize M)
  | CApp (e1,e2) => (
    let 
      val e1' = (normalize e1)
      val e2' = (normalize e2)
    in
      (normalize (apply e1' e2'))
    end) 
;

val w = normalize tst;

val e = Lam (App (Var zero) (Var zero));

val ee = App e e;


val w = normalize ee; (* it will freeze the computations*)
(**)

(*  
      case e1' of
        Var m => CApp (e1',e2')
      | Lam W => 
      | CApp (r1,r2) => CApp (e1',e2')
*)


