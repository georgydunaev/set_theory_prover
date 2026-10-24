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

(* Proper de Bruijn variable shifting above cutoff *)
fun shift_exp (d:int) (cutoff:int) (e:Exp) : Exp =
  case e of
    Var n =>
      let val idx = Nat.toInt n in
        if idx >= cutoff then Var (Nat.fromInt (idx + d)) else Var n
      end
  | Lam m => Lam (shift_exp d (cutoff + 1) m)
  | CApp (e1, e2) => CApp (shift_exp d cutoff e1, shift_exp d cutoff e2)
;

(* Substitution of replacement for de Bruijn index target *)
fun subst_exp (repl:Exp) (target:int) (e:Exp) : Exp =
  case e of
    Var n =>
      let val idx = Nat.toInt n in
        if idx = target then shift_exp target 0 repl
        else if idx > target then Var (Nat.fromInt (idx - 1))
        else Var n
      end
  | Lam m => Lam (subst_exp repl (target + 1) m)
  | CApp (e1, e2) => CApp (subst_exp repl target e1, subst_exp repl target e2)
;

fun apply (LM:Exp) (N:Exp) : Exp =
  case LM of
    Lam M => subst_exp N 0 M
  | _ => CApp (LM, N)
;

val q = apply id fst;

(* Bounded normalizer to prevent divergence on non-terminating lambda terms *)
fun normalize_bounded (fuel:int) (e:Exp) : Exp =
  if fuel <= 0 then e
  else
    case e of
      Var n => Var n
    | Lam m => Lam (normalize_bounded (fuel - 1) m)
    | CApp (e1, e2) =>
        let
          val e1' = normalize_bounded (fuel - 1) e1
          val e2' = normalize_bounded (fuel - 1) e2
        in
          case e1' of
            Lam body => normalize_bounded (fuel - 1) (subst_exp e2' 0 body)
          | _ => CApp (e1', e2')
        end
;

fun normalize (e:Exp) : Exp = normalize_bounded 1000 e;

val w = normalize tst;

val e = Lam (App (Var zero) (Var zero));
val ee = App e e;

(* Bounded normalization prevents infinite computation freeze *)
val w_divergent = normalize_bounded 50 ee;
val _ = print_endl "[PASS] Bounded normalization avoided infinite divergence freeze.";

(*
      case e1' of
        Var m => CApp (e1',e2')
      | Lam W =>
      | CApp (r1,r2) => CApp (e1',e2')
*)


