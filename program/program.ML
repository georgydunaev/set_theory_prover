(*
Here the mechanism of theories will be implemented.
*)

(*
polyc program.ML ; ./a.out
sed -i 's/[[:blank:]]*$//' program.ML

polyc program.ML & ./a.out
rlwrap poly --use program.ML
*)

PolyML.print_depth 1000;
fun print_endl s = print (s^"\n")
exception excErr of string
fun ERROR s = (raise (excErr s));
(** Error strings **)
val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution."

(* Just a simple implicational part of propositional formulas.
I'm trying to make contexts derivable. And then add them in a "complexity-free" way. 
Also it is for development of theories mechanism.
*)
datatype Fm =
  CAtom of string
| CImpl of (Fm * Fm)
;
fun Atom s     = CAtom s;
fun Impl f1 f2 = CImpl (f1, f2);

fun   Fm_eq (f1:Fm  ) (f2:Fm  ) : bool = (f1 = f2)

infix -->
val op --> = CImpl

val A = Atom "A";
val B = Atom "B";

(A --> B);


signature ThmWithoutPrf =
sig
  type Thm
  val A1 : Fm -> Fm -> Thm
  val A2 : Fm -> Fm -> Fm -> Thm
  val MP : Thm -> Thm -> Thm
end;

fun paren s = "("^s^")"
(*fun parenf s flag = if flag then paren s else s*)
val sImpl = "\226\134\146 " (*→*)
fun Fm2str (f:Fm) : string =
  case f of
    CAtom s => s
  | CImpl (f1, f2) => paren ((Fm2str f1)^sImpl^(Fm2str f2))
;


fun Fm_show (f:Fm) = print_endl (Fm2str f)
;

fun A1_fm (A:Fm)(B:Fm) : Fm = (
 A-->(B-->A)
);
fun A2_fm (A:Fm)(B:Fm)(C:Fm) : Fm = (
 (A-->(B-->C))-->((A-->B)-->(A-->C))
);
(*fun MP_fm (A:Fm)(B:Fm)(B:Fm) : Fm = (
 (A-->(B-->C))-->((A-->B)-->(A-->C))
);*)

fun MP_fm (FA1:Fm)(FAtoB:Fm) : Fm =
  case FAtoB of
    CImpl (FA2,FB) =>
        if (Fm_eq FA1 FA2) then
          FB (*(MP_prf (proof A) (proof AtoB))*)
        else (
          (*print_endl "qqqqq";
          Fm_show FA1;
          print_endl "wwwww";
          Fm_show FA2;*)
          ERROR ("MP: antecedental formula "^Fm2str(FA1)^" is different from "^Fm2str(FA2)^".")
        )
  | _ => ERROR "MP: not even an implication."
;


structure ThmWithoutPrf:>ThmWithoutPrf =
struct
  type Thm = Fm
  val A1 = A1_fm
  val A2 = A2_fm
  val MP = MP_fm
end
;

print_endl "Compilation was successful.";

fun main() = (
  print_endl "main_begin";
  (let
  in
    ()
  end) handle
    excErr msg => print ("Caught exception: " ^ msg ^ "\n");
  print_endl "main_end";
  ()
);

(*
signature ThmWithoutPrf =
sig
  type Thm
  val stmt : Thm -> Stmt

  (* Inference rules' signatures: *)
  val cheat : Fm list -> Fm -> Thm
  val Weakening : Fm -> Thm -> Thm
  val Weak : Ctx -> Thm -> Thm
  val InCtx : Ctx -> Thm -> Thm
  val Ident : Fm -> Thm
  val Cut : Thm -> Thm -> Thm
  val ImplL : Thm -> Thm -> Thm
  val ImplR : Thm -> Thm
  val Or1R : Fm -> Thm -> Thm
  val Or2R : Fm -> Thm -> Thm
  val OrL : Thm -> Thm -> Thm
  val And1L : Fm -> Thm -> Thm
  val And2L : Fm -> Thm -> Thm
  val AndR : Thm -> Thm -> Thm
  val NegL : Fm -> Thm -> Thm
  val NegR : Thm -> Thm
  val ForaL : Fm -> Term -> Variable -> Thm -> Thm
  val ExisR : Fm -> Term -> Variable -> Thm -> Thm
  val ForaR : Fm -> Variable -> Variable -> Thm -> Thm
  val ExisL : Fm -> Variable -> Variable -> Thm -> Thm
  val SubDef : Variable -> Variable -> Variable -> Thm
  val SetDef : Variable -> Variable -> Thm

  val A0 : Variable -> Thm
  val MP : Thm -> Thm -> Thm
  val IffDef : Fm -> Fm -> Thm
  val EqDef : Variable -> Variable -> Thm
  val ComprAx : (Fm Bound) -> Thm
  val EpsIndAx : Term -> Thm
  val PowSetAx : Term -> Thm
  val PowDef : Variable -> Term -> Thm

  val show_proof : Thm -> unit; (* it shows IF it can *)
  val prf_show : Thm -> unit; (* it shows IF it can *)
end;

signature ThmWithPrf =
sig
  include ThmWithoutPrf
  val prf : Thm -> Prf
  val derive : Prf -> Stmt
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
end;


signature THMS =
sig
  structure ThmWithoutPrf:ThmWithoutPrf
  structure ThmWithPrf:ThmWithPrf
end
  (*
  val q:Thm = (([],Top), Ccheat_prf ([],Bot));
  *)
(***
structure THMS:>THMS =
struct
...
end
; (*THMS*)
open THMS;
***)

*)

