(**
  program/newchecker/00_preamble.ML
  Component lines 1..162 of newchecker architecture.
**)

(** Commands:

1) Minimalistic:
rlwrap poly --use newchecker.ML

2) With slow coloring:
rlwrap poly --use newchecker.ML 2>&1 | ccze -A

3) With fast coloring:
rlwrap poly --use newchecker.ML 2>&1 | grep --color=always -E "error|0|1|2|3|4|5|6|7|8|9$"

**)
(** sed -i 's/[[:space:]]\+$//' *.ML **)
(**


**)
PolyML.use "libs/000_use_all_libs.ML";

(* Experimental section *)
(*
Notation in comments to the code: (actually it is not used much yet)
Typing in code is written with unary quotation marks: '(a:A)'.
Typing in theory is written with binary quotation marks: "(a:A)".
*)

(*
TODO:

Value |-> ValueTerm
Stmt.Expression |-> Stmt.Expression_Expression (kinda)

*)

(*
Idea "Shift-to-Term":
=====================
If something has type 'a in theory, then it should have type 'a expression in the implementation.
(Basically it is something like virtualisation or interpretation.)

1) Why it is necessary?
Certain types cannot be implemented as datatypes, only as data structures.
It, if not prevents them from depending on other types, but makes it very verbose and with lots of type parameters, which are hard to deal with.

2) Also it allows to avoid "partially implemented types".
(It is good, because naively making a (forbidden) structural induction
on them leads to contradictions.)

3) if "(\226\159\166\240\157\155\151\226\159\167:Truth)" is in theory, then '((FAntiquote (EyVar vphi)):Truth.Expression)' is in memory/implementation/sml-code/here.

Compare it with: (everything in Theory_Expression)
   Inference of the judgement "(\240\157\155\151:Truth.Expression)" allows to infere "(\226\159\166\240\157\155\151\226\159\167:Truth)".
   Inference of the judgement "(t:Class.Expression)" allows to infere "(\226\159\166t\226\159\167:Class)".
*)
(**  DEPRECATED IMPLEMENTATION OF PROP. (see above. No need for any implementation of it anymore.)
signature PROP =
sig
  type t (* not "eqtype". *)
  val top:t
  val bot:t
end;

structure Truth :> PROP =
struct
  type t = bool; (* or Truth.Expression ? *)
  val top = true;
  val bot = false;
  (*
  Variant 1:
  fun eq t1 t2 = false;
  Variant 2:
  fun eq t1 t2 = raise excErr "Equality for PROP, SET, CLASS is forbidden.";
  Variant 3:
           (* nothing *)
  Variant 4:
  "lookup in the base, fail if not found"
  *)
end;
(** TESTS
val (q1:bool) = (Truth.top = Truth.top);
val (q2:bool) = (Truth.top = Truth.bot);
exit();
**)
**)
(**
val oldOut = !PolyML.Compiler.output;
val oldErr = !PolyML.Compiler.error_output;


PolyML.Compiler.output := (fn _ => ());
PolyML.Compiler.error_output := (fn _ => ());
**)

PolyML.Compiler.reportUnreferencedIds := true;
PolyML.Compiler.reportDiscardFunction := true;
PolyML.Compiler.reportDiscardNonUnit  := true;



val eClassSubst  = "Variables in the class are bounded by a quantifier.";
val eTruth_ExpressionNotFound  = "Formula not found in ctx.";
val eBadSimSubst = "Bad simultaneous substitution.";

val show_tests = false;
PolyML.print_depth 1000;
fun print_endl s = print (s^"\n");

(*
PolyML.use "half.ML";
*)

(*
in De Brujin, "LBind" is just is "Lam"
*)

(**
All comments with two stars and letter 'L' ("**L" and "L**") from "TO PDF PART" are converted to the LaTeX code between listings. Comments with "*" are ignored. It is important to start and ti end comment on a separate line, otherwise it doesn't work. It also reqires addin a whitespace in the beginning of each line for unknown reasons.
**)



(*

Inclusion relations between types:
==================================

Small_Obj_Expression \226\138\134 Class.Expression \226\138\134 ConglomeateTerm

    Small_Type \226\138\134   Small_Obj_Expression \226\138\138        Class.Expression =
= ClassType \226\138\134 Class.Expression \226\138\138 Huge.Col.Expression(*Type*)

(in general, "xxxType" is implementd as a SML-"subtype" of "xxf_Expression")

Correspondence with Rocq system's naming:
=========================================

1) without the flag "-impredicative-set": (  common usage)
Rocq's "Set"       is           U0Type (not present)
Rocq's "Type1"     is           U1Type (not present)
Rocq's "Type2"     is           U2Type (not present)
...
Rocq's "Type"      is          Small_Type
Rocq's "Typeclass"  \226\138\134        Class.Expression               (for both MK and NBG)

2)    with the flag "-impredicative-set": (uncommon usage)
Rocq's "Set"       is          Small_Type
Rocq's "Type1"     is        Class.Expression               (case for NBG)
Rocq's "Type1"     is        (no name) (not present) (case for MK)
Rocq's "Type2"     is        (no name) (not present) (for both MK and NBG)
...
Rocq's "Type"      is        Class.Expression               (for MK)
Rocq's "Typeclass" ~~ Huge.Col.Expression(*Type*)               (for MK) (not sure)

Typing relations:
=================

 (:) :   Small_Obj_Expression *        Class.Expression ->   SetJudgement

(\226\138\145) : Class.Expression * Huge.Col.Expression(*Type*) -> ClassJudgement

*)

