(**
  program/newchecker/09_entries.ML
  Component lines 12466..13938 of newchecker architecture.
**)

signature Entry =
sig
  (**
  type t
  type Sort = Entry_Sort
  **)
  val show  : Entry -> unit
end;
(**
type Entry = Entry.t;
**)


val defcol = sectypecolor1;
val axmcol = sectypecolor2;
val thmcol = sectypecolor3;
val rulcol = sectypecolor2;

structure LongSortnames =
struct
  val xEmp = "          ";
  val xAxm = "     Axiom";
  val xDef = "Definition";
  val xThm = "   Theorem";
  val xRul = "      Rule";
end;

structure ShortSortnames =
struct
  val xEmp = "    ";
  val xAxm = "Axm.";
  val xDef = "Def.";
  val xThm = "Thm.";
  val xRul = "Rule";
end;

structure Sortnames = ShortSortnames;

open Sortnames;

fun EntryToStr1 (e:Entry_Sort) : string = (
  case e of
    YEmp => ""
  | e => (
        " "
      ^ (
        case e of
          YAxm => (axmcol ^ xAxm ^ Color_Off)
        | YDef => (defcol ^ xDef ^ Color_Off)
        | YThm => (thmcol ^ xThm ^ Color_Off)
        | YRul => (rulcol ^ xRul ^ Color_Off)
        | _    => ("???")
        )
      ^ Color_Off
    )
);


fun newsubsection_adv yty s = (
  let
    val _ = (subsectioncnt := ((!subsectioncnt)+1));
    val _ = print_endl (
        subsectioncolor
      ^ (Int.toString ((!   sectioncnt) - 1))
      ^ "."
      ^ (if ((!subsectioncnt) - 1) < 10 then "0" else "")
      ^ (Int.toString ((!subsectioncnt) - 1))
      ^ ")"
      ^ Color_Off
      (*^ sectypecolor*)
      ^ (EntryToStr1 yty)
      ^ " "
      ^ namecol
      (*^ subsectioncolor *)
      ^ s
      ^ Color_Off
      ^ ":"
    ); 

    val _ = print_endl ("");
    
    val _ = 
      (case yty of 
         YEmp => ()
       | YRul => ()
       | _    =>
           print ("      "^xEmp^" ")
      );
  in
    ()
  end
);

fun newsubsection s = (
  newsubsection_adv YEmp s
);


fun Entry_show (entry:Entry) : unit = (
  let

    val title = (#field_title entry);
    val yty   = (#field_yty entry);
    val _     = (newsubsection_adv yty title);

    val _ = (
      case (#field_data entry) of
        DEmp   => ()
      | DFm f  => (
          let val _ = Truth.Expression.show (f ()) in () end
        )
      | DRul ur  => (
          (Rule_show (ur ()))
        )
      | DShow uw  => (
          uw ()
        )
    );
       
    val _ = (
      case (#field_opt_comment entry) of
        NONE         => ()
      | SOME comment => (print_endl comment)
    );

    val _ = (
      case (#field_cmd entry) of
        cmd => (cmd ())
    );
    
    val _ = print_endl("");
  in

    ()

  end
);



structure Entry : Entry =
struct
  (**
  type t = Entry
  type Type = Entry_Sort
  **)
  val show   =        Entry_show;
end;

(***************************)


val subsubsectioncolor = subsectioncolor;
val subsubsectioncolor = Color_Off;

fun newsubsubsection s = (
  let
    val _ = (subsubsectioncnt := ((!subsubsectioncnt)+1));
    val _ = print_endl (
        "\r"
      ^ subsubsectioncolor
      ^ (Int.toString ((!      sectioncnt) - 1))
      ^ "."
      ^ (Int.toString ((!   subsectioncnt) - 1))
      ^ "."
      ^ (Int.toString ((!subsubsectioncnt) - 1))
      ^ ") "
      ^ s
      ^ Color_Off
      ^ ":"
    ); 
  in
    ()
  end
);


fun shen_test () : unit = (
  let
    open GlobVar;
    val shen_goal:Goal =
      (EInject (HA (ApStmt
        (
          Fau,
          (Ctx_EQuote (XCtx [])),
          Fm_EQuote ((
(
  Exis (TyVariable_id (vy,TClass))
  (Fora (TyVariable_id (vx,TClass)) (InXY))
) -->
(
  Fora (TyVariable_id (vx,TClass))
 (Exis (TyVariable_id (vy,TClass)) (InXY))
)
          ))
        )
      )));
    val shen_tac_variant4:Tactic = (
    ImplR_tac >>
    ForaR_tac va >>
    ExisL_tac vb >>
    ForaL_tac (EInject (HLO (VClass cta))) >>
    ExisR_tac (EInject (HLO (VClass ctb))) >>
    Ident_tac
    );
(*
----------------------------------------------------
(InXY) |- (InXY)
----------------------------------------------------
(InXY) |- (Exis y (InXY))
----------------------------------------------------
(Fora x (InXY)) |- (Exis y (InXY))
----------------------------------------------------
(Exis y (Fora x (InXY))) |- (Exis y (InXY))
----------------------------------------------------
(Exis y (Fora x (InXY))) |- (Fora x (Exis y (InXY)))
----------------------------------------------------
(Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY)))
*)
    val _ = print_endl ("");
    val _ = newsubsection
      "A simple theorem being proven using tactics"
    ;

    val shen_tac = shen_tac_variant4;
    val shen_goal0 =
  (EInject (HA (ApStmt
    (
      Fau,
      (Ctx_EQuote (XCtx_of_formulas [( (Fora (TyVariable_id (vx,TClass)) InXY))])),
      Fm_EQuote (Exis (TyVariable_id (vy,TClass)) InXY)
    )
  )));
  (*([], (Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY))) );*)
    val shen_tac0 = (
  (*  ExisL_tac vy >>*)
    ForaL_tac (EInject (HLO (VClass ctx))) >>
    ExisR_tac (EInject (HLO (VClass cty))) >>
    Ident_tac
    );
    val shen_test_thm = (prove shen_tac shen_goal);
    val _ = print_endl "Displaying the proof of that theorem:";
    val _ = print_endl "Proof.";
    val _ = show_proof shen_test_thm;
    val _ = print_endl "Q.E.D.";
  in
    ()
  end
);


(* --- main --- *)


(*
Theorem:
 |- \forall x: B
 --------------- (t free for x in B)
 |- B[t/x]
Proof:

 Claim1:
  "
  ------------ (t free for x in B)
  \forall x: B |- B[t/x]
  "
 Proof of Claim1:
  ------------------------ Ident
  B[t/x] |- B[t/x]
  ------------------------ ForaL  (ForaL (A:Truth.Expression) (t:Class.Expression) (x:Variable) (d:Thm))
  \forall x: B |- B[t/x]
 Done

  ------------------------ Claim1      ------------------------ Given
  \forall x: B |- B[t/x]                |- (\forall x: B)
  ------------------------------------------------------------- Cut
  B[t/x]
QED.

(A[t/x], l |- B)
-------------------- ForaL [(t is free for x in A)]
((Fora x A), l |- B)

*)


(** Meta inference rules **)

(***
This is how implication, entailment and inference are connected.

for any l:{

1)
A,l |- B
===> ImplR
l |- A --> B
Proof
It is exactly the inference rule ImplR of sequent calculus.
It corresponds to metatheoretical (for predicate calculus without contexts) statement of the deduction theorem .
QED
2)
l |- A --> B
===> (ImplRE) (Weak; Ident, InCtx, MP ...)
A,l |- B
*)

fun ImplRE (t:Thm) : Thm =
  case (Thm.Stmt_Expression t) of
    (EInject (HA (ApStmt
      (
        th,
        l,
        (EInject (HQuote (EInject (HP (TpImpl (A,B))))))
      )
    ))) => (
  let
    val maj = (Weak (Ctx_EQuote (XCtx_of_formulas [( A)])) t)         (* A, l |- A --> B *)
    val min = (InCtx l (Ident Fau ( A)))  (* A, l |- A       *)
  in
    MP maj min                     (* A, l |- B       *)
  end)
  | _ => raise (excErr ("The formula is not an implication."))
;

(**
3)
l |- A --> B
===> impl_to_infer
(
l |- A
--------
l |- B
)
Proof
l |- A --> B          l |- A
---------------------------- (MP)
l |- B
QED
**)

(**
l |- (phi --> psi)

===> (impl_to_infer)

(
l |- phi
--------
l |- psi
)
**)
fun impl_to_infer (AtoB:Thm) : Thm -> Thm = (fn th => MP th AtoB);

(* TEST: *)
if show_tests then
  let
    open GlobVar;
    val AinB = (In ctA ctB);
    val XinY = (In ctX ctY);
    val _ = print_endl "TEST: impl_to_infer ";
    val thmAtoB = cheat Fau (Ctx_EQuote (XCtx_of_formulas [( LL)])) ((Impl AA BB));
    val _ = Thm_show thmAtoB;
    val inference = (impl_to_infer thmAtoB);
    val arg = cheat Fau (Ctx_EQuote (XCtx_of_formulas [( LL)])) ((AA));
    val _ = print_endl "(((((((((";
    val _ = Thm_show arg;
    val _ = print_endl "---------";
    val res = inference arg;
    val _ = Thm_show res;
    val _ = print_endl ")))))))))";
  in
    ()
  end 
else 
  ()
;

(**
4) But also

"for j:=A::l{" or "for all j{"
(
j |- A
---------
j |- B
)
"}"

===> (see proof below)

l |- A --> B

Proof:
---------(assumption(with j := A::l))
A, l |- A
---------(Ident)
A, l |- B
------------(ImplR)
l |- A --> B
QED

}
***)


fun ctx_of (t:Thm) : Ctx.Expression =
  case (Thm.Stmt_Expression t) of
    (EInject (HA (ApStmt (th, l, _)))) => l
;


(**
l |- A/\B
---------  and_elim1_I A B l
l |- A
**)

(* Proof2: GOOD
A |-  A
--------------And2L
A/\B |-  A
--------------ImplR
|- A/\B -> A
-------------- Weak
l |- A/\B -> A
--------------------- impl_to_infer
(
l |- A/\B
---------
l |- A
)
QED
*)

(* number in a rule means the place in conjugation where the original formula stays *)
if show_tests then
  let
    open GlobVar;
    val _ = Thm_show (And1L (Fm_EQuote BB) (Ident Fau ( AA)));
  in 
    ()
  end
else 
  ();

fun and_elim1_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theo, l, EInject (HQuote (EInject (HP (TpAnd (A,B))))))))) =>
      impl_to_infer (InCtx (ctx_of th) (ImplR (And1L (Fm_EQuote B) (Ident theo ( A)))) ) th
  | _ => raise (excErr "alert")
;

(*  = impl_to_infer (Weakening (ImplR (And2L (Ident A) B )) (A/\B) ); *)
(** TEST of and_elim1_I: **)
if show_tests then
  let
    open GlobVar;
    val _ = print_endl "";
    val _ = print_endl "TEST: and_elim1_I ";
    val _ = Thm_show (ImplR (And1L (Fm_EQuote BB) (Ident Fau ( AA))));

    val inference = (and_elim1_I);
    val arg = cheat Fau (Ctx_EQuote (XCtx_of_formulas [(LL)])) ((AA/\BB)); (*Ident (AA/\BB)*)
    val _ = print_endl "(((((((((";
    val _ = Thm_show arg;
    val _ = print_endl "---------";
    val res = (inference arg);
    val _ = Thm_show res;
    val _ = print_endl ")))))))))";
  in 
    ()
  end
else
  ();

fun and_elim2_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theor, l, EInject (HQuote (EInject (HP (TpAnd (A,B))))))))) =>
      impl_to_infer (InCtx l (ImplR (And2L (Fm_EQuote A) (Ident theor ( B))))) th
  | _ => raise (excErr "alert")
;

(** TEST of and_elim2_I: **)

if show_tests then
  let
    open GlobVar;
    val _ = print_endl "";
    val _ = print_endl "TEST: and_elim2_I ";
    val _ = Thm_show (ImplR (And2L (Fm_EQuote AA) (Ident Fau ( BB))));
    val inference = (and_elim2_I);
    val arg = cheat Fau (Ctx_EQuote (XCtx_of_formulas [(LL)])) ((AA/\BB)); (*Ident (AA/\BB)*)
    val _ = print_endl "(((((((((";
    val _ = Thm_show arg;
    val _ = print_endl "---------";
    val res = (inference arg);
    val _ = Thm_show res;
    val _ = print_endl ")))))))))";
  in
    ()
  end
else
  ();

(**
|- ((phi --> psi)/\(psi --> phi)) --> (phi <-> psi)
[WHY] Derived from the axiom IffIntro (implication only):
from the hypothesis C = (phi --> psi) /\ (psi --> phi), its two halves and IffIntro give
phi <-> psi; the deduction rule discharges C.
**)
fun iff_elim1
  (phi:Truth.Expression)
  (psi:Truth.Expression)
  : Thm =
  let
    val h = Ident Fau ((phi --> psi) /\ (psi --> phi))
    val intro = Weak (ctx_of h) (IffIntro phi psi)
  in
    ImplR (MP (and_elim2_I h) (MP (and_elim1_I h) intro))
  end;


if show_tests then
  let
    open GlobVar;
    val _ = print_endl "iff_elim1";
    val _ = Thm_show (iff_elim1 XX YY);
  in
    ()
  end
else
 ();


(**
|- (phi <-> psi) --> ((phi --> psi)/\(psi --> phi))
**)
(*
*)

(* [WHY] Operator 2026-12-10: derived from the axioms IffFwd and IffBwd (implication only): from
   the hypothesis phi <-> psi both implications follow, and their conjunction is discharged. *)
fun iff_elim2 (phi:Truth.Expression)(psi:Truth.Expression) : Thm =
  let
    val h = Ident Fau (phi <-> psi)
    fun from ax = MP h (Weak (ctx_of h) ax)
  in
    ImplR (AndR (from (IffFwd phi psi)) (from (IffBwd phi psi)))
  end;

if show_tests then
  let
    open GlobVar;
    val _ = print_endl "iff_elim2";
    val _ = Thm_show (iff_elim2 XX YY);
  in
    ()
  end
else
  ();


(**
l |- (phi <-> psi) --> (phi --> psi)
**)

(**
l |- (phi <-> psi)
------------------ (iff_elim_right_I)
l |- (phi --> psi)
**)

fun iff_elim_right_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theor, l, EInject (HQuote (EInject (HP (TpIff (A,B))))))))) =>
      (and_elim1_I (impl_to_infer (Weak l (iff_elim2 A B)) th))
  | _ => raise (excErr "alert")
;


if show_tests then
  let
    open GlobVar;
    val _ = print_endl "";
    val _ = print_endl "TEST: iff_elim_right_I";

    val inference = (iff_elim_right_I);
    val arg = cheat Fau (Ctx_EQuote (XCtx_of_formulas [( LL)])) ((AA <-> BB));
    val _ = print_endl "(((((((((";
    val _ = Thm_show arg;
    val _ = print_endl "---------";
    val res = (inference arg);
    val _ = Thm_show res;
    val _ = print_endl ")))))))))";
  in
    ()
  end
else
  ();


(**
l |- (phi <-> psi)
------------------ (iff_elim_left_I)
l |- (psi --> phi)
**)

fun iff_elim_left_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theor, tga, EInject (HQuote (EInject (HP (TpIff (A,B))))))))) =>
      (and_elim2_I (impl_to_infer (Weak tga (iff_elim2 A B)) th))
  | _ => raise (excErr "alert")
;

(**
l |- \forall x : psi
-------------------- (inst)
l |- psi[t/x]
**)
(*Proof:
-------------------- ForaL
(\forall x : psi), l |- psi[t/x]
-------------------- ImplR
l |- (\forall x : psi) --> psi[t/x]
---------------------------------  impl_to_infer
(
l |- \forall x : psi
-------------------- (inst)
l |- psi[t/x]
)
*)
fun instance (B:Truth.Expression)(va:Large.Obj.Expression)(x:Variable) : Thm =
  (*try catch exception*)
  let
    val Btx_opt = (Truth_Expression_subst va Nat.zero x B)
  in
    case Btx_opt of
      NONE     => ERROR "instance: such substitution is not possible"
    | SOME Btx => (ForaL (Fm_EQuote B) va x (Ident Fau ( Btx)))
  end

fun inst (va:Large.Obj.Expression)(th:Thm): Thm =
  (*try catch exception*)
  (case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt 
      (
        theor,
        tga,
        (EInject (HQuote (EInject (HP (
    TpFora (Fm_TyBound_id (TyBound_id ( (TyVariable_id (x,ty), B))))
        )))))
      )
    ))) => (
  let
    val _ = if (ty = typeof va) then () else ERROR "inst: Wrong type!"
    val Btx_opt = (Truth_Expression_subst va Nat.zero x B)
  in
    case Btx_opt of
      NONE     => ERROR "instance: such substitution is not possible"
    | SOME Btx => (impl_to_infer (Weak tga (ImplR (ForaL (Fm_EQuote B) ( va) ( x) (Ident theor ( Btx))))) th)
  end)
  | _ => (raise (excErr "inst: alert"))
  )
;

(**
l |- (phi <-> psi)

===> (def_to_intro)

(
l |- psi
--------
l |- phi
)
**)
(* For higher-order logic:
datatype Huge.Col.Expression(*Type*) =
  i
| o
| imp of Huge.Col.Expression(*Type*) * Typ
;
*)


fun def_to_intro (th:Thm) : Thm -> Thm =
  impl_to_infer (iff_elim_left_I th)
;


if show_tests then
  let
  open GlobVar;
  val _ = print_endl "";
  val _ = print_endl "TEST: def_to_intro";
  val th1 = (SetDef lvB (LVariable_id vx));
  val _ = Thm_show th1;
  val th2 = inst (EInject (HLO (VClass ctB))) th1; (* error here *)
  val _ = Thm_show th2;
  val inference = def_to_intro th2;
  val arg = cheat Fau (Ctx_EQuote (XCtx [])) ((Exis (TyVariable_id (vx,TClass)) (In ctB ctx)));
  val _ = print_endl "(((((((((";
  val _ = Thm_show arg;
  val _ = print_endl "---------";
  val res = (inference arg);
  val _ = Thm_show res;
  val _ = print_endl ")))))))))";
  in
    ()
  end
else
  ();

(**
l |- (phi <-> psi)

===> (def_to_elim)

(
l |- phi
--------
l |- psi
)
**)
(*good: https://symbl.cc/en/1D6D7/*)

fun print_axioms () = (
let
  open GlobVar
in
  print_endl ("");
  print_endl ("===================================");
  print_endl ("");
  print_endl "Legacy variant of definitions:";
  print_endl "==============================";
  print_endl "";

  print_endl "Definitions:";
  print_endl "...";

  print_endl "";


  print_endl "Axioms:";


  print_endl "5. Limitation of size axiom";
  Stmt.Expression.show (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), Fm_EQuote ((Iff (Neg (Set ctX)) (Exis (TyVariable_id (vT,TClass)) (And (Func ctT) (Sub Sets (Image ctT ctX))))))))));
(*
(X in V) <--> forall (f function) exists (a set) forall (x in X) : (f(x) =/= y)
*)
  print_endl "6. Tarski's axiom";
  Stmt.Expression.show (TarskiAx_Stmt_Expression ());
  print_endl "";
  print_endl "";
  print_endl "Definitions: ";

  Truth.Expression.show (KernelDefinitions.def_formula def_class_preuniverse_cert);
  Truth.Expression.show (KernelDefinitions.def_formula def_class_universe_cert);
  Truth.Expression.show (KernelDefinitions.def_formula def_universe_cert);
  print_endl "(A transitive) <-> (forall (B in A): (B C A))";

  print_endl "(A hereditary) <-> (forall (B in A): forall (X C B): (X in A))";
  print_endl "(U powerful) <-> (forall (B in U): ((Pow B) in U))";
(*
  print_endl "(U tight) <-> (forall(z subclass U):";
  print_endl "  (forall (f function): exists(y in U): forall(x in X):(f(x) =/= y)) ";
(* not(exists f surj func from z to U) *)
  print_endl "  --> (z in U)";
  print_endl ")";
*)
(* GOOD DEFINITIONS:*)
  print_endl "(z smaller than U) <--> (exists f surj func from z to U)";
  print_endl "(z large for U) <--> (not (z smaller than U))";
  print_endl "(U tight) <--> (forall (z subclass of U): (z smaller than U) <--> (z in U))";

  print_endl "Axiom of limitation of size:";
  print_endl "(V tight)";
  Stmt.Expression.show (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), Fm_EQuote ((Impl (Neg (Set ctX)) (Exis (TyVariable_id (vT,TClass)) (And (Func ctT) (Sub Sets (Image ctT ctX))))))))));
  Truth.Expression.show (EInject (HPClassUniverse Sets));
  ()
  end
);


(*note: Family can represent a "CONSTRUCTION", i.e. it has some arguments...*)

(** old ordered pair definition
 (x,y) = {{x},{x,y}}        (* :Class.Expression*Class.Expression->Prf *) (* Kuratowski is good for sets, but is inadequate for classes *)
**)

(** old, but okey definition. It is not necessary anymore, since epsilon operator is more general.
 (THE x : phi) = (union { x | phi /\ !x:phi }) (* If necessary, f(x) can be defined as (THE y : (x,y) in f), but it doesn't work for F(x). So don't multiply entities. *)

 {x,y} = (THE q : (x in q) /\ (y in q) /\ (forall w in q: (w=x)\/(w=y))) (*GOOD definition is good for both sets and proper classes, but will give V if x or y is a proper class*)
note: this is also not good, we decided, that it should be unspecified, rather than V.
it should always be obvious when something is speccified or not.
**)


(** {t(x1,...,xn)|phi} = {z|exists x1, ..., xn: (z = t(x1,...xn)) /\ phi }, z is not free in t, z is not free in phi. Note: (z set). **)


(*
 (*{x,y} set,!, x set, y set -> {x,y} set, but wen families are considered, axiom may be different*)
 (*forall (a1, b1, a2, b2 sets): (((a1, b1) = (a2, b2)) <-> ((a1=a2)/\(b1=b2)))*)
can ordered pairs be used for proper classes?
forall (a1, b1, a2, b2): (((a1, b1) = (a2, b2)) <-> ((a1=a2)/\(b1=b2)))
it doesn't include anythyng about memberships, but does such class REALLY exist?
Even {x,y} can(i think so) be defined via
 forall (a1, b1, a2, b2 sets): (((a1, b1) = (a2, b2)) <-> (((a1=a2)/\(b1=b2))\/((a1=b2)/\(b1=a2))))
But does a proper set with such property REALLY exists?
Maybe the solution is a disjoint union: it preserves the elements of both classes, and they can be recreated.
Sigma F = E^(-1) o F
F:{0,1}-> A cup B
F(0)=A
F(1)=B

It raises the necessity to define a union on proper classes.
If proper classes are indexed by a set, then it may be possible to define a dependent product, via defining F.

forall i in I: exists
Basically family of proper classes is a class of ordered pairs, where the first element belongs to I, and ran[{i}] is a desired class with index i.
Definition: "Family of classes" (indexed by a set? not necessary!)
(F family) <=> (F relation) /\ (F injective NOT NECESSARY!: some classes have the same elements) /\ ...
union of a family of classes:
(x in U F) <-> (exists i: (i,x) in F)
U F := union (ran F)
F_i := F[{i}]
Delta(X) := {(x,x)|x in X}
To which family (for the union of a family) corresponds the union of a set X?
ran(Delta(X))=X, therefore  U (Delta X) = union(ran(Delta(X))) = union(X). So one of the answers is Delta(X). Also "{{}} x X" (aka "1xX").

"range of a family" has no sense, since it may collect proper classes, e.g. "{V}", for F := 1xV.
"Families as Relations" approach:
Families are represented as relations.
"range of a relation F" makes sense.
ouside of the domain of the discourse it looks like "q:Relations -> Families".
"F:Family" may mean something like (F family).
But if we can code in this way Families, then maybe we also can also code an element of the collection?

"P IN F" <-> (exists (i set): union(F[{i}])=P)  (maybe i in dom(F))
So even if A and B are proper classes, we still can define "{A,B}" as a family F={(x,y)|((x=0)/\(y in A))\/((x=1)/\(y in B))}. (And even (A,B), in the same coding, but being treated differently)
in this encoding it is also true, that (A set /\ B set -> {A,B} set), as with a pair of sets definition via "THE ...".

Obviously, a generalization of a powerset of a family should not be possible, but i'll try anyway.

F:={(x,{y})|x any, y in x} \cup {({},{})}  . (it is E^(-1),  so F[{i}] = E^(-1)[{i}]=union({i})=i )
then (Q IN F) <-> (Q set) .
proof:
1) Q IN F. <=> exists (i set): union(F[{i}])=Q.
if i not in dom F then union(F[{i}]) = {}, so Q={}, obviously a set.
if i in dom F. then  union(F[{i}]) = E^(-1)[{i}]=union({i})=i. i is in dom F, so i is a set. Therefore F[{i}] is a set. We have F[{i}]=Q, so Q is a set.
2) Q set. i:=Q. So (i set). So {i} is defined and {i} is a set. (via simple definition of {-}). So (i in {i}). Also (i,{i}) is a set. So (i,{i}) is in {(x,y)|x any, y in x} via x:={i}, y:=i.
QED

Is it possible to define a family of all classes? (NO, but i need to prove that)
Task: define F, such that for all P, P IN F <-> T.
to show T<-> (exists (i set): F[{i}]=P).
to show i:=?
F:={()}
Assume
(*For classes {a,b}_C := (a,b) \cup (b,a)  NO*)

Maybe it will require coding of "families of families".
Maybe then every object in the discussion should have a semantics of a pair: (level, object). It will allow to speak about families(and even more?).

(*
even super global choice doesn't help in specifying the proper class. Therefore epsilon operator is primary.
BUT there is a problem: it cannot be interpreted if phi <-> Bot.
(\206\181 x : phi)

strange: "epsop : Truth.Expression -> Class.Expression option", and wrong

BUT, it can have special standard model: 1+V, but it opens gates for changng the logic from existence logic to definedness logic.
The solution is to make sure through axioms that it can never be used in wrong context. Is it possible?

(\206\181 x : Bot)

\208\156\208\190\208\182\208\181\209\130 \208\177\209\139\209\130\209\140 \208\188\208\190\208\182\208\189\208\190 \208\190\208\191\209\128\208\181\208\180\208\181\208\187\208\184\209\130\209\140 \208\180\208\181\209\129\208\186\209\128\208\184\208\191\209\130\208\190\209\128\209\139 \208\176\208\186\209\129\208\184\208\190\208\188\208\176\208\188\208\184 \209\130\208\176\208\186, \209\135\209\130\208\190\208\177\209\139 \209\129\208\189\208\176\209\128\209\131\208\182\208\184 \208\189\208\181\208\178\208\190\208\183\208\188\208\190\208\182\208\189\208\190 \208\177\209\139\208\187\208\190 \208\191\208\190\208\189\209\143\209\130\209\140, \209\135\209\130\208\190 \209\128\208\181\209\135\209\140 \208\184\208\180\209\145\209\130 \208\190 V, \208\189\208\190 \209\141\209\130\208\190 \208\189\208\181\208\178\208\190\208\183\208\188\208\190\208\182\208\189\208\190 \208\177\209\139\208\187\208\190 \208\177\209\139 \208\180\208\190\208\186\208\176\208\183\208\176\209\130\209\140.

(eps x: phi) exists <-> \exist (x set): phi


(iota x: phi) defined <-> \exist (x set):

*)
(*
ANY x:phi := (c {x|phi})
THE x:phi := (c {x|phi /\ (!x:phi)})     or  inter {x|phi /\ (!x:phi)}
optional:  (c {}) = Sets, or any other proper class. But it is useless, except for equality of definitions in the previous line.
(\206\181 x : phi) := (c {x|phi})
phi[(c {x|phi})/x] is provable only if {x|phi} is nonempty and (c {x|phi}) is a set
*)
(**
(A C A) therefore from axiom (A C B) & (B C A) -> (A = B) , we have  (A C A) & (A C A) -> (A = A), and, finally, (A = A).
phi:=(v=A), so (A=B)-> ((A=A)->(B=A))  , so we have symmetry.
therefore for each fixed phi,  (A = B) -> (phi[A/v] <-> phi[B/v]) is provable.
this (A = B) -> (A C B) & (B C A)   follows from phi := (x in v) for theorem  (A = B) -> (phi[A/v] <-> phi[B/v]) . Indeed, (A = B) -> ((x in A) <-> (x in B)) is obtained.
   (A = B) -> (forall M: A in M <-> B in M)  it can't imply second axiom for formulas about A and B, for the case when A anb B are proper classes
  Sets = {w|True}           (* :Var->Prf *) (* note: use ax class constr instead *)
**)
(*
 {W|phi} C Sets                          (*:Var*Truth_Expression->Prf*)
 (W in {W|phi}) -> phi                   (*:Var*Truth_Expression->Prf*)

 forall x: x in Sets -> exists (U universe): (x in U) & (U in Sets)  (*:Var*Var->Prf*)
*)

if show_tests then let
in () end else ();

(*
Stmt.Expression.show ([],
*)
(* OR "not (z small in U)"
(z large in U)
<-->
not(exists f surj func from z to U)
*)
(*
(U tight)
<-->
(forall (z subclass of U):
  not(exists f surj func from z to U)
)
*)
(* BAD DEFINITION
(U tight)
<-->
{z in Pow U | not(exists f surj func from z to U)} is subclass of U
*)
(* BAD THEOREM(TRIVIAL)
(Here V = Sets.)
Thm: (V class-universe). (trivial in this formulation
1,2,3) obvious
4) obvious:
Since
((Pow V) = V)
and the following is the subclass of (Pow V)
{z in Pow V | not(exists f surj func from z to V)}
we obtain
{z in Pow V | not(exists f surj func from z to V)} is subclass of V.
Therefore (V is tight).
So (V is a class-universe).
QED
*)
(*


Large sets of the universe U:
LargeSets(U) := {z | (z subset U) and (not(exists f surj func from z to U))}.
-- doesn't help with V, since z are sets. (empty set for V)

Small sets of the universe U:
SmallSets(U) := U.

*)
(* bad
print_endl "";
print_endl "5': Limitation of size axiom";
print_endl "(X set) <-> (forall (f function): exists(y set): forall(x in X):(f(x) =/= y)  )";
*)
(****

print_endl "";
print_endl "";

****)

(** FUNCTION "SAVE THEOREM" **)
(**
saves the proven statemnt to the axioms
It will allow to avoid hidden variables in proofs.
It will allow to shorten the proofs.

**)
(*
fun save_thm (t:Thm) = ... .

save_thm : Thm -> new state of additonal axioms.
*)
*)

val ectx = (Ctx_EQuote (XCtx []));

fun Stmt_Expression th tga fo =
  (EInject (HA (ApStmt (th, tga, Fm_EQuote fo))));


