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
  (* no need, since, it will be
     ONE STRUCTURE FOR ALL ENTRIES
  val entry : Entry
  *)
  val show  : Entry -> unit
end;
(**
type Entry = Entry.t;
**)



val defcol = sectypecolor1;
val axmcol = sectypecolor2;
val thmcol = sectypecolor3;
val rulcol = sectypecolor2;(*TODO*)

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
(** TODO
const: A -> A.Term

datatype Class_Term_Expre =
...
;

**)


(*** TODO approx
type Styl = BGHalf * FGHalf;

datatype Text =
  TextStri of string
| TextStyl of Style * Text
| TextList of (Text list)
;


TextStyl
(
  innersty,
  TextList
  [
    (
      TextStyl 
      (
        bordersty, 
        TextStri "<"
      )
    ),
    s,
    (
      TextStyl
      (
        bordersty,
        TextStri ">"
      )
    )
  ]
)
**)

fun newsubsection_adv yty s = (
  let
    (*val _ = print_endl ("");*)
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
    ); (*UBlue*)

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

(**
todo
fun Entry_dStr (entry:Entry) : unit = ("");
**)

fun Entry_show (entry:Entry) : unit = (
  let

    val title = (#field_title entry);
    val yty   = (#field_yty entry);
    val _     = (newsubsection_adv yty title);

    (*DEL
    val _ = (
      case (#field_opt_yty entry) of
        NONE     => ()
      | SOME yty => (
          let
            val _ =
              newsubsection_adv 
              ((**EntryToStrOpt**) yty) 
              (
                title
              )
          in
            ()
          end
      )
    );
    *)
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

(* fun tofun x () = x;*)
(* fun append f2 f1 () = f2 (f1 ()); *)


structure Entry : Entry =
struct
  (**
  type t = Entry
  type Type = Entry_Sort
  **)
  val show   =        Entry_show;
(*val showa   =  append Entry_show;*)
(*val showa f = (Entry_show o f);*)
end;

(***************************)














val subsubsectioncolor = subsectioncolor;
val subsubsectioncolor = Color_Off;

fun newsubsubsection s = (
  let
    (*val _ = print_endl ("");*)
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
    ); (*UBlue*)
  in
    ()
  end
);


fun shen_test () : unit = (
  let
    open GlobVar;
   (* val _ = print_endl "??? start";*)
    val shen_goal:Goal =
      (EInject (HA (ApStmt
        (
          Fau,
          (Ctx_EQuote (XCtx [])),
          (Fm_EQuote (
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
  (*
    val shen_tac_variant1:Tactic = (
    ImplR_tac >>
    ForaR_tac x >>
    ExisL_tac y >>
    ExisR_tac (CEVar y) >>
    ForaL_tac (CEVar x) >>
    Ident_tac
    );

    val shen_tac_variant2:Tactic = (
    ImplR_tac >>
    ExisL_tac y >>
    ForaR_tac x >>
    ExisR_tac (CEVar y) >>
    ForaL_tac (CEVar x) >>
    Ident_tac
    );

    val shen_tac_variant3:Tactic = (
    ImplR_tac >>
    ExisL_tac y >>
    ForaR_tac x >>
    ForaL_tac (CEVar x) >>
    ExisR_tac (CEVar y) >>
    Ident_tac
    );
  *)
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
      (Ctx_EQuote (XCtx [((*Fm_EQuote*) (Fora (TyVariable_id (vx,TClass)) InXY))])),
      (Fm_EQuote (Exis (TyVariable_id (vy,TClass)) InXY))
    )
  )));
  (*([], (Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY))) );*)
    val shen_tac0 = (
  (*  ExisL_tac vy >>*)
    ForaL_tac (EInject (HLO (VClass ctx))) >>
    ExisR_tac (EInject (HLO (VClass cty))) >>
    Ident_tac
    );
  (*** Good, but no need:
    val shen_test_thm0 = (prove shen_tac0 shen_goal0);
    val _ = print_endl "!!! middle";
    val _ = show_proof shen_test_thm0;
    val _ = print_endl "!!! middle2";
  ***)
    val shen_test_thm = (prove shen_tac shen_goal);
    val _ = print_endl "Displaying the proof of that theorem:";
    val _ = print_endl "Proof.";
    val _ = show_proof shen_test_thm;
    val _ = print_endl "Q.E.D.";
  in
    ()
  end
);

(** Examples **)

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
    val maj = (Weak (Ctx_EQuote (XCtx [((*Fm_EQuote*) A)])) t)         (* A, l |- A --> B *)
    val min = (InCtx l (Ident Fau ((*Fm_EQuote*) A)))  (* A, l |- A       *)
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
  (*val thmAtoB = cheat [XinY] (Impl (Top\/Bot) Top);*)
    val thmAtoB = cheat Fau (Ctx_EQuote (XCtx [((*Fm_EQuote*) LL)])) (Fm_EQuote (Impl AA BB));
    val _ = Thm_show thmAtoB;
    val inference = (impl_to_infer thmAtoB);
    val arg = cheat Fau (Ctx_EQuote (XCtx [((*Fm_EQuote*) LL)])) (Fm_EQuote (AA));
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

(*
fun add_ctx (l:Ctx) (t:Thm) : Thm =
  case l of
    []     => t
  | he::ta => add ctx (Weakening t he)  !!!! reversed order
*)


(** and_elim1_I **)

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
    val _ = Thm_show (And1L (Fm_EQuote BB) (Ident Fau ((*Fm_EQuote*) AA)));
  in 
    ()
  end
else 
  ();

fun and_elim1_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theo, l, (EInject(HQuote(EInject(HP(TpAnd (A,B)))))))))) =>
      impl_to_infer (InCtx (ctx_of th) (ImplR (And1L (Fm_EQuote B) (Ident theo ((*Fm_EQuote*) A)))) ) th
  | _ => raise (excErr "alert")
;

(*  = impl_to_infer (Weakening (ImplR (And2L (Ident A) B )) (A/\B) ); *)
(** TEST of and_elim1_I: **)
if show_tests then
  let
    open GlobVar;
    val _ = print_endl "";
    val _ = print_endl "TEST: and_elim1_I ";
    val _ = Thm_show (ImplR (And1L (Fm_EQuote BB) (Ident Fau ((*Fm_EQuote*) AA))));

    val inference = (and_elim1_I);
    val arg = cheat Fau (Ctx_EQuote (XCtx [(LL)])) (Fm_EQuote (AA/\BB)); (*Ident (AA/\BB)*)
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
    (EInject (HA (ApStmt (theor, l, (EInject(HQuote(EInject(HP (TpAnd (A,B)))))))))) =>
      impl_to_infer (InCtx l (ImplR (And2L (Fm_EQuote A) (Ident theor ((*Fm_EQuote*) B))))) th
  | _ => raise (excErr "alert")
;

(** TEST of and_elim2_I: **)

if show_tests then
  let
    open GlobVar;
    val _ = print_endl "";
    val _ = print_endl "TEST: and_elim2_I ";
    val _ = Thm_show (ImplR (And2L (Fm_EQuote AA) (Ident Fau ((*Fm_EQuote*) BB))));
    val inference = (and_elim2_I);
    val arg = cheat Fau (Ctx_EQuote (XCtx [((*Fm_EQuote*)LL)])) (Fm_EQuote (AA/\BB)); (*Ident (AA/\BB)*)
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
later
|- ((phi --> psi)/\(psi --> phi)) --> (phi <-> psi)
**)
fun iff_elim1
  (phi:Truth.Expression)
  (psi:Truth.Expression)
  : Thm = (
  and_elim1_I (IffDef phi psi)
);

(*TEST*)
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

fun iff_elim2 (phi:Truth.Expression)(psi:Truth.Expression) : Thm = and_elim2_I (IffDef phi psi);
(*TEST*)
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

(*fun iff_elim_right (phi:Truth.Expression)(psi:Truth.Expression) : Thm = (fn th => MP th AtoB);
*)
(**
l |- (phi <-> psi)
------------------ (iff_elim_right_I)
l |- (phi --> psi)
**)

fun iff_elim_right_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theor, l, (EInject(HQuote(EInject(HP (TpIff (A,B)))))))))) =>
      (and_elim1_I (impl_to_infer (Weak l (iff_elim2 A B)) th))
  | _ => raise (excErr "alert")
;

(*val iff_elim_right_I = and_elim1_I (impl_to_infer (iff_elim2 phi psi));*)

if show_tests then
  let
    open GlobVar;
    val _ = print_endl "";
    val _ = print_endl "TEST: iff_elim_right_I";

    val inference = (iff_elim_right_I);
    val arg = cheat Fau (Ctx_EQuote (XCtx [((*Fm_EQuote*) LL)])) (Fm_EQuote (AA <-> BB));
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
(* later *)
fun iff_elim_left_I (th:Thm) : Thm =
  case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt (theor, tga, (EInject(HQuote(EInject(HP (TpIff (A,B)))))))))) =>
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
    | SOME Btx => (ForaL (Fm_EQuote B) va x (Ident Fau ((*Fm_EQuote*) Btx)))
  end

fun inst (va:Large.Obj.Expression)(th:Thm): Thm =
  (*try catch exception*)
  (case (Thm.Stmt_Expression th) of
    (EInject (HA (ApStmt 
      (
        theor,
        tga,
        (EInject (HQuote (EInject (HP (
(**DEL
          TpFora (
            ty,
            (LPredicate_id (LTpDef (LBound_id ((**AnyBind**)  (LVariable_id x,B)))))
          )
**)
    TpFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), B))))
        )))))
      )
    ))) => (
  let
    val _ = if (ty = typeof va) then () else ERROR "inst: Wrong type!"
    val Btx_opt = (Truth_Expression_subst va Nat.zero x B)
  in
    case Btx_opt of
      NONE     => ERROR "instance: such substitution is not possible"
    | SOME Btx => (impl_to_infer (Weak tga (ImplR (ForaL (Fm_EQuote B) ( va) ((*LVariable_id*) x) (Ident theor ((*Fm_EQuote*) Btx))))) th)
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
  val arg = cheat Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Exis (TyVariable_id (vx,TClass)) (In ctB ctx)));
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


(* TODO:  check for without prf?
  print_endl "1. Class comprehension axiom schema";
  Thm_show (check (ComprAx_prf vX phi));
  print_endl "2. Heredity axiom";
  Stmt.Expression.show ([], Impl (And (Set tA) (Sub tB tA)) (Set tB));
  print_endl "3. Powerset axiom";
  Thm_show (check (PowSetAx_prf tA));
  print_endl "4. Epsilon induction axiom";
  Thm_show (check (EpsIndAx_prf tK));

  (EInject (HLO
*)
  print_endl "5. Limitation of size axiom";
  Stmt.Expression.show (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), (Fm_EQuote (Iff (Neg (Set ctX)) (Exis (TyVariable_id (vT,TClass)) (And (Func ctT) (Sub Sets (Image ctT ctX))))))))));
(*
(X in V) <--> forall (f function) exists (a set) forall (x in X) : (f(x) =/= y)
*)
  print_endl "6. Tarski's axiom";
  print_endl "Fora (X set) (Exis (U set) ((X in U) /\\ (U universe))";
  print_endl "";
  print_endl "";
  print_endl "Definitions: ";

  print_endl "(U universe) <-> (U  transitive, hereditary, powerful, tight)";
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
  Stmt.Expression.show (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), (Fm_EQuote (Impl (Neg (Set ctX)) (Exis (TyVariable_id (vT,TClass)) (And (Func ctT) (Sub Sets (Image ctT ctX))))))))));
  print_endl "(V universe)";
  ()
  end
);

(**  Complete Presentation of underlying theory of Class-Theoretic Foundations:
Morse-Kelley class theory + Tarski's axiom

Syntax:
a,b,c,...,x,y,z denote variables and classes; phi,psi,... denote formulas
phi[a/x] denote the substitution. (only for cases when a is free for x in phi("ffi a x phi"))
Technical axioms for substitutions of binders are ommited: e.g. {x|phi}={w|phi[w/x]} (ffi w x phi).

Constructors of classes and formulas:
Sets : Class_Expression
c : Class.Expression -> Class.Expression (* "super global choice" *)
 _ : Var -> Class_Expression
-[-/-] : Var * Class.Expression * Truth.Expression -> Truth.Expression (*order: x,t,phi for phi[t/x]; raises exception if subst isn't possible)*)
Bot : Truth.Expression (* falsehood *)
(- <-> -), (- & -), (- \/ -), (- -> -) : Truth.Expression * Truth.Expression -> Truth_Expression
forall, exists : Var * Truth.Expression -> Truth_Expression
{-|-} : Var * Truth.Expression -> Class_Expression
{-,-}, (-,-): Class.Expression * Class.Expression -> Class_Expression
{-}, pow(-), dom(-), ran(-), union(-), inter(-) : Class.Expression -> Class_Expression
(- in -),(- = -), (- C -),(- from -),(- onto -),(- smaller than -) : Class.Expression * Class.Expression -> Truth_Expression
(- func),(- transitive),(- hereditary),(- powerful),(- tight),(- universe) : Class.Expression -> Truth_Expression
(!-:-): Var * Truth.Expression -> Truth_Expression

Todo: measure the complexity of the definition in depth of amount of constructors/connectives
or in... ?
Definitions: (constructors of type Prf; rules of the 1st order logic are ommited)
{t|phi, x bound} := {z| exists x : t = z /\ phi }  (* z is not free neither in t not in phi *)
                  = Class (z. (exists x : t = z /\ phi))
Compr : LBound Truth.Expression -> Class_Expression

   { } = {x|Bot} (* compl. = 2 *)
    V  = {x|Top}
(A x B) := {(a,b)| (a in A) /\ (b in B)} (* compl. = 4 *)
(F relation) :<-> (F C (V x V))  (* compl. = 2 *)
(A C B) <-> (forall x: x in A -> x in B)  (* :Var*Class_Expression*Class_Expression->Prf *) (**s"A C B" means "A is a subclass of B"**)

(if (X empty) then V else union X)
{t|phi, }

{z|phi} = Class (z.phi)

(unite x.t) := {(union t)| (x any) /\ (t inhabited)} (*x is a bound variable for both sides*)
             = {z| exists x: (z=(union t))/\(t inhabited) }
             = {z| exists x': (z=(union t[x'/x]))/\(t inhabited) }
             = {z| exists x': (z=(union (x.t)(x') ))/\(t inhabited) }

W = {w|(w inhabited)}
"x.t" is surely a bounded class

(* s.phi := x. x=s /\ phi[s/x] ? *)

(Lam x t) = {(x,s)|(s sss t)}
(Lam x.t) = {(x,s)|(s sss t)}
          = {z| exists x: ((z=(x,s)) /\ (s sss t))}
          = Class z.(exists x.((z=(x,s)) /\ (s sss t)) )
F(x) := (union {s|(x,s) in F})

(pow B) := {A|(A C B)}       (* :Var*Class_Expression->Prf *)  (* compl. = 2 *)
(dom R) := {x|exists s: (x,s) in R}  (* compl. = 3 *)
(ran R) := {y|exists x: (x,y) in R}  (* compl. = 3 *)
(Dom F) := dom(F)
(Ran F) := { F(x) | (x in Dom(F)) }
         = Repl (x |-> F(x)) Dom(F)
         = F[Dom F]
         = (unite {s|(x,s) in F} for x)
 ?
F|A = F n fst^{-1}[A]


  F|A := {(a,s) in F | a in A}

 F[A] := Ran F|A
dom F := fst[F]

union : Class.Expression -> Class_Expression

 [-]: Class.Expression -> ((Class.Expression -> Class_Expression) -> Class_Expression)
-[Q]: (Class.Expression -> Class_Expression) -> Class_Expression

U:Class.Expression -> Class_Expression
"U[Q]":= {union m| m in Q}

up : Class.Expression -> (Class.Expression -> Class_Expression)
  (up F) := (fn x => F(x))

down : (Class.Expression -> Class_Expression) -> Class_Expression
(down S) := { (x, S(x)) | x any }

up_opt : Class.Expression -> (Class.Expression -> Prf -> (Class.Expression option))
  (up F) := (fn x => if (x in (dom F)) then SOME F(x) else NONE)

down_opt : (Class.Expression -> (Class.Expression option)) -> Class_Expression
(down S) := { (x,z) | (x any) /\ (case S(x) of SOME y => z=y ; NONE => Bot) }

"-[-]" : (Class.Expression -> Class_Expression) -> Class.Expression -> Class_Expression

"(F |--> (x |--> F(x))" : Class.Expression -> (Class.Expression -> Class.Expression)


F|A = F n (A x V)
F[A] = (Ran (F|A))
Ran F|(A n dom(F))

   F/A/ := {F(a) | (a in A)}
(Ran F) := F/dom(F)/
   F[A] := Ran F|A

   F[A] := {F(a) | (a in A)/\(a in dom(F))}
   F[A] := {F(a) | (a in (A n dom(F)))}
   F[A] := {F(a) | (a in A)/\(a in dom(F))}

(Ran F) := { F(x) | (x in dom(F)) }
(Ran F) := F[V]
(Ran F) := F[dom(F)]

(Ran F) := {y|exists (x in dom(F)): F(x) = y}    (* compl. = 4 *)
(Ran F) := {y|exists x: (exists s: (x,s) in F)/\ F(x) = y}    (* compl. = 4 *)

(Ran F) := {y|exists x: (exists s: (x,s) in F) /\ (union {s|(x,s) in F} = y)}    (* compl. = 4 *)
(Ran F) := {(union m)|exists x: (exists s: (x,s) in F) /\ ({s|(x,s) in F} = m)}
(Ran F) := {(union m)|exists x: (m inhabited) /\ ({s|(x,s) in F} = m)}
(Ran F) := {(union {s|(x,s) in F})| (x any) /\ ({s|(x,s) in F} inhabited)}
(qqq t) := {(union t)| (x any) /\ (t inhabited)}
(Ran F) := unite_inhabited ( x.{s|(x,s) in F} )


(m inhabited) <-> (exists q: q in m)  (* compl. = 2 *)
F[A] = {s| exists (a in A): (a,s) in F}
F[{x}] = {s|(x,s) in F}

(F from A) <-> (dom(F) = A)   (* :Class.Expression*Class.Expression->Prf *)
(F onto B) <-> (ran(F) = B)  (* :Class.Expression*Class.Expression->Prf *)
(not phi) <-> (phi -> Bot) (* negation *)
(z smaller than U) <-> (not (exists f: (f func) & (f from z) & (f onto U)))  (* :Var*Class.Expression*Class.Expression->Prf *)
(U transitive) <-> (forall (B in U): (B C U))  (* :Var*Class.Expression->Prf *) (*B not free in U*)
(U hereditary) <-> (forall (B in U): forall (X C B): (X in U))  (* :Var*Var*Class.Expression->Prf *)
(U powerful) <-> (forall (B in U): ((pow B) in U))  (* :Var*Class.Expression->Prf *)
(U tight) <-> (forall (z C U): ((z smaller than U) <-> (z in U)))  (* :Var*Class.Expression->Prf *)
(U universe) <-> (U  transitive, hereditary, powerful, tight)  (* :Class.Expression->Prf *)
SetUniverses = {U|U universe}   (* :Var->Prf *)
(union X) = {z|exists (y in X): z in y}  (*:Var*Var*Class.Expression -> Prf*) (*order: z,y,X*)

Axioms: (constructors of type Prf) (* first 4 are given axiomatically, but they can be defined *)
 (A C B) & (B C A) -> (A = B)
 (A = B) -> (phi[A/v] -> phi[B/v])
 (phi & (W in Sets)) <-> (W in {W|phi})  (*:Var*Truth_Expression->Prf*)
 ((pow K) C K) -> (Sets C K)             (*:Class.Expression->Prf*)
 (Sets universe)                         (*:Prf*)
 Sets C (union SetUniverses)             (*:Prf*)

Def. ("s is a semi-singleton subset of x")
 (s sss x) <-> (s C x) /\ (s ss)

Axioms for constructions:
Sometimes objects can be defined by explicit class, but often they are working only in certain conditions, and we don't want the details, and keep focus on important properties.
The main idea is that you cannot say anything about class, if it is unspecified.
# Singleton (3 equivalent variants.)
(
intro: (A set) -> (A in {A})
elim: (A set) -> ((B in {A}) -> (B = A))
,
(A set) -> ((B in {A}) -> (B = A))
(A set) -> ((B = A) -> (B in {A}))
,
(A set) -> ((B in {A}) <-> (B = A))
)

(A set) -> ({A} set)
Projection class-functions:
  fst := {z|exists x,y: z = ((x,y),x)}
  snd := {z|exists x,y: z = ((x,y),y)}
# Composition ?
# union of two classes
  A u B := {x|(x in A) \/ (x in B) }

# Ordered pair of sets.
  forall (a1, b1, a2, b2 sets): (((a1, b1) = (a2, b2)) <-> ((a1 = a2) /\ (b1 = b2)))
  forall (a, b sets): ((a, b) set)

  ([a, b] sets) -> ((a, b) set)
# Family constructor (big lambda)
  (x |-> t) := {(x,s) | (s C t) /\ (s ss)}  := {(x,s)|(s sss t)}
  (both x and s are bound by class comprehension on r.h.s., variable s is not free in t)
# Identity:
  Function: id = {(x,x) | x any}
  Family:   (note: here Id = {(x,s) | (s C x) /\ (s ss)})  ("sic! preimage of the inverse of sss relation class")
            Id := (x |-> x). (*GOOD for family! "(Lambda x x)" *)
# (Binary) Product of families of classes:
  Classes:  A x B := {(a,b)|(a in A)/\(b in B)}
  Families: F x G := ...
  it implies that there is an ordered pair of proper classes. E.g. [F(a), G(a)]. ... sth is shady

# Binary product of functions
  For usual functions:
  (f1 times f2) := {(x,(y1,y2)) | ((x,y1) in f1) /\ ((x,y2) in f2)}
  For families(WIP):
  (F1 times F2) := {(x,[y1,y2]) | (F1(x)=y1) /\ ((F2(x)=y2))}
  (F1 times F2) := {(x,s) | (x in dom(F1)) /\ (dom(F1)=dom(F2)) /\ (s ss) /\ (s C [y1,y2]) /\ (F1(x)=y1) /\ (F2(x)=y2)}
  (F times G) := (x |-> [F(x),G(x)])
  For any classes A and B,
  [A, B] := {(1,s)|(s sss A)}u{(0,s)|(s sss B)} (*Note the reversed order! It is correct.*)
          = (x |-> A)|`{1} u (x |-> B)|`{0}
# Lists of classes(!).
  Intended use:
   "([a,b,c] are sets) -> ..."
  Constructors: (nil:Class.Expression), (cons:Class.Expression->Class.Expression)
  Notation:
       :: := cons    (infix op)
       [] := nil
      [c] := c::nil
    [b,c] := b::[c]
  [a,b,c] := a::[b,c]
  "(h :: t) increases first elements of pairs in t by one(1+alpha), and adds {(0,{q})|q in t}."

  Semantics:
       nil := emptyclass
  (h :: t) := {(0,{q})|q in h} u ((1+_) times Id)[t]
  (h :: t) := {(0,{q})|q in h} u {(1+n,x)|(n,x) in t}
(*" 'n+1':= n u {n} "
    '1+n':=?
  By Transfinite recursion:
    1+0 := 1
    1+(q+1) = (1+q)+1
    (1+\206\177) := sup {1+m| m < \206\177}. (if n is a limit ordinal)
           = if (\206\177 non-zero limit ordinal) then \206\177 else (\206\177+1).
           note: Ord is a limit ordinal proper class.
# Transfinite recursion (yet for functions only, which is enough for the previous application)

    G:V^On -> V   ?
    K={f\in V^On| \forall x in (dom f): f(x)=G(f|`x)}
    F:=(union K)
    1) (F mapping), (dom(F) = On)
    2) forall (\206\177 ordinal): F(\206\177) = G(F|`\206\177)
    3) Mapping with properties (1) and (2) is unique.

\208\158\209\128\208\180\208\184\208\189\208\176\208\187 \206\177 \208\189\208\176\208\183\209\139\208\178\208\176\208\181\209\130\209\129\209\143 \208\191\209\128\208\181\208\180\208\181\208\187\209\140\208\189\209\139\208\188, \208\181\209\129\208\187\208\184 \208\189\208\181 \209\129\209\131\209\137\208\181\209\129\209\130\208\178\209\131\208\181\209\130 \208\190\209\128\208\180\208\184\208\189\208\176\208\187\208\176 \206\178 \209\130\208\176\208\186\208\190\208\179\208\190, \209\135\209\130\208\190 \206\177 = \206\178 + 1.
\209\129\208\181\208\188\208\176\208\189\209\130\208\184\208\186\208\176 \209\129\209\131\208\191\209\128\208\181\208\188\209\131\208\188 \208\190\209\128\208\180\208\184\208\189\208\176\208\187\208\190\208\178 \208\178 \208\190\209\128\208\180\208\184\208\189\208\176\208\187\209\140\208\189\209\139\209\133 \208\188\208\189\208\190\208\182\208\181\209\129\209\130\208\178\208\176\209\133 \226\128\148 \208\190\208\177\209\138\208\181\208\180\208\184\208\189\208\181\208\189\208\184\208\181.)
*)
  ([x1,x2,...] are sets) :<-> forall (j in (dom [x1,x2,...])): ([x1,x2,...](j) is set)

# Descriptors
  (exists X: phi) -> phi[(eps X: phi)/X]
  (exists_unique X: phi) -> phi[(iota X: phi)/X]
  (basically the extension by definitions embedded in the system)
  (if (not (exists X: phi)) then (eps X: phi) is not specified.)

# Dependent classes
  E = {(x,y)| x \207\181 y}  (*A relation, it can not be a family, since it is not functional. *)
 \206\163P = {(x,y)| y \207\181 P(x)} (* good for both cases: function P and family P *)

# image of a function

(* Every class can be enumerated by an ordinal class.
   Therefore, it is possible to define family of classes as an image of some family.
   Basically, it is a restriction of original family to any class.
*)
# Value of a function
  (x in (dom f)) -> f(x) := (U(f[{x}]))

End of foundations. **)

(*
 (* BEGIN ! TODO: define separately for classes and for sets *)
 (x in (dom f)) -> f(x) := (union {y|(x,y) in f}) (* works good for a relation *)

*)

(*
 {x,y} = {w|(w=x)\/(w=y)}   (* :Var*Class.Expression*Class.Expression->Prf *) (* BAD: good for sets, but is inadequate for classes *)
(* OLD:   {x} = {x,x}              (* :Class.Expression->Prf *) *)
*)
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

(** Old choice axiom:
 (* ... *)
 ((X = {}) \/ ((c X) in X))
 (c {}) = {} (* since c is a funtional symbol, it need to be defined. It is defined this way({} not V), to coincide with choice function.*)

**)


(** {t(x1,...,xn)|phi} = {z|exists x1, ..., xn: (z = t(x1,...xn)) /\ phi }, z is not free in t, z is not free in phi. Note: (z set). **)
(** maybe for classes, but too complex
 ({a1, b1} = {a2, b2}) <-> (((a1=a2)/\(b1=b2))\/((a1=b2)/\(b1=a2)))
 ({a,b} set) <-> ((a set)/\(b set))
 ((a1, b1) = (a2, b2)) <-> ((a1=a2)/\(b1=b2))
 ((a,b) set) <-> ((a set)/\(b set))
**)

(* stop overcomplicating. Just don't consider "unatural" cases as interesting.

(F family) :<-> (F relation) (*?*)

(!x:phi) <-> (forall a: forall b: phi[a/x] & phi[b/x] -> (a = b)) (* :Var*Var*Var*Truth_Expression->Prf; order: a,b,x,phi *)
(f univocal relation) <->  (f relation) /\ (forall x: !y: (x,y) in f) (* :Var*Var*Class.Expression->Prf *) (* not in line *)
(f function) :<-> (f univocal relation)

(*
(F family) <->
(*

(Dom F) "is defined"
(forall x in (Dom F): F(x) "is defined"

(F dfn) <-> ((Dom F) dfn) /\ (forall (x in (Dom F)): (F(x) dfn))

\exists! y: y=z.

\exists! y: y=(Dom F). -- trviallly true

eval := {(F,(a,b)) | (F family) /\ (b sss F(a)) } BAD
BUT FAMILY MAY NOT BE A SDpT!

*)
1) (F in (Dom Dom)) BUT FAMILY MAY NOT BE A SDpT!
2) forall x in (Dom F): ?
Dom \208\189\208\181 \208\190\208\191\209\128\208\181\208\180\208\181\208\187\208\181\209\145\208\189, \209\130\208\176\208\186 \209\135\209\130\208\190 \208\189\208\181 \208\183\208\189\208\176\208\181\208\188, \209\135\209\130\208\190 \209\141\209\130\208\190 V.
(eval F x) = F(x)
F in

(forall x in (Dom F): exists!
\forall x in

*)

(F family) -> (x in (dom F)) -> F(x) := (union {s|(x,s) in F})

(R relation) -> (dom R) := {x|exists y: (x,y) in R}  (* :Var*Var*Class.Expression->Prf *) (*order: x,y,f*)
(R relation) -> (ran R) := {y|exists x: (x,y) in R}  (* :Var*Var*Class.Expression->Prf *) (*order: x,y,f*)

(F family) -> (Dom F) := {x|exists s: (x,s) in F}
(F family) -> (Ran F) := {y|exists (x in Dom(F)): F(x)=y}
(* Q: What can go wrong with: (ran F) := {y|exists x: F(x)=y} ?
   A: Easy: F(x) is not specified when x not in (dom F). Therefore the default value will bin in range, that is unacceptable.
   Previous definition works only for univocal relations.
   Note: We need to restrict a definition being unspecified for non-relations.
*)


*)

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
Thm: (V universe). (trivial in this formulation
1,2,3) obvious
4) obvious:
Since
((Pow V) = V)
and the following is the subclass of (Pow V)
{z in Pow V | not(exists f surj func from z to V)}
we obtain
{z in Pow V | not(exists f surj func from z to V)} is subclass of V.
Therefore (V is tight).
So (V is a universe).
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
  (EInject (HA (ApStmt (th, tga, fo))));


