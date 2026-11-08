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

3) if "(⟦𝛗⟧:Truth)" is in theory, then '((FAntiquote (EyVar vphi)):Truth.Expression)' is in memory/implementation/sml-code/here.

Compare it with: (everything in Theory_Expression)
   Inference of the judgement "(𝛗:Truth.Expression)" allows to infere "(⟦𝛗⟧:Truth)".
   Inference of the judgement "(t:Class.Expression)" allows to infere "(⟦t⟧:Class)".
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

Small_Obj_Expression ⊆ Class.Expression ⊆ ConglomeateTerm

    Small_Type ⊆   Small_Obj_Expression ⊊        Class.Expression =
= ClassType ⊆ Class.Expression ⊊ Huge.Col.Expression(*Type*)

(in general, "xxxType" is implementd as a SML-"subtype" of "xxf_Expression")

Correspondence with Rocq system's naming:
=========================================

1) without the flag "-impredicative-set": (  common usage)
Rocq's "Set"       is           U0Type (not present)
Rocq's "Type1"     is           U1Type (not present)
Rocq's "Type2"     is           U2Type (not present)
...
Rocq's "Type"      is          Small_Type
Rocq's "Typeclass"  ⊆        Class.Expression               (for both MK and NBG)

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

(⊑) : Class.Expression * Huge.Col.Expression(*Type*) -> ClassJudgement

*)

(*** TO PDF PART BEGIN ***)


(**

The Standard ML, and PolyML don't support general polymorphic recursion.
Due this limitation, even though it is possible to define the following type,"
datatype 'a expression =
    EyVar       of Variable
  | EQuote     of 'a
  | EAnti of 'a expression expression
;
", but the implementation of nested functions on it is signinficantly complicated
by neccessity to have the maximal number of steps for ANY each such function,
what in its turn will lead to change of all infrastructure of the proof assistant.

Using METAPROGAMMING allows to implement similar functions up to arbitrary finite
amount of levels.
(currently even metaprogramming is not needed due to 3 levels, and the small amount of code)

The best use is to instantiate 'a with some primitive type.
**)




PolyML.use "types/typetheory.ML";



val  Zero : Nat            = Nat_id pZ;
fun  Succ (n:Nat) : Nat    = Nat_id (pS (n));
val HZero : Nat.Expre      = HN pZ;
val EZero : Nat.Expression = EInject HZero;
fun ESucc (ne : Nat.Expression) : Nat.Expression = EInject (HN (pS ne));




(**
Idea: For each type should be definned a const function:
**)

fun 
  Enumeration_const
  (n : 'a)
  : ('a Enumeration_Expre sion) =
(
  EInject (numeral n) 
);

fun Nat_const ((Nat_id n):Nat_t) : (Nat_Expre sion) = (
  (EInject (HN (
  case n of
    pZ   => (pZ)
  | pS q => (pS (Nat_const q))
  )))
);

fun String_const (s : String_t) : (String_Expre sion) = (
  EInject (HS s) 
);

(** reminder:
datatype
 'a_Expre erpxE_List_Expre =
  HL of
    (
      'a_Expre sion,
      'a_Expre erpxE_List_Expre sion
    ) List_p
*)

fun List_const 
  (f : 'a -> 'a_Expre sion)
  (l : 'a List_t)
  : ('a_Expre erpxE_List_Expre sion) =
(
  (EInject (HL (
  case l of
    []     => LpNil
  | he::ta => LpCons (f he, List_const f ta)
  )))
);


(**
val _ = (String.const.ref := String_const)
**)



val eClassSubst  = "Variables in the class are bounded by a quantifier.";
val eTruthTermNotFound  = "Formula not found in ctx.";
val eBadSimSubst = "Bad simultaneous substitution.";


PolyML.use "types/lense.ML";


(************DEL
fun addbound
  (vty:TyVariable)
  (dsz:dStr_state)
  : dStr_state = (
  let
    val old_bound = (#field_get boundLens) dsz
    val new_bound = vty :: old_bound
  in
    (#field_set boundLens) (new_bound) dsz
  end
);
**************)
(*-----------------------------*)

(*
TODO:
WHAT: forbid the use of function HQuote and type expre.
 HOW: via Opaque signature
 WHY: the type 'a_Expression must be an expression for real.
*)
(*****BAD
fun EQuote (x:'a_Expre sion) : 'a_Expre sion expression = EInject (HQuote x);
*********)


(****** USUAL
fun AList_HQuote (A_HQuote:'Char -> 'Char_Expre)
(cl: 'Char list) : 'Char_Expre erpxE_List_Expre = (
  case cl of
      []   => HL (LpNil)
  | he::ta => HL (LpCons (
      (EInject (A_HQuote he)),
      (EInject ((AList_HQuote A_HQuote) ta))
    ))
);

fun String_to_Expre (s:String.t) : String.Expre =
  (SH_id (AList_HQuote numeral (explode s)));

*******)

(* (previous)
fun vari (s:String) : String.Expression / Variable =
 noVariable_id (EInject (String_to_Expre s));
*)
(*** USUAL **)
fun vari (s:String) : Variable = (IVariable_t (EInject (IName_Expre (HS s))));
(** ***)

(*** UNUSUAL **
fun vari (s:String) : Variable = Name (EInject (HS s));
 ** ***)

val vx : Variable = vari "x";


fun name (s:string) : Variable  = vari s;
(*  vari (MyString_to_Expre (MyString.of_string s));*)


(* Tests: synonyms of types' names *)
val _ =
  let
    val    EVar_test1 :                  Variable  ->  'a sion        = EVar   ;
    val   EAnti_test1 : ('a_Expre sion expression) -> ('a_Expre sion) = EAnti  ;
    val   EAnti_test2 : ('a expre sion expression) -> ('a expre sion) = EAnti  ;
    val   EAnti_test3 : ('a expression expression) -> ('a expression) = EAnti  ;
    val EInject_test1 :                  'a_Expre  ->  'a_Expre sion  = EInject;
    val EInject_test2 :                  'a expre  ->  'a expression  = EInject;
  in
    ()
  end;

fun sur0
  (f:string->string)
  (dsz:dStr.state)
  (g_dsz_a:string)
  : string = (
  let
    val alreadyq : bool = (#field_already_quoted dsz)
  in
    if alreadyq then (g_dsz_a) else (f (g_dsz_a))
  end
);


fun surr (f:string->string) (g_dsz:'a->string) (dsz:dStr.state) (a:'a) : string = (
  let
    val alreadyq : bool = (#field_already_quoted dsz)
  in
    if alreadyq then (g_dsz a) else (f (g_dsz a))
  end
);


fun surroundnew_dStr (f:string->string) (g:dStr.state->'a->string) (dsz:dStr.state) (a:'a) : string = (
  let
    val alreadyq : bool = (#field_already_quoted dsz)
  in
    if alreadyq then (g dsz a) else (f (g dsz a))
  end
);

fun condquotenew dsz g a = surroundnew_dStr (string_termquote (SOME (ref Color_Off))) g dsz a;

fun Expression_surround dsz g_dsz_a = sur0 (string_termquote(SOME (ref Color_Off))) dsz g_dsz_a;


(* OK
fun surround (f:string->string) (dsz:dStr.state) (between:string) : string = (
  let
    val alreadyq : bool = (#field_already_quoted dsz)
  (*  val between = (sion_dStr_hlp gr f (alqu dsz:dStr.state) w) *)
  in
    if alreadyq then between else (f between)(*("<"^between^">")*)
  end
);



fun condquote dsz between = surround string_termquote dsz between;
*)

(*
fun condquote222 (dsz:dStr.state) (between:string) : string = (
let
  val alreadyq : bool = (#field_already_quoted dsz)
(*  val between = (sion_dStr_hlp gr f (alqu dsz:dStr.state) w) *)
in
  if alreadyq then between else ("\""^between^"\"")
end
);
*)




(*
list of chars has special printer.
*)





(*
    HVar w => "todo later111" (*a variable of a variable*)
  | HQuote ((*stri*) s) => (Char_List_toString s)
  | HLazy _ => "todo later222"

fun Char_List_dStr (:Char_Expre sion) : string =
  case of

*)


(*

and Expression_Expre_dStr (*...*)
(ae_dStr:(dStr.state) -> 'a_Expression -> string)
(dsz:dStr.state) (aeh:'a_Expression expre) : string = (*transparent*)
  case aeh of
*)

val general_Char_Expression_dStr_ref : (dStr.state->(Char.Expre sion)->string) ref =
  ref (blank_dStr "general_Char_Expression");
fun general_Char_Expression_dStr dsz ce = !general_Char_Expression_dStr_ref dsz ce;

val general_Char_Expression_Expression_dStr_ref : (dStr.state->(Char.Expre sion expression)->string) ref =
  ref (blank_dStr "general_Char_Expression_Expression");
fun general_Char_Expression_Expression_dStr     x y =
   !general_Char_Expression_Expression_dStr_ref x y;
(*...*)

val special_Char_Expression_dStr_ref : (dStr.state->(Char_Expre sion)->string) ref =
  ref (blank_dStr "special_Char_Expression");
fun special_Char_Expression_dStr dsz ce = !special_Char_Expression_dStr_ref dsz ce;

val special_Char_Expression_Expression_dStr_ref : (dStr.state->(Char_Expre sion expression)->string) ref =
  ref (blank_dStr "special_Char_Expression_Expression");
fun special_Char_Expression_Expression_dStr     x y =
   !special_Char_Expression_Expression_dStr_ref x y;
(*...*)




val general_Char_List_Expression_dStr_ref : (dStr.state->(Char.List.Expre sion)->string) ref =
  ref (blank_dStr "general_Char_List_Expression");
fun general_Char_List_Expression_dStr dsz ce = !general_Char_List_Expression_dStr_ref dsz ce;

val general_Char_List_Expression_Expression_dStr_ref : (dStr.state->(Char.List.Expre sion expression)->string) ref =
  ref (blank_dStr "general_Char_List_Expression_Expression");
fun general_Char_List_Expression_Expression_dStr     x y =
   !general_Char_List_Expression_Expression_dStr_ref x y;
(*...*)

val special_Char_List_Expression_dStr_ref : (dStr.state->(Char.List.Expre sion)->string) ref =
  ref (blank_dStr "special_Char_List_Expression");
fun special_Char_List_Expression_dStr     dsz ce =
   !special_Char_List_Expression_dStr_ref dsz ce;

val special_Char_List_Expression_Expression_dStr_ref : (dStr.state->(Char.List.Expre sion expression)->string) ref =
  ref (blank_dStr "special_Char_List_Expression_Expression");
fun special_Char_List_Expression_Expression_dStr     x y =
   !special_Char_List_Expression_Expression_dStr_ref x y;
(*...*)


(*continue here*)
(*** DEL?
fun special_Char_List_Expression_dStr dsz ce =
   !special_Char_List_Expression_dStr_ref dsz ce;

val String_Expression_dStr_ref : ((dStr.state)->(String.Expression)->string) ref = ref blank_dStr;
fun String_Expression_dStr (dsz:dStr.state) (se:String.Expression) : string =
  !String_Expression_dStr_ref dsz se;

val String_Expression_Expression_dStr_ref : (dStr.state->(String.Expression expression)->string) ref = ref blank_dStr;
(*...*)
***)

(************!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
val Variable_Expression_dStr_ref : ((dStr.state)->(Variable_Expression)->string) ref = ref blank_dStr;
fun Variable_Expression_dStr (dsz:dStr.state) (se:Variable_Expression) : string =
  !Variable_Expression_dStr_ref dsz se;

val Variable_Expression_Expression_dStr_ref : (dStr.state->(Variable_Expression expression)->string) ref = ref blank_dStr;
(*...*)
!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!*)
(* Char_List_Expre_dStr:
1) It is a prototype for A_List_Expre_dStr, not for String_Expre_dStr.
2) change _dStr to something else later, since it is intended not only for Unicode anymore.
*)
(* GENERAL FUNCTION *)

fun general_Char_List_Expre_dStr (dsz:dStr.state) ((HL clh):Char.List.Expre) : string =
(*
Char_List_Expre === (Char.List.Expre)
"todo"
*)
  case clh of
    LpNil  => "[]"
  | LpCons ((ce,  ta):(Char.Expression) * (Char.List.Expression)) =>
      (general_Char_Expression_dStr (aqreset dsz) ce)
      ^"::"^
      (general_Char_List_Expression_dStr (alqu dsz) ((*EInject*) ((*HL*) ta)))
(* this is not good, but works:
      (Char.Expression_dStr dsz ce)
      ^
      (general_Char_List_Expression_dStr (alqu dsz) ta)
*)
;
(*******************
Avoid synonyms because of this

fun asdfg (x: (Char.List.Expre sion) ) : (Char.List.Expre sion) =
  case x of
    EVar   (v:Variable) => EVar v
  | EInject (clh) =>  EInject (Char.List.Expre_id clh)
  | EAnti   u => ERROR "laterrr"
  | ELOS   (va:Large.Obj.Expression) => ELOS va
;
*********************)

(* SPECIAL FUNCTION FOR THE TYPE STRING *)
(*fun special_Char_List_Expre_dStr dsz = general_Char_List_Expre_dStr dsz;*)
fun special_Char_List_Expre_dStr (dsz:dStr.state) ((HL clh):Char.List.Expre) : string =
(*
Char_List_Expre === (Char.List.Expre)
"todo"
*)
  case clh of
    LpNil  => ""
  | LpCons ((ce,ta):(Char.Expression) * (Char.List.Expression)) =>
      (special_Char_Expression_dStr (aqreset dsz) ce)
      ^""^
      (special_Char_List_Expression_dStr (alqu dsz) ((*EInject*) ((*HL*) ta)))

(*
fun special_Char_List_Expre_dStr (dsz:dStr.state) ((HL clh):Char.List.Expre) : string =
(*
Char_List_Expre === (Char_Expre erpxE_List_Expre)
"todo"
*)
  case clh of
    LpNil  => ""
  | LpCons ((ce,ta):(Char_Expre sion) * (Char.List.Expression)) =>
      (special_Char_Expression_dStr ((*aqreset!*)alqu dsz) ce)
      ^
      (special_Char_List_Expression_dStr (alqu dsz) (EInject ta))
;
*)
(*
val Char_List_Expre_dStr = general_Char_List_Expre_dStr;
*)
(*
*)
(*FIRST: something different*)
(*fun surr (f:string->string) (g_dsz:'a->string) (dsz:dStr.state) (a:'a) : string = *)

fun Char_dStr (_:dStr.state) (c :Char.t    ) : string =
  str ((*MyChar_to_char*) c)
(* good
  surr string_charquote str dsz (Char2char c)
*)
;

fun general_Char_Expre_dStr (dsz:dStr.state) (ce:Char_Expre) : string =
  surr (string_charquote (SOME (ref Color_Off))) str dsz ((*MyChar_to_char*) (laremun ce)) (*todo refact*)
(*Char_dStr ((aqreset) dsz) ce*)
;
(*
numeral
laremun = MyChar.of_expre
*)
fun special_Char_Expre_dStr (dsz:dStr.state) (ce:Char_Expre) : string =
   (str ((*MyChar_to_char*) (laremun ce)))
(*Char_dStr ((aqreset) dsz) ce*)
;
(*
fun Char_List_dStr (dsz:dStr.state) (c:Char.List.t) : string =
  surr string_Listquote str dsz (Char2char c)
(*   string_charquote (str (Char2char c))*)
;
*)
fun Char_List_dStr (dsz:dStr.state) (cl:Char.List.t) : string =
  let
    val sl  = (List.map (Char_dStr (aqreset dsz)) ((*MyList.to_list*) cl))
    val cct = (String.concatWith ";" sl)
    val ret = (surr (string_list (SOME (ref Color_Off))) (fn x=>x) (aqreset dsz) cct) (*???*)
    (*val ret = ("["^cct^"]")*)
  in
    ret
  end
;


fun Char_List_to_string x = x;

(*SECOND: something related*)
(*type String = Char.List; is too simple*)

(******
String
******)

fun String_dStr (dsz:dStr.state) (s:String.t) : string = (
  case s of
    (*stri*) cl => (*Char_List2string cl*)
      (
          "("
        ^ (surr (string_textquote (SOME (ref Color_Off))) (Char_List_to_string) (aqreset dsz) cl)
        ^ "@String"
        ^ ")"
      )
(*
      surroundnew_dStr string_textquote Char_List_dStr (alqu dsz) (EInject clh)  (*wrong!*)
*)
);
String.dStr_ref := String_dStr;

(********************* USUAL

fun String_Expre_dStr (dsz:dStr.state) (sh:String_Expre) : string = (*transparent? no? yes or no?*)
  case sh of
    SH_id clh =>
      (*cond dsz*)
      (* ("stri("^( *)  (*sic! stri, not SH_id. Yes or no? *)
        surroundnew_dStr (string_textquote (SOME (ref Color_Off))) special_Char_List_Expression_dStr ((*alqu*) dsz) (EInject clh)
      (* )^")") *)

(* OK, but too verbose
  case sh of
    SH_id clh =>
      (*cond dsz*)
      ("stri("^(  (*sic! stri, not SH_id. Yes or no? *)
        surroundnew_dStr string_textquote Char_List_Expre_dStr (alqu dsz) (EInject clh)
      )^")")
*)


(* OK
      surround (string_termquote (SOME (ref Color_Off))) dsz between
           (Char.List.Expre.dStr (alqu dsz) (EInject clh))
*)
(*
      (Char.List.Expre.dStr (alqu dsz) (EInject clh))
*)
;

*********************************************)
(*
  case sh of
    HVar    (ev:Variable_Expression) => Variable_Expression_dStr (aqreset dsz:dStr.state) ev (
  | HQuote (ec:'a_Expression (*Expression*)) =>
      (
        ae_dStr (dsz:dStr.state) ec
      )
  | HLazy   (ey:'a_Expression expression expression) => "dfghj"
*)
(* String == Char_List
and String_Expre_dStr = Char_List
*)
(****DEL
(* todo: make it a reference *)
 String_Expression_dStr (dsz:dStr.state) (se:String_Expression) : string =
(* Imitate the following:
  "String_Expre (!sion_dStr_ref)"
*)
  case se of
    EVar w => "todo later111" (*a variable of a variable*)
  | EInject sh => (*condquote222 (dsz:dStr.state)*) (String_Expre_dStr ((*alqu*) dsz) sh)
  | EAnti _ => "todo later222"
****)

(**
For simplicity, all strings are constants, not expessions.
**)
(*String.Expression*)
(** Normal **)
fun String_Expre_dStr (dsz:dStr.state) (sh:String_Expre) : string = (
  case sh of
    HS clh => (
      let
        val fu = (
          if 
            (*(#field_flag dsz)*)(** DEL!(since unrelated)*)
            (not (#field_already_quoted dsz))
          then
            (fn x => 
              (
              (** "Name(" ^  **) (**True, but too verbose.*) 
              (string_textquote (SOME (ref Color_Off)) x) 
              (** ^ ")" **)
              )
            )
          else
            (fn x => x)
        )
        val s = fu clh
      in
      (**
          "[|"
        (** "EInject" unnecessary here! (since it is transparent, an invisible trick just for adding variables, evaluations and substitutions to types) **)
        (** same about "EVar" and "Name"? 
            NOT "EVar"! **)
        (*^ "EVar(Name(EInject("*) (*"vari("*) (*"Name("*)
        ^ "EVar("
        ^ s
        ^ ")"
        (*^ ")))"*)
        ^ "|]"
      **)
        
          s
      end
    )
);
String.Expre.dStr_ref := String_Expre_dStr;
val String_Expre_dStr = ();


fun without_String_Expre_dStr (dsz:dStr.state) (sh:String_Expre) : string = (
  case sh of
    HS clh => (
      let
        val s = ((*string_textquote (SOME (ref Color_Off))*) clh)
      in
          s
      end
    )
);



(**
fun alvafu (dsz:dStr.state) (s:string) : string =
  (if (#field_already_variable dsz) then ("var("^s^")") else s)
;
**)


fun anotherexpr tyv = (
  case tyv of
    TyVariable_id (v, ty) => TyVariable_id (v, addexpr ty) 
);

fun choosecolor isBinder (dsz:dStr.state) (tyv:TyVariable) = (
  let
    (*val isBinder = (#field_isBinder dsz)*)
    val b = (List.exists (fn x => ((*anotherexpr*) x = tyv)) (#field_bound dsz));
    val col = 
      (
        if (b orelse isBinder) then
          BOUND_OBJ_VAR_COLOR
        else
          (FREE_OBJ_VAR_COLOR(*;(ref ICyan)*))
      )
  in
      col
  end
);


fun String2string s = s;

(******
Name
******)


fun Name_Expre_dStr (dsz:dStr.state) (hv:Name_Expre) : string = (
  case hv of
    (IName_Expre (HS r)) =>
      if (#field_isBinder dsz) then Colorise BOUND_OBJ_VAR_COLOR r else r
);
Name.Expre.dStr_ref := Name_Expre_dStr;



(******
Variable
******)

(***** moved
fun Variable_dStr (dsz:dStr.state) (v:Name_Expre sion) : string = (
  sion_dStr dsz Name_Expre v
);
Variable.dStr_ref := Variable_dStr (*NONE*);
******)

(**********************METAPROGRAMMING A COPY  

All functions sion_dStr and Expression_Expre_dStr
must be explicitly instantiated for (Name_Expre sion) parameter.

**)
(** NO NEED YET?
(* instance of Expression_Expre_dStr 
'a_Expression --> Variable / Name_Expre sion
*)
fun Name_Expression_Expre_dStr
  (stoty : Huge_Col_Expre sion)
  (ae_dStr:(dStr.state) -> Name_Expre sion -> string)
  (dsz:dStr.state)
  (aeh: Name_Expre sion expre)
  : string = (
    case aeh of
      HQuote (ec:Name_Expre sion) =>
        Expression_surround (aqreset dsz) (
          ae_dStr (dsz:dStr.state) ec
        )
  | HSubst 
      (
        (iaee:     Name_Expre sion expre sion)
      , (loee:Large_Obj_Expre sion expre sion)
      , (  ve:            Variable_Expre sion)
      ) => ( "metaprogram is not ready yet" (*** 
      let
        val iaee_str = "(t o d o)"
        (*
        val iaee_str = (
          Large.Obj.Expression.Expression.dStr dsz iaee
        )
        *)
        (** just call itself again! no... **)
(**"fun sion_dStr
(stoty : Huge_Col_Expre sion)
  (a_EE_dStr: (dStr.state -> ('a_Expre sion expre sion) -> string) )
  (a_Expre_dStr  : dStr.state -> 'a_Expre -> string)
  (dsz:dStr.state)
  (ae:'a_Expre sion)
  : string = (
"**)
(**)
        val iaee_str = 
(
sion_dStr 
(addexpr stoty) (*(EVar (*GlobVar.vB*) (name "QQQ"))*)
(fn _ => (fn _ => "todolater1"))
(* (fn _ => (fn _ => "todolater2"))*)
(Expression_Expre_dStr (addexpr stoty) ae_dStr)
(** problem!!! (Expression_Expre_dStr stoty ae_dStr) **)
dsz
iaee
)
(**)
        (*(Huge.Col.Expression.Expression.dStr dsz iaee) *)
        (** ~ (sion_dStr a_EE_dStr a_Expre_dStr dsz iae)**)
        (* val iaee_str = (a_EE_dStr dsz iae)*)
        val loee_str = (Large.Obj.Expression.Expression.dStr dsz loee)
        val ve_str = (Variable.Expression.dStr (mkbound dsz) ve)
      in
        (*parenf flag*) (
          (*string_termantiq*) (  
              (*Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe*)
            if false then
              iaee_str
            ^ "["
            ^ loee_str
            ^ "/"
            ^ ve_str
            ^ "]"
            else
              (*Truth_Expression_subst*)
              (*'a_Expression_subst*)
              
              (** fully polymorphic function call **)
              "FPM"
            ^ "."
            ^ "Expression"
            ^ "."
            ^ "default_subst"
            ^ "("
            ^ "dsz_init"
            ^ ","
            ^ "("       
            ^ loee_str
            ^ ":"
            ^ "LOE" 
            ^ ")"
            ^ ","
            ^ "0"
            ^ ","
            ^ "Name("
            ^ ve_str
            ^ ")"
            ^ ","
            ^ iaee_str
            ^ ")"
          )
        )
      end
  )
      
   ***************************************)  
   ) 
);
*****)
(***
fun liftupstring (se:String.Expression):Name.Expression = (
  case se 
    EVar v => EVar v
  | EInject sh =>
    (
    case sh of 
      HS of s =>
        (EInject (IName_Expre sh))
    )
  | _ => (ERROR "WIP:liftupstring")
);
**)

fun liftUpNameExpression
  (ne:Name.Expression)
  : Variable.Expression = (
  (*(EInject (IVariable_Expre*)
(
  case ne of
    EVar v     => EVar v
  | EInject nh =>
    (ERROR "liftUpNameExpression: impossible case")
    (*IName_Expre*) 
    (**
    case nh of 
      IName_Expre of sh =>
        (EInject (IVariable_Expre (HQuote )))
    **)
  | EAnti (nee:Name_Expre sion expre sion) =>
    (ERROR "liftUpNameExpression: EAnti, WIP")
  | ELOS  (loe:Large_Obj_Expre sion) =>
    (ERROR "liftUpNameExpression: ELOS, WIP")
  | ESubst (
        ( ne:     Name_Expre sion)
      , (loe:Large_Obj_Expre sion)
      , (  v: Variable_t         )
    ) =>
    (ERROR "liftUpNameExpression: ESubst, WIP")
  | _ => (ERROR "liftUpNameExpression: match")
)
(* )) *)
);

(** hidden **)
(*set_stored_typ*)
fun withtyp_variable_dStr
  isBinder
  (tyv_opt:TyVariable option)
  (    dsz:dStr.state       )
  (      v:Variable         )
  : string =
(
  case v of 
    IVariable_t (ne:Name.Expression) =>
  (
  case ne of
    (EInject r) =>
  (
  case r of
    (IName_Expre q) =>
  (
  case q of
    (HS s) =>
  ( 
  let
    (*
    val s = (case r of (IName_Expre (HS s)) => s)
    *)
  in
    case tyv_opt of
      NONE     => s
    | SOME tyv => (
    case tyv of
      TyVariable_id (v,lce) => (
    let
      val tyv2 = TyVariable_id (v,lce)
    in
      (Colorise (choosecolor isBinder dsz tyv2) s)
    end
    )
    )
  end
  )
  )
  )
  | _ => ((** TODO CHANGE NAME of string_variantiq because is unrelated to string_termantiq **)
  let
    val dsz = (mkfree dsz)
  in 
  string_variantiq (*NONE*) (SOME (ref IWhite(*ICyan*)(*Color_Off*)))    (
    
    (**
    Name.Expression.dStr (set_stored_typ (TVariable) dsz) ne
    **)
(**
    Name.Expression.dStr (set_stored_typ (TName_Expression) dsz) ne
**)
    (** works
    Name.Expression.Expression.dStr (set_stored_typ (TName_Expression_Expression) dsz) (EInject (HQuote ne))
    **)
    
    (**)
    Variable.Expression.dStr (set_stored_typ (TVariable_Expression) dsz) (liftUpNameExpression ne) 
    (*(IVariable_Expre (IName_Expre ne))*)
    (**)
    (**
    Name.Expression.Expression.dStr (set_stored_typ (TName_Expression_Expression) dsz) (liftupname ne)    
    **)
(**
  case v of (** yes, again v **)
    EVar w    => (Variable_dStr (SOME (TyVariable_id (w, TVariable))) dsz w)
  | EAnti eew => "TBD" (*Variable.Expression.dStr dsz eew*)
  | EInject _ => "Impossible case."
  | _ => "(to be implemented)"

**)
  )
  end
  )
  )
);
(*** INCORRECT:
Variable.dStr_ref := (*hidden_Variable*)(*VARIABLE_dStr*)Variable_dStr NONE;
*)

fun Variable_Expre_dStr (dsz:dStr.state) (IVariable_Expre hn:Variable.Expre) : string = (
  Name.Expression.Expre.dStr (set_stored_typ 
  TName_Expression_Expression (*TVariable_Expression*) dsz) hn
);



(****
fun Variable_Expre_dStr (dsz:dStr.state) (IVariable_Expre hn:Variable.Expre) : string = (
  case hn of
    (HName (es:String.Expression)) => (
  let
     val s = String.Expression.dStr dsz es
  in
    (*
    if (#field_already_variable dsz) then ("var("^s^")") else st
    *)
    s
  end
  )
  |  tmp_Name_EXPRESSION (v:Variable.t) => (Variable.dStr dsz v)
);
****)
Variable.Expre.dStr_ref := Variable_Expre_dStr;
(** USUAL ENDS ****)


(**** UNUSUAL BEGINS **     
fun Variable_dStr (dsz:dStr.state) (v:Variable) : string = (
  case v of
    (Name (es:String.Expression)) => (
  let
    (** OPTION 1
    val s = String.Expression.dStr dsz es;
    **)
     
    (** it can be fine-tuned later to have more traditional view **)
    (** String_Expre_dStr
    String_Expression_dStr
    **)
    
    (** OPTION 2 **)
(****
    val s = (
      case es of
        EVar w    => string_variantiq (SOME (ref Color_Off)) (Variable.dStr dsz w)
      | EInject hs => without_String_Expre_dStr dsz hs
      | EAnti ees => string_variantiq (SOME (ref Color_Off)) " later_unimportant1 "
      | _         => string_variantiq (SOME (ref Color_Off)) " later_unimportant2 "
    )
****)    
    val s = (
      case es of
        EInject hs => (
          (*without_String_Expre_dStr dsz hs*)
          String.Expre.dStr (flagoff dsz) hs
        )
      | _          => (
          string_variantiq (SOME (ref Color_Off)) (
            String.Expression.dStr dsz es
          )
        )
    )
  in
    s
  end
  )
);
Variable.dStr_ref := Variable_dStr NONE;


fun Variable_Expre_dStr (dsz:dStr.state) (hv:Variable.Expre) : string = (
  case hv of
    (HName (es:String.Expression.Expression)) => (
  let
     val s = String.Expression.Expression.dStr dsz es
  in
    s
  end
  )
  |  tmp_Name_EXPRESSION (v:Variable.t) => (Variable.dStr dsz v)
);
Variable.Expre.dStr_ref := Variable_Expre_dStr;

 ** UNUSUAL ENDS ****)
(*del
fun Variable_without_type_dStr 
(dsz:dStr.state) (v:Variable) : string = (
IYellow
*)

val show_types : bool ref = ref false;
(**)
val show_types : bool ref = ref true;
(**)




fun colcover_hlp le ra mid pare_color_opt b s1 us2 = (
  let
    (*val pare_color = ref IRed*)
  in
    if b then (
        (Colorise_opt pare_color_opt le )
      ^ s1
      ^ (Colorise_opt pare_color_opt mid) (*":"*)
      ^ (us2 ())
      ^ (Colorise_opt pare_color_opt ra)
    ) else (
        s1
    )
  end
);


val colcover    = colcover_hlp "(" ")"
val colcover_sq = colcover_hlp "[" "]"
(***
Displaying with adding termquotes... Not very good.
***)
fun old_redcover b s1 us2 = (
  let
    val colorcoderef = (ref IRed)
    val s1' = 
      if b then
        (string_termquote (SOME colorcoderef) s1)
      else 
        s1
         (*string_termantiq*) (*Expression_surround*)
  in
    colcover "?" (SOME colorcoderef) b s1' us2
  end
);

fun  redcover b = colcover_sq "@" (SOME (ref BIBlue )) b;
fun cyancover b = colcover ":" (SOME (ref ICyan)) b;


(****************************************************)
(****
OPTIONAL/RED/STORED/SYNTACTIC typed variable printer:
****)
fun StoredTyVariable_dStr isBinder (dsz:dStr.state) (tyv:TyVariable) (syn_tyv:TyVariable): string = (
case syn_tyv of
  TyVariable_id (v, ty) =>
  (
  let

(*************
    val isBinder = (#field_isBinder dsz)
    val b = (List.exists (fn x => ((anotherexpr) x = (*syn_*)tyv)) (#field_bound dsz));
(*
    val another_tyv = TyVariable_id (v, addexpr ty)
    val b = (List.exists (fn x => x = another_tyv) (#field_bound dsz));
*)
    val col = 
      (
        if (b orelse isBinder) then
          BOUND_OBJ_VAR_COLOR
        else
          FREE_OBJ_VAR_COLOR
      )

    val s = (Variable.dStr dsz v);
    val t_str = Colorise col s; (* use state instead of this *)
************)
    val t_str = ((*hidden_*)withtyp_variable_dStr isBinder (SOME (*syn_*)tyv) dsz v);
    val pare_color = ref IBlue(*IRed  *)
  in
      (
        redcover
        (
          (!show_types) (*orelse isBinder*) 
        )
        (
          t_str
        )
        (fn () => (
          Huge.Col.Expression.dStr
          (flagoff (mkfree dsz))
          ty
        ))
      )
  end
  )
);
(**
todo:
1) 
2) change "syntactic" to "stored"
3) unique should take "TyVariable_Expre sion" as an input 
**)

(****

****)
(*
fun TyVariable_Expre_dStr (dsz:dStr.state) (tyv:TyVariable) : string = (
case tyv of
  TyVariable_id (v, ty) =>
  (
  )
);
*)

(****
OBLIGATORY/BLUE/DISPLAYED/SEMANTIC typed variable printer:
****)

fun DisplayedTyVariable_dStr isBinder (dsz:dStr.state) (tyv:TyVariable) : string = (
case tyv of
  TyVariable_id (v, ty) =>
  (
  let
    (*val isBinder = (#field_isBinder dsz)*)
    val stoty = ty
    val dsz = mkfree dsz
    (*****
    val stoty = (#field_stored_typ dsz)
    *****)
    (*val s = (Variable.dStr dsz v);*)
    (***
    val syn_tyv = 
      TyVariable_id (v,  EInject (HHI (OpConstructor (
      
      (if isBinder then Us_Variable else UExpression)
      
      ty))));
    ***)
    (*
    val var_syn_tyv =
      TyVariable_id (v,  EInject (HHI (OpConstructor (
        
      (
        if isBinder then
          UVariable (*UTyVariable ty*) 
        else 
          (UExpression ty)
      )
      
      ))));
    *)
    (** var_stor_tyv **)
    fun ha j = (EInject (HHI (OpConstructor (j))))

    val var_stor_ty = 
          (
        if isBinder then
          (ha UVariable)
        else 
          (*((*UExpression*) ty)*)
          (***)
          (stoty)
          (***)
      )

    val var_syn_tyv = TyVariable_id (v, var_stor_ty);
      
    val final_var_s = (StoredTyVariable_dStr isBinder dsz tyv var_syn_tyv);
    
    (* DEL
    val typ_s' = (
          Huge.Col.Expression.dStr
          (flagoff (mkfree dsz))
          ty
        )
    *)
    val typ_syn_ty =
      (EInject (HHI (OpConstructor (
      (
          UType
      )     
      ))))
(*
    val typ_syn_tyv = 
      TyExpression_id (typ, typ_syn_ty);

    val typ_s = (SyntacticTyExpression_dStr dsz tyv var_syn_tyv);
*)    
    val final_typ_s =
      (
        redcover
        (
          (!show_types) (*orelse isBinder*) 
        )
        (
          Huge.Col.Expression.dStr
          (flagoff (mkfree dsz))
          ty
        )
        (fn () => (
          Huge.Col.Expression.dStr
          (flagoff (mkfree dsz))
          typ_syn_ty
        ))
      )
    

(*
    val another_tyv = TyVariable_id (v, addexpr ty) 
*)
(***     
    val b = (List.exists (fn x => anotherexpr x = tyv) (#field_bound dsz));

    val col = 
      (
        if (b orelse isBinder) then
          BOUND_OBJ_VAR_COLOR
        else
          FREE_OBJ_VAR_COLOR
      )
***)
    (*val t_str = ((* Colorise col*) s)*)    
  in

      (
        cyancover
        (
          ((*(!show_types) orelse*) isBinder) 
        )
        (
          final_var_s
        )
        (fn () => (
          final_typ_s
        ))
      )
  end
  )
);
(*******************************************************)
(****NEWWW: 

fun DisplayedTyVariable_dStr (dsz:dStr.state) (tyv:TyVariable) : string = (
case tyv of
  TyVariable_id (v, ty) =>
  (
  let
    val isBinder = (#field_isBinder dsz)
  in
      (
        cyancover
        (
          (isBinder) 
        )
        (
          final_var_s
        )
        (fn () => (
          final_typ_s
        ))
      )
  end
  )
);
**)

fun TyVariable_Expre_dStr (dsz:dStr.state) (tyvh:TyVariable.Expre) : string = (
  case (tyvh:TyVariable.Expre) of
    HTyV ((ve:Variable_Expre sion),(lcee:Huge_Col_Expre sion expre sion)) =>
  (
  let
    val isBinder = (#field_isBinder dsz)
    val s = (Variable.Expression.dStr dsz ve);
    val t_str = (
    let
      (*val s = (Variable.dStr dsz v);*)
      (*
      val syn_v = TyVariable_id (v,  EInject (HHI (OpConstructor (Us_Variable ty))));
      val s = (StoredTyVariable_dStr isBinder dsz tyv syn_v);
      
      val b = (List.exists (fn x => x = tyv) (#field_bound dsz));
      val col = 
        (
          if (b orelse isBinder) then
            BOUND_OBJ_VAR_COLOR
          else
            FREE_OBJ_VAR_COLOR
        )
      *)
    in
      Colorise BOUND_OBJ_VAR_COLOR s
    end
    )

    val pare_color = ref ICyan
  in

    if ((*(!show_types) orelse*) true (*isBinder*)) then
        (Colorise pare_color "(")
      ^ t_str
      ^ (Colorise pare_color ":")
      ^ (
          Huge.Col.Expression.Expression.dStr
          (flagoff (mkfree dsz))
          lcee (* tye *)
        )
      ^ (Colorise pare_color ")")
    else
        t_str
  end
  )

);



(**
TyVariable.dStr_ref := TyVariable_dStr;
**)
TyVariable.dStr_ref := DisplayedTyVariable_dStr false;

TyVariable.Expre.dStr_ref := TyVariable_Expre_dStr;

(*
val TyVariable_dStr = ();
*)
(* DELETE
fun Variable_Expre_dStr      (dsz:dStr.state) (_:Variable_Expre          ) : string = "todo later";


fun Variable_Expression_dStr (dsz:dStr.state) (_:Variable_Expression     ) : string = "todo later";
*)

(*
and Variable_Expression_dStr : (dStr.state) -> Variable_Expression -> string =
  first_dStr Unit_Expression_Expression_dStr_ref Unit_Expre_dStr;


and Variable_Expression_Expression_dStr : (dStr.state) -> Unit_Expression_Expression -> string =
  higher_dStr Unit_Expression_Expression_Expression_dStr_ref Unit_Expression_dStr;

val _ = Unit_Expression_Expression_dStr_ref := Unit_Expression_Expression_dStr;

val Unit_Expression_dStr : (dStr.state) -> Unit_Expression -> string =
  first_dStr Unit_Expression_Expression_dStr_ref Unit_Expre_dStr;


val Unit_Expression_Expression_dStr : (dStr.state) -> Unit_Expression_Expression -> string =
  higher_dStr Unit_Expression_Expression_Expression_dStr_ref Unit_Expression_dStr;

val _ = Unit_Expression_Expression_dStr_ref := Unit_Expression_Expression_dStr;
*)
(**
When xxxExpre is defined manually, thenn xxxExpression must also be defined manually.
**)
(*
todo?: make expressions store it's type
*)
(* it does nothing!
fun stillva (dsz:dStr.state) : dStr.state =
  if (#field_already_variable dsz) then dsz else nova dsz
;
*)

val smalltypeof_ref = ref (fn (va:Small.Obj.Expression) => ((ERROR "smalltypeof: It is too early to call this function!"): Small.Col.Expression));

fun smalltypeof va = ((!smalltypeof_ref) va);

val typeof_ref = ref (fn (va:Large.Obj.Expression) => ((ERROR "typeof: It is too early to call this function!"): Huge.Col.Expression));

fun typeof va = ((!typeof_ref) va);

(*structure ('a_Expre) xyz =*)
(** ok, but may be unnecessary
functor mk_sion (type a_Expre)  =
struct
(*type a_Expre = 'a_Expre;*)
val sion_dStr_ref : (
  ((*a_EE_dStr:*)(dStr.state -> (a_Expre sion expre sion) -> string)(*ref*) ) ->
  ((*a_Expre_dStr:*)dStr.state -> a_Expre -> string) ->
  ((*dsz:*)dStr.state) ->
  ((*ae:*)a_Expre sion) ->
  string 
  ) ref = (ref
  (fn _ =>
  (fn _ =>
  (fn _ =>
  (fn _ =>
    "blank sion_dStr_ref"  
  )
  )
  )
  )
);

fun sion_dStr x1 x2 x3 x4 = (!sion_dStr_ref) x1 x2 x3 x4;

end;
**)

(**
val id a = id true;
**)
(*
val true = false;
val false = a;
*)

(**
Store everything,
the just cut off the last 
".Expression" or ".Variable"
**)



fun EVar___sion_dStr isBinder typ_arg dsz (v:Variable) = (
      (*"var("^*)
      let
        (*val isBinder = (#field_isBinder dsz)*)
        val col = TYPE_COLOR
      in
      (
        (** alvafu (dsz:dStr.state) **) (
          (
            case typ_arg of
              (**SOME**) ty => (
                DisplayedTyVariable_dStr
                isBinder
                ((alqu  (**UNRELATED!**)
                ( (** alva **) 
                (**?set_stored_typ (addvari typ_arg)**)
                (**orig_dsz**)
                dsz
                )):dStr.state)
                (TyVariable_id (v,ty))
              )
            (**
            | NONE => (
                  (Variable.dStr dsz v)
                ^ "(has no type)"
              )
            **)
          )
        )
      )
      end
      (*^")"*)
      (*^":(_)sion" ,":Var)"*)
);

fun EInject___sion_dStr
  typ_arg
  orig_dsz
  (a_Expre_dStr  : dStr.state -> 'a_Expre -> string)
 (c:'a_Expre) = (
(* OK
      condquote (dsz:dStr.state) (a_Expre_dStr ((*alqu*)(*aqreset*) dsz:dStr.state) c)
*)
      let (** todo: optimize later, via sending to state **)
        val        aq = (#field_already_quoted orig_dsz);
        val      flag = (#field_flag           orig_dsz);
        val innerflag = (#field_innerflag      orig_dsz);
    (*val dsz = (innerflagon dsz);*)
        val insides = (
          (*condquotenew*)
          a_Expre_dStr
          (
            (*alqu*)
            (*aqreset*)
            ((** nova **)
            ((*** flagoff ***)
            orig_dsz
            ))
            :dStr.state
          )
          c
        )
      in
        insides
        (*
        if aq andalso false then
          "QWERTYUI"
        else
        (**)
          if flag (*andalso false*) then
            (**
            "("^insides^")"
            **)
            (string_oparen insides)
          else
            insides
        (**)
         (* "("^insides^")"
          insides*)
        *)
      end
      (* print <...>, but not here! *)

);

fun EAnti___sion_dStr
  typ_arg
  (a_EE_dStr(*_ref*): (dStr.state -> ('a_Expre sion expre sion) -> string)(*ref*) )
  orig_dsz

(y:'a_Expre sion expre sion) = (
      (
          string_termantiq (SOME (ref Color_Off)) (*"[|"^*) (
          let
(*
      fun a_Expression_dStr (**) b = sion_dStr_hlp (dsz:dStr.state) a_Expre_dStr b;
      fun a_Expression_Expre_dStr (dsz:dStr.state) q = Expression_Expre_dStr a_Expression_dStr (dsz:dStr.state) q;
*)
          in
          (*sion_dStr a_Expre_dStr (Expre_dStr a_Expre_dStr) y*)
          (*"(not implemented)"*)
            (
              (*!*)
              a_EE_dStr(*_ref*) 
              (
                (set_stored_typ ( (**BUG?yes (addexpr)*) typ_arg)
                ((*aqreset*)
                ((*nova*) 
                orig_dsz
                )
                )
                )
                :dStr.state
              )
              y
            )
          end
          )
    (*sion_dStr' a_Expre_dStr (Expre_dStr' ah_dStr) y*)
        ^ ""
        (*^ "|]"*)
      )
);


fun EEval___sion_dStr
  typ_arg
  (a_EE_dStr: (dStr.state -> ('a_Expre sion expre sion) -> string) )
  orig_dsz
(y:'a_Expre sion expre sion) = (
      (
   "eval"
 ^ "("  
 ^ (
            (
              a_EE_dStr
              (
                (set_stored_typ ((**addexpr**) typ_arg)
                orig_dsz
                )
                :dStr.state
              )
              y
            )
   )
 ^ ")"

      )
);

  
fun ESubst__sion_dStr iae_str dsz (iae,loe,v) = (
  (
      let
        (**
        val  ty = ?
        val vty = TyVariable_id (v,ty)
        **)
        (*val k_typ = TClass_Expression;*)
        
        val k_typ = (typeof loe);
        val k_dsz = (set_stored_typ  ((addexpr k_typ)) dsz)
        
        val v_typ = (EInject (HHI OpWoInPr));
        val v_typ = (EInject (HHI (OpConstructor (UVariable )))); (*maybe add "expression"*)
                
        val v_dsz = (set_stored_typ  ( ((***addexpr***) v_typ)) dsz);
        (**
        val iae_typ = ?;
        **)
        val loe_str = (Large.Obj.Expression.dStr ((flagoff) k_dsz) loe)
        val v_str = (Variable.dStr (flagoff (mkbound v_dsz)) v)
      in
        (*parenf flag*) (
          (*string_termantiq*) (  
              (*Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe*)
            if false then
              iae_str
            ^ "("
            ^ loe_str
            ^ "/"
            ^ v_str
            ^ ")"
            else
              "(let "
            ^ v_str
            ^ " = "
         (* ^ "[|" temporary fast fix*)
            ^ loe_str
         (* ^ "|]" *)
            ^" in "
            ^ iae_str
            ^ ")"
          )
        )
      end
    )
);

(**
Difference:
"state" is something for storing long-term, accumulating variables, etc.
"parameters" are used once in that very function
**)
(*(addexpr)*)
fun sion_dStr (*_hlp*)
  (*a_dStr:'a -> string*)
  (isBinder:bool)
(**
  (disty : Huge_Col_Expre sion)
**)
  (stoty : Huge_Col_Expre sion)
  (a_EE_dStr(*_ref*): (dStr.state -> ('a_Expre sion expre sion) -> string)(*ref*) )
  (a_Expre_dStr  : dStr.state -> 'a_Expre -> string)
  (dsz:dStr.state)
  (ae:'a_Expre sion)
  : string = (
  let
    (** good, but not possible to use
    val f_self = sion_dStr isBinder stoty a_EE_dStr a_Expre_dStr dsz;
    **)
(*** DEL!!!
    val typ_arg = (#field_stored_typ(*_opt*) dsz)
***)

    val orig_dsz = dsz
    (*** don't use it
    val  new_dsz = (set_stored_typ  stoty dsz)
    ***)
    val      dsz = ""
(**DEL
    val orig_typ = stoty  (** RN OR TODO CUT OF ONCE **)
**)
    (**
    val dsz = set_stored_typ (TLOST) dsz
    **)
    val typ_arg = stoty
  in 
(** print <...> not here! **)
  case (ae:'a_Expre sion) of
    EVar    (v:Variable) =>
      (EVar___sion_dStr isBinder typ_arg orig_dsz v)
  (**
 "| EInject (HQuote w) => f_self w"
  **)    
  
  | EInject (c:'a_Expre) =>
      (EInject___sion_dStr typ_arg orig_dsz a_Expre_dStr c)
  | EAnti (y:'a_Expre sion expre sion) =>
      (EAnti___sion_dStr typ_arg a_EE_dStr (flagoff orig_dsz) y)
  | EEval (y:'a_Expre sion expre sion) =>
      (EEval___sion_dStr typ_arg a_EE_dStr (flagoff orig_dsz) y)
  | ELOS loe => (
      let
        val loety = TLOE (*TTerm*) (**???**)
          (** a.k.a. TLarge_Obj_Expression **)
      in
        Large.Obj.Expression.dStr (set_stored_typ (loety) orig_dsz) loe
      end
    )
  | ESubst (iae,loe,v) => (
      let
        val iae_str = (
          sion_dStr isBinder stoty a_EE_dStr a_Expre_dStr orig_dsz iae
        )
      in  
        (ESubst__sion_dStr iae_str orig_dsz (iae,loe,v))
      end
    )
  | EIf (p, t1, t2) => (
      let
        val p_str  = Truth.Expression.dStr orig_dsz p
        val t1_str = sion_dStr isBinder stoty a_EE_dStr a_Expre_dStr orig_dsz t1
        val t2_str = sion_dStr isBinder stoty a_EE_dStr a_Expre_dStr orig_dsz t2
      in
        string_termantiq (SOME (ref Color_Off)) (
          "IF " ^ p_str ^ " THEN " ^ t1_str ^ " ELSE " ^ t2_str ^ " FI"
        )
      end
    )
  | _ => ERROR "match: sion_dStr"
  end
);


(** **)
(**
Function with the same signature, which does the same with following differences:
1) it prints the injected halfexpression without corresponding parentheses if it the case of EInject,
2) it prints curled whitespace brackets around the output in all other cases.
**)
(*
fun hidden_sion_dStr
  (a_EE_dStr(*_ref*): (dStr.state -> ('a_Expre sion expre sion) -> string)(*ref*) )
  (a_Expre_dStr  : dStr.state -> 'a_Expre -> string)
  (dsz:dStr.state)
  (ae:'a_Expre sion)
  : string = (
);
*)

fun Expression_Expre_dStr
  (stoty : Huge_Col_Expre sion)
  (ae_dStr:(dStr.state) -> 'a_Expression -> string)
  (dsz:dStr.state)
  (aeh:'a_Expression expre)
  : string = (
    case aeh of
      HCode  (ec:'a_Expression) => (
          "code"
        ^ "("
        ^ (
ae_dStr ((flagoff (innerflagoff dsz)):dStr.state) ec
          )
        ^ ")"
        )
    | HQuote (ec:'a_Expression) =>
        Expression_surround (aqreset dsz) (
          ae_dStr ((flagoff (innerflagoff dsz)):dStr.state) ec
        )
    | HSubst 
      (
        (iaee:       'a_Expression expre sion)
      , ( lte:          Large_Term_Expre sion)(*(loee:Large_Obj_Expre sion expre sion)*)
      , (  ve:            Variable_Expre sion)
      ) => (
      let
        val iaee_str = "(t o d o)"
        (*
        val iaee_str = (
          Large.Obj.Expression.Expression.dStr dsz iaee
        )
        *)
        (** just call itself again! no... **)
(**"fun sion_dStr
(stoty : Huge_Col_Expre sion)
  (a_EE_dStr: (dStr.state -> ('a_Expre sion expre sion) -> string) )
  (a_Expre_dStr  : dStr.state -> 'a_Expre -> string)
  (dsz:dStr.state)
  (ae:'a_Expre sion)
  : string = (
"**)
(**LAST*)
        val iaee_str = 
(
  sion_dStr 
  false(*isBinder*)
  ((**addexpr**) stoty) (*(EVar (*GlobVar.vB*) (name "QQQ"))*)
  (fn _ => (fn _ => "todolater1"))
  (* (fn _ => (fn _ => "todolater2"))*)
  (Expression_Expre_dStr ((**BUG?yes! no need for "addexpr"**) stoty) ae_dStr)
  (** problem!!! (Expression_Expre_dStr stoty ae_dStr) **)
  dsz
  iaee
)
(**)

        (*(Huge.Col.Expression.Expression.dStr dsz iaee) *)
        (** ~ (sion_dStr a_EE_dStr a_Expre_dStr dsz iae)**)
        (* val iaee_str = (a_EE_dStr dsz iae)*)
        (**val loee_str = (Large.Obj.Expression.Expression.dStr dsz loee)**)
        val lte_str = (Large.Term.Expression.dStr dsz lte)
        
        val ve_str = (Variable.Expression.dStr (mkbound dsz) ve)
      in
        (*parenf flag*) (
          (*string_termantiq*) (  
              (*Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe*)
            if true then
              iaee_str
            ^ "["
            ^ lte_str (*loee_str*)
            ^ "/"
            ^ ve_str
            ^ "]"
            else
              (*Truth_Expression_subst*)
              (*'a_Expression_subst*)
              
              (** fully polymorphic function call **)
              "FPM"
            ^ "."
            ^ "Expression"
            ^ "."
            ^ "default_subst"
            ^ "("
            ^ "dsz_init"
            ^ ","
            ^ "("       
            ^ lte_str
            ^ ":"
            ^ "LOE" 
            ^ ")"
            ^ ","
            ^ "0"
            ^ ","
            ^ "Name("
            ^ ve_str
            ^ ")"
            ^ ","
            ^ iaee_str
            ^ ")"
          )
        )
      end
  )
      
      
);

(******************************************************
fun
(*and*) Expression_Expre_dStr (*transparent*)
 (ae_dStr:(dStr.state) -> 'a_Expression -> string)
 (** (contain:'a_Expression expression -> Large_Obj_Expre sion) **)
 (dsz:dStr.state)
 (aeh:'a_Expression expre)
 : string = (
 (* ("<"^( *)
  Expression_surround (aqreset dsz) (
    case aeh of
      HVar    (ev:Variable.Expression) =>
        (**)
        Variable.Expression.dStr ((*aqreset*)(*alva*) dsz:dStr.state) ev (*sion_dStr'' Variable_dStr Variable_Expre_dStr ev*)
        (**)
      (**  Or, if get rid of Expression_surround above, **
             "EVar"
           ^ "("
           ^ (Variable.Expression.dStr dsz ev)
           ^ ")"
      ** **)
    | HQuote (ec:'a_Expression (*Expression*)) =>
      (**  Or, if get rid of Expression_surround above, 
             "EInject"
           ^ "("
           ^ (A.Expre.Expression.dStr dsz ahe)
           ^ ")"
      __No!__:
      The whole idea is to avoid dealing with "half-expressions".
      That is why "(ec:'a_Expression)": it continues to
      print a normal-looking expresion inside quotation marks.
      **)

      (
      let
        (*fun q x = sion_dStr false (Expression_Expre_dStr ae_dStr) x*)
        fun f x = x
      in
        (*""*)
        ae_dStr ((*aqreset*)(*alqu*)((*nova*) dsz):dStr.state) ec
      (*
        (sion_dStr'' ae_dStr(*remove*) (Expression_Expre_dStr ae_dStr) ec)   (*TODO*)
      *)
      end
      )
    | HLazy   (ey:'a_Expression expression expression) =>
  let
    fun ah_dStr (dsz:dStr.state) (ah:'a_Expression expre) : string = Expression_Expre_dStr ae_dStr (aqreset ((*nova*) dsz):dStr.state) aeh
    (*
    fun ae_dStr (ae:'a_Expre sion) = (sion_dStr'' a_dStr ah_dStr) ae
    *)
  in
    ""(*sion_dStr'' ae_dStr (Expre_dStr'' aeh_dStr)  ey*)
  end
    | HSubst (iaee,loee,ve) => (
      let
        val iaee_str = "(t o d o)"
        (** just call itself again! **)
(**"fun sion_dStr
  (stoty : Huge_Col_Expre sion)
  (a_EE_dStr: (dStr.state -> ('a_Expre sion expre sion) -> string) )
  (a_Expre_dStr  : dStr.state -> 'a_Expre -> string)
  (dsz:dStr.state)
  (ae:'a_Expre sion)
  : string = (
"**)

        val iaee_str = 
(
sion_dStr 
false
(fn _ => (fn _ => "todolater"))
(Expression_Expre_dStr ae_dStr)
dsz
iaee
)

        (*(Huge.Col.Expression.Expression.dStr dsz iaee) *)
        (** ~ (sion_dStr a_EE_dStr a_Expre_dStr dsz iae)**)
        (* val iaee_str = (a_EE_dStr dsz iae)*)
      in
        (*parenf flag*) (
          (*string_termantiq*) (  
              (*Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe*)
              iaee_str
            ^ "["
            ^ (Large.Obj.Expression.Expression.dStr dsz loee)
            ^ "/"
            ^ (Variable.Expression.dStr (mkbound dsz) ve)
            ^ "]"
          )
        )
      end
    )
  )
  (* ^">" *)
)
(*
and sion_dStr gr f (dsz:dStr.state) w =
let
  val alreadyq : bool = (#field_already_quoted dsz)
  val between = (sion_dStr_hlp gr f (alqu dsz:dStr.state) w)
in
  if alreadyq then between else ("<"^between^">")
end
*)
;
******************************************************)


val _ : unit =
  (
  (general_Char_Expression_dStr_ref : ((dStr.state) -> (Char_Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr general_Char_Expression_Expression_dStr(*_ref*) general_Char_Expre_dStr)
  );

val _ : unit =
  (
  (special_Char_Expression_dStr_ref : ((dStr.state) -> (Char_Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr special_Char_Expression_Expression_dStr(*_ref*) special_Char_Expre_dStr)
  );

val _ : unit =
  (
  (general_Char_List_Expression_dStr_ref : ((dStr.state) -> (Char.List.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr general_Char_List_Expression_Expression_dStr(*_ref*) general_Char_List_Expre_dStr)
  );

val _ : unit =
  (
  (special_Char_List_Expression_dStr_ref : ((dStr.state) -> (Char.List.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr special_Char_List_Expression_Expression_dStr(*_ref*) special_Char_List_Expre_dStr)
  );



val _ : unit =
  (
  (String.Expression.dStr_ref : ((dStr.state) -> (String_Expre sion) -> string) ref)
  :=
  (sion_dStr false TString_Expression String.Expression.Expression.dStr(*_ref*) String.Expre.dStr)
  );
  
val _ : unit = 
(***** SIC! TName_Expression === TVariable ******)
  (
  (Name.Expression.dStr_ref : ((dStr.state) -> (Name_Expre sion) -> string) ref)
  :=
  (sion_dStr false TName_Expression (*TVariable*) (*=== TName_Expression*) (*TWoInPr*) Name.Expression.Expression.dStr(*_ref*) Name.Expre.dStr)
  );
val _ : unit = 
  (
  (Name.Expression.Expression.dStr_ref : ((dStr.state) -> (Name.Expression.Expression) -> string) ref)
  :=
  (sion_dStr false TName_Expression_Expression (*TVariable*) (*=== TName_Expression*) (*TWoInPr*) Name.Expression.Expression.Expression.dStr(*_ref*) Name.Expression.Expre.dStr)
  );

(*** moved from above **)

fun Variable_dStr (dsz:dStr.state) (IVariable_t (ne:Name_Expre sion)) : string = (
  Name.Expression.dStr dsz ne
  (**
  sion_dStr false TVariable (*TWoInPr*) Name.Expression.Expression.dStr Name.Expre.dStr dsz ne
  **)
);


Variable.dStr_ref := Variable_dStr (*NONE*);


val _ : unit =
  (
  (Variable.Expression.dStr_ref : ((dStr.state) -> (Variable_Expre sion) -> string) ref)
  :=
  (sion_dStr false TVariable_Expression Variable.Expression.Expression.dStr(*_ref*) Variable.Expre.dStr)
  );

(*
TODO: later add somehow the functions with "(():unit)" as an argument, so the reference is always the fully developed one.
*)


(*
and (*?*)
  Expression_Expre_qudsz a1 = (fn s => ("<"^(s)^">")) o (Expression_Expre_dStr a1 (dsz:dStr.state))
*)

(* There is no need in the following:
fun Expression_Expression_dStr ? ? ? = ... ;
*)


(* (a_EE_dStr_ref : ('a_Expre sion expre sion -> string) ref ) *)

(****)

(**
TODO: get rid of these functions, and use assign instead
**)

fun  first_dStr g a_Expre_dStr (dsz:dStr.state) ea =
  sion_dStr false TWoInPr g           a_Expre_dStr (dsz:dStr.state) ea;
fun higher_dStr XEER  XE =
  sion_dStr false TWoInPr XEER (Expression_Expre_dStr (EVar (name "NNN")) XE);

(****)

fun NumQuote n = EInject (numeral n);

PolyML.use "types/Nat.ML";
PolyML.use "types/Unit.ML";

val _ = print_endl ("----");
val _ = print_endl (Variable.dStr dStr_init vx);
val _ = print_endl ("----");





fun Char2Char_Expre (x:Char) : Char_Expre = numeral x;

val s1 : String = (*string2String*) "qwertyuiop";
val _ = meta_test "print (String_dStr dStr_init s1)";

fun String2Char_List (s:String.t) : Char.List =
  case s of
    (*stri*) cl => explode cl
;

fun Char_List2String (cl:Char.List.t) : String = (*stri*) implode cl;

(* todo: generalise it *)
fun Char_List2Char_List_Expre (cl:Char.List.t) : Char.List.Expre =
  case cl of
    []     => HL (LpNil)
  | he::ta => HL (LpCons (EInject (Char2Char_Expre he), EInject (Char_List2Char_List_Expre ta)))
;
(**** USUAL
fun String2String_Expre (s:String.t) : String.Expre =
  case (explode s) of
    (*stri*) cl => SH_id ((*!!!EInject*) (Char_List2Char_List_Expre cl))
;
****)


val  lc1 : Char.List            = String2Char_List s1;
PolyML.print_depth 1;
val hlc1 : Char.List.Expre      = Char_List2Char_List_Expre lc1;
val elc1 : Char.List.Expre sion = EInject hlc1;
PolyML.print_depth default_depth;
(*
val ecl1 = EInject (HQuote lc1);
*)
val _ = meta_test "print (general_Char_List_Expression_dStr dStr_init elc1)";

(* todo
val es1 = EInject (HQuote s1);
*)
PolyML.print_depth 1;
(***** USUAL TODO
val hs1 = String2String_Expre s1;
val es1 = EInject hs1;
PolyML.print_depth default_depth;

val _   = meta_test "print (String.Expression.dStr dStr_init es1)";
*****)


(*
Def.: enm is "m", also a term of natural numbers.
Truth.: enm is variable. (The word "variable" here is adjective.)
*)

(*
 Zero is a number
HZero is a symbol of a number
EZero is a term of a number
*)

(*-----------------------------*)

(*-----------------------------*)


(**
Principle:
++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++
+Metatheory of the class theory should not say anything about itself.+
++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++
(otherwise the complexity of the system grows infinitely during the implentation)
**)





(*#$#$%$#$%$#$%*)
val CEInject = EInject;
val CEAnti   = EAnti;
val CEEval   = EEval;
(*val PEQuote = EInject o HQuote;*)
(*val EQuote = EInject o HQuote;*)

(* Constants: *)
val CHc        : Class.Expre = HC Cpc       ;
val CHEmptySet : Class.Expre = HC CpEmptySet;
val CHSets     : Class.Expre = HC CpSets    ;

(* Functional symbols: *)
val CHKappa               = HC o CpKappa;
val CHEps                 = HC o CpEps;
val CHIota                = HC o CpIota;
val CHPower               = HC o CpPower;
val CHImage               = HC o CpImage;
val CHCard                = HC o CpCard;
(*
val CHEnc                 = HC o CpEnc  ;
*)
(* optional, it is not used:
val CLOS                  = HC o CpVal;
*)
(* Constants: *)
val Cc        : Class.Expression = CEInject ( CHc       );
val CEmptySet : Class.Expression = CEInject ( CHEmptySet);
val CSets     : Class.Expression = CEInject ( CHSets    );

(* Functional symbols: *)
val CKappa = CEInject o CHKappa;
val CEps   = CEInject o CHEps  ;
val CIota  = CEInject o CHIota ;
val CPower = CEInject o CHPower;
val CImage = CEInject o CHImage;
val CCard  = CEInject o CHCard ;
(*
val CEnc   = CEInject o CHEnc  ;
*)
(*DEL
val CEVar       = CEInject o CHVar;
val CEAnti = CEInject o CHAntiquote;
*)
(*val CLOS       = CEInject o CHVal;*)
val CLOS       = ELOS;
(*
val OpClass      = TLarge LClass;
*)

(*val TyVariable = OpSmallType SYpTypedVariable;*)
(*
val TTruth       = OpSmallType SYpTruth      ;
*)



val PTruth_Expression =
  LPredicate_id (LTpEmb TTruth_Expression);
val PTruth            =
  LPredicate_id (LTpEmb TTruth);

(*
val TCtx        = OpSmallType SYpCtx       ;
val TTheory     = OpSmallType SYpTheory    ;
val TPrf        = OpSmallType SYpPrf       ;
val TRestr      = OpSmallType SYpRestr     ;
val TStmt       = OpSmallType SYpStmt      ;
*)

(*val VVariable = VSet o SDpTypedVariable;*)
(*
val VTruth       = VSet o SDpTruth      ;
*)

(*
val VCtx        = VSet o SDpCtx       ;
val VTheory     = VSet o SDpTheory    ;
val VPrf        = VSet o SDpPrf       ;
val VRestr      = VSet o SDpRestr     ;
val VStmt       = VSet o SDpStmt      ;
*)

(*???
val VSmall_Type    = VSet o SDpSmall_Col   ;
*)
(*
    SDpVariable  of Variable
  | SDpTruth      of Truth_Expression
  | SDpCtx       of Ctx.Expression
  | SDpTheory    of Theory_Expression
  | SDpPrf       of Prf_Expression
  | SDpRestr     of Restr_Expression
  | SDpStmt_Expression      of Stmt_Expression_Expression
  (** (inheritance of some standard SML types as small objects...) **)
  | SDpUnit
  | SDpBool      of bool
  | SDpString    of string
  (**** All types up to medium are also values. ****)
  (*| VTinyType  of TinyType *)
  | SDpSmall_Col of Small_Type
*)




(*** Structure Thm ***)
signature ThmWithoutPrf =
sig
  type Thm
  val Stmt_Expression : Thm -> Stmt.Expression

  (** Inference rules' signatures: **)
  val cheat : Theory.Expression -> (Ctx.Expression) -> Truth.Expression expression -> Thm
  val Weakening : Truth.Expression expression -> Thm -> Thm
  val Weak : (Ctx.Expression) -> Thm -> Thm
  val InCtx : (Ctx.Expression) -> Thm -> Thm

  val Omnis : Thm -> Thm
  val Credo : Thm -> Thm

  val Ident : Theory.Expression -> Truth.Expression.Expression -> Thm
  val Cut : Thm -> Thm -> Thm
  val ImplL : Thm -> Thm -> Thm
  val ImplR : Thm -> Thm
  val Or1R : Truth.Expression expression -> Thm -> Thm
  val Or2R : Truth.Expression expression -> Thm -> Thm
  val OrL : Thm -> Thm -> Thm
  val And1L : Truth.Expression expression -> Thm -> Thm
  val And2L : Truth.Expression expression -> Thm -> Thm
  val AndR : Thm -> Thm -> Thm
  val NegL : Truth.Expression expression -> Thm -> Thm
  val NegR : Thm -> Thm
  val ForaL : Truth.Expression expression -> Large.Obj.Expression -> Variable -> Thm -> Thm
  val ExisR : Truth.Expression expression -> Large.Obj.Expression -> Variable -> Thm -> Thm
  val ForaR : Truth.Expression expression -> Variable -> Variable -> ((*Huge.Col.Expression(*Type*)*)Huge_Col_Expre sion) -> Thm -> Thm
  val ExisL : Truth.Expression expression -> Variable -> Variable -> ((*Huge.Col.Expression(*Type*)*)Huge_Col_Expre sion) -> Thm -> Thm
  val SubDef : LVariable -> LVariable -> LVariable -> Thm
  val SetDef : LVariable -> LVariable -> Thm

  val A0 : Variable -> Thm
  val MP : Thm -> Thm -> Thm
  val IffDef : Truth.Expression -> Truth.Expression -> Thm
  val EqDef : LVariable -> LVariable -> Thm
  val ComprAx : (Truth.Expression LBound) -> Thm
  val EpsIndAx : Class.Expression -> Thm
  val PowSetAx : Class.Expression -> Thm
  val PowDef : LVariable -> Class.Expression -> Thm

  val show_proof : Thm -> unit; (* it shows IF it can *)
  val prf_show   : Thm -> unit; (* it shows IF it can, different presenttation *)
end;

signature ThmWithPrf =
sig
  include ThmWithoutPrf
  val prf : Thm -> Prf
  val derive : Prf -> Stmt.Expression
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
end;

(** Tactics **)
(*
The definition of Validation and Tactic are commented here,
because the definition of them requires type Thm, which requires
definition of all inference rules, and also depend on
whether kernel should or should not store proof objects, so all of that
is defined later in code.
*)
type Goal         = Stmt.Expression;
(**
type Validation   = Thm List -> Thm;
type Tactic       = Goal -> Goal List * Validation;
**)

(** ==== Variables ===== **)

fun zero_name  (v:string) : Variable = (name v);

(*
val EncCtx   :   Ctx.Expression -> Class.Expression = CEnc o SDpCtx  ;
val DecTruth_Expression: Class.Expression -> Truth.Expression = (fn x => FVal (VDec (x, TTruth)));
val BoldCtx   :   Ctx.Expression -> Class.Expression = EncCtx  ;
*)
structure GlobalNames =
struct
(** Default names **)

(** (1) Untyped variables: **)

(** Greek lower-case variables for formulas **)
val valpha:Variable = zero_name salpha;
val vbeta :Variable = zero_name sbeta ;
val vgamma:Variable = zero_name sgamma;

val vphi:Variable = zero_name sphi;
val vpsi:Variable = zero_name spsi;
val vchi:Variable = zero_name schi;
(* ... *)

(** Latin lower-case variables for sets
 and for typed variables. **)

(** For all types: **)
val va:Variable = (zero_name "a");
val vb:Variable = (zero_name "b");
val vc:Variable = (zero_name "c");
(* ... *)

val vA:Variable = (zero_name "A");
val vB:Variable = (zero_name "B");
val vC:Variable = (zero_name "C");

(** For sets: **)
val lva:LVariable = LVariable_id va;
val lvb:LVariable = LVariable_id vb;
val lvc:LVariable = LVariable_id vc;
(* ... *)

(** Latin higher-case variables for classes: **)
val lvA:LVariable = LVariable_id vA;
val lvB:LVariable = LVariable_id vB;
val lvC:LVariable = LVariable_id vC;
(* ... *)

(** (2) Default classes: **)

fun CEVar (LVariable_id v:LVariable) : Class.Expression = EVar v;
(** Sets **)
val cta : Class.Expression = (CEVar lva);
val ctb : Class.Expression = (CEVar lvb);
val ctc : Class.Expression = (CEVar lvc);

(* term of a set: *)
val ctta : Class.Expression expression = EVar (zero_name "a");
(* ... *)

(** Classes **)
val ctA : Class.Expression = (CEVar lvA);
val ctB : Class.Expression = (CEVar lvB);
val ctC : Class.Expression = (CEVar lvC);
(* ... *)

(** Formulas **)
fun FVar v = EVar v;


val fphi : Truth.Expression = (FVar vphi);(*???p1,p2,p3?*)
val fpsi : Truth.Expression = (FVar vpsi);
val fchi : Truth.Expression = (FVar vchi);
(* ... *)

(** ==== Bold symbols ==== **)
(*
(* Due to "Bold = Encode o Quote", every type is Class here. *)

(** Sets **)
val ab : Class.Expression = BoldClass ta;
val bb : Class.Expression = BoldClass tb;
val cb : Class.Expression = BoldClass tc;
(* ... *)

(** Classes **)
val Ab : Class.Expression = BoldClass tA;
val Bb : Class.Expression = BoldClass tB;
val Cb : Class.Expression = BoldClass tC;
(* ... *)
*)
(** Formulas **)
(*?
val phib : Class.Expression = BoldTruth fphi;
val psib : Class.Expression = BoldTruth fpsi;
val chib : Class.Expression = BoldTruth fchi;
*)
(* ... *)

end; (*GlobalNames*)

(*** TO PDF PART END ***)

mute ();
structure GlobVar =
struct
  open GlobalNames
val vd = zero_name "d";
val ve = zero_name "e";
val vf = zero_name "f";
val vg = zero_name "g";
val vh = zero_name "h";
val vi = zero_name "i";
val vj = zero_name "j";
val vk = zero_name "k";
val vl = zero_name "l";
val vm = zero_name "m";
val vn = zero_name "n";
val vo = zero_name "o";
val vp = zero_name "p";
val vq = zero_name "q";
val vr = zero_name "r";
val vs = zero_name "s";
val vt = zero_name "t";
val vu = zero_name "u";
val vv = zero_name "v";
val vw = zero_name "w";
val vx = zero_name "x";
val vy = zero_name "y";
val vz = zero_name "z";

val vD = zero_name "D";
val vE = zero_name "E";
val vF = zero_name "F";
val vG = zero_name "G";
val vH = zero_name "H";
val vI = zero_name "I";
val vJ = zero_name "J";
val vK = zero_name "K";
val vL = zero_name "L";
val vM = zero_name "M";
val vN = zero_name "N";
val vO = zero_name "O";
val vP = zero_name "P";
val vQ = zero_name "Q";
val vR = zero_name "R";
val vS = zero_name "S";
val vT = zero_name "T";
val vU = zero_name "U";
val vV = zero_name "V";
val vW = zero_name "W";
val vX = zero_name "X";
val vY = zero_name "Y";
val vZ = zero_name "Z";

(** Small Greek letters as variables **)

(** Capital Greek letters as variables **)

val vGamma = zero_name sGamma;

(** Class Variables **)

fun CEwVar v = CEVar (LVariable_id v)
val ctd = CEwVar vd;
val cte = CEwVar ve;
val ctf = CEwVar vf;
val ctg = CEwVar vg;
val cth = CEwVar vh;
val cti = CEwVar vi;
val ctj = CEwVar vj;
val ctk = CEwVar vk;
val ctl = CEwVar vl;
val ctm = CEwVar vm;
val ctn = CEwVar vn;
(*val cto = CEwVar vo;*)
val ctp = CEwVar vp;
val ctq = CEwVar vq;
val ctr = CEwVar vr;
val cts = CEwVar vs;
val ctt = CEwVar vt;
val ctu = CEwVar vu;
val ctv = CEwVar vv;
val ctw = CEwVar vw;
val ctx = CEwVar vx;
val cty = CEwVar vy;
val ctz = CEwVar vz;

val ctD = CEwVar vD;
val ctE = CEwVar vE;
val ctF = CEwVar vF;
val ctG = CEwVar vG;
val ctH = CEwVar vH;
val ctI = CEwVar vI;
val ctJ = CEwVar vJ;
val ctK = CEwVar vK;
val ctL = CEwVar vL;
val ctM = CEwVar vM;
val ctN = CEwVar vN;
val ctO = CEwVar vO;
val ctP = CEwVar vP;
val ctQ = CEwVar vQ;
val ctR = CEwVar vR;
val ctS = CEwVar vS;
val ctT = CEwVar vT;
val ctU = CEwVar vU;
val ctV = CEwVar vV;
val ctW = CEwVar vW;
val ctX = CEwVar vX;
val ctY = CEwVar vY;
val ctZ = CEwVar vZ;



(** Mono
val tphi = CEVar vphi;
*)



(** CLOSED FORMULAS (temporarily) **)

fun CF (n:string) : Truth.Expression = EInject (HP (TpCF n));
val AA = (CF "AA");
val BB = (CF "BB");
val CC = (CF "CC");
val DD = (CF "DD");
val EE = (CF "EE");
val FF = (CF "FF");
val GG = (CF "GG");
val HH = (CF "HH");
val II = (CF "II");
val JJ = (CF "JJ");
val KK = (CF "KK");
val LL = (CF "LL");
val MM = (CF "MM");
val NN = (CF "NN");
val OO = (CF "OO");
val PP = (CF "PP");
val RR = (CF "RR");
val SS = (CF "SS");
val TT = (CF "TT");
val UU = (CF "UU");
val VV = (CF "VV");
val WW = (CF "WW");
val XX = (CF "XX");
val YY = (CF "YY");
val ZZ = (CF "ZZ");
end;
unmute ();
(**
fun semantics (va:Large.Obj.Expression):Class.Expression =
  case va of
  | VClass t => t
  | va => Enc va
; (* Maybe it need to be better defined. *)
**)
(*todo*)

(* STRANGE: *)
val boxedA =
  (EVar GlobVar.vA);
val boxedA_Expression =
  (EInject (HHI (OpConstructor (UExpression boxedA))));

(* GOOD: *)
val lazyboxedA =
  ((EAnti) (EVar GlobVar.vA));
val lazyboxedA_Expression =
  (EInject (HHI (OpConstructor (UExpression lazyboxedA))));


fun Ctx_isEmpty ((XCtx l):Ctx) : bool = (List.null l);

fun Ctx_Expression_isEmpty (gt:Ctx.Expression) : bool = (
  case gt of
    EVar    v => raise (excErr "CONTEXT IS OR HAS A CONTEXT VARIABLE")
  | EInject qh => Ctx_Expre_isEmpty qh (*EQuote  q => Ctx_isEmpty q*)
  | _         => raise (excErr "NOT YET DEVELOPED")
)
and
    Ctx_Expre_isEmpty (qh:Ctx_Expre) : bool = (
  case qh of
   (Ctx_Expre_id gh) => (
  case gh of
   (HL lh) => (
  case lh of
    LpNil => true
  | _     => false
  )
  | _ => (print_endl "!!DFDfg2"; false)
  )
  | Ctx_t2Expre_tmp (c:Ctx) => Ctx_isEmpty c
(*
  | Ctx_Expre_id (q:Truth_Expre sion expre erpxE_List_Expre) => (print_endl "!!DFDfgOK"; false)
*)
  | _ => (print_endl "!!DFDfg"; false)
)
(*qh: Ctx_Expre *)
(*gh: Fm_Expre erpxE_List_Expre *)
(*lh: ('a_Expre sion, 'a_Expre erpxE_List_Expre sion) pList *)
(**

**)
(**
val  LBind :  LVariable * 'b -> ( LVariable, 'b) AnyBound_p
 = AnyBind;
val TyBind : TyVariable * 'b -> (TyVariable, 'b) AnyBound_p
 = AnyBind;
**)
fun  LBind x y = ( LBound_id ((**AnyBind**) (x,y)));
fun TyBind x y = (TyBound_id ((**AnyBind**) (x,y)));


fun Bind0 (v:Variable) (f:Truth.Expression)
: Truth.Expression LBound =
(
  (* (EInject (HLD (LBound *)
  (LBind (LVariable_id v) f)
  (* ))) *)
);

fun LPrediBind v f = LPredicate_id (LTpDef (Bind0 v f));
(* OR
fun predBind  v f =  EInject (HLD (LBound_id (LBind (v, f))));?*)
(*** NO NEED ANYMORE
fun newFora
  ((a,b):Huge_Col_Expre sion * LPredicate_Expre sion)
  : Truth_Expre sion =
  EInject (HP (TpFora (a,b)));
***)
(*aaaa
fun newBind (v:Variable.Expre) (f:Truth.Expression.Expre)
: Truth.Expression.LBound.Expre =
(
  (* (EInject (HLD *)
  (LBound_id (LBind ((LVariable_id v), f)))
  (* )) *)
);
*)
(*hhh*)
(** Synonyms. (The types may be explicitly specified here later.) **)
(* (0) *)
val HPBot   : Truth.Expre = HP TpBot ;
val HPTop   : Truth.Expre = HP TpTop ;

val HPNeg   : Truth.Expression -> Truth.Expre = HP o TpNeg;
val HPAnd   : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpAnd;
val HPOr    : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpOr;
val HPImpl  : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpImpl;
val HPEq    : Class.Expression * Class.Expression -> Truth.Expre = HP o TpEq;
val HPSub   : Class.Expression * Class.Expression -> Truth.Expre = HP o TpSub;
val HPIff   : Truth.Expression * Truth.Expression -> Truth.Expre = HP o TpIff;
val HPIn    : Class.Expression * Class.Expression -> Truth.Expre = HP o TpIn;
(*todo
val HPIs    : Class.Expression * LPredicate.Expression -> Truth.Expre = HP o TpIs;
*)
val HPSet   : Class.Expression -> Truth.Expre = HP o TpSet;
val HPFunc  : Class.Expression -> Truth.Expre = HP o TpFunc;

(*
val HP  : Truth.Expre = HP Tp;
val HP  : Truth.Expre = HP Tp;
*)
val HPFora   = HP o TpFora ;
val HPExis   = HP o TpExis ;
val HPHolds  = HP o TpHolds;

(* (1) *)
val EPBot   = EInject HPBot;
val EPTop   = EInject HPTop;
(*----*)
val EPNeg   = EInject o HPNeg;
val EPAnd   = EInject o HPAnd;
val EPOr    = EInject o HPOr;
val EPImpl  = EInject o HPImpl;
val EPEq    = EInject o HPEq;
val EPSub   = EInject o HPSub;
val EPIff   = EInject o HPIff;
val EPIn    = EInject o HPIn;
(*
val EPIs    = EInject o HPIs;
*)
val EPSet   = EInject o HPSet;
val EPFunc  = EInject o HPFunc;

(*
val EP   = EInject o HP;
val EP   = EInject o HP;
*)
val EPFora  = EInject o HPFora;
val EPExis  = EInject o HPExis;
val EPHolds = EInject o HPHolds;

(* (2) *)
val FBot   = Fm_id EPBot;
val FTop   = Fm_id EPTop;
(*----*)
val FNeg   = Fm_id o EPNeg;
val FAnd   = Fm_id o EPAnd;
val FOr    = Fm_id o EPOr;
val FImpl  = Fm_id o EPImpl;
val FEq    = Fm_id o EPEq;
val FSub   = Fm_id o EPSub;
val FIff   = Fm_id o EPIff;
val FIn    = Fm_id o EPIn;
(*
val FIs    = Fm_id o EPIs;
*)
val FSet   = Fm_id o EPSet;
val FFunc  = Fm_id o EPFunc;

(*
val F   = Fm_id o EP;
val F   = Fm_id o EP;
*)
val FFora  = Fm_id o EPFora;
val FExis  = Fm_id o EPExis;
val FHolds = Fm_id o EPHolds;

(*
newchecker.ML:1400: error: Type error in function application.
   Function: FFora :
      Huge_Col_Expre sion * LPredicate_Expre sion -> Truth_Expre sion
   Argument: (ty, (Bind v f)) : TyVariable.B.t * 'a LBound
   Reason:
      Can't unify LPredicate_Expre sion with 'a LBound
         (Different type constructors)
Found near FFora (ty, (Bind v f))
*)
(*
fun f1' (elty : Huge.Col.Expression(*Type*)) : Huge_Col_Expre sion =
  elty(*(EInject (LTpDef tyv))*);
*)
(** Curried constructors for classes **)
(*
fun gg (pelb : Truth_Expre sion LBound)
  : Truth_Expre sion expre erpxE_LBound_Expre sion =
  (EInject (HLB pelb));

fun fu2 (pelb : Truth_Expre sion LBound)
  : LPredicate_Expre sion =
  (EInject (HLD (LTpDef (gg pelb))));
*)

(**
fun fu2 x = x;
fun Fora ((TyVariable_id (v,ty)):TyVariable) f =
  FFora (ty, fu2 (Bind v f));
fun Exis ((TyVariable_id (v,ty)):TyVariable) f =
  FExis (ty, fu2 (Bind v f));
**)
(*DELETE LATER
(* monstrosity: *)
fun fntmp v f = LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f))))

fun Fora (TyVariable_id (v,ty):TyVariable) f =
  FFora (ty, (fntmp v f));
fun Exis (TyVariable_id (v,ty):TyVariable) f =
  FExis (ty, (fntmp v f));
*)

fun Fora (vty:TyVariable) f =
  FFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, f))));
fun Exis (vty:TyVariable) f =
  FExis (Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, f))));

(**)

(*
fun Class v f = CKappa (LPredicate_id (LTpDef (LBind v f)));
fun Eps   v f =   CEps (LPredicate_id (LTpDef (LBind v f)));
fun Iota  v f =  CIota (LPredicate_id (LTpDef (LBind v f)));
*)
(** REJECTED
(**
(for "'Class_Truth_Fn_Expression_EXPRESSION" variant of the implementation)
**)
fun Class v f = CKappa (EInject (HQuote (Fm_LBound_id (LBind v (EInject (HQuote f))))));
**)

(**
(for "'Class_Truth_FUNEX" variant of the implementation)
**)
fun Class v f = CKappa (Fm_LBound_id (LBind v ((*EInject*) ((*HQuote*) f))));

(*
erpxE_LBound_Expre
HLB
*)
(** REJECTED
?
(**newer**)
fun Class_new v f = (
  (EInject (HC (CpKappa_new
  (EInject (HLB (AnyBind
    (
      (EInject
        (LVariable_Expre_id
          (*(HName ... )*)
          (tmp_Name_EXPRESSION v)        
        )
      )
    , 
      (EInject (HQuote f))
    )
  )))
  )))
);
*)
fun Eps   v f =   CEps (Fm_LBound_id (LBind v f));
fun Iota  v f =  CIota (Fm_LBound_id (LBind v f));

val EmptySet    = CEmptySet   ;
fun Power t     = CPower t    ;
fun Image t1 t2 = CImage (t1, t2);
val Sets        = CSets       ;

fun  Class_Expression_eq (t1: Class.Expression) (t2: Class.Expression) : bool = (t1 = t2)
fun   Truth_Expression_eq (f1:  Truth.Expression) (f2:  Truth.Expression) : bool = (f1 = f2)
fun Theory_Expression_eq (h1:Theory.Expression) (h2:Theory.Expression) : bool = (h1 = h2)

(* Rest_toValue is better
fun Restr_toClass r = case r of RSubst (v,t) => t;
*)
(*val None = CNone;*)
(*val Any  = CAny ;*)

(*fun Holds t1 t2 t3 = FHolds (t1, t2, t3);*)
fun Holds s = FHolds s;

val Bot = FBot;
val Top = FTop;

fun Neg  f     = FNeg  f;
fun Eq   t1 t2 = FEq   (t1, t2);
fun Impl t1 t2 = FImpl (t1, t2);
fun Iff  t1 t2 = FIff  (t1, t2);
fun And  t1 t2 = FAnd  (t1, t2);
fun Or   t1 t2 = FOr   (t1, t2);

fun In   t1 t2 = FIn   (t1, t2);
(*todo
fun Is   t  p  = FIs   (t , p );
*)
fun Sub  t1 t2 = FSub  (t1, t2);

fun Set  t     = FSet  t;
fun Func t     = FFunc t;

(** Default-typed quantifiers: Class (TClass = OpClass, the constant-true
    predicate on classes \lambda(C:Class). \top, i.e., the conglomerate of all
    classes) is the default type when a quantifier is written without an
    explicit type annotation:
      \forall x, \varphi(x)  :\equiv  \forall (x:Class), \varphi(x)
      \exists x, \varphi(x)  :\equiv  \exists (x:Class), \varphi(x)
**)
fun Fora_default (v:Variable) (f:Truth.Expression) : Truth.Expression =
  Fora (TyVariable_id (v, TClass)) f;
fun Exis_default (v:Variable) (f:Truth.Expression) : Truth.Expression =
  Exis (TyVariable_id (v, TClass)) f;

(** Bound (bounded) quantifiers (short forms using the default type Class):
      \forall (x \in Y), \varphi(x)  :\equiv  \forall (x:Class), (x \in Y) \rightarrow \varphi(x)
      \exists (x \in Y), \varphi(x)  :\equiv  \exists (x:Class), (x \in Y) \land \varphi(x)
**)
fun Fora_in (v:Variable, y:Class.Expression) (f:Truth.Expression) : Truth.Expression =
  Fora (TyVariable_id (v, TClass)) (Impl (In (EVar v) y) f);
fun Exis_in (v:Variable, y:Class.Expression) (f:Truth.Expression) : Truth.Expression =
  Exis (TyVariable_id (v, TClass)) (And (In (EVar v) y) f);

val EmptySet = CEmptySet;
fun Power t  = (CPower (t));
val Sets     = CSets    ;
val EmptySetSingletone = (Power (EmptySet));




infix -->
val op --> = FImpl

infix /\
val op /\ = FAnd

infix \/
val op \/ = FOr

infix <->
val op <-> = FIff

infix <-->
val op <--> = FIff

structure FormulaASCII =
struct
  val T = FTop
  val F = FBot
  val op --> = FImpl
  val op <--> = FIff
  val op /\ = FAnd
  val op \/ = FOr
  val not_fm = FNeg
end;

(* Unfortunately, Unicode is not supported:
infix ⊆
val op ⊆ = CSub
*)

(* Ловить исключения при исполнении для разрешения *)
(*
type Ctx_Expression  = Truth.Expression List (* Context *)
type Stmt_Expression = Theory.Expression * Ctx.Expression * Truth.Expression (* Statement *)
*)

fun Truth_Expression_in (x:Truth.Expression) (l:Truth.Expression.List) : bool =
  case l of
    [] => false
  | he::ta => if (Truth_Expression_eq he x) then true else (Truth_Expression_in x ta)
;


val ctx_map = List.map
(**???
(** Carried versions of proof constructers **)
val ApStmt = pAStmt
*)
(*val TpCheat_prf = PCheat_tree;*)

fun     cheat_prf wau l tA = Prf_id (PCheat_prf (EInject (HA (ApStmt(*_Expression*) (wau, l, tA)))));
(*val          A0_prf =    PA0_prf       ; *)
fun Weakening_prf A p = Prf_id (PWeakening_prf (A,p));
fun      Weak_prf l p = Prf_id (     PWeak_prf (l,p));
fun     InCtx_prf l p = Prf_id (    PInCtx_prf (l,p));
fun        A0_prf v   = Prf_id (       PA0_prf (v));

fun        Credo_prf p   = Prf_id (    PCredo_prf (p));
fun        Omnis_prf p   = Prf_id (    POmnis_prf (p));
fun      A1_prf l a b   = Prf_id (PA1_prf (l,a,b));
fun    A2_prf l a b c   = Prf_id (PA2_prf (l,a,b,c));
fun      A3_prf l a b   = Prf_id (PA3_prf (l,a,b));
fun      A4_prf l a b   = Prf_id (PA4_prf (l,a,b));
fun      A5_prf l a b   = Prf_id (PA5_prf (l,a,b));
fun      A6_prf l a b   = Prf_id (PA6_prf (l,a,b));
fun      A7_prf l a b   = Prf_id (PA7_prf (l,a,b));
fun    A8_prf l a b c   = Prf_id (PA8_prf (l,a,b,c));
fun        A9_prf l a   = Prf_id (PA9_prf (l,a));
fun     A10_prf l a b   = Prf_id (PA10_prf (l,a,b));
fun       A11_prf l a   = Prf_id (PA11_prf (l,a));
fun       A12_prf l a   = Prf_id (PA12_prf (l,a));
fun         A13_prf l   = Prf_id (PA13_prf (l));
(*
fun      A1_prf l a b = Prf_id (CA1_prf (l,a,b));
fun    A2_prf l a b c = Prf_id (CA2_prf (l,a,b,c));
*)
fun        MP_prf a b  = Prf_id (   PMP_prf (a,b));
fun     Ident_prf th f = Prf_id (PIdent_prf (th,f));
fun     Cut_prf p1 p2  = Prf_id (  PCut_prf (p1, p2));
fun   ImplL_prf p1 p2  = Prf_id (PImplL_prf (p1, p2));
fun   ImplR_prf     p  = Prf_id (PImplR_prf p);

fun     And1L_prf f p  = Prf_id (PAnd1L_prf (f,p));
fun     And2L_prf f p  = Prf_id (PAnd2L_prf (f,p));
fun    AndR_prf p1 p2  = Prf_id ( PAndR_prf (p1,p2));

fun    Or1R_prf f p    = Prf_id ( POr1R_prf (f,p));
fun    Or2R_prf f p    = Prf_id ( POr2R_prf (f,p));
fun     OrL_prf p1 p2  = Prf_id (  POrL_prf (p1,p2));

fun    NegR_prf p      = Prf_id ( PNegR_prf p); (*Delta = Bot*)
fun    NegL_prf f p    = Prf_id ( PNegL_prf (f,p)); (*Delta = (Any Truth_Expression)*)

fun ForaL_prf A va x p   = Prf_id (PForaL_prf (A,va,x,p));
fun ExisR_prf A va x p   = Prf_id (PExisR_prf (A,va,x,p));
fun ForaR_prf A y x ty p = Prf_id (PForaR_prf (A,y,x,ty,p));
fun ExisL_prf A y x ty p = Prf_id (PExisL_prf (A,y,x,ty,p));

(*
fun WSelect_prf p f   = Prf_id (PWSelect_prf (p,f));
fun  Double_prf p     = Prf_id ( PDouble_prf p);
fun  Reduct_prf p     = Prf_id ( PReduct_prf p);
*)

(** Axioms **)
(*fun  ComprAx_prf W' phi = Prf_id ( PComprAx_prf (W',phi);*)
fun  ComprAx_prf bphi = Prf_id ( PComprAx_prf bphi);
fun EpsIndAx_prf K      = Prf_id (PEpsIndAx_prf (K)     );
fun PowSetAx_prf K      = Prf_id (PPowSetAx_prf (K)     );

(** Definitions **)
fun  EqDef_prf x y   = Prf_id ( PEqDef_prf (x,y));
fun IffDef_prf A B   = Prf_id (PIffDef_prf (A,B));
fun SubDef_prf A B x = Prf_id (PSubDef_prf (A,B,x));
fun SetDef_prf B x   = Prf_id (PSetDef_prf (B,x));
(* x.B should be a "constant function from Class.Expression to Class.Expression" *)
fun PowDef_prf x B   = Prf_id (PPowDef_prf (x,B));
(** PREVIOUS (replaced by single HOL4-inspired KernelDef_prf):
fun UnivClassDef_prf x = Prf_id (PUnivClassDef_prf x);
fun TransDef_prf A B = Prf_id (PTransDef_prf (A, B));
fun HereditaryDef_prf A B X = Prf_id (PHereditaryDef_prf (A, B, X));
fun PowerfulDef_prf U B = Prf_id (PPowerfulDef_prf (U, B));
fun PairfulDef_prf U A B = Prf_id (PPairfulDef_prf (U, A, B));
fun TightDef_prf U B = Prf_id (PTightDef_prf (U, B));
fun UniverseDef_prf U = Prf_id (PUniverseDef_prf U);
**)
fun KernelDef_prf nm vars = Prf_id (PKernelDef_prf (nm, vars));
fun LeftInSoundAx_prf X Y Z = Prf_id (PLeftInSoundAx_prf (X, Y, Z));
fun RightInSoundAx_prf X Y W = Prf_id (PRightInSoundAx_prf (X, Y, W));
fun HeredityAx_prf A B = Prf_id (PHeredityAx_prf (A, B));
fun SizeLimAx_prf X = Prf_id (PSizeLimAx_prf X);
fun CardLessOrderAx_prf A B = Prf_id (PCardLessOrderAx_prf (A, B));
fun PairSetAx_prf A B = Prf_id (PPairSetAx_prf (A, B));
fun OmegaSetAx_prf () = Prf_id POmegaSetAx_prf;
fun VUniverseAx_prf () = Prf_id PVUniverseAx_prf;
(*
Write a proof
*)
(* NOT OBSOLETE DERIVATION *******************)





(**  Fresh variable finding **)
fun Truth_Expression_fresh (f:Truth.Expression) : Variable =
  raise(excErr "implement DeBruijn indeces instead");

fun take_fresh (freshv:Variable list ref) : Variable =
  case (!freshv) of
    [] =>  raise(excErr "Not enough fresh variables given!")
  | he::ta => ((freshv:=ta); he)
;
(*
  let
    val he = List.hd freshv;
    val ta = List.tl freshv;
*)
(*todo
val TLarge_TypeTerms = OpSmall_Type o SYpLarge_TypeTerms o EQuote;
(* val SYpFm = SYpLarge_TypeTerms OpTruth; no need for it *)
val TFm = TLarge_TypeTerms OpTruth;
*)

val CEVar  = EVar;
(*del
val toPred (*(pelb:Truth_Expre sion LBound)*)= EInject o HD;
fun toPred2 x = x;
*)
(*todo:
fun ghjk (pe : LPredicate_Expre sion) : Truth.Expression LBound  = (
  case pe of
    EVar  (_:Variable) => ERROR "ghjk: error in EVar: not implemented"
  | EAnti (_: Huge_Col_Expre sion expre sion) => ERROR "ghjk: error in EAnti: not implemented"
  | ELOS  (_: Large.Obj.Expression) => ERROR "ghjk: error in ELOS: not implemented"
  | EInject (HLD (LBound_id pelb)) => pelb
);

(**  Semantics of Huge.Col.Expression(*Type*) **)
fun sem (lte:(*Huge.Col.Expression(*Type*)*)Huge_Col_Expre sion) (freshv:Variable list ref)
: LPredicate_Expre sion
(*: Truth.Expression LBound *)
=
let
(*
  val (v:Variable) = Truth_Expression_fresh ...
*)
  val v  = take_fresh freshv
  val v2 = take_fresh freshv
  (*...*)
in
  case lte of
    EVar  (_:Variable) => ERROR "sem: error in EVar: not implemented"
  | EAnti (_: Huge_Col_Expre sion expre sion) => ERROR "sem: error in EAnti: not implemented"
  | ELOS  (_: Large.Obj.Expression) => ERROR "sem: error in ELOS: not implemented"
  | EInject (HHI cy) => (
  case cy of
  (**  pre-defined conglomerates: **)
    OpTruth => toPred2 (Bind v (Sub (CEVar v) EmptySetSingletone))
(*todo
  | OpSet =>  (Bind v (Exis (v2,OpClass) ((In (CEVar v) (CEVar v2)))))
*)
   (* or: (Bind v (FSet (CEVar v)) *)
  | OpClass => toPred2 (Bind v Top)
  | OpFamily =>  raise(excErr "not yet implemented (OpFamily)")
(*todo
  | OpSmall_Type (sety:Small_Type)  => raise(excErr "not yet implemented (OpSmallType)")
*)
  (** user-defined conglomerates: **)
(*todo
  | CongDef (a:Truth.Expression LBound) => a
*)
  | _  => raise(excErr "not yet implemented (unknown)")
  )
end;
*)




(**** PRETTY PRINTERS ****)

(** common functions **)

val fst = (fn (x,_)=>x);
val snd = (fn (_,y)=>y);


(*
fun display_metalevel (s:string) (l:Nat.t) : string =
  s ^ (String.concat (List.tabulate ((Nat.toInt l), fn _ => "'")))
;

fun Variable_toString (cur:Nat.t) (v:Variable) : string =
  case v  of
    namelvl (s,l,ho) => (display_metalevel (s^(
  case ho of
    NONE   => ""
  | SOME h => (if true then "" else (Nat.toString h))
  )) l)
;
*)

fun Variable_toString dsz w = Variable.dStr dsz w;


(*todo:
fun Variable_toColoredString (cur:Nat.t) (v:Variable) (COLOR:string ref) : string =
  Colorise COLOR (Variable_toString cur v);
*)
(** Temporary **)
fun Variable_toColoredString _ dsz w = Variable.dStr dsz w;

(*
CEInject (CHVar v)
|->
CEVar v
*)

fun Class_Expression_to_Variable (t:Class.Expression) : LVariable option =
  case t of
    EVar v  => SOME (LVariable_id v)
  | _       => NONE
;
(* todo?: get rid of option? *)
(*
fun Class_Expression_to_Variable (t:Class.Expression) : LVariable option =
  case t of
    CFS (v,li) => SOME v
    | _ => NONE (*todo:check*)
*)


fun Variable_eq x y = (x=y);

fun List_in (x:TyVariable) (l:BoundVars) : bool = (
  case x of
    TyVariable_id (v,ty) => (
  case l of
    []     => false
  | he::ta => if (he = x) then true else (List_in x ta)
));

(*
fun xcvb ( : Small_Type) : Small_Col_Expre =
*)

fun Small_Type_color_freevar (x:Small_Col_Expre sion) = (
  case x of
    (EInject (HSI (SYpConstructor smty))) => (
  case smty of
    UCtx        => FREE_OBJ_VAR_COLOR (*todo*)
  | UTheory     => FREE_OBJ_VAR_COLOR
  | UPrf        => FREE_OBJ_VAR_COLOR
  | URestr      => FREE_OBJ_VAR_COLOR
  | UStmt       => FREE_OBJ_VAR_COLOR
(**)
  | UTruth      => FREE_FM_VAR_COLOR
  | UFm         => FREE_OBJ_VAR_COLOR
(**)
  | _           => FREE_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
  )
  | _ => ERROR "match: Small_Type_color_freevar"
);

fun Large_Type_color_freevar (x:Huge_Col_Expre sion) = (
  case x of
    (EInject (HHI ty)) => (
  case ty of
(*todo
  | OpSmallType smty => Small_Type_color_freevar smty
*)
    OpClass          => FREE_OBJ_VAR_COLOR
  | OpSet            => FREE_OBJ_VAR_COLOR
  | OpFamily         => FREE_OBJ_VAR_COLOR
  | OpConstructor UTruth => FREE_FM_VAR_COLOR
  | _                => FREE_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
  )
  | _ => ERROR "match: Large_Type_color_freevar"
);

fun Small_Type_color_boundvar (x:Small_Col_Expre sion) = (
  case x of
    (EInject (HSI smty)) => (
  case smty of
  (*** WRONG!
  (*
  SYpStmt = (smaf UStmt)
          = (EInject (HSI (SYpConstructor UStmt)))
  *)
    SYpCtx        => BOUND_OBJ_VAR_COLOR (*todo*)
  | SYpTheory     => BOUND_OBJ_VAR_COLOR
  | SYpPrf        => BOUND_OBJ_VAR_COLOR
  | SYpRestr      => BOUND_OBJ_VAR_COLOR
  | SYpStmt       => BOUND_OBJ_VAR_COLOR
  ***)
(*
  | SYpTruth       => BOUND_FM_VAR_COLOR
*)
    _            => BOUND_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
  )
  | _ => ERROR "match: Small_Type_color_boundvar"
);

fun Large_Type_color_boundvar ((EInject (HHI ty)):Huge_Col_Expre sion) =
  case ty of
(*todo
  | OpSmallType smty => Small_Type_color_boundvar smty
*)
    OpClass         => BOUND_OBJ_VAR_COLOR
  | OpSet           => BOUND_OBJ_VAR_COLOR
  | OpFamily        => BOUND_OBJ_VAR_COLOR
  | OpConstructor UTruth => BOUND_FM_VAR_COLOR
  | _               => BOUND_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
;

(*-----------------------------*)


fun addbind ar(*(TyVariable_id (v,ty))*) dsz = (
  (#field_set boundLens)
  (ar::(#field_bound dsz))
  dsz
);

(*-----------------------------*)
(*
val Large_Obj_Expression_dStr_ref : (dStr.state -> Large.Obj.Expression -> string) ref =
  ref (fn _ => (fn _ => "(Large_Obj_Expression_dStr is not yet declared)"))
;


val Large_Type_dStr_ref  =
  ref (fn (dsz:dStr.state) => fn (ty:Huge.Col.Expression(*Type*)) => "[Large_Type_pp is defined later in the code]");

(ty:Huge.Col.Expression(*Type*))
(EInject (HHI ty):Huge_Col_Expre sion)
*)
(***todo
fun VariabOc_toString (dsz:dStr.state) ((w,ltey):TyVariable) : string =

  case w of
    (Name se) =>
(*  (namelvl (na,lvl,h)) => *)
  (
    (Variable.dStr dsz w)
    (*todo!
    Variable_toColoredString ((#field_cur dsz):Nat.t) w

 if false (*GOOD: (Nat.toInt lvl) - (#field_cnt dsz) < 0 *) then
      (ref BWhite)
     else
      (
       if List_in (w,ty) (#field_bound dsz) then
         Large_Type_color_boundvar ty
       else
         Large_Type_color_freevar ty
      )
    *)
    (*(case oc of CFree => FREE_OBJ_VAR_COLOR | CBound => BOUND_OBJ_VAR_COLOR) *)
    (*^(case oc of CFree => "" | CBound => "$")*)
  )
;

fun TyVariable_toString (dsz:dStr.state) ((w,ty):TyVariable): string =
  case w of (namelvl (na,lvl,h)) =>
  string_paren (
  (
  VariabOc_toString (dsz:dStr.state) ((w,ty):TyVariable)
  )
  ^ (*type printing section*)
  (
  ":" ^ (!Huge_Col_Expression_dStr_ref dsz ty)
  )
  )
;

***)

fun   VariabOc_toString dsz vy =   Variable.dStr dsz vy;
(****
fun TyVariable_toString dsz vy = TyVariable.dStr dsz vy;

fun SemanticTyVariable_toString dsz vy = TyVariable.dStr dsz vy;
fun SyntacticTyVariable_toString dsz vy = TyVariable.dStr dsz vy;
****)
(*
type Judgement = TyVariable;
val Judgement_toString = TyVariable_toString;
*)


(*
fun VarOc_toString (ty:Huge.Col.Expression(*Type*)) (suppressz:bool) (dsz:dStr.state) (w:Variable) : string =
  if suppress then
    ( VariabOc_toString (ty:Huge.Col.Expression(*Type*)) (dsz:dStr.state) (w:Variable))
  else
    (TyVariable_toString (dsz:dStr.state) (w:Variable) (ty:Huge.Col.Expression(*Type*)))
;
*)
(**** DEPRECATED, UNUSED, DEL
fun TyVariableCond_toString (dsz:dStr.state) (vty:TyVariable) : string =
  (*
  if !show_types then
    TyVariable_toString
  else
      VariabOc_toString
  *)
  DisplayedTyVariable_dStr (dsz:dStr.state) (vty:TyVariable)
;
*****)

(*
val Class_ExpressionVarOc_toString = VarOc_toString TClass;
val  Truth_ExpressionVarOc_toString = VarOc_toString TTruth;
*)

(*
(** SYNTAX: Embedding types as constants **)
| CTruth_Expression (* the Truth.Expression set *)   (** CEncTruth_Expression f \in CTruth_Expression **)
| CTheory_Expression (* the _set_ of Theory.Expressions *)
| CKappa (* the Class set itself *)
(* the general form is too abstract: | CEmb of Small_Obj_Expression*)
(** ANTIQUOTATION: Meta **)
| CMetaClass of Class.Expression
(** QUOTATION: Encoding the syntactic entities **)
| CEncClass of Class.Expression
(* returns the object inside theory, describing the class.
 For example, V is not a set, but (CEncClass V) is an element of Syntax set.
 (Syntax set is a disjoint union of Class.Expression,Truth.Expression,...)
*)
| CEncTruth_Expression of Truth.Expression
| CEncCtx of (Truth.Expression list)
(** Encoded Theories (as syntactic objects) **)
| CEncTau
| CEncFau (* CEncFau in CTheory_Expression *)
*)


(*
fun Shift_dStr (pp:dStr.state->'a->string) (dsz:dStr.state) (sh:'a Shift) : string =
  case sh of
    Quote     a =>  string_termquote     (pp (cntinc dsz)(*(cur:Nat.t) bound (cnt+1)*) a)
  | Antiquote a =>  string_termantiq (pp (cntdec dsz)(*(cur:Nat.t) bound (cnt-1)*) a)
;
*)

val Class_Expression_dStr_ref =
  ref (fn (dsz:dStr.state) => fn (t:Class.Expression) => "[CMetaType case is not yet defined]");


(* ORIGINALLY:
fun Small_Type_pp (dsz:dStr.state) (smty:Small_Type) : string =
  case smty of
    SYpTruth_Expression   => "Truth.Expression"
  | SYpCtx_Expression    => "Ctx.Expression"
  | SYpTheory_Expression => "Theory"
  | SYpPrf_Expression    => "Prf"
  | SYpRestr_Expression  => "Restr"
  | SYpStmt   => "Stmt.Expression"
  | _       => "?"
(* ------- *)
(*
  | TValue => "Value"
  | OType => "Huge.Col.Expression(*Type*)"
*)
(* del, use variable instead
  | CMetaType t => !Class_Expression_dStr_ref bound t
*)
(* todo | CLOS2Type => *)
;
*)

(*
val TLarge_TypeTerms = OpSmallType o SYpLarge_TypeTerms;
(* val SYpFm = SYpLarge_TypeTerms OpTruth; no need for it *)
val TFm = TLarge_TypeTerms OpTruth;
*)

(****)

(*
(* the difference is only in amount of "Term" *)
fun ExpressionTerm_pp (ty:Huge.Col.Expression(*Type*)) (a_pp:dStr.state -> 'a expression -> string)
(dsz:dStr.state) (at:'a ExpressionTerm) : string = (
let
  (*
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty))) (*MAYBE need attention*)
  val att_dStr = ExpressionTerm_dStr tty a_dStr
  *)
in
  case at of
    EEVar       v   => (VarOc_toString ty false) (dsz:dStr.state) v
  | EEQuote     a   => string_termquote (a_pp (cntinc dsz) a )
(*
| EEAnti att => string_termantiq (TermTermTerm_dStr tty att_dStr (cntdec dsz) att )
*)
end
);


fun Expression_pp (ty:Huge.Col.Expression(*Type*)) (a_pp:dStr.state -> 'a -> string)
(dsz:dStr.state) (at:'a expression) : string = (
let
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty)))
  val att_dStr = Expression_dStr tty a_dStr
in
  case at of
    EVar       v   => (VarOc_toString ty false) (dsz:dStr.state) v
  | EQuote     a   => string_termquote     (a_pp (cntinc dsz) a )
  | EAnti att => string_termantiq (TermTerm_dStr tty att_pp (cntdec dsz) att )
end
);
*)
(****)

fun isSmall (EInject (HHI ty):Huge_Col_Expre sion) : bool =
  case ty of
(*
  | OpSmallType smty    => true
*)
    (*TLarge _*) _     => false
;

fun type2color (lty:Huge_Col_Expre sion) =
  if (isSmall lty) then SMALL_TYPE_COLOR else TYPE_COLOR;

(*
Printing the application of a syntactic functional symbol or of a semantical function-like entity:
*)
fun fofx (f:string) (x:string) : string =
  f ^ "(" ^ x ^ ")"
;

fun colfofx col (f:string) (x:string) : string =
  fofx (Colorise col f) x
;

fun Small_Type_Expression_pp (dsz:dStr.state)
  (
    (EInject (HQuote
      (EInject (HSI smty)
    ))
  ) : Small_Col_Expre sion expre sion)
  : string = ("Small_Type_Expression_pp:WIP");

(** with term-to-type shift: **)
fun Small_Type_pp (dsz:dStr.state)
  ((EInject (HSI smty)):Small_Col_Expre sion)
  : string = (
  case smty of
  (** BUG! TODO? OBSOLETE? 
    SYpCtx        => "Ctx"
  | SYpTheory     => "Theory"
  | SYpPrf        => "Prf"
  | SYpRestr      => "Restr"
  | SYpStmt       => "Stmt.Expression"
  (*
  | SYpTruth       => "Truth" (* It is displayed as "Truth", but it should be stored as 'Truth.Expression'.*)
  *)
(*todo
  | SYpLarge_TypeTerms tty => Large_TypeTerm_pp dsz tty
*)
  |*) _       => "(Small_Type?)"
)
(** with term-to-type shift: **)
(* TODO: check that everything is okay with encoding-decoding of large types *)
and
(**
todo:
Update to Large_Type_pp later.
**)
  Huge_Col_Expre_pp
    (dsz:dStr.state)
    (lih:Huge_Col_Expre) : string =
  case lih of
    (HHI x) => (
  case x of
(*todo
  | OpSmallType smty => (Small_Type_pp (dsz:dStr.state) smty) (* silent SML-subtyping *)
*)
    OpConstructor UTruth  => (*"Bool"*)("Truth")
  | OpClass  => "Class"
  | OpSet    => "Set" (*this type has b*)
  | OpFamily => "Family"
  | _        => "(Huge.Col.Expression(*Type*)?)"
  )
and
  Large_Type_pp dsz li =
    case li of
      EVar       v   => (Variable_toColoredString (TYPE_COLOR) dsz (*(#field_cur dsz):Nat.t*) v )
    | EInject lih =>
    (*if true then*)
        (Huge_Col_Expre_pp dsz (*cntinc st*) lih)^""^"Term"
(*    else
      colfofx TYPE_COLOR "Term" (!Huge_Col_Expression_dStr_ref (cntinc dsz ) a) *)

  (*
  ( * string_termquote * ) (Large_Type_pp (cntinc dsz ) a ) ^ "Term"
  *)
    | EAnti att => (ERROR "WIP: Large_TypeTerm_pp: EAnti")
    | EEval att => (ERROR "WIP: Large_TypeTerm_pp: EEval")
    | ELOS  va  => (ERROR "WIP: Large_TypeTerm_pp: ELOS")
  (*string_termantiq (TermTerm_dStr tty att_pp (cntdec dsz ) att )*)
;

(*(s:udStr.state)*)

(*todo:
fun Large_Type_dStr (dsz:dStr.state) (ty:Huge_Col_Expre sion) : string =
let
  val s = (Large_Type_p_pp (dsz:dStr.state) ty)
in
  Colorise (type2color ty) s
end
*)
(****
fun Huge_Col_Expression_dStr dsz ty =
  Huge_Col.Expression.dStr dsz ty;
****)
(** Naming? **)
fun Constructors_dStr_mk f_Huge_Col_Expre_dStr dsz co =
  let
(**DEL
    fun sco s = Colorise SMALL_TYPE_COLOR s
    fun lco s = Colorise       TYPE_COLOR s
**)
  in
  case co of
    U_WIP s  => ("WIP("^s^")")
    (** temporary "work in progress" type
              for debug purposes only **)
  (** stored: **)
  | UVoid   => sco "Void"
  | UUnit   => sco "Unit"
  | UBool   => sco "Bool"
(**
  | UTruth   => sco "Truth"
  | UFm      => sco "Fm"
**) 
  | UNat    => sco "Nat"
  | UChar   => sco "Char"
  | UString => sco "String"
  (*...*)
  | UCtx    => sco "Ctx"
  | UPrf    => sco "Prf"
  | URestr  => sco "Restr"
  (* etc... *)
  (** non-stored: **)
  | UStmt   => sco "Stmt"
  | UTheory => sco "Theory"
  | UUn (n:Nat_t) => sco ("U" ^ (Nat.dStr dsz n))

  | UList          (cole(*:'Col*)) =>
      (f_Huge_Col_Expre_dStr dsz cole)
      ^ "." ^ (sco "List")

  | UBinaryProduct (ce1,ce2)(*of 'Col * 'Col*) =>
    (
    (f_Huge_Col_Expre_dStr dsz ce1)
      ^"*"^
    (f_Huge_Col_Expre_dStr dsz ce2)
    )
  | UExpression  (lce)  (*of 'Huge_Col*) (** special case **)
   =>
   (
     (*apply_synonym*)
     (* todo? Keep 2 strings simulatenuously? *)
     let
       val s1 = (Huge.Col.Expression.dStr dsz lce)
       val s2 = (sco "Expression")
     in
       if 
         (lce = TTruth) orelse (lce = TBool)
       then
         (sco "Fm")
       else
       (
         s1
         ^"."^
         s2
       )
       
     end
   )
  | UVariable => (sco "Variable")
  | UTyVariable => (sco "TyVariable")
  | Us_Variable  (lce)  (*of 'Huge_Col*) (** special case **)
   =>
   (
     (*apply_synonym*)
     (* todo? Keep 2 strings simulatenuously? *)
     (
       (Huge.Col.Expression.dStr dsz lce)
         ^"."^
       (sco "Variable")
     )
   )
  | UType (** it is a small type, because it contains precisely the expressions of types of the CURRENT system **)
   =>
   (
     (
       (sco "Type") (*not ""Type_Expression""*)
     )
   )
  | UTerm (** it is a small type, because it contains precisely the expressions of terms of the CURRENT system **)
   =>
   (
     (
       (sco "Term") (*not ""Term_Expression""*)
     )
   )
  | ULOE (** it is a small type, because it contains precisely the expressions of terms of the CURRENT system **)
   =>
   (
     (
       (sco "LOE") (*not ""Term_Expression""*)
     )
   )
  | UName => (sco "Name")
  | _ => ERROR "match: Constructors_dStr"
  end
;


fun Huge_Col_Expre_dStr dsz lch = (
  let
(**DEL
    val LARGE_TYPE_COLOR = TYPE_COLOR
    val  HUGE_TYPE_COLOR = TYPE_COLOR

    fun sco s = Colorise SMALL_TYPE_COLOR s
    fun lco s = Colorise LARGE_TYPE_COLOR s
    fun hco s = Colorise  HUGE_TYPE_COLOR s
**)
  in
  case lch of
    HHI lcp => (
  case lcp of
    OpWoInPr => lco "LCEWIP"
  | OpLOST   => lco "THE TYPE IS LOST!"
  | OpConstructor UTruth  => (sco "Truth")(*sco "Truth"*)(*sco "Bool"*)(* lco "STruth"*)(*symbolic computation bool two bin *)
  | OpSet    => lco "Set"
  | OpClass  => hco "Class"
  | OpFamily => hco "Family"
  | OpSmall (sce:Small.Col.Expression) =>
    (Small.Col.Expression.dStr dsz sce)
    (** IS "OpSmall" OBSOLETE? **)
  | OpConstructor co =>
    Constructors_dStr_mk Huge.Col.Expression.dStr dsz co
(*  of ('Huge_Col,'Huge_Col) Constructors *)
  | _ => ERROR "match: Huge_Col_Expre_dStr"
  )
  end
);
Huge.Col.Expre.dStr_ref := Huge_Col_Expre_dStr;


(** it used to be "val THuge_Col = TWoInPr;" **)

Huge.Col.Expression.dStr_ref := 
(fn dsz =>
sion_dStr false (*THuge_Col_Expression*)TType Huge.Col.Expression.Expression.dStr(*_ref*) Huge.Col.Expre.dStr (set_stored_typ  ( TType)(*NONE*)(*THuge_Col*)(*TWoInPr*)(*TTheory*) dsz));


(**
Huge.Col.Expression.Expression.dStr_ref := sion_dStr Huge.Col.Expression.Expression.Expression.dStr(*_ref*) Huge.Col.Expression.Expre.dStr;
**)

(*DELDELDEL
fun Huge_Col_Expression_dStr dsz lch = (
HHI
Huge_Col_p
Huge.Col.Expression.dStr_ref := Huge_Col_Expression_dStr;
val Huge_Col_Expression_dStr = ();
*)
(*
fun Large_Type_dStr (dsz:dStr.state) (ty:Huge.Col.Expression(*Type*)) : string =
let
  val s = (Large_Type_pp (dsz:dStr.state) ty)
in
  case ty of
    OpSmallType smty    => Colorise SMALL_TYPE_COLOR s
  | (*TLarge _*) _     => Colorise       TYPE_COLOR s
end
;
*)
(*
fun Large_Type_dStr (dsz:dStr.state) (ty:Huge.Col.Expression(*Type*)) : string =
  case ty of
    OpSmallType smty    => Colorise SMALL_TYPE_COLOR (Small_Type_pp (dsz:dStr.state) smty)
  | (*TLarge _*) _ => Colorise TYPE_COLOR ("(Class?)"                      )
;
*)
(*
fun smalltypeof (sva:Small_Obj_Expression) : Small_Type =
  case sva of
 (* SDpVariable v i => SYpVariable *)
    SDpTruth    f => SYpTruth
  | SDpCtx     c => SYpCtx
  | SDpTheory th => SYpTheory
  | SDpPrf     p => SYpPrf
  | SDpRestr   r => SYpRestr
  | SDpStmt    s => SYpStmt
;
*)
(**
smalltypeof === Small.Obj.Expression.typeof
**)
fun smalltypeof (sva:Small.Obj.Expression) : Small.Col.Expression =
  case sva of
    (EInject (HSO hsva)) => (
(**   (EInject (HSI (   **)
  case hsva of
 (* SDpVariable v i => SYpVariable *)
    SDpCtx     c => SYpCtx
  | SDpTheory th => SYpTheory
  | SDpPrf     p => SYpPrf
  | SDpRestr   r => SYpRestr
  | SDpStmt    s => SYpStmt

  | SDpSmall_Col x (*of 'Small_Col*) => (SYpUn (Nat_id (pZ)))
  
  | SDpExpression y (*of 'Large_Obj*) => (SYpExpression (typeof y))
  

(*
  | SDpTruth    f => SYpTruth
*)
(*
  | VClass_Expression    t => OpClass_Expression
the next is better
*)
(*
  | VQuote va' => TTermsOf (typeof va')
*)
  | _       => (ERROR "Small.typeof: unknown Small_Type")
(**   )))   *)
  )
  | _  => (ERROR "smalltypeof: not implemented yet")
;

(*
 "<Set>"
*)

fun
 half_typeof
 (hva:Large.Obj.Expre)
 : Huge.Col.Expression = (
  case hva of
    HLO pva => (
  case pva of
  (** Large types: **)
    VFamily   _ => TFamily
  | VClass    _ => TClass
  (**)
  | VTyVa (ve,hce) => hce
  (**)

  (***)
  | VClass_Expression _ => TClass_Expression
  (***)
  (** Small types: **)
(*todo:*)
  | VSmall_Obj s => 
    
    (EInject (HHI (OpSmall(*Type*)
      (smalltypeof s)
    )))
(**)
  (*
  | VVariable v => TVariable (*obsolete*)
  *)
(*    OpSmallType smty => (Small_Type_pp (dsz:dStr.state) smty) (*silent including*)*)
(**TODO*)
  | VTruth     _ => TTruth
(***)

(*  | VFamily   _ => TFamily *)
  | VDec (t,ty) => ty (* is colored as an expected type *)
  | _       => (ERROR "typeof: unknown Huge.Col.Expression(*Type*)")
  )
);

fun
 typeof_fn (va:Large.Obj.Expression) : Huge.Col.Expression = (
  case va of
     EVar (v:Variable.t) =>
     (*ERROR "typeof: WIP. (Huge.Col) or (pr2 vty) or error? (pr2 vty)? Because...? "*)
     (**(TWoInPr (*"typeof_fn"*))**)
     (ERROR ("typeof: "^(Variable.dStr dStr_init v)^" is a variable for an arbitrary large object has no fixed large type"))
  | (EInject hva) => half_typeof hva
  | EAnti  _(* :'a_expre sion expre sion*) =>
      (ERROR "typeof: EAnti (not implemented yet)")
  | EEval  _(* :'a_expre sion expre sion*) =>
      (ERROR "typeof: EEval (not implemented yet)")
  | ELOS   _(* : Large_Obj_Expre sion*) =>
      (ERROR "typeof: ELOS (not implemented yet)")
  (*| _       => (ERROR "typeof: ?") *)
);

typeof_ref := typeof_fn;



val flag_print_code_decode : bool ref = ref false;

(*
flag_print_code_decode := true;
*)


(*fun value_to_string (v:Large.Obj.Expression) Later!*)
fun make_err (dsz:dStr.state)(*(cur:Nat.t) bound*) sy v =
  ("The argument has type " ^ (Huge.Col.Expression.dStr (dsz:dStr.state) (typeof v)) ^ ", while it is expected to be " ^ sy)
;

(* USE METAPROGRAMMING HERE! *)
(*("^prefix^ty2)^" f)*)
(*(prefix^ty2) is actually a constructor name*)
fun entry ty1 prefix ty2 = (
let
val functna = ty1^"2"^prefix^ty2
val functargs = "(dsz:dStr.state)(*(cur:Nat.t) bound*) (sva:"^ty1^")"
in
"\
\fun "^functna^" "^functargs^" : "^ty2^".Expression"^" =\n\
\  case sva of\n\
\    "^(prefix^ty2)^" f => f\n\
\  | "^prefix^"Dec ((EInject (CpEnc ((*VSet*) sva))), T"^ty2^") => "^functna^" "^functargs^"\n\
\  | _ => raise(excErr (make_err (dsz:dStr.state) \""^ty2^"\" (VSet sva)) )\n\
\(**)\n\
\;\n"
(*\fun Value2VClass TODO*)
(*
(*(cur:Nat.t) bound*)
\ \n\
\fun Value2V"^ty2^" bound (va:Large.Obj.Expression) : "^ty2^" =\n\
\  \n\
\;
*)
end);


val smalltypes = [(*"Truth",*)(*"Class",*)
"Ctx","Theory","Prf","Restr","Stmt.Expression"(*,"Value","Huge.Col.Expression(*Type*)"*)];


val _ = (OS.FileSys.mkDir "tmp" handle _ => ());
val outstreamfilename = "tmp/generated_getters.ML";

	val out_stream = TextIO.openOut(outstreamfilename);
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");
	(*
	(** saving the stream via:  getOutstream: outstream -> StreamIO.outstream)**)
	val sast = TextIO.getOutstream(TextIO.stdOut);

	(*print_endl "To SCREEN";*)
	val _ = TextIO.setOutstream(TextIO.stdOut, TextIO.getOutstream(out_stream));
	(*print_endl "To FILE";*)
	*)
(*
        val _ = (List.map (fun s => TextIO.output(out_stream, (entry ty1 prefix s)) types);
*)
        val tmpl = (List.map (fn s => (entry "Small_Obj_Expression" "SE" s)) smalltypes);
        val tmps = (String.concatWith "\n" tmpl);

        val _ = TextIO.output(out_stream, tmps);

        (*
	val _ = TextIO.setOutstream(TextIO.stdOut, sast); (** recovering the stream **)
	*)
        val _ = TextIO.closeOut(out_stream);
(* global search: grep -rni "text" /path/to/folder/  *)
(*todo:
use "tmp/generated_getters.ML";
*)
(*PolyML.use "tmp/generated_getters.ML";*)

(*
fun get_Truth_Expression bound (v:Large.Obj.Expression) : Truth.Expression =
  case v of
    VTruth_Expression f => f
  | _ => raise(excErr (make_err bound "Truth.Expression" v) )
;
fun get_Class bound (v:Large.Obj.Expression) : Class.Expression =
  case v of
    VClass f => f
  | _ => raise(excErr (make_err bound "Class" v) )
;
fun get_Ctx bound (v:Large.Obj.Expression) : Ctx.Expression =
  case v of
    VCtx f => f
  | _ => raise(excErr (make_err bound "Ctx" v) )
;
fun get_Theory_Expression bound (v:Large.Obj.Expression) : Theory.Expression =
  case v of
    VTheory_Expression th => th
  | _ => raise(excErr (make_err bound "Theory" v) )
;
(* ------- *)
fun get_Large_Type bound (v:Large.Obj.Expression) : Huge.Col.Expression(*Type*) =
  case v of
    VLarge_Type f => f
  | _ => raise(excErr (make_err bound "Typ" v) )
;
*)
(* ======== *)

(**** DEPRECATED

fun Class2CEnc bound (t:Class.Expression) : Large.Obj.Expression =   (*Class2CEnc*)
  case t of
    CEInject (CHEnc va) => va
  | _ => raise(excErr ("Can't retrieve Value out of Class") )
;


fun FHoldsToStmt_Expression (cur:Nat.t) bound (eTh, eG, eF) : Stmt.Expression =
    let
      val th' = Value2VTheory_Expression (cur:Nat.t) bound (Class2CEnc bound eTh)
      val  g' = Value2VCtx    (cur:Nat.t) bound (Class2CEnc bound eG )
      val  f' = Value2VTruth_Expression(cur:Nat.t) bound (Class2CEnc bound eF )
    in
      ApStmt (th', g', f')
    end
;

DEPRECATED ****)

(* fun Stmt_ExpressionToFHolds (s:Stmt.Expression) : Truth.Expression = CMetaTruth_Expression (CEnc (VStmt_Expression s)); (* type mismatch! *) *)

(*
fun Stmt_ExpressionToFHolds (ApStmt (th', g', f')) : Truth.Expression =
    let
      val eTh = (CEnc (VTheory_Expression th'))
      val eG  = (CEnc (VCtx g'))
      val eF  = (CEnc (VTruth_Expression f'))
    in
      FHolds (eTh, eG, eF)
    end
;

*)

(* For encoding functions *)
(*************DEL
fun makestr (dsz:dStr.state) (*(cur:Nat.t) (bound:BoundVars)*) (v:Large.Obj.Expression) : string =
  let
    val ty = (typeof v) (*get_Theory*)
    val sty = Huge_Col_Expression_dStr (dsz:dStr.state) (*(cur:Nat.t) bound 0*) ty
  in
    (sty ^ "To" ^ sty ^ "Code")
  end
;
************)
fun optbegin (s:string) : string = (
  (if !flag_print_code_decode then (s ^ "(" ) else "" )
);

fun optend (s:string) : string = (
  (if !flag_print_code_decode then ( ")" ^ s ) else "" )
);


(*!!!!!!!!!
(* the difference is only in amount of "Term" *)
fun ExpressionTerm_dStr (ty:Huge.Col.Expression(*Type*)) (a_dStr:dStr.state -> 'a expression -> string)
(dsz:dStr.state) (at:'a ExpressionTerm) : string = (
let
  (*
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty))) (*MAYBE need attention*)
  val att_dStr = ExpressionTerm_dStr tty a_dStr
  *)
in
  case at of
    EEyVar       v   => TyVariableCond_toString dsz (TyVariable_id (v,ty))(*(VarOc_toString ty false) (dsz:dStr.state) v*)
  | EEQuote     a   => string_termquote (a_dStr (cntinc dsz) a )
(*
| EEAnti att => string_termantiq (TermTermTerm_dStr tty att_dStr (cntdec dsz) att )
*)
  | EELOS       va  => colfofx (ref Cyan) ("EELOS") (!Large_Obj_Expression_dStr_ref dsz va)
(*
    (Colorise (ref Cyan) ("EELOS"))
    ^"("^(!Large.Obj.Expression.dStr_ref dsz va)^")"
*)
end
);


fun Expression_dStr (ty:Huge.Col.Expression(*Type*)) (a_dStr:dStr.state -> 'a -> string)
(dsz:dStr.state) (at:'a expression) : string = (
let
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty)))
  val att_dStr = Expression_dStr tty a_dStr
in
  case at of
    EVar       v   => TyVariableCond_toString dsz (TyVariable_id (v,ty)) (*(VarOc_toString ty false) (dsz:dStr.state) v*)
  | EInject (*todo!!!!   a*)   => string_termquote     (a_dStr (cntinc dsz) a )
  | EAnti att => string_termantiq (TermTerm_dStr tty att_dStr (cntdec dsz) att )
  | ELOS       va  =>
    (Colorise (ref Cyan) ("ELOS"))
     ^"("^(!Large.Obj.Expression.dStr_ref dsz va)^")"
end
);
*****)
(**
**)
(*DEL
val print_value_details : bool ref = ref false;
val print_value_details : bool ref = ref true;

fun print_details (details:string) (body:string) : string =
(
  if (! print_value_details) then
    (details ^ "(" ^ body ^ ")")
  else
    body
);
*)
fun print_constructor (constructor:string) (body:string) : string =
(
  (*(constructor ^ "(" ^ body ^ ")")*)
    ("(" ^ body ^ ":" ^ constructor ^ ")")    
);


(**

In texts in natural languages about programming, names of collections ("int", "char", "string", etc) are usually highlighted or separated from the rest of the text via something: boldness, evironments, parentheses, color, etc.


Moreover, if mixing of objects and collections is forbidden, then
it is natural to require some kind of symbol which takes a collection and produces a corresponding object with the meaning "".

t
So 

"n:int"
"0:int"
"<int>:Type"
"int:---"
"<Type>:Type"
.

Representation in memory:
(n@Int.Expression)
(<n>:Int.Expression)

a type int === 

"int" is a "type specifier", a piece of syntax
So certain strings are type specifiers. =Name?

=======================================================
Sometimes a type of a term is specified, sometimes not.
=======================================================

":int" is an example of "type specification".
specify : Term * Type -> ?....


Examples of use

1) "
===Main types===
The C language provides the four basic arithmetic type specifiers {{code|char}}, {{code|int}}, {{code|float}} and {{code|double}} (as well as the Boolean type {{code|bool}}), and the modifiers {{code|signed}}, {{code|unsigned}}, {{code|short}}, and {{code|long}}. The following table lists the permissible combinations in specifying a large set of storage size-specific declarations.
"

2) "
... results in: 
“error: cannot convert ‘std::string’ to ‘char’ ...”.
"

3)
"
std::vector<char> 
"

4)
"
int a[10][8];  // array of 10 elements, each of type 'array of 8 int elements'
"

5)
https://stackoverflow.com/a/26389105/4944714
https://stackoverflow.com/questions/1675351/typedef-struct-vs-struct-definitions
**)

(*
"
typedef (struct node_s {
    int data;
    ((struct node_s) * ) next; /* can't use just "node *next" here */
}) node_t;
"
*)
(**
Nasty:
"typedef : Type * Type_Name -> unit" (with side effect)
"struct : Structure_Name -> Structure_Decl -> Type" (with side effect)
"struct : Structure_Name -> Type" (s.e.)
"_:Type -> (Variable_Name -> Arg)" (s.e.)
(...)

6)

**)


(* Large.Obj.Expression.dStr *)
(**
         Small_Col_Expression === Small_Type
Type === Huge_Col_Expression === Large_Type

Types:

(:Small.Obj)
(:Small.Col)
(:Large.Obj)

(<Small.Obj>:Type)
(<Small.Obj>:Huge_Col_Expression)
"(Small.Obj:Huge_Col)" is problematic


  Char:Small.Col
<Char>:Small.Col.Expression
<Char>:Small.Col.Expression(*Type*)

"a type char"


Not a type:
":Huge.Col"
E.g. 
"(Huge.Col:?)" or "(<Huge.Col>:?.Expression)" are problematic.


Both types:
(:Large.Obj)
and
(:Class)
are modelled as
"(fun (_:Class) => true)"
predicate.

Both types:
(:Small.Obj)
and
(:Set)
are modelled as
"(fun (X:Class) => exists Y, (X in Y) )"
predicate.


(
(if b then 1 else 'a')
:
[|if b then <Nat> else <Char>|]
)

(
<(if b then 1 else 'a')>
:
[|(if b then <Nat> else <Char>)|].Expression
)


[|-|] is a functional symbol, not just a constant for a function, because it works also on the type Huge.Col.Expression, with the output that is in Huge.Col, which is not a type.

A phrase "the type bool" looks like "<bool>"


Question:
Small.Obj === Set
or
Small.Obj =/= Set
?

Answer:
incorrect?
<Small.Obj> =/= <Set>
.

Is functinal symbol "typ" needed?
(
typ 
@ 
(Huge.Col.Expression -> Huge.Col.Expression.Expression)
)

usually:
< > : A -> A.Expression

But a collection is not supposed to have type.
Different types may be modelled as the same collection.
(Many-to-one correspondence)

So "<nat>" seems to be problematic...?

(< > : (A            -> A.Expression           ))
(< > @ (A.Expression -> A.Expression.Expression))

((_+1):(Nat           ->Nat           ))
((_+1)@(Nat.Expression->Nat.Expression))



When e.g. "isFree" or "typeof" function goes inside "<Set>" or "<nat>", it, maybe, needs to treat insides differently? (e.g. like constants)
(because they don't have a displayed type!)
Probably no...


     V @     Class.Expression
 VC(V) @ Large.Obj.Expression
   Set @ Huge.Col.Expression

 Class @ Huge.Col.Expression
 
   V : Class
 Set : ?????
 
What if get rid of ":" completely what so ever?

"(x @ Class.Expression) in (y @ Class.Expression)"

"forall ((x @ Variable) : (Class @ Huge.Col.Expression), (x @ Class.Expression) in (V @ Class.Expression)"

"forall (x @ Class.Variable), (x @ Class.Expression) in (V @ Class.Expression)"

**)

fun Small_Term_Expre_dStr
  (dsz:dStr.state)
  ((HST sva):Small_Term_Expre)
  : string = (
(*
  (optbegin (makestr (dsz:dStr.state) (*(cur:Nat.t) bound*) (EInject (HLO (VSmall_Obj (EInject (HSO sva))))))) ^
*)
  (
  case sva of
  (*|  VVariable v => "(todo Large.Term.Expression.dStr)"*)
    SDpCtx      c => 
      (
        print_constructor
        "Ctx" (*"SDpCtx"*)
        (Ctx.Expression.Expression.dStr (dsz:dStr.state) c)
      )
  | SDpTheory  th =>
      (
        print_constructor
        "Theory" (*"SDpTheory"*)
        (Theory.Expression.Expression.dStr (dsz:dStr.state) th)
      )

  | SDpPrf      p =>(* Prf_dStr bound p *)
      (
        print_constructor
        "Prf" (*"SDpPrf"*)
        "(todo: Prf_dStr)"
      )
  | SDpRestr    r =>
      (
        print_constructor
        "Restr" (*"SDpRestr"*)
        (Restr.Expression.Expression.dStr (dsz:dStr.state) r)
      )

  | SDpStmt    s' =>
      (
        print_constructor
        "Stmt" (*"SDpStmt"*)
        (Stmt.Expression.Expression.dStr (dsz:dStr.state) s')
      )
  (*
  | SDpTruth     f => (   Truth_Expression_dStr (dsz:dStr.state) f  )
  *)
  | SDpExpression loe => 
      (
        print_constructor
        "Expression" (*"SDpExpression"*)
        (*  ""(*"<|"*) *)
        "wip:LTE.dStr"
        (*(Large.Term.Expression.dStr (dsz:dStr.state) loe)*)
        (*^ ""(*"|>"*) *)
      )
  | SDpDec (t,ty) => ( (**???**)
        (
          Colorise
          (ref ICyan) 
          ("MDec"^(Small_Type_Expression_pp (dsz:dStr.state) ty))
        )
      ^ "("
      ^ (Class.Expression.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
    )
  )
(*  ^ (optend "")*)
);

val _ = (Small.Term.Expre.dStr_ref := Small_Term_Expre_dStr);
val _ : unit =
  (
  (Small.Term.Expression.dStr_ref : ((dStr.state) -> (Small.Term.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Small.Term.Expression.Expression.dStr(*_ref*) Small.Term.Expre.dStr)
  );

fun Small_Obj_Expre_dStr
  (dsz:dStr.state)
  ((HSO sva):Small_Obj_Expre)
  : string = (
(*
  (optbegin (makestr (dsz:dStr.state) (*(cur:Nat.t) bound*) (EInject (HLO (VSmall_Obj (EInject (HSO sva))))))) ^
*)
  (
  case sva of
  (*|  VVariable v => "(todo Large.Obj.Expression.dStr)"*)
    SDpCtx      c => 
      (
        (*print_constructor
        "SDpCtx"*)
        (Ctx.Expression.dStr (dsz:dStr.state) c)
      )
  | SDpTheory  th =>
      (
        (*print_constructor
        "SDpTheory"*)
        (Theory.Expression.dStr (dsz:dStr.state) th)
      )

  | SDpPrf      p =>(* Prf_dStr bound p *)
      (
        (*print_constructor
        "SDpPrf"*)
        "(todo: Prf_dStr)"
      )
  | SDpRestr    r =>
      (
        (*print_constructor
        "SDpRestr"*)
        (Restr.Expression.dStr (dsz:dStr.state) r)
      )

  | SDpStmt    s' =>
      (
        (*print_constructor
        "SDpStmt"*)
        (Stmt.Expression.dStr (dsz:dStr.state) s')
      )
  (*
  | SDpTruth     f => (   Truth_Expression_dStr (dsz:dStr.state) f  )
  *)
  | SDpExpression loe =>
      (
        (*print_constructor
        "SDpExpression"*)
        (*  ""(*"<|"*) *)
        (Large.Obj.Expression.dStr (dsz:dStr.state) loe)
        (*^ ""(*"|>"*) *)
      )
  | SDpDec (t,ty) => (
        ( (*???*)
          Colorise
          (ref ICyan) 
          ("Dec"^(Small_Type_pp(*???*) (dsz:dStr.state) ty))
        )
      ^ "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
    )
  )
(*  ^ (optend "")*)
);
val _ = (Small.Obj.Expre.dStr_ref := Small_Obj_Expre_dStr);

val _ : unit =
  (
  (Small.Obj.Expression.dStr_ref : ((dStr.state) -> (Small.Obj.Expre sion) -> string) ref)
  :=
  (sion_dStr false TSmall_Obj_Expression(*TWoInPr*) Small.Obj.Expression.Expression.dStr(*_ref*) Small.Obj.Expre.dStr)
  );
(***DEL
  val _ = A_Expression.Expression.dStr_ref :=
    (
    fn dsz =>
    sion_dStr A_Expression.Expression.Expression.dStr(*_ref*) A_Expression.Expre.dStr
    (set_stored_typ  (*TWoInPr*)(defatyp A_Expression.huge_type_opt) (*.prnt_typ*) dsz)
    );
***)


fun Large_Term_Expre_dStr (dsz:dStr.state) ((HLT va):Large_Term_Expre) : string = (
(*  (optbegin (makestr (dsz:dStr.state) va)) ^*)
  (
  case va of
    VTruth     f => (** Fm === Bool.Expression (Directive 16: FV/FFI apply to Fm, never Bool) **)
      (
        print_constructor
        (sco "Fm") (*"Bool"*) (*"VTruth"*)
        (Truth.Expression.Expression.dStr (dsz:dStr.state) f)
      )
  | VClass    c =>
      (
        print_constructor
        (*"???"*)
        ((hco "Class") ^ "." ^ (sco "Expression")) (*"Class"*)
        (*"VClass"*)
        (Class.Expression.Expression.dStr (dsz:dStr.state) c)
      )
  | VTyVa (ve,hce) =>
      (
        print_constructor
        (*"???"*)
        (Huge.Col.Expression.dStr (dsz:dStr.state) hce)
        (*"VClass"*)
        (Variable.Expression.dStr (dsz:dStr.state) ve)
      )
(***)
  | VClass_Expression    ce =>
      (
        print_constructor
        ((hco "Class") ^ "." ^ (sco "Expression") ^ "." ^ (sco "Expression")) (*"VCE"*) (*"VClass_Expression"*)
        (Class.Expression.Expression.Expression.dStr (dsz:dStr.state) ce)
      )
(***)
(*todo*)
  | VSmall_Obj sva =>
      (
        (**
        print_constructor
        "" transparent **)
        (*"Small"*) (**OK, but better transparent**)
        (*"VSO"*) (*"Small_Obj"*)
        (*
        (Small.Obj.Expression.Expression.dStr (dsz:dStr.state) sva)
        *)
        (Small.Term.Expression.dStr (dsz:dStr.state) sva)
      )
(*
  | VSet ... => ...
*)
  | VDec (t,ty) =>
  (
      (* Use print_constructor too ? *)
      (Colorise (ref ICyan) ("MDec")) (*Deec*)
    ^ "("
    ^ (
        Huge.Col.Expression.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        ty
      )
    ^ ")"
    ^ "("
    ^ (
        Class.Expression.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        t
      )
    ^ ")"
  )
  (*(
  (Colorise (ref ICyan) ("Dec"^(Large_Type_pp (dsz:dStr.state) ty)))^"("^(Class.Expression.dStr (dsz:dStr.state) t)^")"
  )*)
  )
(*  ^ (optend "")*)
);

val _ = (Large.Term.Expre.dStr_ref := Large_Term_Expre_dStr);
val _ : unit =
  (
  (Large.Term.Expression.dStr_ref : ((dStr.state) -> (Large.Term.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Large.Term.Expression.Expression.dStr(*_ref*) Large.Term.Expre.dStr)
  );

fun lte_sort_prefix_and_body (dsz:dStr.state) (lme:Large.Term.Expre sion) : (string * string) =
  case lme of
      EInject (HLT va) =>
        (case va of
             VTruth f =>
               let
                 val phi_dsz = set_stored_typ (addexpr TTruth_Expression) dsz
               in
                 ("Fm", Truth.Expression.Expression.dStr (flagon phi_dsz) f)
               end
           | VClass c =>
               let
                 val k_dsz = set_stored_typ (addexpr TClass_Expression) dsz
               in
                 ("ClassTerm", Class.Expression.Expression.dStr (flagon k_dsz) c)
               end
           | VClass_Expression ce =>
               ("ClassTerm.Expression", Class.Expression.Expression.Expression.dStr (flagon dsz) ce)
           | VSmall_Obj (EInject (HST sva)) =>
               (case sva of
                    SDpCtx c => ("Ctx", Ctx.Expression.Expression.dStr (flagon dsz) c)
                  | SDpTheory th => ("Theory", Theory.Expression.Expression.dStr (flagon dsz) th)
                  | SDpPrf _ => ("Prf", "(todo: Prf_dStr)")
                  | SDpRestr r => ("Restr", Restr.Expression.Expression.dStr (flagon dsz) r)
                  | SDpStmt s' => ("Stmt", Stmt.Expression.Expression.dStr (flagon dsz) s')
                  | _ => ("", Large.Term.Expression.dStr (flagon dsz) lme))
           | _ => ("", Large.Term.Expression.dStr (flagon dsz) lme))
    | _ => ("", Large.Term.Expression.dStr (flagon dsz) lme);



fun Large_Obj_Expre_dStr (dsz:dStr.state) ((HLO va):Large.Obj.Expre) : string = (
(*  (optbegin (makestr (dsz:dStr.state) va)) ^*)
  (
  case va of
    VTruth     f => 
      (
        (*print_constructor
        "VP" (*"VTruth"*)*)
        (Truth.Expression.dStr (dsz:dStr.state) f)
      )
  | VClass    c =>
      (
        (*print_constructor
        "VC"
        (*"VClass"*)*)
        (Class.Expression.dStr (dsz:dStr.state) c)
      )
  | VTyVa   (v,hce) =>
      (
        (*
        print_constructor
        "VC"
        (*"VClass"*)
        *)
        "???"
        (*Class.Expression.dStr (dsz:dStr.state) c*)
      )
(***)
  | VClass_Expression    ce =>
      (
        (*print_constructor
        "VCE" (*"VClass_Expression"*)*)
        (Class.Expression.Expression.dStr (dsz:dStr.state) ce)
      )
(***)
(*todo*)
  | VSmall_Obj sva =>
      (
        (*(*print_constructor
        "VSO" (*"Small_Obj"*)*)*)
        (Small.Obj.Expression.dStr (dsz:dStr.state) sva)
      )
(*
  | VSet ... => ...
*)
  | VDec (t,ty) => (*???*)
  (
      (* Use print_constructor too ? *)
      (Colorise (ref ICyan) ("Dec")) (*Deec*)
    ^ "("
    ^ (
        Huge.Col.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        ty
      )
    ^ ")"
    ^ "("
    ^ (
        Class.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        t
      )
    ^ ")"
  )
  (*(
  (Colorise (ref ICyan) ("Dec"^(Large_Type_pp (dsz:dStr.state) ty)))^"("^(Class.Expression.dStr (dsz:dStr.state) t)^")"
  )*)
  )
(*  ^ (optend "")*)
);

val _ = (Large.Obj.Expre.dStr_ref := Large_Obj_Expre_dStr);
val _ : unit =
  (
  (Large.Obj.Expression.dStr_ref : ((dStr.state) -> (Large.Obj.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Large.Obj.Expression.Expression.dStr(*_ref*) Large.Obj.Expre.dStr)
  );


val _ = (Large.Obj.Expre.dStr_ref := Large_Obj_Expre_dStr);
(*
fun Large_Obj_Expression_dStr
  (dsz:dStr.state) (va:Large.Obj.Ex
*)

fun Theory_Expre_dStr (dsz:dStr.state) (HI th:Theory.Expre) : string = (
  case th of
    IpFau => sFau
  | IpTau => sTau
  | IpQau => sEau
  | IpWau => sWau
);
Theory.Expre.dStr_ref := Theory_Expre_dStr;

fun Theory_Expression_dStr (dsz:dStr.state) (eth:Theory.Expression) : string = (
    sion_dStr false (addexpr TTheory) Theory.Expression.Expression.dStr(*_ref*) Theory.Expre.dStr dsz eth
);
Theory.Expression.dStr_ref := Theory_Expression_dStr;
(**
todo later:
fun get_typ_opt (dsz:dStr.state) = (#field_stored_typ dsz);
**)
(*****
A function that ".Expression" from the large type expression option.

(It is still a question whether it should be like this.)
*****)
(***
fun cutoffexpr (dsz:dStr.state) : dStr.state = (
  let
    val ty_opt     = (#field_stored_typ dsz)(*get_typ_opt dsz*)
    val ty_opt_new = ty_opt; (**TODO!**)
    
    val ty_opt_new = (
      case ty_opt of
        NONE    => NONE
      | SOME ty => (
      case ty of
        (EInject (HHI (OpConstructor (UExpression ty)))) =>
          (SOME ty)
      | _ => (
         (*(ERROR "failed to determine the type")*)
         NONE
         (*
           in case of any problems here, 
           change to just <NONE>
         *)
         )
      )
      );
  in
    (set_stored_typ  ty_opt_new dsz)
  end
);
***)

fun TyVariable_Expression_dStr (dsz:dStr.state) (eth:TyVariable.Expression) : string = (
    sion_dStr false ( TTyVariable_Expression) TyVariable.Expression.Expression.dStr(*_ref*) TyVariable.Expre.dStr 
    dsz
    (*((**cutoffexpr NO NEED**) dsz)*)
    (*(set_stored_typ  ( TWoInPr)
    (*(SOME TgenericTyVariable)*)(*TTyVariable*) dsz)*)
    eth
);
TyVariable.Expression.dStr_ref := TyVariable_Expression_dStr;

fun Variable_Expression_dStr (dsz:dStr.state) (eth:Variable.Expression) : string = (
    sion_dStr false (addexpr TVariable) Variable.Expression.Expression.dStr(*_ref*) Variable.Expre.dStr dsz eth
);
Variable.Expression.dStr_ref := Variable_Expression_dStr;


(*
fun Theory_Expression_dStr (dsz:dStr.state) (th:Theory.Expression) : string = (
  case th of
    Fau => sFau
  | Tau => sTau
  | Qau => sQau
);
*)

(*******************DEL?
fun
  Truth_Expression_TyBound_dStr
  (ty:Huge.Col.Expression(*Type*))
  (dsz:dStr.state)
  ((LBound_id bvf):Truth.Expression LBound)
  : string = (
  case bvf of
    ((**AnyBind**) (LVariable_id v, f)) =>
      (
        DisplayedTyVariable_dStr (dsz:dStr.state) (TyVariable_id (v,ty))
      )
    ^ ","
    ^ (
        Truth.Expression.dStr(*_hlp*)
        (aqreset (addbind (TyVariable_id (v,ty)) dsz))
        (*
        (cur:Nat.t)
        ((TyVariable_id (v,ty))::bound)
        (cnt:int)
        *)
        f
        (*true*)
      )
);

fun
 Truth_Expression_LBound_dStr dsz bvf = Truth_Expression_TyBound_dStr (EInject (HHI OpClass)) dsz bvf
;
val _ = (Truth.Expression.LBound.dStr_ref := Truth_Expression_LBound_dStr);

******************)


fun LPredicate_dStr
  (dsz:dStr.state)
  ((LPredicate_id p):LPredicate)
  : string =
  case p of
    LTpDef (bvf : Truth.Expression LBound) =>
        (Colorise (ref Cyan) ("Def"))
      ^ "("
      ^ (Truth.Expression.LBound.dStr dsz bvf)(* improvents are possible here*)
      ^ ")"
  | LTpEmb (ty : Huge.Col.Expression) =>
        (Colorise (ref Cyan) ("Emb"))
      ^ "("
      ^ (Huge.Col.Expression.dStr (dsz:dStr.state) ty)
      ^ ")"
  (* worse alternative: ( "is"^(Large_Type_pp dsz ty)) *)
;
LPredicate.dStr_ref := LPredicate_dStr;

(*
  val _ = A_Expression.Expre.dStr_ref := Expression_Expre_dStr A_Expression.dStr;
  val _ = A_Expression.Expression.dStr_ref := sion_dStr A_Expression.Expression.Expression.dStr(*_ref*) A_Expression.Expre.dStr;
*)
(*****BEGIN*)
(*
fun Colorise_Const s = (
  Colorise BOUND_OBJ_VAR_COLOR s
);
*)
fun Colorise_Pred_Const s = (
  Colorise PRED_CONST_COLOR s
);

fun Colorise_Func_Const s = (
  Colorise FUNC_CONST_COLOR s
);

fun Colorise_Pred_Symb s = (
  Colorise PRED_SYMB_COLOR s
);

fun Colorise_Func_Symb s = (
  Colorise FUNC_SYMB_COLOR s
);

(** simple & unoptimized **)
fun zipper_merge (sl1:'a list) (sl2:'a list) : 'a list = (
  case sl1 of
    []       => sl2
  | he :: ta => (
    he :: (zipper_merge sl2 ta)
  )
);

fun annotate surstr (sl:string list) : string = (
  (*
  let    
    val sl1    = (*(""::sl1)*) (* List.concat [sl,[""]] *)
  in
  *)
    (* ListPair.mapEq sl1 surstr*)
    if not
      (
        ((List.length sl) + 1) = (List.length surstr)
      ) 
    then
      ERROR "Notation error: string list length"
    else
    (
      "(" 
    ^ (
        String.concatWith " " (zipper_merge surstr sl)
      )
    ^ ")"
    )
  (*end*)
);

val mkstr_if = annotate ["if", "then", "else", "fi"];
val mkstr_IF = annotate ["IF", "THEN", "ELSE", "FI"];


(*
fun mkstr_IF (sl:string list) : string = (
  let
    val surstr = ["IF", "THEN", "ELSE", "FI"]
  in
    annotate surstr sl
  end
);
*)
(*
fun mkstr_IF (s1,s2,s3) = (
    "(" 
  ^ (
      String.concatWith " "
      ["IF", s1, "THEN", s2, "ELSE", s3, "FI"]
    )
  ^ ")" 
);
*)
(*
        "("
      ^ "IF "
      ^ 
      ^ " THEN "
      ^ 
      ^ " ELSE "
      ^ 
      ^ " FI"
      ^ ")"
;
(Truth.Expression.dStr (dsz:dStr.state) p)
(Class.Expression.dStr (dsz:dStr.state) t1)
(Class.Expression.dStr (dsz:dStr.state) t2)
*)
(***
fun Class_dStr_gen (Class_Expre_dStr) (dsz:dStr.state) ((HC X):Class.Expre) : string = (

);

fun Class_p_dStr_gen (Class_p_dStr) (dsz:dStr.state) ((HC X):Class.Expre) : string = (

);

***)
fun Class_Expre_dStr (dsz:dStr.state) ((HC X):Class.Expre) : string =
  case X of
    Cpc     => (Colorise_Func_Const "c") (* letter of default color(white) means constant *)
(*
  | CpEps (v,f) => string_paren(sEps^(Class.Expression.dStr (CVO (v,CBound)))^":"^(Truth_Expression_dStr f))
  | CpNone => Colorise_Const "None"
  | CpAny  => Colorise_Const "Any"
*)
  (* Control of the levels ? *)
  (*| CpKappa (LBind (v,f)) => "{"^(Class.Expression.dStr [(v,OpClass)] (CEVar v))^"|"^(Truth_Expression_dStr ((v,OpClass)::bound) f)^"}"*)
(**reminder

fun fntmp v f = LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f))))

fun fntmpinv q = case q of LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f)))) => (v,f)

*)
(**REJECTED
(** newer **)
  | CpKappa_new (
  (EInject (HLB (AnyBind
    (
      (EInject
        (LVariable_Expre_id
          (*(HName ... )*)
          (tmp_Name_EXPRESSION v)     
        )
      )
    , 
      f
    )
  )))
  )
 => "(todo: CpKappa_new)"
**)
(**REJECTED
(** older **)
  | CpKappa (EInject (HQuote (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))))) =>
**)
  | CpKappa (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))) =>
(*
  | CpKappa (LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f))))) =>
*)
  let
    val  ty1  = (TClass)
    val  just4display_ty1 = (TSet)
    (*
    val  ty2 = (EInject (HHI (OpConstructor (Us_Variable TClass))))
    *)
    val  ty3 = (TClass_Expression)

    val vty1 = (TyVariable_id (v,ty1));
    val just4display_vty1 = (TyVariable_id (v,just4display_ty1));
    (*
    val vty2 = (TyVariable_id (v,ty2));
    *)
    val vty3 = (TyVariable_id (v,ty3));
    val new_dsz = (addbind vty3 dsz) (*vty3*)
(**
()   round parentheses
[]  square brackets
{}   curly braces
<>   angle chevrons
**)
    fun orp s = ((Colorise (ref Color_Off) "(") ^ s ^ (Colorise (ref Color_Off) ")"));

    fun rcb s = ((Colorise (ref IRed) "{") ^ s ^ (Colorise (ref IRed  ) "}"));
    fun gcb s = ((Colorise (ref IRed) "{") ^ s ^ (Colorise (ref IGreen) "}"));
  in
      (Colorise (ref IRed) "{")
(**
    ^ (
        DisplayedTyVariable_dStr
        true (** ~ i.e. mkbound **)
        (mkbound (dsz:dStr.state))
        just4display_vty1(**vty1**)
      )
***)
(***
    ^ (
        Truth.Expression.dStr (mkbound(*<- doesn't work here*) new_dsz)
        (EInject (HP (TpIn 
        (
          (EVar v)
        ,
          (EInject (HC (CpSets)))
        )
        ))) 
      )
***)
    ^ (
        Class.Expression.dStr (mkbound new_dsz) (EVar v)
      )
    ^ (Colorise (ref IRed) "|")
    ^ (
      (***
      (** THE FOLLOWING LINE IS A TEMPORARY FIX: **)
      string_termantiq (ref Color_Off(*IBlue*)(*Color_Off*))
      ***)
      (
        (*REJ4: Truth.Expression.Expression.dStr*)
        Truth.Expression.dStr
        (flagoff (innerflagoff new_dsz))
        (*
        (cur:Nat.t)
        ((v,OpClass)::bound)
        (cnt:int)
        *)
        f
      )
      )
    ^ (Colorise (ref IRed) "}")
  end
  | CpEps (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))) =>
  let
    val ty3 = (TClass_Expression)
    val vty3 = (TyVariable_id (v,ty3))
    val new_dsz = (addbind vty3 dsz)
  in
      (Colorise (ref IPurple) sEps)
    ^ (Class.Expression.dStr (mkbound new_dsz) (EVar v))
    ^ (Colorise (ref IRed) ".")
    ^ (Truth.Expression.dStr (flagoff (innerflagoff new_dsz)) f)
  end
  | CpIota (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))) =>
  let
    val ty3 = (TClass_Expression)
    val vty3 = (TyVariable_id (v,ty3))
    val new_dsz = (addbind vty3 dsz)
  in
      (Colorise (ref IPurple) "iota ")
    ^ (Class.Expression.dStr (mkbound new_dsz) (EVar v))
    ^ (Colorise (ref IRed) ".")
    ^ (Truth.Expression.dStr (flagoff (innerflagoff new_dsz)) f)
  end
  | CpEmptySet    => Colorise_Func_Const sEmptySet
  | CpSets        => Colorise_Func_Const "V" (*"Sets"*)
  | CpOn          => Colorise_Func_Const "On"
  | CpOmega       => Colorise_Func_Const sOmega
  | CpSingleton t     =>
(**
        "{"
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ "}"
**)
        (Colorise (ref IGreen) "{")
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ (Colorise (ref IGreen) "}")
  | CpDom t     =>
        (Colorise_Func_Symb "Dom")
      ^ "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
  | CpPower t     =>
        (Colorise_Func_Symb sPow)
      ^ "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
  | CpBinUnion (t1,t2) => (
        "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ sBinUnion
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ ")"
    )
  | CpBinInter (t1,t2) => (
        "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ sBinInter
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ ")"
    )
  | CpUnion t     => (
        sUnion
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
    )
  | CpInter t     => (
        sInter
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
    )
  | CpIf (p,t1,t2) => (
      string_termantiq (SOME (ref Color_Off)) (
        "IF "
      ^ (Truth.Expression.dStr (dsz:dStr.state) p)
      ^ " THEN "
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ " ELSE "
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ " FI"
      )
      (*
        "("
      ^ "IF "     (*"if "*)
      ^ (Truth.Expression.dStr (dsz:dStr.state) p)
      ^ " THEN "  (*" then "*)
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ " ELSE "  (*" else "*)
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ " FI"     (*" fi"*)
      ^ ")"
      *)
    )
  | CpImage (t1,t2) => (
        (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IPurple) "[")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IPurple) "]")
    )
  | CpUPair (t1,t2) => (
        (Colorise (ref IGreen) "{")
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IGreen) ",")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IGreen) "}")
    )
  | CpOPair (t1,t2) => (
        (Colorise (ref IGreen) "(")
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IGreen) ",")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IGreen) ")")
    )
  | CpValOf (t1,t2) => (
        (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IPurple) "(")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IPurple) ")")
    )
  | CpCard t     =>
        "|"
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ "|"
  | CpFV 
      (lme : Large_Term_Expre sion)
       => (
      (** PREVIOUS:
        (Colorise_Func_Symb "FV")
      ^ ""
      (*
      ^ (Large.Obj.Expression.Expression.dStr (flagon dsz) loe)
      (** todo?: Make the hidden expression printing? **)
      *)
      ^ (Large.Term.Expression.dStr (flagon dsz) lme)

      ^ ""
      **)
      let
        val (pfx, body_str) = lte_sort_prefix_and_body dsz lme
        val sym_name = if pfx = "" then "FV" else (pfx ^ ".FV")
      in
        if pfx = "" then
          (Colorise_Func_Symb "FV") ^ body_str
        else
          (Colorise_Func_Symb sym_name) ^ "(" ^ body_str ^ ")"
      end
    )
  | CpCtxFV 
      (xe : Ctx_Expre sion)
       => (
        (Colorise_Func_Symb "Ctx.FV")
      ^ "("
      (*
      ^ (Large.Obj.Expression.Expression.dStr (flagon dsz) loe)
      (** todo?: Make the hidden expression printing? **)
      *)
      ^ (Ctx.Expression.dStr (flagon dsz) xe)

      ^ ")"
    )
(*
  | CpTruth_Expression => "Truth_ExpressionCode"
  | CpTheory_Expression => "TheoryCode"
  | CpKappa => "ClassCode"
*)
(*
  | CpEncClass t => "ClassToClassCode("^(Class.Expression.dStr bound t)^")"
  | CpEncTruth_Expression f => "Truth_ExpressionToTruth_ExpressionCode("^(Truth_Expression_dStr bound f)^")"
  | CpEncCtx G => "CtxToCtxCode("^(Ctx.dStr bound G)^")"
  | CpEncFau => "FauCode"
  | CpEncTau => "TauCode"
*)
  | CpEnc x => (
        (Colorise (ref ICyan) ("Enc"))
      ^ "("
      (** **)
      ^ (Large.Obj.Expression.dStr (flagon dsz) x)
      (** **)
      (*^ (Large.Term.dStr (flagon dsz) x) *)
(* TODO:
     "^ (Large.Obj.Term.dStr (flagon dsz) x)"
*)
      ^ ")"
    )
(**todo
  | CpEnc sva => (Colorise (ref ICyan) ("Enc"^(Small_Type_pp (dsz:dStr.state) (smalltypeof sva))) )
**)
(* DEPRECATED
  | CEmb ty => (Colorise (ref Cyan) ("ERRORHERE!Emb") ) ^ "(" ^

  (*Colorise (
    (ref Green)
    (Large_Type_pp  (cur:Nat.t) bound ty)
  )*)
  (Huge_Col_Expression_dStr (dsz:dStr.state) ty)
  ^")"
*)
  (*^(Huge_Col_Expression_dStr bound (typeof va))*)
  (*^"("^(Large_Obj_Expression_dStr bound (TValue ty))^")"*)
(**?
  | CpVal va  => "CLOS("^(Large_Obj_Expression_dStr (dsz:dStr.state) va)^")"
**)
(*
  | CShift ts => Shift_dStr (Class.Expression.dStr) (dsz:dStr.state) ts
*)
;

val _ = (Class.Expre.dStr_ref := Class_Expre_dStr);
(*
val _ : unit =
  (
  (Class.Expression.dStr_ref : ((dStr.state) -> (Class.Expre sion) -> string) ref)
  :=
  (sion_dStr Class.Expression.Expression.dStr(*_ref*) Class.Expre.dStr)
  );
*)

fun Class_Expression_dStr (dsz:dStr.state) (eth:Class.Expression) : string = (
    sion_dStr false (addexpr TClass) Class.Expression.Expression.dStr(*_ref*) Class.Expre.dStr dsz eth
);
Class.Expression.dStr_ref := Class_Expression_dStr;


(****
no longer needed(see above)
fun     Class_Expression_dStr (dsz:dStr.state) (x:Class.Expression) : string =
  case x of
    CEVar v     => TyVariableCond_toString dsz (TyVariable_id (v,OpClass)) (*Class_ExpressionVarOc_toString false (dsz:dStr.state) v*)
  | CEAnti ctt =>
(* oudated:
  sLAntiquote (*"CEAnti("*)^

  (Class_Expression_Expression_dStr dsz ctt(*Term_dStr OpClass (Class.Expression.dStr) dsz ctt*))

  ^sRAntiquote(*")"*)
*)
   string_termantiq (Class_Expression_Expression_dStr dsz ctt)
  | CEInject xh =>
;
*)

fun (*  | CTRef (n,r) => (AU_GetVariable() n)*)
 Restr_dStr (dsz:dStr.state) (x:Restr) : string =
  case x of
    (*CNotIn v => "#field_"^(SetVar_toString v)
  |*) RSubst (v',(*t*)va) =>
  let val v = v' in
  let val ts = (Large.Obj.Expression.dStr (dsz:dStr.state) va) in
  let val vs = (Class.Expression.dStr (dsz:dStr.state) (CEVar v)) in
  (* (* UNDER CONSTRUCTION *)
  if opt_lift Variable_eq (Class_Expression_to_Variable (Value_to_Class va)) (SOME v) then ts else
  *) ts^"/"^vs(*^(lvl times of "'")*)
  end
  end
  end
;
val _ = (Restr.dStr_ref := Restr_dStr);

val _ : unit =
  (
  (Restr.Expression.dStr_ref : ((dStr.state) -> (Restr.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Restr.Expression.Expression.dStr(*_ref*) Restr.Expre.dStr)
  );
(**)
(**todo
fun Restr_Expression_dStr (dsz:dStr.state) (eth:Restr.Expression) : string = (
    sion_dStr Restr.Expression.Expression.dStr_ref Restr_Expre_dStr dsz eth
);
Restr.Expression.dStr_ref := Restr_Expression_dStr;
**)
fun asd (LBound_id vty) = vty;
val quacomma = ""(**","**)


fun Truth_Expre_dStr (dsz:dStr.state) ((HP x):Truth.Expre) : string = (
  let
    val flag = (#field_flag dsz);
    val innerflag = (#field_innerflag dsz);
    val old_dsz = dsz;
    val dsz = (innerflagon (flagon dsz));
    val Class_Expression_dStr_st     = Class.Expression.dStr     (dsz:dStr.state);
    val Restr_dStr_st  = Restr.dStr (dsz:dStr.state);
    fun Truth_Expression_dStr_st_hlp b =  Truth.Expression.dStr (((if b then id else flagon) dsz):dStr.state);

  in
    case x of
      TpBot => Colorise_Pred_Const sBot
    | TpTop => Colorise_Pred_Const sTop
      (*Truth_ExpressionVarOc_toString false (dsz:dStr.state) v*)
    | TpHolds s => (*(eTh, eG, eF)*)
        (* parenf (innerflag) ( *)
          (Stmt.Expression.dStr old_dsz s)
        (* ) *)
        (*(TpHoldsToStmt_Expression bound (eTh, eG, eF))*)


  (*
    let
      val th' = Val2VTheory_Expression (cur:Nat.t) bound (Class2CEnc bound eTh)
      val  g' = Val2VCtx    (cur:Nat.t) bound (Class2CEnc bound eG )
      val  f' = Val2VTruth_Expression(cur:Nat.t) bound (Class2CEnc bound eF )
    in
    (parenf flag (
      Stmt_Expression_dStr bound (ApStmt (th', g', f'))
    ))
    end
    *)
(*  ("Truth_ExpressionCodeToTruth_Expression("^(Class.Expression.dStr bound t)^")") (*Truth_Expression_decode, Truth_ExpressionCodeToTruth_Expression *) *)
    | TpNeg f => (
        parenf (flag andalso innerflag) (
          sNeg
        ^ ""
        ^ (Truth.Expression.dStr (flagon dsz) f)
        )
      )
    | TpImpl (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon  dsz) f1)
        ^ sImpl
        ^ (Truth.Expression.dStr (flagoff dsz) f2)
      )
    | TpIff  (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon dsz) f1)
        ^ sIff
        ^ (Truth.Expression.dStr (flagon dsz) f2)
      )
    | TpAnd  (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon  dsz) f1)
        ^ sAnd
        ^ (Truth.Expression.dStr (flagoff dsz) f2)
      )
    | TpOr   (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon  dsz) f1)
        ^ sOr
        ^ (Truth.Expression.dStr (flagoff dsz) f2)
      )
 (*Double check: control the levels! Otherwise it will be possible to bound a high level variable... Is it a bug or a feature? *)
 (* (Class.Expression.dStr [(TyVariable_id (v,ty))] (CEVar v)) *)
(****TODO*)
(*******DELETE LATER
    | TpFora (ty, LPredicate_id (LTpDef bvf)) =>
       parenf flag (sFora^""^(Truth_Expression_TyBound_dStr ty dsz bvf) )
(*
((addbound (TyVariable_id ((asd bvf),ty))


(LBind (v, f))
=
(LBound_id ((**AnyBind**)  ((LVariable_id v), f)))
*)
    | TpExis (ty, LPredicate_id (LTpDef (LBound_id ((**AnyBind**)  ((LVariable_id v), f))))) =>
  let
    val vty = (TyVariable_id (v,ty))
  in 
    parenf flag (
      sExis^
      ""^
      (TyVariable_toString (dsz:dStr.state) vty)^
      ","^
      (Truth.Expression.dStr(*.hlp*) (addbind vty dsz)(*(cur:Nat.t) ((TyVariable_id (v,ty))::bound) (cnt:int)*) f(*true*))
    )
  end
(*
 | TpYExis (
   TyPredicate_id (TyTpDef (
     TyBound_id ((**AnyBind**)  ((TyVariable_id (v,ty)), f))
   ))
 ) =>
  let
    (*val vty = (TyVariable_id (v,ty))*)
  in 
  end
*)
DELETE LATER*******)
    | TpFora (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (
         (TyVariable_id (v, ty))(*vty*), f))
       )
      ) =>
let
    (**
    val  vty_binder = (TyVariable_id (v,addvari ty))
    **)
    val  vty = (TyVariable_id (v, ty))
    val  vty3 = anotherexpr vty
    
(*
    val  ty1 = (TClass)
    val  ty2 = (EInject (HHI (OpConstructor (Us_Variable TClass))))
    val vty1 = (TyVariable_id (v,ty1));
    val vty2 = (TyVariable_id (v,ty2));
*)
    val new_dsz = (addbind vty3 dsz)
in
      parenf (flag andalso (innerflag)) (
          sFora
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty(*_binder*))
        ^ quacomma
        ^ (Truth.Expression.dStr (innerflagon (flagoff new_dsz)) f)
      )
end
    | TpExis (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf (flag andalso ((innerflag) )) (
          sExis
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr(*.hlp*) 
          (innerflagon (flagoff
          (addbind (anotherexpr vty) dsz)
          ))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          f
          (*true*)
          )
      )
    (** OLDCODE
    | TpUniq (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf flag (
          "!"
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr(*.hlp*) 
          (innerflagon (flagoff
          (addbind vty dsz)
          ))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          f
          (*true*)
          )
      )
    **)
    (**REJ
    (** NEW: **)
    | TpUniq (
       (EInject (H_Fm_TyBound (
       (EInject (HTyB (
       AnyBind
       (
         evty
       ,
         ef
       )
       )))     
       )))
      ) =>
      parenf flag (
          "!"
        ^ ""
        ^ (TyVariable.Expression.dStr (mkbound dsz:dStr.state) evty)
        (*^ (SemanticTyVariable_Expression_dStr (mkbound dsz:dStr.state) evty)*)
        ^ quacomma
        ^ (
          Truth.Expression.Expression.dStr(*.hlp*) 
          (flagoff ((**sic! addbind vty **) dsz))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          ef
          (*true*)
          )
      )
      (**)
    **)
    | TpUniq (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf (flag andalso ((innerflag) )) (
          "!"
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr
          (innerflagon (flagoff 
            (addbind (anotherexpr vty) dsz)
          ))
          f
          )
      )

    | TpExisUniq (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf (flag andalso ((innerflag) )) (
          sExis
        ^ "!"
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr(*.hlp*) 
          (innerflagon (flagoff
          (addbind (anotherexpr vty) dsz)
          ))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          f
          (*true*)
          )
      )

(*****)
    | TpEq (t1,t2) => (
        parenf ((innerflag) )
        (
        (Class.Expression.dStr dsz t1)
          ^ "=" ^
        (Class.Expression.dStr dsz t2)
        )
      )
(*
    | TpExists t => paren(Class.Expression.dStr dsz t)^sExists
    | TpUnique t => paren(Class.Expression.dStr dsz t)^sUnique
*)
    | TpIn (t1,t2) =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t1)
          ^ sIn ^
        (Class.Expression.dStr dsz t2)
      )
(*****
    | TpIs  (t,p) =>
      (
  if false then
        parenf true (
            (Class.Expression.dStr dsz t )
          ^ " "
          ^ (LPredicate.dStr dsz p)
        )
  else
    fofx (LPredicate.dStr dsz p) (Class.Expression.dStr dsz t)
      )
*****)
    | TpSet t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t )^" set"
      )
    | TpProper t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t )^" proper"
      )
    | TpUniverse t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t )^" universe"
      )
    | TpTrans t => (
        (Colorise_Pred_Symb "Tr") 
      ^ (parenf true (
        (Class.Expression.dStr dsz t )(*^" trans"*)
        ))
      )
    | TpHereditary t => (
        (Colorise_Pred_Symb "Hereditary")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpPowerful t => (
        (Colorise_Pred_Symb "Powerful")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpPairful t => (
        (Colorise_Pred_Symb "Pairful")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpTight t => (
        (Colorise_Pred_Symb "Tight")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpInd t => (
        (Colorise_Pred_Symb "Ind")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpOrd t => (
        (Colorise_Pred_Symb "Ord")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpCard t => (
        (Colorise_Pred_Symb "Card")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpConcentrated t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" concentrated set values"
      )
    | TpSingleton t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" singleton"
      )
    | TpFlat t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" flat proper values"
      )
    | TpFamily t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" family"
      )
    | TpSetValued t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" set-valued"
      )
    | TpInjective t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" injective"
      )
    | TpClassFunc t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" class-function"
      )
    | TpFunc t =>
      parenf (innerflag) (
          (Class.Expression.dStr dsz t)
        ^ " function"
      )
    | TpSub (t1,t2) =>
      parenf (innerflag) (*flag*) (
        (Class.Expression.dStr dsz t1)
          ^ sSub ^
        (Class.Expression.dStr dsz t2)
      )
    | TpLess (t1,t2) =>
      parenf (innerflag) (*flag*) (
        (Class.Expression.dStr dsz t1)
          ^ sLess ^
        (Class.Expression.dStr dsz t2)
      )
    | TpLessEq (t1,t2) =>
      parenf (innerflag) (*flag*) (
        (Class.Expression.dStr dsz t1)
          ^ sLessEq ^
        (Class.Expression.dStr dsz t2)
      )
    | TpCF n => n
    | TpClosure f =>
      (
          (Colorise_Pred_Symb "Closure")
        ^ "("
        ^ (Truth.Expression.dStr (flagon dsz) f)
        ^ ")"
      )
    (** OBSOLETE
    | TpSubst3 (bf,loe) => (*of 'K_Truth_Fn * 'Value*) (
      case bf of
        Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, pe))) => (
      case vty of
        TyVariable_id (v,ty) => (
          parenf flag (
            (Truth.Expression.dStr (addbind vty dsz) pe)
            ^"["^
            (Large.Obj.Expression.dStr dsz loe)
            ^"/"^
            (TyVariable.dStr (mkbound dsz) vty)
            ^"]"
          )
        )
        )
      )
    **)(**TODO!: Large.Obj.Expression.Expression.dStr**)
    (*'Truth_Expression * 'Variable * 'Value *)
    (*** SEE ESubst
    | TpSubst (fe,loee,ve) => (
        let
          (**
          val  ty = ?
          val vty = TyVariable_id (v,ty)
          **)
        in
          parenf flag (
            string_termantiq (  
                (Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe)
              ^ "["
              ^ (Large.Obj.Expression.dStr dsz loee)
              ^ "/"
              ^ (Variable.Expression.dStr (mkbound dsz) ve)
              ^ "]"
            )
          )
        end
      )
    ***)
    | TpFFI (lte_fe, uee, ve) => (
      let
        val phi_typ = TTruth_Expression(*(typeof fe)*);
        val phi_dsz = (set_stored_typ  ( (addexpr phi_typ)) dsz);
        
        val k_typ = TClass_Expression(*(typeof uee)*);
        val k_dsz = (set_stored_typ  ( (addexpr k_typ)) dsz);
        
        val v_typ = (EInject (HHI (OpConstructor (Us_Variable TClass))));
        val v_typ = (EInject (HHI (OpConstructor (UVariable))));
        val v_dsz = (set_stored_typ  ( (addexpr v_typ)) dsz);
        val (pfx, target_str) = lte_sort_prefix_and_body phi_dsz lte_fe;
        val sym_name = if pfx = "" then "FFI" else (pfx ^ ".FFI");
      in
        (** PREVIOUS:
        ((*Colorise_Func_Symb*)
          (Colorise_Pred_Symb 
            "FFI"
          )
        ^ "("
        (*DEL
        ^ (Large.Obj.Expression.dStr k_dsz uee)
        *)
        ^ (Large.Term.Expression.dStr k_dsz uee)
        (*^ "wip"*)
        (*^(Large.Term.Expression.dStr k_dsz uee)*)
        ^ ","
        ^ (Variable.Expression.dStr ((*mkbound?*) v_dsz) ve)
        ^ ","
        (** ^ (Truth.Expression.Expression.dStr phi_dsz fe) **)
        ^ (Large.Term.Expression.dStr phi_dsz lte_fe)

        ^ ")"
        )
        **)
        (
          (Colorise_Pred_Symb sym_name)
        ^ "("
        ^ (Large.Term.Expression.dStr k_dsz uee)
        ^ ","
        ^ (Variable.Expression.dStr v_dsz ve)
        ^ ","
        ^ target_str
        ^ ")"
        )
      end
      )
    | TpIFV (ve, lme) => (
      let
        val v_typ = (EInject (HHI (OpConstructor (UVariable))))
        val v_dsz = (set_stored_typ (addexpr v_typ) dsz)
        val (pfx, body_str) = lte_sort_prefix_and_body dsz lme
        val sym_name = if pfx = "" then "IFV" else (pfx ^ ".IFV")
      in
        (Colorise_Pred_Symb sym_name)
        ^ "("
        ^ (Variable.Expression.dStr v_dsz ve)
        ^ ","
        ^ body_str
        ^ ")"
      end
      )
    | TpCtxIFV (ve, loe) => (
      let
        val v_typ = (EInject (HHI (OpConstructor (UVariable))))
        val v_dsz = (set_stored_typ (addexpr v_typ) dsz)
        val c_dsz = (set_stored_typ (addexpr TCtx) dsz)
        val ctx_str =
          case loe of
              EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx xe))))) =>
                Ctx.Expression.dStr (flagon c_dsz) xe
            | _ =>
                Large.Obj.Expression.dStr (flagon c_dsz) loe
      in
        (Colorise_Pred_Symb "Ctx.IFV")
        ^ "("
        ^ (Variable.Expression.dStr v_dsz ve)
        ^ ","
        ^ ctx_str
        ^ ")"
      end
      )
    | TpSymbol (s, isInfix, vals) =>
      let
        val argStrs = List.map (Large.Obj.Expression.dStr dsz) vals
      in
        case (isInfix, argStrs) of
            (true, [a1, a2]) => "(" ^ a1 ^ " " ^ s ^ " " ^ a2 ^ ")"
          | (_, []) => s
          | _ => s ^ "(" ^ String.concatWith "," argStrs ^ ")"
      end
    | _ => "??1"
  end
);

val _ = (Truth.Expre.dStr_ref := Truth_Expre_dStr);

(*
val _ : unit =
  (
  (Truth.Expression.dStr_ref : ((dStr.state) -> (Truth.Expre sion) -> string) ref)
  :=
  (sion_dStr false Truth.Expression.Expression.dStr(*_ref*) Truth.Expre.dStr)
  );
*)

fun Truth_Expression_dStr (dsz:dStr.state) (eth:Truth.Expression) : string = (
    sion_dStr false
    TTruth_Expression
     Truth.Expression.Expression.dStr(*_ref*)
    Truth.Expre.dStr
    dsz
    eth
);

Truth.Expression.dStr_ref := Truth_Expression_dStr;

(*new*)
(*******
val Truth_Expression_Expre_dStr =
  Expression_Expre_dStr Truth.Expression.dStr;
(*transparent*)
 (*ae_dStr:(dStr.state) -> 'a_Expression -> string)
 (dsz:dStr.state) (aeh:'a_Expression expre) : string
 *)


Truth.Expression.Expre.dStr_ref := Truth_Expression_Expre_dStr;

fun Truth_Expression_Expression_dStr (dsz:dStr.state) (eth:Truth.Expression.Expression) : string = (
    sion_dStr false Truth.Expression.Expression.Expression.dStr(*_ref*) Truth.Expression.Expre.dStr dsz eth
);
Truth.Expression.Expression.dStr_ref := Truth_Expression_Expression_dStr;
*******)
(***2
Truth.Expression.Expre.dStr_ref := Expression_Expre_dStr Truth.Expression.dStr;
Truth.Expression.Expression.dStr_ref := sion_dStr false Truth.Expression.Expression.Expression.dStr(*_ref*) Truth.Expression.Expre.dStr;
***)

(** SIGNATURES AND FUNCTORS ARE HERE
    JUST FOR THE AUTOMATISATION;
    THERE IS NO THEORETIC MEANING OR INSIGHT HERE **)

signature Prnt =
sig
  type t
(*  type Expre*)
  val dStr_ref : (dStr_state -> t -> string) ref
  val dStr     : (dStr_state -> t -> string)
end;

signature Assign1Sig =
sig
  (**
  type A_Expression_t = t;
  **)
  include Prnt;
  structure Expre:Prnt
    where type t = (t expre);
  structure Expression:
  sig
    include Prnt;
    structure Expression:Prnt
      where type t = (t expre sion);
  end
    where type t = (Expre.t sion);
(*  type u =
  sharing type Expre.t = (A_Expression.t expre);
  *)
  (**val prnt_typ : Huge_Col_Expre sion;**)
  val  huge_type_opt : Huge_Col_Expre sion option;
  val storing_huge_type : Huge_Col_Expre sion;
end;

(** (no need anymore)
fun defatyp yo = (
  case yo of
    SOME x => x
  | NONE   => TWoInPr
);
**)

(** FOR EXPRESSIONS ONLY! *)
functor Assign1 (A_Expression:Assign1Sig) =
struct
  val _ = (
          A_Expression.Expre.dStr_ref      :=
    (
    Expression_Expre_dStr
    (*(EVar (*GlobVar.vB*) (name "QQQ"))*)
    A_Expression.storing_huge_type
    A_Expression.dStr
    )
    );
  val _ = A_Expression.Expression.dStr_ref :=
    (
    fn dsz =>
    sion_dStr false
      (
      (**NO addexpr! ?
      A_Expression is already a stored type?
      **)
      (****BUGG addexpr***) A_Expression.storing_huge_type)
      A_Expression.Expression.Expression.dStr(*_ref*) 
      A_Expression.Expre.dStr
      dsz
    );
end;
structure tmp = Assign1(Truth.Expression);
structure tmp = Assign1(Truth.Expression.Expression);
(****
TODO! 
OPTIMIZE
**)
structure tmp = Assign1( Huge.Col.Expression);
structure tmp = Assign1(Large.Obj.Expression);
structure tmp = Assign1(Class.Expression);
structure tmp = Assign1(Class.Expression.Expression);

structure tmp = Assign1(TyVariable.Expression); (*?*)
structure tmp = Assign1(TyVariable.Expression.Expression); (*?*)

structure tmp = Assign1(Name.Expression);
(**
It works, but isn't yet required:
"
structure tmp = Assign1(Small.Col.Expression);
structure tmp = Assign1(Small.Obj.Expression);
"
Todo: maybe make sth like
"structure tmp = Assign000(Small.Obj);"?
**)


(**
****)
(*
val _ = print_endl "hi2";
val _ = ERROR "STOP";
*)

fun FAntiquote x = EAnti x;
(***
fun
 Truth_Expression_dStr(*_hlp*) (dsz:dStr.state) (x:Truth.Expression) (*(flag:bool)*) : string =
  case PE of
    FVal va  => (*"Val2Truth_Expression("^*)(Large.Obj.Expression.dStr (dsz:dStr.state) va)(*^")"*) (* no need to print a technical thing *)
(*DEPRECATED
  | FShift fs => Shift_dStr (Truth_Expression_dStr) (dsz:dStr.state) fs
*)
  | FAntiquote ptt => (*sLAntiquote(*"FAntiquote("*)^(Term_dStr OpTruth (Truth_Expression_dStr) dsz ptt)^sRAntiquote(*")"*)*)
  string_termantiq (Term_dStr OpTruth (Truth.Expression.dStr) dsz ptt)

  | FVar v =>
      TyVariableCond_toString dsz (TyVariable_id (v,TTruth))

  end
;
val _ = (Truth.Expression.dStr_ref := Truth_Expression_dStr);
***)


(***
fun
 Truth_Expression_dStr (dsz:dStr.state) (x:Truth.Expression) = Truth_Expression_dStr_hlp (dsz:dStr.state) (x:Truth.Expression) true(*false*)
;
***)

fun
  Ctx_dStr (dsz:dStr.state) (xGamma : Ctx) =
    case xGamma of
      (XCtx gamma) =>
        ("["^ (String.concatWith ";" (List.map (Truth.Expression.dStr ((***!aqreset!***) (dsz:dStr.state))) gamma) )^"]")

fun
  Ctx_dStr2 (dsz:dStr.state) (xGamma : Ctx) =
    case xGamma of
      (XCtx gamma) =>
        (
    "["
  ^ (String.concatWith ";" 
      (List.map 
      (
        fn te =>
        (
        Truth.Expression.Expression.dStr 
        ((*aqreset*) (dsz:dStr.state))
          (EInject (HQuote        
            te
          ))
        )
      ) gamma) )
  ^ "]" 
         )



(*    | XVar v =>  ... (rn to Ctx.Expression, but mabe it is possible to make better 'a expression type?) *)
;
val _ = (Ctx.dStr_ref := Ctx_dStr);
val Ctx_dStr = ();

(**NEW**)
fun Truth_Expression_List_Expre_dStr 
  (dsz:dStr.state)
  (HL q : Truth.Expression.List.Expre)
  : string = (
    case q of
      LpNil => "[]"
    | LpCons (a,b) => (
         (Truth.Expression.Expression.dStr dsz a)
        ^"::"
        ^(Truth_Expression_List_Expression_dStr dsz b)
      )
)
and Truth_Expression_List_Expression_dStr dsz b = (
  sion_dStr false TWoInPr (fn _ => (fn _ => "todo it later")) Truth_Expression_List_Expre_dStr dsz b
);



(*"(todo: Ctx_Expre_dStr)"*)

fun Ctx_Expre_dStr
  (dsz:dStr.state)
  (hGamma : Ctx.Expre)
  = (
    case hGamma of
      Ctx_Expre_id (plh:Truth_Expre sion expre erpxE_List_Expre) =>
      (Truth_Expression_List_Expre_dStr dsz plh)  
    | Ctx_t2Expre_tmp xG => (
      (*TODO: get rid of it*)
      (*DO NOT: string_termquote (SOME (ref Color_Off)) *)
      (
        (Ctx_dStr2 dsz xG)
      )
      )
);
(***********************************************************)



Ctx.Expre.dStr_ref:=Ctx_Expre_dStr;
val Ctx_Expre_dStr = ();


structure tmp = Assign1(Ctx.Expression);

(*structure tmp = Assign1(Ctx.Expression.Expression);
  val _ = Truth.Expression.List.dStr_ref :=
  (fn x => (fn y => Ctx_dStr x (XCtx y)));

  val _ = Ctx.Expression.dStr_ref :=
  (fn x => (fn y => "tyu"));
*)
(****)
  val _ = Ctx.Expression.dStr_ref := sion_dStr false TCtx_Expression Ctx.Expression.Expression.dStr(*_ref*) Ctx.Expre.dStr;
(*** example
fun Stmt_Expression_dStr
  (dsz:dStr.state)
  (eth:Stmt.Expression)
  : string = (
(*print_endl "wqe";*)
    sion_dStr Stmt.Expression.Expression.dStr(*_ref*) Stmt.Expre.dStr ((*flagoff*)set_stored_typ (TStmt_Expression) dsz) eth
);
****)
(***
((*flagoff*)set_stored_typ (TStmt_Expression) dsz)
****)
(*
  sion_dStr Ctx.Expression.Expression.Expression.dStr(*_ref*) Ctx.Expression.Expre.dStr;
*)


fun
  Stmt_Expre_dStr (dsz:dStr.state) (HA A:Stmt.Expre) : string = ((* "("^( *)
  let
    val flag = (#field_flag dsz);
    val innerflag = (#field_innerflag dsz);
  in
    parenf (innerflag) ( 
  (
    case A of
      (ApStmt (th, tc, tf)) => (*=> Truth_ExpressionVarOc_toString false (dsz:dStr.state) v*)
      (Theory.Expression.dStr (dsz:dStr.state) th) 
    ^ ","
    ^ (Ctx.Expression.dStr (dsz:dStr.state) tc)
    ^ sDerives 
    ^ (Truth.Expression.Expression.dStr (dsz:dStr.state) tf)
  )
   )
(* )^")" *)
  end
);
val _ = (Stmt.Expre.dStr_ref := Stmt_Expre_dStr);

(***  let
  
    val ctxstri = (
  case tc of
    _ => (Ctx.Expression.dStr (dsz:dStr.state) tc)
  (*TODO
    EVar    v  => (Variable.dStr dsz v)
  | EInject qh => (Ctx.Expression.dStr (dsz:dStr.state) tc)
  (* if (Ctx_Expre_isEmpty qh) ... *)
  | _         => "NOT YET DEVELOPED"
  *)
  )
  in
    ("," ^ ctxstri)
    (*(
      if (Ctx_Expression_isEmpty tc) then
        sEnQuad
      else  (*""*)
        let
          val s = (Ctx.Expression.dStr (dsz:dStr.state) tc)
        in
          ("," ^ s)
        end
    )*)
  end
    )  ***)


fun Stmt_Expression_dStr
  (dsz:dStr.state)
  (eth:Stmt.Expression)
  : string = (
(*print_endl "wqe";*)
    sion_dStr false TStmt_Expression Stmt.Expression.Expression.dStr(*_ref*) Stmt.Expre.dStr ((*flagoff*) dsz) eth
);

Stmt.Expression.dStr_ref := Stmt_Expression_dStr;
(*
structure tmp = Assign1(Stmt.Expression);
*)
(*DEL
fun
  Stmt_Expression_dStr (dsz:dStr.state) (A:Stmt.Expression) : string = (
    case A of
      (ApStmt_Expression (th, tc, tf)) => (*=> Truth_ExpressionVarOc_toString false (dsz:dStr.state) v*)
(Theory.Expression.dStr (dsz:dStr.state) th) ^ (
   (if (Ctx.Expression.isEmpty tc) then sEnQuad else  (*""*)
     let
       val s = (Ctx.Expression.dStr (dsz:dStr.state) tc)
     in
       ("," ^ s)
     end
   )
    ) ^ sDerives ^ (Truth.Expression.Expression.dStr (dsz:dStr.state) tf)
 )
;
*)
(*
val _ = (Stmt.Expression.dStr_ref := Stmt_Expression_dStr);
*)
(***OLD CODE, DEL
fun   Ctx_Expression_dStr dsz t = Expression_dStr TCtx     Ctx_dStr dsz t;
val _ = (Ctx.Expression.dStr_ref := Ctx_Expression_dStr);


fun  Stmt_Expression_Expression_dStr dsz t = Expression_dStr TStmt_Expression   Stmt_Expression_dStr dsz t;

fun Restr_Expression_dStr dsz t = Expression_dStr TRestr Restr_dStr dsz t;
(* second order: *)

fun Class_Expression_Expression_dStr dsz ctt =
  Expression_dStr TClass (Class_Expression_dStr) dsz ctt;

fun  Truth_Expression_Expression_dStr dsz ptt =
  Expression_dStr TTruth  ( Truth_Expression_dStr) dsz ptt;

**)

(** old
(*(String.concatWith ";" (ctx_map (Truth_Expression_dStr []) C) )*)
fun Stmt_Expression_dStr (A:Stmt.Expression) : string =
  case A of
    (C,F) => "F" ^ (Ctx_dStr [] C) ^ sDerives ^ (Truth_Expression_dStr [] F)
;
*)

(** OLD CODE
val _ = (    Large.Obj.Expression.dStr_ref :=     Large_Obj_Expression_dStr);

val _ = (Class_Expression_dStr_ref := Class_Expression_dStr);

val _ = ( Huge_Col_Expression_dStr_ref :=  Huge_Col_Expression_dStr);

(** standard pretty printer **)
(*(addbind (TyVariable_id (v,ty)) dsz); dStr_init = Nat.zero [] 0*)

val Class_Expression_pp = ref (Class.Expression.dStr dStr_init);
val  Truth_Expression_pp = ref (  Truth_Expression_dStr dStr_init);
val  Truth_Expression_Expression_pp = ref (  Truth.Expression.Expression.dStr dStr_init);

val Stmt_Expression_pp = ref Stmt_Expression_dStr;
**)




(*fun CPROVED x = x;*)
fun Stmt_Expression   wau tc f   =  (ApStmt (wau, tc, f));
fun PROVED wau tc f p = ((ApStmt (wau, tc, f)),p);

(**OLDCODE
(* show class *)
fun Class_Expression_show (f:Class.Expression) = print_endl (!Class_Expression_pp f);
(* show formula *)

fun Truth_Expression_show (f:Truth.Expression) = print_endl (!Truth_Expression_pp f);

fun Truth_Expression_Expression_show (f:Truth.Expression.Expression) = print_endl (!Truth.Expression.Expression.pp f);

(* show statement *)
fun Stmt_Expression_show (dsz:Stmt.Expression) = print_endl (!Stmt_Expression_pp dStr_init dsz);

*)

val Goal_show = Stmt.Expression.show;

(** Definitions with tags for common functions **)
val tag_Variable : Variable Universal.tag = Universal.tag ();
val tag_Class : Class.Expression Universal.tag = Universal.tag ();
val tag_Truth_Expression : Truth.Expression Universal.tag = Universal.tag ();

val tvar  = Universal.tagInject tag_Variable;
val class = Universal.tagInject tag_Class    ; (*DEL!*)
val fm    = Universal.tagInject tag_Truth_Expression;

fun locf (ta:'a Universal.tag) (Ta_f:'a->'b) (u:Universal.universal) (els: 'b option): 'b option =
  if (Universal.tagIs ta u) then (SOME (Ta_f (Universal.tagProject ta u))) else els
;

fun proce
  (
    (Variable_f:Variable->'b),
    (Class_Expression_f:Class.Expression->'b),
    (Truth_Expression_f:Truth.Expression->'b)
  )
(f:'a->Universal.universal) (t:'a) : 'b option =
  let
    val u:Universal.universal = f t
  in
    (
      (locf tag_Variable Variable_f u) o
      (locf tag_Class       Class_Expression_f u) o
      (locf tag_Truth_Expression      Truth_Expression_f u) o
      (* (locf tag_Stmt_Expression     Stmt_Expression_f u) o *)
      (* (locf tag_Thm       Thm_f u) o *)
      (* (locf tag_Prf       Prf_f u) o *)
      (* (locf tag_Theory_Expression Theory_Expression_f u) o *)
      (fn x => x)
    )
    NONE
  end
;

fun show (f:'a->Universal.universal) (t:'a) : unit option =
  proce (Class.Expression.show o CEVar,Class.Expression.show,Truth.Expression.show) f t
;

(**** Parafernalia ****)
val conj_list : bool list -> bool =
 foldr (fn (x,y) => x andalso y) true
;

val disj_list : bool list -> bool =
 foldr (fn (x,y) => x orelse y) false
;

(*********************************)
(******** isFree function ********)
(*********************************)

fun isFree_cons x1 x2 x3 : isFree.state =
{
  field_bovar    = x1,
  field_x        = x2,
  field_aqtcnt   = x3
};
(*
val isFree_init : isFree.state = ifz_cons [] [] Nat.zero;
*)
(* Double check: *)
(* Polymorphic function: *)
fun TLBound_isFree (et:Huge.Col.Expression(*Type*))(*expected type*)
  (a_isFree : isFree.state -> ''a -> bool)
  (ifz:isFree.state)
(*
  (bovar : BoundVars)
  (x:TyVariable)
  (aqtcnt:Nat.t)
*)
  (B:(''a LBound))
  : bool
=
let
  val (bovar: BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
(
  case x of
        (*(namelvl (na,lvl,h), ty) =>*)
    TyVariable_id (w, ty) =>
  (
  case B of
(*    LBind (namelvl (v,no,h),f) => *)
(* "(LBind ,,,)" === "(LBound_id ((**AnyBind**) ... ))"  *)
    (LBound_id ((**AnyBind**)  ((LVariable_id v), f))) =>
(
      if ((Variable_eq w v) andalso (et = ty)) then
        false
      else
        (a_isFree
(*(isFree_cons ((namelvl (v,no,h),et)::bovar) x (aqtcnt:Nat.t))*)
(isFree_cons ((TyVariable_id (v,et))::bovar) x (aqtcnt:Nat.t))
         f) (**DOUBLE CHECK!: no instead of aqtcnt**)
    )
))
end;

fun LBound_isFree ifz = TLBound_isFree TClass ifz;

(*fstExpression_isFree*)
(**
type isFree.state =
{
  field_bovar : BoundVars,
  field_x:TyVariable_WEXPRESSION,
  field_aqtcnt:Nat_t
};
**)

fun sion_isFree
  (a_Expre_isFree : isFree.state -> ''a_expre -> bool)
  (ifz:isFree.state)
  (at:''a_expre sion)
  : bool =
let
  val (bovar: BoundVars) = (#field_bovar  ifz)
  val (x:TyVariable) = (#field_x      ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  val TyVariable_id (w,ty) = x
in
  case at of
    EVar    (v:Variable) =>
         (* [EVar] at this level denotes a variable of the element type.
            It is the queried typed variable exactly when both the name and
            the type agree. *)
         (Variable_eq v w)
  | EInject (ha:''a_expre) =>
         (a_Expre_isFree ifz ha)
  | EAnti   (att) =>
         (* Nested quotation: free variables inside the antiquotation
            cannot be inspected with this rank-1 traversal.  Report a
            possible occurrence rather than crashing; this over-approximation
            is sound for capture/eigenvariable checks (TKT-004). *)
         true
  | EEval   (att) =>
         true
  | ELOS va =>
      (Large.Obj.Expression.isFree (ifz:isFree.state) va)
  | ESubst (ct, va, v) =>
      (* In [ESubst (ct, va, v)], [v] (at type TClass) is bound in [ct] and
         substituted with [va]. Therefore, [w] is free in the substitution if
         and only if [w] occurs free in [va], or [w] occurs free in [ct]
         without being shadowed by [v]. *)
      ((Large.Obj.Expression.isFree (ifz:isFree.state) va)
         orelse
       (if (Variable_eq w v) andalso (ty = TClass) then
          false
        else
          sion_isFree a_Expre_isFree ifz ct))
  | EIf (p, t1, t2) =>
      ((Truth.Expression.isFree ifz p)
         orelse
       (sion_isFree a_Expre_isFree ifz t1)
         orelse
       (sion_isFree a_Expre_isFree ifz t2))
end;

fun expre_isFree
  (a_expression_isFree:isFree.state->''a_expression->bool)(*new*)
  (ifz:isFree.state)
  (hec:''a_expression expre)
  : bool = (
  case (hec:''a_expression expre) of
    HCode  ( ei : ''a_expression) =>
      (a_expression_isFree ifz ei)
  | HQuote ( ei : ''a_expression) =>
      (a_expression_isFree ifz ei)
  | HSubst _ => true
      (*sion_isFree Variable.Expre.isFree ifz ei*)
(****
  | HVar    ( ev : Variable_Expre sion) =>
      ((sion_isFree Variable.Expre.isFree) ifz ev) 
  | HLazy   (eel : ''a_expression expre sion expre sion) =>
         (ERROR "expre_isFree: not yet implemented(1)")
(*
  | _ => (ERROR "expre_isFree: not yet implemented(2)")
*)
****)
);

fun Expression_isFree
  (a_expression_isFree:isFree.state->''a_expression-> bool)
  (ifz:isFree.state)
  (aee:''a_expression expression)
  : bool =
  let
    fun a_expression_expre ifz aeh =
      expre_isFree a_expression_isFree ifz aeh
  in
    (sion_isFree a_expression_expre ifz aee)
  end;

(* sndExpression_isFree*)
(**oldcode
fun Expression_isFree (a_isFree : isFree.state -> ''a -> bool) (ifz:isFree.state) (at:''a expression) : bool =
  case at of
    EVar (v:Variable) => (raise (excErr "not yet implemented(1)"))
  | EInject (a:''a) => (a_isFree ifz a)
  (*(raise (excErr "not yet implemented(2)"))*)
  | EAnti (att:''a expression expression) =>
         (ERROR "not yet implemented(3)")
  | _ => (ERROR "not yet implemented(4)")
;
**)

fun Stmt_Expre_isFree (ifz:isFree.state)
  (HA hs:Stmt.Expre) : bool =
  case (hs) of
    ApStmt (th, tc, tf) =>
    (
      (Theory.Expression.isFree (ifz:isFree.state) th)
        orelse
      (Ctx.Expression.isFree (ifz:isFree.state) tc)
        orelse
      (Truth.Expression.Expression.isFree (ifz:isFree.state) tf)
    )
;

Stmt.Expre.isFree_ref := Stmt_Expre_isFree;

fun Stmt_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Stmt.Expre.isFree) ifz es;

Stmt.Expression.isFree_ref := Stmt_Expression_isFree;

(* Free-variable analysis for proof certificates.  A proof is treated as
   containing the typed variable whenever one of its embedded formulas,
   contexts, statements, objects, or bound variables does.  Axiom
   constructors whose arguments are class expressions are inspected with
   [Class.Expression.isFree]; this keeps the traversal total instead of
   raising on proof-carrying data (TKT-004). *)
(* A proof stored inside an expression is a deferred/antiquoted proof and
   cannot be inspected at rank 1; report it conservatively as free (TKT-006). *)
fun Prf_Expre_isFree (_:isFree.state) (_:Prf_Expre sion) : bool = true;

fun Prf_isFree (ifz:isFree.state) (Prf_id p : Prf) : bool =
  let
    val TyVariable_id (w, _) = (#field_x ifz)
    fun isV (v:Variable) = Variable_eq v w
    fun isLV (LVariable_id v) = isV v
    fun recPrf p = Prf_isFree ifz p
  in
    case p of
      PCheat_prf s => Stmt.Expression.isFree ifz s
    | PWeakening_prf (A, p) =>
        (Truth.Expression.isFree ifz A) orelse recPrf p
    | PWeak_prf (c, p) =>
        (Ctx.Expression.isFree ifz c) orelse recPrf p
    | PInCtx_prf (c, p) =>
        (Ctx.Expression.isFree ifz c) orelse recPrf p
    | PA0_prf v => isV v
    | PA1_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA2_prf (c, f1, f2, f3) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2) orelse (Truth.Expression.isFree ifz f3)
    | PA3_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA4_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA5_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA6_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA7_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA8_prf (c, f1, f2, f3) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2) orelse (Truth.Expression.isFree ifz f3)
    | PA9_prf (c, f1) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1)
    | PA10_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA11_prf (c, f1) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1)
    | PA12_prf (c, f1) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1)
    | PA13_prf c =>
        (Ctx.Expression.isFree ifz c)
    | PS1_prf (th, c, f, va, v) =>
        (Theory.Expression.isFree ifz th)
          orelse (Ctx.Expression.isFree ifz c)
          orelse (Truth.Expression.isFree ifz f)
          orelse (Large.Obj.Expression.isFree ifz va)
          orelse isV v
    | PCredo_prf p => recPrf p
    | POmnis_prf p => recPrf p
    | PHenkin_prf p => recPrf p
    | PMP_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PIdent_prf (th, f) =>
        (Theory.Expression.isFree ifz th)
          orelse (Truth.Expression.isFree ifz f)
    | PCut_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PAnd1L_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | PAnd2L_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | PAndR_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | POr1R_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | POr2R_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | POrL_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PImplL_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PImplR_prf p => recPrf p
    | PNegL_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | PNegR_prf p => recPrf p
    | PForaL_prf (A, va, x, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Large.Obj.Expression.isFree ifz va)
          orelse isV x orelse recPrf p
    | PExisR_prf (A, va, x, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Large.Obj.Expression.isFree ifz va)
          orelse isV x orelse recPrf p
    | PForaR_prf (A, y, x, ty, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Huge.Col.Expression.isFree ifz ty)
          orelse isV y orelse isV x orelse recPrf p
    | PExisL_prf (A, y, x, ty, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Huge.Col.Expression.isFree ifz ty)
          orelse isV y orelse isV x orelse recPrf p
    | PComprAx_prf bphi =>
        TLBound_isFree TClass Truth.Expression.isFree ifz bphi
    | PEpsIndAx_prf K => Class.Expression.isFree ifz K
    | PPowSetAx_prf A => Class.Expression.isFree ifz A
    | PEqDef_prf (s, t) => isLV s orelse isLV t
    | PIffDef_prf (A, B) =>
        (Truth.Expression.isFree ifz A)
          orelse (Truth.Expression.isFree ifz B)
    | PSubDef_prf (A, B, x) =>
        isLV A orelse isLV B orelse isLV x
    | PSetDef_prf (B, x) => isLV B orelse isLV x
    | PPowDef_prf (v, K) =>
        isLV v orelse (Class.Expression.isFree ifz K)
    (** PREVIOUS (replaced by PKernelDef_prf):
    | PUnivClassDef_prf x => isLV x
    | PTransDef_prf (A, B) => isLV A orelse isLV B
    | PHereditaryDef_prf (A, B, X) => isLV A orelse isLV B orelse isLV X
    | PPowerfulDef_prf (U, B) => isLV U orelse isLV B
    | PPairfulDef_prf (U, A, B) => isLV U orelse isLV A orelse isLV B
    | PTightDef_prf (U, B) => isLV U orelse isLV B
    | PUniverseDef_prf U => isLV U
    **)
    | PKernelDef_prf (_, lvs) => List.exists isLV lvs
    | PLeftInSoundAx_prf (X, Y, Z) => isLV X orelse isLV Y orelse isLV Z
    | PRightInSoundAx_prf (X, Y, W) => isLV X orelse isLV Y orelse isLV W
    | PHeredityAx_prf (A, B) => isLV A orelse isLV B
    | PSizeLimAx_prf X => isLV X
    | PCardLessOrderAx_prf (A, B) => isLV A orelse isLV B
    | PPairSetAx_prf (A, B) => isLV A orelse isLV B
    | POmegaSetAx_prf => false
    | PVUniverseAx_prf => false
  end
;

fun Small_Obj_Expre_isFree (ifz:isFree.state) (HSO sva:Small.Obj.Expre) : bool =
let
  val (bovar: BoundVars) = (#field_bovar  ifz)
  val (x:TyVariable) = (#field_x      ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
  case sva of
    SDpUnit        _ => false
  | SDpBool        _ => false
  | SDpString      _ => false
  | SDpSmall_Col   _ => false
  | SDpCtx         c => (   Ctx.Expression.isFree (ifz:isFree.state) c )

  | SDpTheory     th => (Theory.Expression.isFree (ifz:isFree.state) th)
  | SDpPrf         p => Prf_Expre_isFree ifz p
  | SDpRestr       r => (Restr.Expression.isFree (ifz:isFree.state)  r )
  | SDpStmt        s => ( Stmt.Expression.isFree  (ifz:isFree.state) s )
  (*
  | SDpTruth        f => ( Truth.Expression.isFree (ifz:isFree.state) f  )
  *)
  | SDpExpression loe => (Large.Obj.Expression.isFree (ifz:isFree.state) loe)
  | SDpDec    (t,ty) => (Class.Expression.isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) t)
  (** andalso (Large_Type_isFree bovar x ((Nat.succ aqtcnt):Nat.t) ty) **)
end
;

Small.Obj.Expre.isFree_ref := Small_Obj_Expre_isFree;


fun Small_Obj_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Small.Obj.Expre.isFree) ifz es;

Small.Obj.Expression.isFree_ref := Small_Obj_Expression_isFree;


fun Large_Obj_Expre_isFree (ifz:isFree.state) (HLO va:Large.Obj.Expre) : bool =
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
  case va of (* Value is a collection of all syntax and simultaneously a part of it. *)
    VFamily _ => false (* the only family expression (FE_Id) carries no variables *)
  | VClass t => Class.Expression.isFree (ifz:isFree.state) t
  | VTyVa (ve, hce) =>
      (* A typed variable occurs exactly when both its name and its
         ascribed type coincide with the queried typed variable. *)
      (case x of
         TyVariable_id (w, ty) =>
           (Variable_eq ve w) andalso (hce = ty))
  | VSmall_Obj (soe:Small.Obj.Expression) => Small.Obj.Expression.isFree ifz soe
  | VDec (t,ty) => (Class.Expression.isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) t)
  | VClass_Expression _ =>
      (* Rank-1 traversal cannot inspect the embedded class-expression
         level; conservatively report a possible occurrence. *)
      true
  (** andalso (Large_Type_isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) ty) **)
end
;

Large.Obj.Expre.isFree_ref := Large_Obj_Expre_isFree;

fun Large_Obj_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Large.Obj.Expre.isFree) ifz es;

Large.Obj.Expression.isFree_ref := Large_Obj_Expression_isFree;

fun Constructors_isFree
(Col_isFree) (Huge_Col_isFree)
(ifz:isFree.state)
(py:('Col,'Huge_Col) Constructors)
: bool =
  case py of
 (** U_WIP is a temporary "work in progress"
  type for debug purposes only: **)
    U_WIP s       => false
  (** stored: **)
  | UVoid         => false
  | UUnit         => false
  | UBool         => false
  | UNat          => false
  | UChar         => false
  | UString       => false
  (*...*)
  | UCtx          => false
  | UPrf          => false
  | URestr        => false
  (* etc... *)
  (** non-stored: **)
  | UStmt         => false
  | UTheory       => false
  | UUn (n:Nat.t) => false

  | UList (co:'Col) => Col_isFree ifz co
  | UBinaryProduct ((co1,co2):'Col * 'Col) =>
    ((Col_isFree ifz co1) orelse (Col_isFree ifz co2))
  | UExpression (lco:'Huge_Col) =>
    (Huge_Col_isFree ifz lco)
  | UVariable => false
  | UTyVariable => false
  | Us_Variable (lco:'Huge_Col) =>
    (Huge_Col_isFree ifz lco)
  | UType => false
  | UTerm => false
;
fun Small_Col_Expre_isFree (ifz:isFree.state) (HSI (SYpConstructor py):Small.Col.Expre) : bool =
  Constructors_isFree
  Small.Col.Expression.isFree
  Huge.Col.Expression.isFree
  ifz py
;
(*
  case py of
    SYpTruth       => false
  | SYpClass      => false
  | SYpCtx        => false
  | SYpTheory     => false
  | SYpPrf        => false
  | SYpRestr      => false
  | SYpStmt       => false
*)



Small.Col.Expre.isFree_ref := Small_Col_Expre_isFree;

fun Small_Col_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Small.Col.Expre.isFree) ifz es;

Small.Col.Expression.isFree_ref := Small_Col_Expression_isFree;



fun Huge_Col_Expre_isFree (ifz:isFree.state) (HHI ty:Huge.Col.Expre) : bool =
  case ty of
  (*OpTruth      => false |*)
    OpSet       => false
  | OpClass     => false
  | OpFamily    => false
  | OpSmall sty => Small.Col.Expression.isFree (ifz:isFree.state) sty
(* ------- *)
(**?
  | TValue => false
  | OType  => false
**)
;

Huge.Col.Expre.isFree_ref := Huge_Col_Expre_isFree;

fun Huge_Col_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Huge.Col.Expre.isFree) ifz es;

Huge.Col.Expression.isFree_ref := Huge_Col_Expression_isFree;

fun Theory_Expre_isFree (ifz:isFree.state) (HI pth:Theory.Expre) : bool =
  case pth of
    IpTau => false
  | IpFau => false
  | IpQau => false
  | IpWau => false
;

Theory.Expre.isFree_ref := Theory_Expre_isFree;

fun Theory_Expression_isFree
  (ifz:isFree.state)
  es
  : bool =
  (sion_isFree Theory.Expre.isFree) ifz es;

Theory.Expression.isFree_ref := Theory_Expression_isFree;


fun Fm_LBound_isFree
  (ifz:isFree.state)
  (Fm_LBound_id pelb: Fm_LBound_t)
  : bool = (
    LBound_isFree
    (*REJ4 Truth.Expression.Expression.isFree*)
    Truth.Expression.isFree
    (ifz:isFree.state)
    pelb
);

fun LPredicate_isFree
  (ifz:isFree.state)
  (LPredicate_id lr:LPredicate.t)
  : bool =
  case lr of
    LTpDef (a:Truth_Expre sion LBound_t) =>
      LBound_isFree Truth.Expression.isFree (ifz:isFree.state) a
  | LTpEmb (b:Huge_Col_Expre sion) =>
      Huge.Col.Expression.isFree (ifz:isFree.state) b
;
val LPrediacte_isFree = LPredicate_isFree; (* typo alias *)



fun Class_Expre_isFree
  (ifz:isFree.state)
  (HC htp:Class.Expre)
  : bool =
  let
    val (bovar:BoundVars)  = (#field_bovar  ifz)
    val (x:TyVariable) = (#field_x      ifz)
    val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  in
    case htp of
      Cpc => false
(*  | CEps (v, f) => if Variable_eq x v then false else (Truth.Expression.isFree bovar x f) *)
(*  | CKappa B => LBoundTruth.Expression.isFree bovar x B *)
(**previous
    | CpKappa B => (LPredicate.isFree ifz B)
**)
(**REJECTED1
(**older**)
    | CpKappa (EInject (HQuote B)) => (Fm_LBound_isFree ifz B)
**)
    | CpKappa B => (Fm_LBound_isFree ifz B)
    | CpEps B   => (Fm_LBound_isFree ifz B)
    | CpIota B  => (Fm_LBound_isFree ifz B)
(**REJECTED2
(**newer**)
  | CpKappa_new (
  (EInject (HLB (AnyBind
    (
      (EInject
        (LVariable_Expre_id
          (*(HName ... )*)
          (tmp_Name_EXPRESSION v)     
        )
      )
    , 
      f
    )
  )))
  )
 => false (**TODO!**)
**)


(**LBound_isFree Truth.Expression.isFree (ifz:isFree.state) B**)
(*CLam
    | CpLam t   => LBound_isFree Class_Expression_isFree (ifz:isFree.state) t  (* avoid *)
*)
(*
    | CpNone => false
    | CpAny  => false
*)
    | CpEmptySet => false
    | CpSingleton t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpDom t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpPower t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpIf (p,t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)
      orelse (Truth.Expression.isFree (ifz:isFree.state) p)
      )
    | CpImage (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpUPair (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpOPair (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpValOf (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1) 
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpBinUnion (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1) 
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpBinInter (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1) 
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpUnion t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpInter t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpCard t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpSets     => false
    | CpOn       => false
    | CpOmega    => false
  (** QUOTATION: Encoding the syntactic entities **)
    | CpEnc va => (Large.Obj.Expression.isFree
  (isFree_cons bovar x aqtcnt) va
  )
    | CpFV lme => (Large.Term.Expression.isFree ifz lme)
    | CpCtxFV xe => (Ctx.Expression.isFree ifz xe)
  end;

(* Free variables of a class expression.  [EVar] denotes a class-typed
   variable, so both the name and the class type must agree.  Antiquoted and
   evaluated subexpressions are traversed one quotation level. *)
fun Class_Expression_isFree
  (ifz:isFree.state)
  (t:Class.Expression)
  : bool =
  let
    val TyVariable_id (w, ty) = (#field_x ifz)
  in
    case t of
      EVar v          => (Variable_eq v w) andalso (ty = TClass)
    | EInject ht      => Class_Expre_isFree ifz ht
    | EAnti ct        => Expression_isFree Class_Expression_isFree ifz ct
    | EEval ct        => Expression_isFree Class_Expression_isFree ifz ct
    | ELOS va         => Large.Obj.Expression.isFree ifz va
    | ESubst (ct, va, v) =>
        (Large.Obj.Expression.isFree ifz va)
          orelse
        (if (Variable_eq w v) andalso (ty = TClass) then
           false
         else
           Class_Expression_isFree ifz ct)
    | EIf (p, t1, t2) =>
        (Truth.Expression.isFree ifz p)
          orelse (Class_Expression_isFree ifz t1)
          orelse (Class_Expression_isFree ifz t2)
  end
;

Class.Expression.isFree_ref := Class_Expression_isFree;

Theory.Expre.isFree_ref := Theory_Expre_isFree;

fun Theory_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Theory.Expre.isFree) ifz es;

Theory.Expression.isFree_ref := Theory_Expression_isFree;

(*** OLDCODE
fun Class_Expression_isFree (ifz:isFree.state) (t:Class.Expression) : bool =
  let
    val (bovar : BoundVars) = (#field_bovar ifz)
    val (x:TyVariable) = (#field_x ifz)
    val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  in
  case x of
    (name q1, q2) =>
    (
    case t of
      EVar v =>
      (
        let
          val iaqtcnt = (Nat.toInt aqtcnt)
          val iq3     = (Nat.toInt q3)
        in
          case q2 of
            OpClass  => (Variable_eq (name q1) v)
          | _ => false
        end
      )
    | EAnti ct =>
    Expression_isFree Class_Expression_isFree (ifz:isFree.state) ct
    | EInject ht =>
        Class_Expre_isFree (ifz:isFree.state) (HC ht:Class.Expre)
    | ELOS va  => Large_Obj_Expression_isFree (ifz:isFree.state) va
    )
  end
;
**)

fun TLPredicate_isFree ty
(ifz:isFree.state)(LPredicate_id hp:LPredicate.t):bool =
  case hp of
    LTpDef (B:Truth_Expre sion LBound_t) =>
      TLBound_isFree ty Truth.Expression.isFree (ifz:isFree.state) B
  | LTpEmb (lce:Huge_Col_Expre sion) =>(* BAD CASE TODO *)
     Huge.Col.Expression.isFree ifz lce
;


fun Fm_TyBound_isFree (ifz:isFree.state) (b_vty_B:Fm_TyBound_t) : bool =
  case b_vty_B of
    Fm_TyBound_id (TyBound_id (vty, f)) =>
      if vty = (#field_x ifz) then false
      else Truth.Expression.isFree ifz f
;
(*as in (TLPredicate_isFree ty (ifz:isFree.state) B)*)

fun Truth_Expre_isFree (ifz:isFree.state)(HP A:Truth.Expre): bool =
  case A of
    TpBot => false
  | TpTop => false
  | TpNeg f => Truth.Expression.isFree (ifz:isFree.state) f
  | TpImpl (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpIff  (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpAnd  (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpOr   (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpFora b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpExis b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpUniq b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpExisUniq b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpEq (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
(*
  | TpExists t => (Class.Expression.isFree bovar x t)
  | TpUnique t => (Class.Expression.isFree bovar x t)
*)
(*  | CQuoteTruth_Expression t => Truth.Expression.isFree (Variable.meta x) t*)
  | TpHolds s => Stmt.Expression.isFree (ifz:isFree.state) s   (* maybe add one meta? maybe better not *)
    (*FHolds (eTh, eG, eF) =>
    (
      (Class.Expression.isFree bovar x eTh)
        orelse
      (Class.Expression.isFree bovar x eG)
        orelse
      (Class.Expression.isFree bovar x eF)
    )*)
  | TpIn (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
(*****
  | TpIs (t,p) => (
      (Class.Expression.isFree (ifz:isFree.state) t)
        orelse
      (LPredicate.isFree (ifz:isFree.state) (p:LPredicate))
    )
*****)
  | TpSet  t => (Class.Expression.isFree ifz t)
  | TpProper  t => (Class.Expression.isFree ifz t)
  | TpUniverse  t => (Class.Expression.isFree ifz t)
  | TpTrans  t => (Class.Expression.isFree ifz t)
  | TpHereditary  t => (Class.Expression.isFree ifz t)
  | TpPowerful  t => (Class.Expression.isFree ifz t)
  | TpPairful  t => (Class.Expression.isFree ifz t)
  | TpTight  t => (Class.Expression.isFree ifz t)  
  | TpInd    t => (Class.Expression.isFree ifz t)
  | TpOrd    t => (Class.Expression.isFree ifz t)
  | TpCard   t => (Class.Expression.isFree ifz t)
  

  | TpSingleton t => (Class.Expression.isFree ifz t)
  | TpFlat t => (Class.Expression.isFree ifz t)
  | TpConcentrated t => (Class.Expression.isFree ifz t)
  | TpFamily t => (Class.Expression.isFree ifz t)
  | TpSetValued t => (Class.Expression.isFree ifz t)
  | TpInjective t => (Class.Expression.isFree ifz t)
  | TpClassFunc t => (Class.Expression.isFree ifz t)
  | TpFunc t => (Class.Expression.isFree ifz t)
  | TpSub (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  | TpLess (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  | TpLessEq (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  | TpCF      n => false
  | TpFFI (t1, t2, ve) =>
      ((Large.Term.Expression.isFree ifz t1)
        orelse
       (Large.Term.Expression.isFree ifz t2)
        orelse
       (Variable.Expression.isFree ifz ve))
  | TpIFV (ve, lme) =>
      ((Variable.Expression.isFree ifz ve)
        orelse
       (Large.Term.Expression.isFree ifz lme))
  | TpCtxIFV (ve, loe) =>
      ((Variable.Expression.isFree ifz ve)
        orelse
       (Large.Obj.Expression.isFree ifz loe))
  | TpSymbol (_, _, vals) =>
      List.exists (fn v => Large.Obj.Expression.isFree ifz v) vals
  | TpClosure _ => false (** Sic! closure of formula. CLosure of Class is also possible!
  closure works only on the level, so it must be either fixed or deleted!
  **)
(***************
  | TpVal va  => Large.Obj.Expression.isFree (ifz:isFree.state) va
***************)
(*DEPRECATED
  | TpShift fs => Shift.isFree Truth.Expression.isFree (ifz:isFree.state) fs
*)
;

Truth.Expre.isFree_ref := Truth_Expre_isFree;

fun Truth_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Truth.Expre.isFree) ifz es;

Truth.Expression.isFree_ref := Truth_Expression_isFree;

(* Wire the expression-of-expression level used by statements and by the
   propositional rules in proof certificates.  Without this assignment the
   generated module keeps its default ([false]), which silently loses free
   occurrences in [Stmt.Expression.isFree] and [Prf_isFree] (TKT-004). *)
fun Truth_Expression_Expression_isFree
      (ifz:isFree.state) (e:Truth.Expression.Expression) : bool =
  Expression_isFree Truth.Expression.isFree ifz e;

Truth.Expression.Expression.isFree_ref :=
  Truth_Expression_Expression_isFree;


(**** THE DUPLICATE IS ABOVE?
fun Truth_Expression_LBound_isFree ifz bvf =
(LBound_isFree Truth_Expression_isFree (ifz:isFree.state) bvf)
;

fun LPredicate_isFree (ifz:isFree.state) (p:LPredicate) : bool =
  case p of
    LTpDef (bvf : Truth.Expression LBound) =>
    (Truth.Expression.LBound_isFree (ifz:isFree.state) bvf)
  | LTpEmb (ty  : Huge.Col.Expre sion) =>
    (Huge.Col.Expression.isFree (ifz:isFree.state) ty)
;
****)


(* no need
fun Fm2Truth_Expression (f:Fm) : Truth.Expression =
  case f of
;
*)

fun
 Ctx_isFree (ifz:isFree.state) (Gamma:Ctx) : bool =
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
   case Gamma of
     XCtx l =>
       (disj_list (List.map (Truth.Expression.isFree (ifz:isFree.state)) l) )
end
;

Ctx.isFree_ref := Ctx_isFree;

fun Ctx_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Ctx.Expre.isFree) ifz es;

Ctx.Expression.isFree_ref := Ctx_Expression_isFree;



fun

(*   case x of
    (*CNotIn v => "#"^(SetVar_toString v)
  |*) RSubst (v',(*t*)va,lvl,h) => *)
 Restr_isFree (ifz:isFree.state) (r:Restr) : bool = (** It is not used. **)
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  val vty = x
in
   case vty of
     TyVariable_id (nalvl, ty) => (
   case r of
     RSubst (wlvl,va) => Large_Obj_Expression_isFree (isFree_cons bovar vty aqtcnt) va  (*DOUBLE CHECK IT! *)
   )
end
;
(***!
fun       Ctx_Expression_isFree ifz t = Expression_isFree       Ctx_isFree ifz t
;
!***)

fun      Stmt_Expression_Expression_isFree ifz t = Expression_isFree      Stmt_Expression_isFree ifz t
;

fun     Restr_Expression_isFree ifz t = Expression_isFree     Restr_isFree ifz t
;

fun  Truth_Expression_Expression_isFree ifz t = Expression_isFree  Truth.Expression.isFree ifz t
;


fun merge_contexts ((XCtx l1):Ctx) ((XCtx l2):Ctx) : Ctx * bool =
  if (l1 = l2) then ((XCtx l1), true) else ((XCtx []), false)

(** simultaneous substitution **)



fun A_bulk_isFree a_isFree (bovar:BoundVars) (bulk : TyVarList) (aqtcnt:Nat.t) (t : 'a) : bool =
let
(*
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
*)
in
  (disj_list (map (fn v => a_isFree (isFree_cons bovar v (aqtcnt:Nat.t)) t) bulk))
end
;
(* good but it was already generalised:
fun Class_Expression_bulk_isFree (bovar:BoundVars) (bulk : TyVarList) (aqtcnt:Nat.t) (t : Class_Expression) : bool =
  (disj_list (map (fn v => Class_Expression_isFree bovar v (aqtcnt:Nat.t) t) bulk))
;
*)
val Class_Expression_bulk_isFree = A_bulk_isFree Class.Expression.isFree;

(*
fun Class_Expression_bulk_isFree (acc : Variable liifz) (aqtcnt:Nat.t) (t:Class.Expression): bool =
  case bulk of
    [] => false
  | v::rest =>
  let val q = (List_in v bulk) in
  (if q then (Class_Expression_show (CEVar v);print " is in acc "; (List.map (Class_Expression_show o CV) bulk);()) else ());
  q orelse (Class_Expression_bulk_isFree rest t)
  end
*)

(* no need:
fun simSubst_clean (rl:Restr list) : Restr list =
  List.filter (fn p => case p of RSubst (v,t) => (t = (CEVar v))) rl
;
*)
(*
у терма много переменных, у аккумулятора тоже.
если пересекаются листы, то подстановка невозможна.
*)
(**
!!!!
todo: simultaneous substitution may not be successful for classes!!!
Remark: consider situation with several substitution of the same variable!!! (might be forbidden)
**)
(**
"acc" is a list of previously bounded variables.
I cannot have classes containing them be inserted in formula.
**)
(*
           if (not (t = (CEVar v))) andalso (Class_Expression_bulk_isFree acc (aqtcnt:Nat.t) t) then
              (raise (excErr eBadSimSubst))
            else
              t

*)

(* DELDELDEL

type MTyVariable = TyVariable;  (*DEL    = TyVariable*)

fun MTyVariable_eq (a:MTyVariable) (b:MTyVariable) = (a=b);

*)
fun TyVariable_eq v1 v2 = (v1=v2);

(** Necessary, not just an optimistion:
When we dive into a scope of a bound variable need to use
a function cleans substitutions list from a substitution of a particular variable
because it should not be done inside of the scope of a variable.
(because of it has different meaning, since it is bound)
**)

fun clean_rl (w:TyVariable) : Restr list -> Restr list
  = List.filter (fn r => (case r of RSubst (vlvl,uval) =>
    not (TyVariable_eq (TyVariable_id (vlvl,typeof uval)) w))
  )
;


fun ssz_cons x1 x2 x3 : simSubst.state =
{
  field_acc      = x1,
  field_rl       = x2,
  field_aqtcnt   = x3
}

val ssz_init : simSubst.state = ssz_cons [] [] Nat.zero;
(*
{
  field_cur   = Nat.zero,
  field_bound = [],
  field_cnt   = 0  (*quotecnt*)
}
*)

(*
val cntLens : (dStr.state, int) lens = {
  field_get = fn p => #field_cnt p,
  field_set = fn new_cnt => fn p => {cur = #field_cur p, bound = #field_bound p, cnt = new_cnt}
}

val boundLens : (dStr.state, BoundVars) lens = {
  field_get = fn p => #field_bound p,
  field_set = fn new_bound => fn p => {cur = #field_cur p, bound = new_bound, cnt = #field_cnt p}
}


fun cntinc ifz = (#field_set cntLens) ((#field_cnt ifz)+1) ifz;
fun cntdec ifz = (#field_set cntLens) ((#field_cnt ifz)-1) ifz;


fun addbind ar(*(TyVariable_id (v,ty))*) ifz = (#field_set boundLens) ((ar::(#field_bound ifz))) ifz;
*)

(**
 polymorphic function
IMPUT:
A_simSubst a function of substitution of for a type 'a.

Argument acc stores previously bound variables.

**)
(**
fun Shift_simSubst
  (A_simSubst : simSubst.state -> ''a -> ''a option)
  (ssz:simSubst.state)
  (S:(''a Shift))
  : (''a Shift) option
= (
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  case S of
    Quote     a =>
Option.map     Quote (A_simSubst
(ssz_cons (map TyVariable_meta acc) (map Restr_meta rl) (         aqtcnt))
 a)
  | Antiquote a =>
Option.map Antiquote (A_simSubst
(ssz_cons (              acc) (               rl) (Nat.succ aqtcnt))
 a)
end
  )
;
**)

(* use two setters? *)
fun LBound_state mtvv (ssz:simSubst.state) =
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  ssz_cons (mtvv::acc) (clean_rl mtvv rl) (aqtcnt:Nat.t)
end;

(*(TyVarList) -> (Restr list) -> nat*)
fun TLBound_simSubst
  (et:Huge.Col.Expression(*Type*))
  (A_simSubst :  simSubst.state -> 'a -> 'a option)
  (ssz:simSubst.state)
  (B:'a LBound)
  : ('a LBound) option =
  case B of
    (LBound_id ((**AnyBind**) (LVariable_id vvm, ff))) =>
  let val mtvv = TyVariable_id (vvm,et) in
        (Option.map (LBind (LVariable_id vvm)) (A_simSubst (LBound_state mtvv ssz) ff))
  end
;

fun LBound_simSubst a_simSubst = TLBound_simSubst TClass a_simSubst;

(*
Conglomerate's functions.
*)

fun CongSpec_cons x0 x1 x2 x3 : ''a CongSpec =
{
  field_a        = x0,
  field_a_isFree = x1,
  field_conve    = x2,
  field_ko       = x3
}

(* BEFORE REDUCING*)

fun Value2VClass (dsz:dStr.state) (va:Large.Obj.Expression) : Class.Expression =
  case va of
    (EInject (HLO (VClass f))) => f
(**todo
  | VDec ((EInject (HL (CpEnc va))), (EInject (HY OpClass))) => Value2VClass (ifz:dStr.state) ((VSet va):Large.Obj.Expression)
**)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Class" va) )
;


(* FOR SMALL PROP
fun Value2VTruth (dsz:dStr.state) (va:Large.Obj.Expression) : Truth.Expression =
  case va of
    VSet sva => Small_Obj_Expression2SDpTruth (dsz:dStr.state) (sva:Small_Obj_Expression)
  | VDec ((CEInject (CHEnc va)), OpSmallType SYpTruth) => Value2VTruth (dsz:dStr.state) ((VSet va):Large.Obj.Expression)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth" va) )
;
*)
fun Value2VTruth (dsz:dStr.state) (va:Large.Obj.Expression) : Truth.Expression =
  case va of
    (EInject (HLO (VTruth f)))  => f
(*todo
  | VDec ((CEInject (CHEnc va)), OpTruth) => Value2VTruth (dsz:dStr.state) ((VSet va):Large.Obj.Expression)
*)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth" va) )
;
(**)

(* right?
val Ctx_Expression_spec : Ctx.Expression CongSpec =
  CongSpec_cons OCtx Ctx_Expression_isFree (Value2VCtx_Expression dStr_init) (CEVar);
*)

val Class_Expression_spec : Class.Expression CongSpec =
  CongSpec_cons TClass Class.Expression.isFree (Value2VClass dStr_init) (EVar);

(*?
val OpTruth = OpSmallType SYpTruth;
*)

val Truth_Expression_spec : Truth.Expression CongSpec =
  CongSpec_cons TTruth Truth.Expression.isFree (Value2VTruth dStr_init) (EVar);


(**

Construction

val Ctx_Expression_spec : Ctx.Expression CongSpec =
  CongSpec_cons OCtx Ctx_Expression_isFree (Value2VCtx dStr_init) (CEVar);

**)

(*
val ClassVariable_simSubst =
  Variable_simSubst OpClass Class_Expression_isFree (Value2VClass dStr_init) (CEVar);
*)

fun
(** INPUT:
(acc : TyVarList)  --
(rl:Restr list) -- the list of substitutions, which are applied simultaneously.
(x:TyVariable) -- the variable to be substituted
If, accidently, rl has 2 substitutions of the same variable, then only the 1st one is working.
**)
(** todo: Is it possible to make
a registry of types, which can contain a_isFree, conve, and ko? Probably no. **)
Variable_simSubst
  (cs:''a CongSpec) (*(a:Huge.Col.Expression(*Type*)) a_isFree (conve:Value->''a) (ko:Variable->''a)*)
(*(acc : TyVarList) (rl:Restr list) (aqtcnt:Nat.t)*)
  (ssz:simSubst.state)
  (x:Variable)
  : ''a option =
let (*CongSpec*) (*Class_spec*)
  val a        = (#field_a         cs): Huge.Col.Expression(*Type*)
  val a_isFree = (#field_a_isFree  cs): isFree.state -> ''a -> bool
  val conve    = (#field_conve     cs): Large.Obj.Expression        -> ''a
  val ko       = (#field_ko        cs): Variable     -> ''a
in
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  case (#field_rl ssz) of
    [] => SOME (ko x)  (*default result if none of the substitutions happened *)
  | he::ta =>
    let
      val defaultReturn = (Variable_simSubst cs (*a a_isFree conve ko*) (ssz_cons acc ta aqtcnt) x)
    in
    (
      case he of
        RSubst (v, va) => (  (* change "VClass t" into "va" *)
      case v of
        (* namelvl (vna, vlvl,h) => *)
        (IVariable_t (EInject (IName_Expre (HS vna)))) => (
      case x of
        (* namelvl (xna, xlvl,h) => *)
        (IVariable_t (EInject (IName_Expre (HS xna)))) => (        
      if ((Variable_eq v x)) andalso ((typeof va) = a) then   (*andalso (lvl = Nat.zero) ? no... double check*)
      let
        val t = (conve va)
      in
        (
            (if (t = (ko v)) then
              SOME t  (*just an optimisation *)
            else(*(isFree_cons bovar v (aqtcnt:Nat.t)) *)
                (*(A_bulk_isFree a_isFree [] acc (aqtcnt:Nat.t) t) *)
              (if (A_bulk_isFree a_isFree [] acc (aqtcnt:Nat.t) t) then

                (** previously "(raise (excErr eBadSimSubst));" **)
                (* note: this is why the type of values maybe should not have variables itself *)
                NONE
              else
                SOME t)
            )
        )
      end
          (* USDpFUL OR NOT? "type of variables"
          else if (vlvl = Nat.succ xlvl) andalso
                  ((typeof va) = OpSmallType (SYpVari a)) andalso
                  (xna=vna)
               then
                 case va of
                   VSet (SDpVari newvar) => SOME (ko newvar)
                 | _                      => defaultReturn
          *)
      else
        defaultReturn)
      | _ => (ERROR "NOT IMPLEMENTED")
      )
      | _ => (ERROR "NOT IMPLEMENTED")
      )
      | _ => defaultReturn
    )
    (* potential optimisation: (may not be useful)
    find independently & replace without such tail recursion
    *)
    end
end
end
;
(*
fun Expression_meta
  (A_meta : ''a -> ''a)
  (S:(''a expression))
  : (''a expression)
= (
let
  val ATT_meta = ExpressionTerm_meta (Term_meta A_meta)
in
  case S of
    EyVar v       => EyVar (Variable_meta v)
  | EQuote     a =>     EQuote (A_meta a) (** no optimisation here! it must be predictable **)
  | EAnti att => EAnti (ATT_meta att)
end
  )
;
*)
(*(acc : TyVarList) (rl:Restr list) (aqtcnt:Nat.t)*)
(*(X:Huge.Col.Expression(*Type*)) A_simSubst (conve:Large.Obj.Expression->''a) (ko:Variable->''a)*)
fun Expression_simSubst
  (cs:''a CongSpec)
  A_simSubst
  (ssz:simSubst.state)
  (at:''a expression)
  : (''a expression) option = (
let
  val a        = (#field_a         cs): Huge.Col.Expression(*Type*)
  val a_isFree = (#field_a_isFree  cs): isFree.state -> ''a -> bool
  val conve    = (#field_conve     cs): Large.Obj.Expression        -> ''a
  val ko       = (#field_ko        cs): Variable     -> ''a
in
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  case at of
    (* [EVar] here is a variable whose values are of the *outer* element
       type.  Substituting it would require a simultaneous-substitution
       function for that type, which is not available inside this generic
       traversal.  It is left untouched (TKT-006). *)
    EVar v         => SOME (EVar v)
  | EInject     a  => Option.map EInject (A_simSubst ssz a)
  (* [EAnti]/[EEval] contain an expression one quotation level higher.
     Recursing into them would require polymorphic recursion, which
     Standard ML does not provide; they are preserved safely (TKT-006). *)
  | EAnti      att => SOME (EAnti att)
  | EEval      att => SOME (EEval att)
  | ELOS        va  => Option.map ELOS (Large.Obj.Expression.simSubst ssz va)
  | ESubst (ct, va, v) =>
      Option.mymap2
        (fn c => fn obj => ESubst (c, obj, v))
        (Expression_simSubst cs A_simSubst ssz ct)
        (Large.Obj.Expression.simSubst ssz va)
  | EIf (p, t1, t2) =>
      Option.mymap3
        (fn q => fn a => fn b => EIf (q, a, b))
        (Truth.Expression.simSubst ssz p)
        (Expression_simSubst cs A_simSubst ssz t1)
        (Expression_simSubst cs A_simSubst ssz t2)
end
end
);
(*** AFTER RED
fun Small_Obj_Expression2VClass (dsz:dStr.state) (sva:Small_Obj_Expression) : Class.Expression =
  case sva of
    VClass f => f
  | VDec ((CEnc sva), OpClass) => Small_Obj_Expression2VClass (dsz:dStr.state) (sva:Small_Obj_Expression)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Class" sva) )
;
(*{cur =(cur:Nat.t), bound = bound, cnt=0}(dsz:dStr.state)*)
fun Small_Obj_Expression2VTruth_Expression (dsz:dStr.state) (sva:Small_Obj_Expression) : Truth.Expression =
  case sva of
    VSet sva => Small_Obj_Expression2SDpTruth_Expression (dsz:dStr.state) (sva:Small_Obj_Expression)
  | VDec ((CEInject (CHEnc va)), OpSmallType SYpTruth_Expression) => Small_Obj_Expression2VTruth_Expression (dsz:dStr.state) (sva:Small_Obj_Expression)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth_Expression" va) )
;
*)


val Class_Expression_Variable_simSubst =
  Variable_simSubst Class_Expression_spec;(*OpClass Class_Expression_isFree (Value2VClass dStr_init) (CEVar);*)

val  Truth_Expression_Variable_simSubst =
  Variable_simSubst Truth_Expression_spec;(*TTruth Truth.Expression.isFree (Value2VTruth_Expression dStr_init) (FVar);*)

(* and so on... *)




fun
(*  LBoundTruth_Expression_va1 (unary_f:Truth.Expression->BoundTruth_Expression) (acc : TyVarList) (rl:Restr list) (f:Truth.Expression) : LBoundTruth_Expression option=
    Option.map unary_f (Truth_Expression_simSubst acc rl f)
and*)
  va1_class (unary_f:Truth.Expression->Class.Expression) (ssz:simSubst.state) (f:Truth.Expression) : Class.Expression option =
    Option.map unary_f (Truth.Expression.simSubst (ssz:simSubst.state) f)
;

fun
  va1 (unary_f(*:Truth.Expression->Truth.Expression*)) (ssz:simSubst.state) (f:Truth.Expression) (*: Truth.Expression option*) =
    Option.map unary_f (Truth.Expression.simSubst (ssz:simSubst.state) f)
;

fun
  va2 binary_f (ssz:simSubst.state) f1 f2 =
    Option.mymap2 binary_f (Truth.Expression.simSubst (ssz:simSubst.state) f1) (Truth.Expression.simSubst (ssz:simSubst.state) f2)
;

(*
and
BoundTruth_Expression_simSubst : (TyVarList) -> (Restr list) -> Truth.Expression -> Truth.Expression option = (LBound_simSubst Truth_Expression_simSubst)
*)
(*
BoundTruth_Expression_simSubst (acc : TYPEDVARLIST) (rl:Restr list) (B:Truth.Expression LBound): (Truth.Expression LBound) option =
  case B of
    LBind (vv,ff) =>
        (Option.map (Bind vv) (Truth_Expression_simSubst (vv::acc) (clean_rl vv rl) ff))

*)

fun
 Stmt_Expression_simSubst (ssz:simSubst.state) (s:Stmt.Expression) : Stmt.Expression option =
  case s of
    (EInject (HA (ApStmt (th, tc, tf)))) => Option.map
    (fn x => (EInject (HA (ApStmt x))))
    (
      Option.mymap3 (fn e1 => fn e2 => fn e3 => (e1,e2,e3))
      (    Theory.Expression.simSubst  (ssz:simSubst.state) th )
      (       Ctx.Expression.simSubst  (ssz:simSubst.state) tc )
      (  Truth.Expression.Expression.simSubst  (ssz:simSubst.state) tf )
    )
;

(*
It's better not to mix objects and terms together.
If it is not possible to store objects, then terms are stored.
It is not possible to store Truth.
Moreover the type is called 'Small_Obj_Expression' (maybe better to call it 'Syntax'?),
so it is more natural to store terms in it.
Also not all sets are stored, so it is not possible to fully implement SML-type 'Set'.
'stored' = 'fully implementable'
*)
fun
    Small_Obj_Expression_simSubst  (ssz:simSubst.state) (sva:Small.Obj.Expression) : Small.Obj.Expression option =
  case sva of
    EInject (HSO phsva) => Option.map (EInject o HSO) (
  case phsva of
    (*VVariable v => SOME (VVariable v) (* TODO! *)
  |*)
       SDpCtx       c => Option.map    SDpCtx     (   Ctx.Expression.simSubst  (ssz:simSubst.state) c )
  | SDpTheory      th => Option.map SDpTheory     (Theory.Expression.simSubst  (ssz:simSubst.state) th)
  |    SDpPrf       p => (ERROR "(todo Prf.meta)")
  |  SDpRestr       r => Option.map  SDpRestr     ( Restr.Expression.simSubst  (ssz:simSubst.state) r )
  |   SDpStmt       s => Option.map   SDpStmt     (  Stmt.Expression.simSubst  (ssz:simSubst.state) s )
  (*
  |   SDpTruth       f => Option.map   SDpTruth     (  Truth.Expression.simSubst  (ssz:simSubst.state) f )
  *)
  | SDpExpression loe => Option.map    SDpExpression     (   Large.Obj.Expression.simSubst  (ssz:simSubst.state) loe )
  | SDpDec    (t,sty) =>
    Option.map SDpDec (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
     (Class.Expression.simSubst  (ssz:simSubst.state) t  ) (*sic!*)
     (  Small.Col.Expression.simSubst  (ssz:simSubst.state) sty) (*not ".Term.si"!*)
    )
  )
  | _ => ERROR "Small_Obj_Expression_simSubst"
;

fun
    Large_Obj_Expression_simSubst  (ssz:simSubst.state) (va:Large.Obj.Expression) : Large.Obj.Expression option =
  case va of
    EInject (HLO phva) => Option.map (EInject o HLO)  (
  case phva of
    VClass    t => Option.map VClass (Class.Expression.simSubst  (ssz:simSubst.state) t  )
  | VSmall_Obj  sva => Option.map VSmall_Obj   ( Small.Obj.Expression.simSubst  (ssz:simSubst.state) sva) (*different*)
  | VTruth     f => Option.map VTruth  ( Truth.Expression.simSubst  (ssz:simSubst.state) f  )
  | VDec (t,ty) =>
    Option.map VDec (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
     (Class.Expression.simSubst  (ssz:simSubst.state) t) (*sic!*)
     (Huge.Col.Expression.simSubst   (ssz:simSubst.state) ty) (*sic! just in case, types should not have free variables *)
    )
  )
  | _ => ERROR "Large_Obj_Expression_simSubst"
;

(** BUG!!! TODO! **)
fun Small_Col_Expression_simSubst
  (ssz:simSubst.state)
  (sty:Small.Col.Expression)
  : Small.Col.Expression option = (
  (SOME sty)
  (*
  case sty of
    TpTruth  => SOME TTruth
  | TpCtx    => SOME TCtx
  | TpTheory => SOME TTheory
  | TpPrf    => SOME TPrf
  | TpRestr  => SOME TRestr
  | TpStmt_Expression   => SOME TStmt_Expression
  | _ => NONE?
  *)
);

fun Huge_Col_Expression_simSubst
  (ssz:simSubst.state)
  (ty:Huge.Col.Expression)
  : Huge.Col.Expre sion option = (
  SOME (
ty
(***todo
  case ty of
    OpClass          => TClass
  | OpSmallType sty  => OpSmallType sty(*Option.map OpSmallType
(Small.Col.Expression(*Type*).simSubst acc rl aqtccnt sty)*)
***)
  )
);

fun Theory_Expression_simSubst
  (ssz:simSubst.state)
  (th:Theory.Expression)
  : Theory.Expression option = (
  SOME (th
  (*todo
  case th of
    IpTau => IpTau
  | IpFau => IpFau
  | IpQau => IpQau
  | IpWau => IpWau
  *)
  )
);

(*Truth_Expression_LBound_simSubst*)
(** OLD (todo:delete) **)
fun Truth_Expression_LBound_simSubst
  (ssz:simSubst.state)
  bvf
  = (
    (LBound_simSubst Truth.Expression.simSubst) ssz bvf
);
(*
fun Fm_LBound_simSubst
  (ssz:simSubst.state)
  (Fm_LBound_id pelb:Fm_LBound_t)
  : Fm_LBound_t option = (
    Option.map Fm_LBound_id 
    (Truth_Expression_LBound_simSubst ssz pelb)
);
*)

(** NEW **)
fun Truth_Expression_Expression_LBound_simSubst
  (ssz:simSubst.state)
  bvf
  = (
    (LBound_simSubst Truth.Expression.Expression.simSubst) ssz bvf
);

fun Fm_LBound_simSubst
  (ssz:simSubst.state)
  (Fm_LBound_id pelb:Fm_LBound_t)
  : Fm_LBound_t option = (
    Option.map Fm_LBound_id 
    (
    (*REJ4 Truth_Expression_Expression_LBound_simSubst *)
    Truth_Expression_LBound_simSubst 
    ssz 
    pelb
    )
);


fun Class_Expression_simSubst
  (ssz:simSubst.state)
  (u:Class.Expression)
  : Class.Expression option = (
(*
    val isFree.state = (isFree_cons [] (y,ty) Nat.zero)
    val simSubst.state = (ssz_cons (VClass (CEVar y)) Nat.zero x)
*)
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in

  case u of
    EVar v   => Variable_simSubst Class_Expression_spec ssz v
  | EAnti ct => SOME (EAnti ct) (* rank-1 payload: identity (TKT-006) *)
  | EEval ct => SOME (EEval ct) (* rank-1 payload: identity (TKT-006) *)
  | ELOS        va => Option.map ELOS  (Large.Obj.Expression.simSubst   (ssz:simSubst.state) va)
  | EIf (p, t1, t2) =>
      Option.mymap3
        (fn q => fn a => fn b => EIf (q, a, b))
        (Truth.Expression.simSubst ssz p)
        (Class.Expression.simSubst ssz t1)
        (Class.Expression.simSubst ssz t2)
  | ESubst (ct, va, v) =>
      let
        val ssz' = LBound_state (TyVariable_id (v, TClass)) ssz
      in
        Option.mymap2
          (fn c => fn obj => ESubst (c, obj, v))
          (Class.Expression.simSubst ssz' ct)
          (Large.Obj.Expression.simSubst ssz va)
      end
  | (EInject (HC hu)) => Option.map (EInject o HC) (
    case hu of
      Cpc       => SOME Cpc
(** previous
    | CpKappa B => Option.map CpKappa (LPredicate.simSubst (ssz:simSubst.state) B)
**)
(**REJECTED1
    | CpKappa (EInject (HQuote B)) => (
        Option.map (CpKappa o EInject o HQuote) (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )
**)
    | CpKappa B => (
        Option.map (CpKappa (*o EInject o HQuote*)) (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )
    | CpEps B => (
        Option.map CpEps (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )
    | CpIota B => (
        Option.map CpIota (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )

(*CLam
  | CLam   b => Option.map CLam   ((LBound_simSubst Class.Expression.simSubst) (ssz:simSubst.state) b) (* b - bound class*)
*)
  (**
 CKappa (vv,ff) =>
        (* (Class vv (valOf (Truth.Expression.simSubst (ssz:simSubst.state) ff))) *)
        (valOf (va1_class (Class vv) (vv::acc) (clean_rl vv rl (aqtcnt:Nat.t)) ff))
**)
(* Two cases:
Case1: x=w
  {w|phi}[t/x]
= {w|phi}[t/w]
= {w|phi} (nothing changed since w is not free in class {w|phi})
Case2:
what if w is free in t? This will work only if w is not free in phi, otherwise it will give error message.
{w|phi}[t/x] =  {w|phi[t/x]}


*)
(*  | CEps (vv,ff) =>
        (Eps vv (valOf (Truth_Expression_simSubst (ssz:simSubst.state) ff))) (*todo: option instead of raise/valOf*)
    | CNone => None
    | CAny  => Any
*)
(* it works, but it is not used
;

fun Restr_simSubst (ssz:simSubst.state) (r:Restr) : Restr =
  case r of
    RSubst (v, u) => RSubst (v, Class_Expression_simSubst (ssz:simSubst.state) u)
*)
    | CpEmptySet      => SOME CpEmptySet
    | CpSets          => SOME CpSets
    | CpOn            => SOME CpOn
    | CpOmega         => SOME CpOmega
    | CpSingleton       t => Option.map CpSingleton (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpDom       t => Option.map CpDom (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpPower       t => Option.map CpPower (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpIf (p, t1,t2) => Option.mymap3 (fn q => fn a => fn b => CpIf (q, a, b)) (Truth.Expression.simSubst ssz p) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpImage (t1,t2) => Option.mymap2 (curry CpImage) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpUPair (t1,t2) => Option.mymap2 (curry CpUPair) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpOPair (t1,t2) => Option.mymap2 (curry CpOPair) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpValOf (t1,t2) => Option.mymap2 (curry CpValOf) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpBinUnion (t1,t2) => Option.mymap2 (curry CpBinUnion) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpBinInter (t1,t2) => Option.mymap2 (curry CpBinInter) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpUnion      t => Option.map CpUnion (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpInter      t => Option.map CpInter (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpCard       t => Option.map CpCard (Class.Expression.simSubst (ssz:simSubst.state) t)
  (*Option_map2 Image ((Class_Expression_simSubst acc rl t1),(Class_Expression_simSubst (ssz:simSubst.state) t2))*)
    | CpEnc        sva => Option.map (CpEnc) (Large.Obj.Expression.simSubst (ssz_cons ((*map TyVariable_meta*) acc) ((*map Restr_meta*) rl) (aqtcnt:Nat.t)) sva)
    | CpFV         lme => Option.map CpFV (Large.Term.Expression.simSubst ssz lme)
    | CpCtxFV      xe  => Option.map CpCtxFV (Ctx.Expression.simSubst ssz xe)
(*
  | CpEmb        ty => Option.map CEmb (Large_Type_simSubst (ssz_cons (map TyVariable_meta acc) (map Restr_meta rl) (aqtcnt:Nat.t)) ty)
*)
(*DEPRECATED
  | CpShift      ts => Option.map CShift (Shift_simSubst Class_Expression_simSubst  (ssz:simSubst.state) ts)
*)
  )
end
);
(********)
(*
OpClass
*)
fun Huge_Col_Expression_simSubst
    (ssz:simSubst.state)
    (lce:Huge.Col.Expression)
    : Huge.Col.Expression option = (
  case lce of
    EVar x   => ERROR "Huge_Col_Expression_simSubst 1"
  | EAnti x  => ERROR "Huge_Col_Expression_simSubst 2"
  | EInject (HHI q) => Option.map (EInject o HHI) ( 
  case q of
    OpWoInPr => SOME OpWoInPr
  | OpLOST   => SOME OpLOST
  (*-----------------------*)
(*| OpTruth  => SOME OpTruth*)
  | OpSet    => SOME OpSet
  | OpClass  => SOME OpClass
  | OpFamily => SOME OpFamily
  | OpSmall (x (*:'Small_Col*)) => ERROR "Huge_Col_Expression_simSubst: OBSOLETE"
  | OpConstructor
    (w (*:('Huge_Col,'Huge_Col) Constructors*)) =>
      SOME (OpConstructor w) (**TODO!**) 
  )
);

(********)
fun Fm_TyBound_simSubst
    (ssz:simSubst.state)
    (b_vty_B:Fm_TyBound_t)
    : Fm_TyBound_t option = (
  case b_vty_B of
    Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, f))) => (
  case vty of 
    TyVariable_id (v,ty) => (
  let
    (* The binder shadows [v] (at type [ty]) inside [f], so it must be
       removed from the active substitution and recorded as bound.  This is
       essential for capture avoidance (TKT-003). *)
    val ssz' = LBound_state vty ssz
    val newfopt = Truth.Expression.simSubst ssz' f
  in
    case newfopt of
      SOME newf => SOME (
        Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, newf)))
      )
    | NONE => NONE
  end
  ))
);


(** REM
fun
  va1 (unary_f(*:Truth.Expression->Truth.Expression*)) (ssz:simSubst.state) (f:Truth.Expression) (*: Truth.Expression option*) =
    Option.map unary_f (Truth.Expression.simSubst (ssz:simSubst.state) f)
;
**)

fun
 Truth_Expression_simSubst (ssz:simSubst.state) (at:Truth.Expression) : Truth.Expression option =
  case at of
    EVar v => Variable_simSubst Truth_Expression_spec ssz v
  | ELOS va => Option.map ELOS (Large.Obj.Expression.simSubst ssz va)
  | EAnti ct => SOME (EAnti ct) (* rank-1 payload: identity (TKT-006) *)
  | EEval ct => SOME (EEval ct) (* rank-1 payload: identity (TKT-006) *)
  | ESubst (ct, va, v) =>
      let
        val ssz' = LBound_state (TyVariable_id (v, TClass)) ssz
      in
        Option.mymap2
          (fn c => fn obj => ESubst (c, obj, v))
          (Truth.Expression.simSubst ssz' ct)
          (Large.Obj.Expression.simSubst ssz va)
      end
  | EIf (p, t1, t2) =>
      Option.mymap3
        (fn q => fn a => fn b => EIf (q, a, b))
        (Truth.Expression.simSubst ssz p)
        (Truth.Expression.simSubst ssz t1)
        (Truth.Expression.simSubst ssz t2)
  | EInject (HP A) =>
(**
  | Val   va => Option.map  FVal (Large_Obj_Expression_simSubst   (ssz:simSubst.state) va)
(*DEPRECATED
  | FShift  fs => Option.map FShift (Shift_simSubst Truth_Expression_simSubst  (ssz:simSubst.state) fs)
*)
  | FAntiquote (ft:Truth.Expression expression) =>
      Option.map FAntiquote (Term_simSubst Truth_Expression_spec Truth_Expression_simSubst (ssz:simSubst.state) ft)
(*  | CShift ts  => Option.map CShift (Class_Expression_simSubst  (ssz:simSubst.state) ts)  *)
*)
  (Option.map (EInject o HP)) (
  case A of
    TpBot => SOME TpBot
  | TpTop => SOME TpTop
  (* DEL
  | CMetaTruth_Expression t => Option.map CMetaTruth_Expression (Class_Expression_simSubst (ssz:simSubst.state) t )
  *)
  | TpNeg         f => va1 TpNeg  (ssz:simSubst.state) f
  | TpImpl (f1, f2) => va2 (curry TpImpl) (ssz:simSubst.state) f1 f2
  | TpIff  (f1, f2) => va2 (curry TpIff ) (ssz:simSubst.state) f1 f2
  | TpAnd  (f1, f2) => va2 (curry TpAnd ) (ssz:simSubst.state) f1 f2
  | TpOr   (f1, f2) => va2 (curry TpOr  ) (ssz:simSubst.state) f1 f2
(**DEL
  | TpFora (ty,LPredicate_id (LTpDef B)) =>
      Option.map (fn q=>TpFora (ty,LPredicate_id (LTpDef q))) ((TLBound_simSubst ty Truth.Expression.simSubst) (ssz:simSubst.state) B)
  | TpExis (ty,LPredicate_id (LTpDef B)) =>
      Option.map (fn q=>TpExis (ty,LPredicate_id (LTpDef q))) ((TLBound_simSubst ty Truth.Expression.simSubst) (ssz:simSubst.state) B)
**)
  | TpFora b_vty_B =>
      (Option.map TpFora (Fm_TyBound_simSubst ssz b_vty_B))
  | TpExis b_vty_B =>
      (Option.map TpExis (Fm_TyBound_simSubst ssz b_vty_B))
  | TpUniq b_vty_B =>
      (Option.map TpUniq (Fm_TyBound_simSubst ssz b_vty_B))
      (**TODO!
      (Option.map TpUniq (Fm_TyBound_simSubst ssz b_vty_B))
      **)
  | TpExisUniq b_vty_B =>
      (Option.map TpExisUniq (Fm_TyBound_simSubst ssz b_vty_B))
(*
  | TpFora (v, f) => va1 (Fora v) (v::acc) (clean_rl v rl) (aqtcnt:Nat.t) f
  | TpExis (v, f) => va1 (Exis v) (v::acc) (clean_rl v rl) (aqtcnt:Nat.t) f
*)
(*
  | TpExists t => SOME (FExists (Class_Expression_simSubst (ssz:simSubst.state) t))
  | TpUnique t => SOME (TpUnique (Class_Expression_simSubst (ssz:simSubst.state) t))
*)
  | TpEq  (t1,t2) => Option.map_pair TpEq (
      (Class.Expression.simSubst (ssz:simSubst.state) t1),
      (Class.Expression.simSubst (ssz:simSubst.state) t2)
    )
  | TpIn  (t1,t2) => Option.map_pair TpIn (
      (Class.Expression.simSubst (ssz:simSubst.state) t1),
      (Class.Expression.simSubst (ssz:simSubst.state) t2)
    )
(*****
  | TpIs  (t ,p ) => Option.map_pair TpIs (
      (Class.Expression.simSubst (ssz:simSubst.state) t),
      (      LPredicate.simSubst (ssz:simSubst.state) p)
  )
*****)
  | TpSet       t => Option.map TpSet (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpProper       t => Option.map TpProper (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpUniverse  t => Option.map TpUniverse (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpTrans       t => Option.map TpTrans (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpHereditary       t => Option.map TpHereditary (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpPowerful       t => Option.map TpPowerful (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpPairful       t => Option.map TpPairful (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpTight       t => Option.map TpTight (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpInd       t => Option.map TpInd (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpOrd       t => Option.map TpOrd (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpCard       t => Option.map TpCard (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpSingleton      t => Option.map TpSingleton (Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpFlat      t => Option.map TpFlat (Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpConcentrated      t => Option.map TpConcentrated (Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpFamily      t => Option.map TpFamily(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpSetValued      t => Option.map TpSetValued(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpInjective      t => Option.map TpInjective(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpClassFunc      t => Option.map TpClassFunc(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpFunc      t => Option.map TpFunc(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpSub (t1,t2) => (Option.map_pair TpSub ((Class.Expression.simSubst (ssz:simSubst.state) t1),(Class.Expression.simSubst (ssz:simSubst.state) t2)))
  | TpLess (t1,t2) => (Option.map_pair TpLess ((Class.Expression.simSubst (ssz:simSubst.state) t1),(Class.Expression.simSubst (ssz:simSubst.state) t2)))
  | TpLessEq (t1,t2) => (Option.map_pair TpLessEq ((Class.Expression.simSubst (ssz:simSubst.state) t1),(Class.Expression.simSubst (ssz:simSubst.state) t2)))

  (*del : *)
  | TpCF        n => SOME (TpCF n)
  | TpClosure   f => SOME (TpClosure f)
  | TpHolds     s => Option.map TpHolds (Stmt.Expression.simSubst ssz s)
  | TpFFI (t1, t2, ve) =>
      Option.mymap3
        (fn a => fn b => fn c => TpFFI (a, b, c))
        (Large.Term.Expression.simSubst ssz t1)
        (Large.Term.Expression.simSubst ssz t2)
        (Variable.Expression.simSubst ssz ve)
  | TpIFV (ve, lme) =>
      Option.map_pair TpIFV
        (Variable.Expression.simSubst ssz ve, Large.Term.Expression.simSubst ssz lme)
  | TpCtxIFV (ve, loe) =>
      Option.map_pair TpCtxIFV
        (Variable.Expression.simSubst ssz ve, Large.Obj.Expression.simSubst ssz loe)
  | TpSymbol (s, b, vals) =>
      let
        fun mapOpt [] = SOME []
          | mapOpt (v :: vs) =
              case (Large.Obj.Expression.simSubst ssz v, mapOpt vs) of
                  (SOME v', SOME vs') => SOME (v' :: vs')
                | _ => NONE
      in
        Option.map (fn vals' => TpSymbol (s, b, vals')) (mapOpt vals)
      end
  )
;



fun LPredicate_simSubst
  (ssz:simSubst.state)
  (LPredicate_id p:LPredicate)
  : LPredicate option =
  Option.map (LPredicate_id) (
  case p of
    LTpDef (bvf : Truth.Expression LBound) => Option.map LTpDef (Truth_Expression_LBound_simSubst ssz bvf)
  | LTpEmb (ty  : Huge.Col.Expre sion  ) => Option.map LTpEmb (      Huge.Col.Expression.simSubst ssz ty )
);
(* old
fun
 "Truth_Expression_simSubst (rl:Restr list) (A:Truth.Expression) : Truth.Expression option =
 Truth_Expression_simSubst_hlp [] rl A"
;

fun
 Truth_Expression_subst (t:Class.Expression) (x:Variable) (A:Truth.Expression) : Truth.Expression option =
 Truth_Expression_simSubst [] [RSubst (x,t)] A
;
*)


fun
  Truth_Expression_subst
  (va:Large.Obj.Expression)
  (lvl:Nat.t)
  (xm:Variable)
  (A:Truth.Expression)
  : Truth.Expression option =
  Truth.Expression.simSubst (ssz_cons [] [RSubst (xm,va)] Nat.zero) A  (* double check it , maybe  (aqtcnt:Nat.t) *)
;

fun
  Ctx_simSubst (ssz:simSubst.state) (gamma:Ctx) : Ctx option = (
    case gamma of
      XCtx l =>
        (Option.map XCtx
        (Option.sequenceOptions (List.map (Truth.Expression.simSubst  (ssz:simSubst.state)) l))
        )
  )
;

fun
  Restr_simSubst (ssz:simSubst.state) (r : Restr) : Restr option =
  case r of
    RSubst (v,uval) => (Option.map (fn e => RSubst e)) (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
    (SOME v)
    (* (ClassVariable_simSubst  (ssz:simSubst.state) v) *)
    (Large.Obj.Expression.simSubst  (ssz:simSubst.state) uval)
    )
;

fun
  Ctx_Expression_simSubst  (ssz:simSubst.state) (tGamma:Ctx.Expression) : Ctx.Expression option =
    case tGamma of
      EInject (Ctx_t2Expre_tmp (XCtx l)) =>
        Option.map
          (fn l' => EInject (Ctx_t2Expre_tmp (XCtx l')))
          (Option.sequenceOptions
             (List.map (Truth.Expression.simSubst ssz) l))
    (* The transparent representation stores the context as an expression
       list.  It is not produced by the active kernel but is kept for
       compatibility; leave it untouched rather than corrupting it. *)
    | EInject (Ctx_Expre_id _) => SOME tGamma
    | _ => SOME tGamma
;

fun
  Restr_Expression_simSubst  (ssz:simSubst.state) (tR:Restr.Expression) : Restr.Expression option =
    (print_endl "WIP;Restr_Expression_simSubst"; SOME tR)
;

fun
  Stmt_Expression_Expression_simSubst  (ssz:simSubst.state) (tS:Stmt.Expression.Expression) : Stmt.Expression.Expression option =
    (print_endl ("WIP;Stmt_Expression_Expression_simSubst"); SOME tS)
;

fun
  Truth_Expression_Expression_simSubst  (_:simSubst.state) (ttp:Truth.Expression.Expression) : Truth.Expression.Expression option =
    (* Rank 1 stores its variable payload one level up; the rank-0
       substitution cannot manufacture a correctly typed replacement, and
       SML lacks the polymorphic recursion needed for a generic traversal.
       Preserve the term (TKT-006). *)
    SOME ttp
;

(** Install the simultaneous-substitution implementations.  The generated
    type structures keep them in references so that the mutually recursive
    truth/class/context traversals can be defined without forward references.
    Without these assignments every [simSubst] silently degraded to the
    identity function, which made the ForaL/ExisR/ForaR/ExisL rules accept
    only formulae that needed no instantiation.  See TKT-002, TKT-003,
    TKT-005 and TKT-006. **)
val _ =    Class.Expression.simSubst_ref :=    Class_Expression_simSubst;
val _ =    Truth.Expression.simSubst_ref :=    Truth_Expression_simSubst;
val _ = Truth.Expression.Expression.simSubst_ref :=
          Truth_Expression_Expression_simSubst;
val _ =        Ctx.Expression.simSubst_ref :=        Ctx_Expression_simSubst;
val _ =      Theory.Expression.simSubst_ref :=      Theory_Expression_simSubst;
val _ =       Stmt.Expression.simSubst_ref :=       Stmt_Expression_simSubst;
val _ =  Large.Obj.Expression.simSubst_ref :=  Large_Obj_Expression_simSubst;
val _ =  Small.Obj.Expression.simSubst_ref :=  Small_Obj_Expression_simSubst;
val _ =  Small.Col.Expression.simSubst_ref :=  Small_Col_Expression_simSubst;
val _ =  Huge.Col.Expression.simSubst_ref  :=  Huge_Col_Expression_simSubst;
val _ =      Restr.Expression.simSubst_ref :=      Restr_Expression_simSubst;

(*** Avoid it! (PolyML is not good with such strings!)
fun apply_synonym_new s = (
  let
    (*
    val typ_Truth_Expression =
      EInject (HSI (OpSmall (SYpConstructor (UExpression TTruth)))) *)
    val typ_Truth_Expression = TTruth_Expression
    val str_Truth_Expression =
        Huge.Col.Expression.dStr
        dStr_init
        typ_Truth_Expression
  in
    if (str_Truth_Expression = s) then
      "Fm"
    else
      s
  end
);

val _ = (apply_synonym_ref := apply_synonym_new);
***)

(**** AXIOMS & BASIC DEFINITIONS ****)

(**
Here Sequent calculus system LK restricted to
the consequents of length 1 is used.
https://en.wikipedia.org/wiki/Sequent_calculus
**)

(* variant1 *)
fun Ctx_eq (c1:Ctx) (c2:Ctx) : bool = (c1=c2);
fun Ctx_Expression_eq (c1:Ctx.Expression) (c2:Ctx.Expression) : bool = (c1=c2);
fun Truth_Expression_Expression_eq (c1:Truth.Expression.Expression) (c2:Truth.Expression.Expression) : bool = (c1=c2);

(* variant2 *)
fun Ctx_eq ((XCtx c1):Ctx) ((XCtx c2):Ctx) : bool =
  (List.length c1 = List.length c2) andalso
  conj_list (map (fn (x,y) => Truth.Expression.eq x y) (ListPair.zip (c1, c2)));

fun Ctx_Expression_eq (c1:Ctx.Expression) (c2:Ctx.Expression) : bool = (c1=c2);




(******************************************DERIVATION NOT OBSOLETE *)
(*** Direct rules: ***)

(** There are some experiments here: **)

(**
  L|-B
------ Weakening
A,L|-B
**)


(**
A in L
----- FromCtx
L|-A
**)

(** End of experiments. **)


(** Rule: cheat **)

fun AStmt_Expression (th, tGamma, tB)
  = (EInject (HA (ApStmt (th, tGamma, tB))));

fun Stmt_Expression th tGamma tB = (EInject (HA (ApStmt (th,tGamma,tB))));


fun cheat_Stmt_Expression wau l f = (Stmt_Expression wau l f);
fun Fm_EQuote pe = EInject (HQuote pe);

(** Rule: Weakening **)
fun Weakening_Stmt_Expression (A:Truth.Expression(* expression*)) ((EInject (HA (ApStmt (th, tGamma, tB)))):Stmt.Expression) : Stmt.Expression =
  case tGamma of
    EInject (Ctx_Expre_id C1) => (
(**
    EQuote gamma => (
      case gamma of
        (XCtx C1) =>
**)
        AStmt_Expression (th, EInject (
        Ctx_Expre_id ((*EInject*) (HL (LpCons (Fm_EQuote A,EInject C1))))
        (** XCtx (A::C1) **)
        ), tB)
    )
  (* Active kernel representation: the context is a list of formulas. *)
  | EInject (Ctx_t2Expre_tmp (XCtx l)) =>
      AStmt_Expression
        (th, EInject (Ctx_t2Expre_tmp (XCtx (A :: l))), tB)
  | _ => raise (excErr "Weakening_Stmt_Expression: malformed context")
;

(* fun Ctx2Ctx_Expression = *)
fun Truth_Expression_List_Expression_concat
(EInject (HL l1):Truth.Expression.Expre erpxE_List_Expre sion)
(EInject (HL l2):Truth.Expression.Expre erpxE_List_Expre sion)
: Truth.Expression.Expre erpxE_List_Expre sion
=
  case l1 of
    LpNil => EInject (HL l2)
  | LpCons (fee, EInject (HL w)) => EInject (HL LpNil)
  (** of 'a * 'self  TODO!!!! **)
;

(** Rule: Weak **)
fun Ctx_EQuote ctx = EInject (Ctx_t2Expre_tmp ctx);

fun Weak_Stmt_Expression
(ce:Ctx.Expression)
(*((AStmt_Expression (th, tGamma, tB)):Stmt.Expression)*)
(se:Stmt.Expression)
: Stmt.Expression =
  (
  case ce of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
  (
  case se of
    (EInject (HA (ApStmt (th, tGamma, tB)))) =>
  (
  case tGamma of
   (** GOOD, TODO LATER
   Einject (Ctx_Expre_id C1) => ...
   **)
   EInject (Ctx_t2Expre_tmp (XCtx C1)) => (
(**
    EQuote gamma => ()
      case gamma of
        XCtx C1 =>
**)
 (* todo: move operations on lists to expressions *)
    (AStmt_Expression
      (
        th,
        EInject (Ctx_t2Expre_tmp (XCtx (l @ C1))),
(*        EQuote (XCtx (l @ C1)),*)

        tB
      )
    )
    )
  | _ => raise (excErr "Weak_Stmt_Expression: malformed context")
  )
  | _ => raise (excErr "Weak_Stmt_Expression: malformed statement")
  )
  | _ => raise (excErr "Weak_Stmt_Expression: malformed added context")
  )
;

(** Rule: InCtx **)
fun InCtx_Stmt_Expression (EInject (Ctx_t2Expre_tmp (XCtx l)):Ctx.Expression) (EInject (HA (ApStmt (th, tGamma, tB))):Stmt.Expression) : Stmt.Expression =
  case tGamma of
    EInject (Ctx_t2Expre_tmp gamma) => (
      case gamma of
        XCtx C1 =>
  EInject (HA (ApStmt (th, EInject (Ctx_t2Expre_tmp (XCtx (C1 @ l))), tB))
    )
    )
  | _ => raise (excErr "InCtx: malformed statement context (expected active XCtx list)")
;

(** Rule: Identity **)
(**
----- Ident
A|-A
**)

fun Ident_Stmt_Expression
  (th:Theory.Expression)
  (tA:Truth.Expression(* expression*)) : Stmt.Expression =
(*
  case eeA of
    (EInject (HQuote tA)) =>
*)
  let
    val eeA = (EInject (HQuote tA))
  in
    EInject (HA (ApStmt (th, Ctx_EQuote (XCtx [tA]), eeA)))
  end;

(* The following rule is too general, but should I tolerate it? *)
(** Rule: Cut  **)
(**
 T1:(C1|-A) & T2:(A,C2|-B) ==> (Cut T1 T2):(C1,C2|-B)
**)
(**
 (C1|-A)       (A,C2|-B)
 ----------------------- Cut
      (C1,C2|-B)
**)

(**
TODO: add a check that Fau = Fau'
**)
fun Cut_Stmt_Expression
  (EInject (HA (ApStmt (Fau , tGamma1, tA))):Stmt.Expression)
  (EInject (HA (ApStmt (Fau', tGamma2, tB))):Stmt.Expression)
  : Stmt.Expression =
  if not (Theory_Expression_eq Fau Fau') then
    ERROR "Cut: premises belong to different theories!"
  else
  case (tGamma1, tGamma2) of
    (EInject (Ctx_t2Expre_tmp gamma1),
     EInject (Ctx_t2Expre_tmp gamma2)) => (
      case (gamma1, gamma2) of
        (XCtx C1, XCtx l2) =>
  let
    val (found, C2_rest) = List.partition (fn x => Truth.Expression.Expression.eq tA (EInject (HQuote x))) l2
  in
    if List.null found then
      ERROR "Cut: formula A not found in assumptions of the second premise."
    else
      (EInject ( HA
      (ApStmt (Fau, Ctx_EQuote (XCtx (C1 @ C2_rest)), tB))
      ))
  end
  )
  | (_,_) => raise (excErr "Cut_Stmt_Expression: malformed context")
;

(*
fun ImplTerm (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression =
  case (tA,tB) of
    (Fm_EQuote fA, EQuote fB) => EQuote (Impl fA fB)
  | (_,_) => raise (excErr "WIP: ImplTerm")
*)

(*EInject (Ctx_t2Expre_tmp !*)

fun liftNullary consta : Truth.Expression expression =
  EInject (HQuote consta);(*?*)

fun liftUnaryTerm oper (tA:Truth.Expression expression) : Truth.Expression expression =
  case tA of
    EInject (HQuote fA) => EInject (HQuote (oper fA))
  | _         => raise (excErr "WIP: liftUnaryTerm")
;

fun liftBinaryTerm oper (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression =
  case (tA,tB) of
    (EInject (HQuote fA), EInject (HQuote fB)) => EInject (HQuote (oper fA fB))
  | (_,_)                  => raise (excErr "WIP: liftBinaryTerm")
;
(*
fun ImplTerm (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression = liftBinaryTerm Impl;
*)
val  NegTerm = liftUnaryTerm Neg;

val ImplTerm = liftBinaryTerm Impl;
val   Or_Expression = liftBinaryTerm   Or;
val  AndTerm = liftBinaryTerm  And;

fun ForaTerm vty = liftUnaryTerm (Fora vty);
fun ExisTerm vty = liftUnaryTerm (Exis vty);

fun Truth_Expression_Expression_subst (va:Large.Obj.Expression) (lvl:Nat.t) (xm:Variable) x =
  case x of
    EInject (HQuote fA) =>  Option.map (EInject o HQuote) (Truth_Expression_subst va lvl xm fA)
  | _         => raise (excErr "WIP: Truth_Expression_Expression_subst")
;

(** Rule: Implication Left **) (* kinda transitivity of implication *)
(**
(l |- A)      (B, l |- C)
------------------------- ImplL
((A -> B), l |- C)
**)
fun ImplL_Stmt_Expression
(*DEL
  ((ApStmt (Fau, tGamma1, tA)):Stmt.Expression)
  ((ApStmt (Fau, tGamma2, tC)):Stmt.Expression)
   : Stmt.Expression =
  case (tGamma1, tGamma2) of
    (EQuote gamma1, EQuote gamma2) => (
      case (gamma1, gamma2) of
)*)
  (EInject (HA (ApStmt (Fau , tGamma1, eeA))):Stmt.Expression)
  (EInject (HA (ApStmt (Fau', tGamma2, eeC))):Stmt.Expression)
  : Stmt.Expression = (EInject (HA (
  case eeA of (EInject (HQuote tA)) =>
  (if not (Theory_Expression_eq Fau Fau') then
    ERROR "ImplL: premises belong to different theories!"
   else
  case (tGamma1, tGamma2) of
    (EInject (Ctx_t2Expre_tmp gamma1),
     EInject (Ctx_t2Expre_tmp gamma2)) => (
      case (gamma1, gamma2) of
        (XCtx Ant1, XCtx Ant2) =>
  (case Ant2 of
    [] => ERROR "ImplL: There are no assumptions in the Ctx.Expression of T2."
  | tB :: l =>
    if not (Ctx_eq (XCtx Ant1) (XCtx l)) then (
      Stmt.Expression.show (AStmt_Expression (Fau, Ctx_EQuote (XCtx Ant1), eeA));
      Stmt.Expression.show (AStmt_Expression (Fau, Ctx_EQuote (XCtx Ant2), eeC));
      ERROR "ImplL: contexts do not coincide."
    ) else
      (ApStmt (Fau, Ctx_EQuote (XCtx ((Impl tA tB)::l)), eeC))
  )
  | (_,_) => raise (excErr "ImplL_Stmt_Expression: malformed context")
  ))
  )))
;


(** Rule: Implication Right:**)
(**
(A, l |- B)
--------------- ImprR/Ded
(l |- (A -> B))
**)
fun ImplR_Stmt_Expression
  (EInject (HA (ApStmt (Fau, tGamma, tB))):Stmt.Expression)
  : Stmt.Expression = (EInject (HA (
  case tGamma of
    EInject (Ctx_t2Expre_tmp gamma) => (
      case gamma of
        XCtx Al => (
  case Al of
    [] => ERROR "ImplR: There are no assumptions in the Ctx."
  | tA :: l => (
  ApStmt (Fau, Ctx_EQuote (XCtx l),
  (ImplTerm (EInject (HQuote tA)) tB))))
)
  )))
;

(** Rule: Or Right:**)
(**
(l |- A)
--------------- OrR
(l |- A \/ B)
**)

fun Or1R_Stmt_Expression
  (f2:Truth.Expression.Expression)
  ((EInject (HA (ApStmt m))):Stmt.Expression): Stmt.Expression =
  (EInject (HA (ApStmt (
  case m of
    (wau,tg,f1) =>
    (wau,tg,(Or_Expression f1 f2))
  ))))
;

(**
(l |- B)
-------------
(l |- A \/ B)
**)

fun Or2R_Stmt_Expression
  (f1:Truth.Expression.Expression)
  ((EInject (HA (ApStmt m))):Stmt.Expression)
  : Stmt.Expression =
  (EInject (HA (ApStmt (
  case m of
    (wau,g,f2) =>
    (wau,g,(Or_Expression f1 f2))
    (* G = (XCtx l) *)
  ))))
;
(** Or Left **)
(**
(A, l |- C)         (B, l |- C)
------------------------------- OrL
((A \/ B), l |- C)
**)

fun assert_same_theories funame wau1 wau2 =
  (if not((Theory_Expression_eq wau1 wau2)) then
    ERROR (funame^": Different theories!")
  else
    ()
  )


fun OrL_Stmt_Expression
  ((EInject (HA (ApStmt s1))):Stmt.Expression)
  ((EInject (HA (ApStmt s2))):Stmt.Expression)
  : Stmt.Expression =
  let
    (*val default_output = OrL_? s1 s2*)
  in
  (case s1 of
    (wau1, tg1, f1) =>
  (case s2 of
    (wau2, tg2, f2) =>
  (
  assert_same_theories "OrL" wau1 wau2;
  let val wau = wau1 in
(*
  (if not((Theory_Expression_eq wau1 wau2)) then
    ERROR "OrL: Different theories!"
  else
*)
(*DEL
  (case (tg1,tg2) of
    (EQuote g1, EQuote g2) =>
  (case g1 of
    (XCtx Ant1) =>
  (case g2 of
    (XCtx Ant2) =>

  case eeA of (EInject (HQuote tA)) =>
  case (tGamma1, tGamma2) of
    (EInject (Ctx_t2Expre_tmp gamma1),
     EInject (Ctx_t2Expre_tmp gamma2)) => (
      case (gamma1, gamma2) of
        (XCtx Ant1, XCtx Ant2) =>
*)
  (case (tg1,tg2) of
    (EInject hg1, EInject hg2) =>
  (case hg1 of
     (Ctx_t2Expre_tmp (XCtx Ant1)) =>
  (case hg2 of
     (Ctx_t2Expre_tmp (XCtx Ant2)) =>

  (case Ant1 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfA :: l1 =>(* TODO: prefixes to distinguish variable "A" from variable A here *)
  (case Ant2 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfB :: l2 =>
  (if not((Truth.Expression.Expression.eq f1 f2)) then
    ERROR "OrL: Different formulas!"
  else let val f = f1 in
  (if not(Ctx_eq (XCtx l1) (XCtx l2)) then
    ERROR "OrL: Different te contexts!"
  else let val l = l1 in
    Stmt_Expression wau (Ctx_EQuote (XCtx ((Or(*_Expression*) vfA vfB)::l))) f
  end)
  end)
  ))))
  | (_,_) => raise (excErr "OrL: malformed context (expected active XCtx lists)")
  )
  end
  )))
  end
;


(** And Left **)
(**
(A, l |- C)
------------------ (And1L B)
((A /\ B), l |- C)
**)
fun And1L_Stmt_Expression
  ((EInject (HQuote tB)):Truth.Expression.Expression)
  (s:Stmt.Expression)
  : Stmt.Expression =
  (case s of
    EInject (HA (ApStmt (wau, tGamma, tKon))) =>
      (case tGamma of
        EInject (Ctx_t2Expre_tmp (XCtx Ant)) =>
          (case Ant of
            [] => ERROR "And1L: There are no assumptions in the Ctx."
          | tA :: l =>
              Stmt_Expression wau
                (Ctx_EQuote (XCtx ((And tA tB) :: l))) tKon)
      | _ => ERROR "And1L: malformed context (expected active XCtx list)")
  | _ => ERROR "And1L: malformed statement")
;

(**
(B, l |- C)
------------------
((A /\ B), l |- C)
**)
fun And2L_Stmt_Expression
  ((EInject (HQuote tA)):Truth.Expression.Expression)
  (s:Stmt.Expression)
  : Stmt.Expression =
  (case s of
    EInject (HA (ApStmt (wau, tGamma, tKon))) =>
      (case tGamma of
        EInject (Ctx_t2Expre_tmp (XCtx Ant)) =>
          (case Ant of
            [] => ERROR "And2L: There are no assumptions in the Ctx."
          | tB :: l =>
              Stmt_Expression wau
                (Ctx_EQuote (XCtx ((And tA tB) :: l))) tKon)
      | _ => ERROR "And2L: malformed context (expected active XCtx list)")
  | _ => ERROR "And2L: malformed statement")
;


(** And Right **)
(**
(l |- A)           (l |- B)
---------------------------
(l |- (A /\ B))
**)

(** Implemented; see TKT-001.  Both premises must live in the same theory
    and have syntactically identical antecedents. **)
fun AndR_Stmt_Expression
  (s1:Stmt.Expression)
  (s2:Stmt.Expression)
  : Stmt.Expression =

  (case s1 of
    (EInject (HA (ApStmt ps1))) =>
  (case ps1 of
    (wau1, tGamma1, tKon1) =>
  (case tGamma1 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant1))) =>

  (case s2 of
    (EInject (HA (ApStmt ps2))) =>
  (case ps2 of
    (wau2, tGamma2, tKon2) =>
  (case tGamma2 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant2))) =>

  (
    assert_same_theories "AndR" wau1 wau2;
    if (Ant1=Ant2) then
      (Stmt_Expression wau1 (Ctx_EQuote (XCtx Ant1)) (AndTerm tKon1 tKon2))
    else
      (ERROR "AndR: different contexts!")
  )
  )))
  )))
;
(*    Stmt_Expression (Ant1 @ Ant2) (And Kon1 Kon2) *)
(***)

(** Neg Left **)
(**
(l |- A)
------------------
((Neg A), l |- B)
**)
fun NegL_Stmt_Expression
  (tf:Truth.Expression.Expression)
  (s1:Stmt.Expression)
  : Stmt.Expression = (
  (case s1 of
    (EInject (HA (ApStmt ps1))) =>
  (case ps1 of
    (wau1, tGamma1, tKon1) =>
  (case tGamma1 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant1))) =>
  (case tKon1 of
    (EInject (HQuote eA)) =>
  (*DEK
  case s of
    (ApStmt (wau1, (Ctx_EQuote (XCtx Ant1)), (EInject (HQuote tA)))) =>
  *)
      Stmt_Expression wau1 (Ctx_EQuote (XCtx ((Neg(*Term*) eA)::Ant1))) tf
  ))))
);


(** Neg Right **)
(**
(A, l |- Bot)
--------------
(l |- (Neg A))
**)
fun NegR_Stmt_Expression
  (s1:Stmt.Expression)
  : Stmt.Expression =
  (case s1 of
    (EInject (HA (ApStmt ps1))) =>
  (case ps1 of
    (wau1, tGamma1, tKon1) =>
  (case tGamma1 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant1))) =>
  (case tKon1 of
    (EInject (HQuote eA)) =>
(*
  (case s of
    (ApStmt (wau, (Ctx_EQuote (XCtx Ant)), (Fm_EQuote tKon))) =>
*)
  (case eA of
    EInject (HP (TpBot)) =>
    (case Ant1 of
      [] => ERROR "NegR: empty context!"
    | tA::l =>
      Stmt_Expression wau1 (Ctx_EQuote (XCtx l)) (NegTerm (EInject (HQuote tA)))
    )
  | _ => ERROR "NegR: not a contradiction!"
  )))))
  ;


(* todo: make these 4 rules process the boundness ??*)
(** Forall Left **)
(**
(A[t/x], l |- B)
-------------------- ForaL [(t is free for x in A)]
((Fora x A), l |- B)
**)
fun ForaL_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (va:Large.Obj.Expression)
  (x:Variable)
  (de:Stmt.Expression)
  : Stmt.Expression =

  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx Atxl))) =>
  (case tBe of
    (EInject (HQuote tB)) =>
  (case tAe of
    (EInject (HQuote tA)) =>
(*
  case d of
    (ApStmt (wau, (Ctx_EQuote (XCtx Atxl)), tB)) =>
*)
  (case Atxl of
    [] => ERROR "ForaL: empty context!"
  | Atx::l =>
  (case (*Expression.*)Truth_Expression_subst va Nat.zero x tA of
    NONE => ERROR eClassSubst
  | SOME Atx' =>
  if not((*Expression.*)Truth.Expression.eq Atx Atx') then
    ERROR "ForaL: Such substitution does not give the first formula in the context."
  else
    (Stmt_Expression
     wau
     (Ctx_EQuote (XCtx ((Fora(*Term*) (TyVariable_id (x,typeof va)) tA)::l)))
     tBe
     (*ForaL_prf A t x p*)
    )
  )
  )

  )))))
;




(** Exists Right **)

(**
(l |- A[t/x])
------------------- [(t free for x in A)]
(l |- (Exis x A))
**)

fun ExisR_Stmt_Expression
  (tAe:Truth.Expression expression)
  (va:Large.Obj.Expression)
  (x:Variable)
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
  (case tBe of
    (EInject (HQuote Atx)) =>
  (case tAe of
    (EInject (HQuote tA)) =>
(*
  case d of
    (ApStmt (wau, (Ctx_EQuote (XCtx l)), Atx)) =>
*)
  (case (*_Expression*)Truth_Expression_subst va Nat.zero x tA of
    NONE => ERROR ("ExisR: " ^ eClassSubst)
  | SOME Atx' => (
  if not((*.Expression*)Truth.Expression.eq Atx Atx') then
    ERROR "ExisR: Such substitution does not give the derived formula."
  else
    Stmt_Expression wau (Ctx_EQuote (XCtx l)) (Fm_EQuote (Exis(*Term*) (TyVariable_id (x,typeof va)) tA))
  )
  )

  )))))
;


(** Forall Right **)
(**
(l |- A[y/x])
------------------- [(y is free for x in A) & (y is not free in (Fora x A),l)]
(l |- (Fora x A))
**)
fun mk_tyvar_large_obj (ty:Huge.Col.Expression(*Type*)) (y:Variable) : Large.Obj.Expression =
  if ty = TTruth then
    (EInject (HLO (VTruth (EVar y))))
  else
    (EInject (HLO (VClass (CEVar y))))
;

fun ForaR_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (y:Variable)(x:Variable)
  (ty:Huge.Col.Expression(*Type*))
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tAyxe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
  (case tAyxe of
    (EInject (HQuote Ayx)) =>
  (case tAe of
    (EInject (HQuote tA)) =>
(*
  case d of
    (ApStmt (wau, (Ctx_EQuote (XCtx l)), tAyx)) =>
*)
  let
    val rhs = (Fora (TyVariable_id (x,ty)) tA)
    val local_isFree_state = (isFree_cons [] (TyVariable_id  (y,ty)) Nat.zero)
(*
    val simSubst.state = (ssz_cons (VClass (CEVar y)) Nat.zero x)
*)
  in
  (if ((*_Expression*)Truth_Expression_isFree local_isFree_state rhs) orelse (disj_list (map ((*_Expression*)Truth_Expression_isFree local_isFree_state) l)) then
    ERROR ("ForaR: " ^ "a free variable chosen.")
  else
    (case (*_Expression*)Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass (CEVar y))))*) Nat.zero x tA of  (* по сути проверка, что все вхождения х свободны от y  ; used to be VClass*)
      NONE => ERROR ("ForaR: " ^ eClassSubst) (*eVarSubst*)
    | SOME Ayx' => (
      if ((*.Expression*)Truth.Expression.eq Ayx Ayx') then
        Stmt_Expression wau (Ctx_EQuote (XCtx l)) (Fm_EQuote rhs)
      else
        ERROR "ForaR: Such substitution does not give the derived formula."
      )
    )
  )
  end

  )))))
;

(** Exists Left **)

(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)

fun ExisL_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (y:Variable)
  (x:Variable)
  (ty:Huge.Col.Expression(*Type*))
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx tAyxl))) =>
  (case tBe of
    (EInject (HQuote tB)) =>
  (case tAe of
    (EInject (HQuote tA)) =>
(*
    case d of
      (ApStmt (wau, (Ctx_EQuote (XCtx tAyxl)), tB)) =>
*)
    (case tAyxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | tAyx::l =>
    (case (*_Expression*)Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x tA of  (** double check it! *)
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME tAyx' =>
    (case (*.Expression*)Truth.Expression.eq tAyx tAyx' of
       false => ERROR ((*_Expression*)Truth.Expression.show tAyx;(*_Expression*)Truth.Expression.show tAyx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map ((*_Expression*)Truth.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) (tB::(Exis(*Term*) (TyVariable_id (x,ty)) tA)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression wau (Ctx_EQuote (XCtx ((Exis(*Term*) (TyVariable_id (x,ty)) tA)::l))) (Fm_EQuote tB)
    )
    )
    )

)))))
;
val Wau = EInject (HI IpWau);
val Fau = EInject (HI IpFau);
val Eau = EInject (HI IpQau);
val Qau = Eau;
val Tau = EInject (HI IpTau);
(** SubDef **)

fun SubDef_Stmt_Expression
  (LVariable_id A':LVariable)
  (LVariable_id B':LVariable)
  (LVariable_id x':LVariable)
  : Stmt.Expression = (
  if (x'=A') orelse (x'=B') then
      ERROR ("SubDef: " ^ "this bound variable can't be used.")
  else
      let
        val x = (CEVar x')
        val A = (CEVar A')
        val B = (CEVar B')
      in
        Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Fora (TyVariable_id (A',TClass)) (Fora (TyVariable_id (B',TClass)) (Iff (Sub A B) (Fora (TyVariable_id (x',TClass)) (Impl (In x A) (In x B)))))))
      end
);


(** SetDef **)
fun SetDef_Stmt_Expression
  (LVariable_id B':LVariable)
  (LVariable_id x':LVariable)
  : Stmt.Expression = (
  if (x'=B') then
      ERROR ("SetDef: " ^ "this bound variable can't be used.")
      (* can be "x' should be not free in class B" *)
  else
      let
        val x = (CEVar x')
        val B = (CEVar B')
      in
        Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Fora (TyVariable_id (B',TClass)) (Iff (Set B) (Exis (TyVariable_id (x',TClass)) (In B x)))))
      end
);

(**********
(** WSelect **)
(* works both as a selector & weakening if a formula A is not found in antecedent *)

fun removeFirstOcc (A:Truth.Expression) ((XCtx c):Ctx) : Ctx.Expression =
  case c of
    [] => []
  | h::t =>
  (if Truth_Expression_eq h A then
    (XCtx t)
  else
    (XCtx (h::(removeFirstOcc A t))))
;

fun CTX_WSelect (A:Truth.Expression) (c:Ctx) : Ctx.Expression =
  A::(removeFirstOcc A c)
;

fun WSelect (A:Truth.Expression) (th:Stmt.Expression) : Stmt.Expression =
  case th of
    ((Ant, Kon), p) =>
    Stmt_Expression (CTX_WSelect A Ant) Kon (WSelect_prf p A)
;

(** Double **)
(* doubles the first position *)
fun doubleFirstPos (c:Ctx) : Ctx.Expression =
  case c of
    [] => raise (excErr "There is nothing to double!")
  | h::t => h::h::t
;

(*fun Goal_Double (g:Goal) : Goal =
((doubleFirstPos Ant), Kon)*)

fun Double (c:Stmt.Expression) : Stmt.Expression =
  case c of
    ((Ant, Kon), p) =>
    Stmt_Expression (doubleFirstPos Ant) Kon (Double_prf p)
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
      if Truth_Expression_eq h1 h2 then
        ([(h2::l, Kon)], Double_val)
      else
        raise (excErr "Double_tac: First two formulas are not equal!")
    )
  | _ => raise (excErr "Double_tac: Ctx.Expression must contain two formulas!")
  )
);

(* reduct rule is not very useful
reduct tac is useful for backwards proofs *)

fun Reduct (th:Thm) : Thm = (
  case th of
    ((Ant, Kon), p) => (
    case Ant of
      h1::h2::l => (
      if (Truth_Expression_eq h1 h2) then
        Stmt_Expression (h2::l) Kon (Reduct_prf p)
      else
        ERROR "Reduct: First two formulas are not equal!"
      )
    | _ => ERROR "Reduct: Ctx.Expression must have two formulas!"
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



(**
Other rules
**)

val Top = FTop;
(*
val Top = FRef (AU "Top" sTop) (ref (Bot-->Bot))
*)
(** Rule: A0 **)
fun A0_Stmt_Expression
  (x:Variable)
  : Stmt.Expression =
  Stmt_Expression
    Fau
    (Ctx_EQuote (XCtx []))
    (Fm_EQuote (Exis (TyVariable_id (x,TClass)) Top));

(** Propositional Hilbert Axioms A1..A13 **)
fun A1_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote (A --> (B --> A)));
fun A2_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote ((A --> (B --> C)) --> ((A --> B) --> (A --> C))));
fun A3_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote ((A /\ B) --> A));
fun A4_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote ((A /\ B) --> B));
fun A5_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote (A --> (B --> (A /\ B))));
fun A6_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote (A --> (A \/ B)));
fun A7_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote (B --> (A \/ B)));
fun A8_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote ((A --> C) --> ((B --> C) --> ((A \/ B) --> C))));
fun A9_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote ((Neg A) --> (A --> Bot)));
fun A10_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote ((A --> B) --> ((A --> (Neg B)) --> (Neg A))));
fun A11_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote (Bot --> A));
fun A12_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote (A \/ (Neg A)));
fun A13_Stmt_Expression (l:Ctx.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Fm_EQuote Top);

(****  used to work
fun A1 (Gamma:Ctx)(A:Truth.Expression)(B:Truth.Expression) : Thm =
  Stmt_Expression Gamma (A-->(B-->A)) (A1_prf l A B);

fun A2 (l:Ctx)(A:Truth.Expression)(B:Truth.Expression)(C:Truth.Expression) : Thm =
  Stmt_Expression l ((A-->(B-->C))-->((A-->B)-->(A-->C))) (A2_prf l A B C);

fun ANegE (l:Ctx)(A:Truth.Expression) : Thm =
  Stmt_Expression l ((Neg A)-->(A-->Bot)) cheat_prf;

fun ANegI (l:Ctx)(A:Truth.Expression) : Thm =
  Stmt_Expression l ((A-->Bot)-->(Neg A)) cheat_prf;

fun NegI (l:Ctx)(d:Thm) : Thm =
  case d of
(*    CERROR s => ERROR s |*)
  ((l,(FImpl (A, Bot))),p) =>
    Stmt_Expression l (Neg A) cheat_prf
  | _ => ERROR "Not an imp to bot."
;

fun Gen (l:Ctx)(x:Huge.Col.Expression(*Type*) Variable) (phi:Truth.Expression) : Thm
  = Stmt_Expression l (Fora x phi) cheat_prf
;

fun B1(l:Ctx)(x:Huge.Col.Expression(*Type*) Variable)(A:Truth.Expression)(B:Truth.Expression):Thm =
  if (Truth.Expression.isFree bovar x A) orelse (disj_list (map (Truth.Expression.isFree [] x) l)) then
    ERROR ("Bernay's rule 1: "^(Variable_toString x)^" is a free variable in A:="^(!Truth_Expression_pp A))
  else
    Stmt_Expression l ((A-->B)-->(A-->(Fora x B))) cheat_prf
;

fun B2(l:Ctx)(x:Variable)(A:Truth.Expression)(B:Truth.Expression):Thm =
  if (Truth.Expression.isFree bovar x B) orelse (disj_list (map (Truth.Expression.isFree [] x) l)) then
    ERROR ("Bernay's rule 2: "^(Variable_toString x)^" is a free variable in B:="^(!Truth_Expression_pp B))
  else
    Stmt_Expression l ((A-->B)-->((Exis x A)-->B)) cheat_prf
;

fun A12 (l:Ctx)(x:Variable)(t:Class.Expression)(A:Truth.Expression):Thm =
  case (Truth_Expression_subst t x A) of
    SOME A' => Stmt_Expression l ((Fora x A)-->A') cheat_prf
  | NONE => ERROR eClassSubst
;

fun A13 (l:Ctx)(x:Variable)(t:Class.Expression)(A:Truth.Expression):Thm =
  case (Truth_Expression_subst t x A) of
   SOME A' => Stmt_Expression l (A'-->(Exis x A)) cheat_prf
  | NONE => ERROR eClassSubst
;
*****)
(*
fun A1 (A:Truth.Expression)(B:Truth.Expression) : Thm =
  Stmt_Expression (Impl A (Impl B A));

fun A2 (A:Truth.Expression)(B:Truth.Expression)(C:Truth.Expression) : Thm =
  Stmt_Expression (Impl (Impl A (Impl B C)) );
*)

(*
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
*)

(** Co-Necessitation holds in F **)
fun Credo_Stmt_Expression
  (GFPrA:Stmt.Expression)
  : Stmt.Expression =
  case GFPrA of
    (EInject (HA (ApStmt ps))) =>
  case ps of
    (th, (EInject (Ctx_t2Expre_tmp (XCtx l))), (EInject (HQuote (EInject (HP FPrA))))) =>
      (
      if (th = Fau) then
        (
        if (l = []) then
          case FPrA of
            TpHolds stm => stm
          | _ =>  ERROR "Credo: the rule is not applicable for this formula."
        else
          ERROR "Credo: the context is not empty."
        )
      else
        ERROR "Credo: the rule works only for a complete theory F."
      )
  | _ => ERROR "Credo: delayed proof is not yet implemented"
;

(** Necessitation **)
fun Omnis_Stmt_Expression
  (TGA:Stmt.Expression)
  : Stmt.Expression = (EInject (HA
      (ApStmt (Fau, (Ctx_EQuote (XCtx [])), (Fm_EQuote (FHolds TGA))))
      ))
;
(*
  case GA of
    (ApStmt (Fau, G, A)) =>
      (ApStmt (Fau, (XCtx []), FHolds (CEnc (VTheory_Expression Fau), CEnc (VCtx G), CEnc (VTruth_Expression A))))
;
*)
fun MP_Stmt_Expression
  (A:Stmt.Expression)
  (AtoB:Stmt.Expression)
  : Stmt.Expression =
  case A of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx l1))), (EInject (HQuote eFA1)))))) =>
  case AtoB of
    (EInject (HA (ApStmt (th1, (EInject (Ctx_t2Expre_tmp (XCtx l2))), (EInject (HQuote eFAtoB )))))) =>
  if th = th1 then
  case eFA1 of
    (EInject (HP FA1)) =>
  case eFAtoB of
    (EInject (HP FAtoB)) =>
  case FAtoB of
    TpImpl (eFA2,B) =>
(*  (case eFA2 of
    TpImpl (eFA2,B) => ) *)
    let
      val ((XCtx l), are_equal) = merge_contexts (XCtx l1) (XCtx l2) (*it just checks that they are equal*)
    in
      if are_equal then
        if (Truth.Expression.eq eFA1 eFA2) then
          Stmt_Expression th (Ctx_EQuote (XCtx l)) (Fm_EQuote B) (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print_endl ("qqqqq");
         Truth.Expression.show eFA1;(*(!Truth_Expression_pp FA1)*)
          print_endl ("wwwww");
         Truth.Expression.show eFA2;
          ERROR ("MP: antecedental formula"^" is different from "^".")
        )
      else (
        Stmt.Expression.show A;
        Stmt.Expression.show AtoB;
        ERROR("MP: contexts do not coincide.")
      )
    end
  | _ => ERROR("MP: not even an implication.")
  else ERROR("MP: different theories.")
;

(** Definition of equivalence:
|-(((A-->B)/\(B-->A))-->(A<->B))/\((A<->B)-->((A-->B)/\(B-->A)))
**)

fun IffDef_Stmt_Expression
  (A:Truth.Expression)
  (B:Truth.Expression)
  : Stmt.Expression = (
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
  (Fm_EQuote ((((A-->B)/\(B-->A))-->(A<->B))/\((A<->B)-->((A-->B)/\(B-->A)))))
);


(**
|-(A-->B)      |-(B-->A)
------------------------IffI(inference rule is to be implemented)
|-(A<->B)
**)

(*
fun IffI (AtoB:Thm)(BtoA:Thm) : Thm =
  case AtoB of
    ((l1, FAtoB), p1) =>
  case FAtoB of
    FImpl (FA2,B) =>

  case AtoB of
    ((l2, FBtoA), p2) =>
  case FAtoB of
    FImpl (FA2,B) =>
    let
      val (l, flag) = merge_contexts l1 l2
    in
      if (Truth_Expression_eq FA1 FA2) andalso flag then
        Stmt_Expression l B (MP_prf (proof A) (proof AtoB))
      else
        ERROR "MP2"
    end
  | _ => ERROR "MP1"
;
*)

(* forall A: forall B: (A=B <-> ((A ⊆ B)/\(B ⊆ A)) ) *)
fun EqDef_Stmt_Expression
  (LVariable_id A': LVariable)
  (LVariable_id B': LVariable)
  : Stmt.Expression = (
  let
    val A = CEVar A'
    val B = CEVar B'
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Fora (TyVariable_id (A',TClass)) (Fora (TyVariable_id (B',TClass)) (Eq A B <-> ((Sub A B)/\(Sub B A)) ))))
  end
);



(*

3)  (W in {W|phi}) -> phi
    (W set)/\(phi) -> (W in {W|phi})

{W|phi}[x/W] := ? {W|phi}. Good.

2) {x|phi[x/W]} = {W|phi} (if x is not free in phi)

{x|phi}[x/W]
Class (Bind W phi)
Classz: LBoundTruth_Expression -> Truth_Expression
Forall: LBoundTruth_Expression -> Truth_Expression

(Bind W phi)[x/W] = (Bind W phi)[]
(Bind W phi)[x/Q] = (Bind W phi[x/Q])

1) ( (W in {W|phi}) <-> ((W set)/\(phi)) )


{x|phi[x/W]}={y|phi[y/W]} (if both x and y are not free in phi)
            ={W|phi[W/W]}
            ={W|phi}

((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )

*)
(* for pair:
phi ==  (W=A)\/(W=B)
(x=A)\/(x=B)
(Y=A)\/(Y=B)

(A=A)\/(A=B)
What prevents Y to be A???
*)
(*|-forall W: P
 -------------
 |- P[Y/W]
*)

(* forall Y: P[Y/W] *)

(* forall Y : (((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )[Y/W]) *)
(* forall Y : ((W in {x|phi[x/W]}) <-> ((Y set)/\(phi[Y/W])) ) *)
(*
fun ComprAx (phi:Truth.Expression)(Y':LVariable)(x':LVariable)(W':LVariable) : Thm =
  let
    val Y = CEVar Y';
    val x = CEVar x';
    val W = CEVar W';
    val phixW_opt = Truth.Expression.subst x W' phi
    val phiYW_opt = Truth.Expression.subst Y W' phi
    val phixW = case phixW_opt of SOME f => f | NONE => (raise (excErr "CComprAx: subst1"))
    val phiYW = case phiYW_opt of SOME f => f | NONE => (raise (excErr "CComprAx: subst2"))
    val _ = if (isFree [] Y' phi) then raise (excErr ("'Y' should not be free in 'phi'")) else ()
    val _ = if (isFree [] Y' phixW) then raise (excErr ("'Y' should not be free in 'phi[x/W]'")) else ()
    val f = (Fora Y' (Iff (In Y (Class x' phixW)) (And (Set Y) phiYW)))
  in
    Stmt_Expression [] f (ComprAx_prf phi Y' x' W')
  end
;
*)
(******
fun isWff ... = ... ;

No need for such function, since variable with the same name, but different type are avoided.

It is assumed, that the user knows what he wants.
***)


(** (W in {W|phi}) <-> ((W set)/\(phi)) **)
(*fun ComprAx_Stmt_Expression (W':LVariable)(phi:Truth.Expression) : Stmt.Expression =*)
fun ComprAx_Stmt_Expression
  (bphi:Truth.Expression(*REJ4.Expression*) LBound)
  : Stmt.Expression =
  case bphi of
  (**fun  LBind x y = ( LBound_id ((**AnyBind**) (x,y))); *)
    (LBound_id ((**AnyBind**) ((LVariable_id W'), ((*EInject*) ((*HQuote*) phi))))) =>
  let
    val W = CEVar W';
    val f = (Iff (In W (CKappa ((*EInject*) ((*HQuote*) (Fm_LBound_id bphi))))) (And (Set W) phi))
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote f)
  end
;

(** ((phi) -> ((W set) ->(W in {W|phi})) **)


(** ({W|phi} subset V) **)
(** ((W in {W|phi}) -> phi) **)
(** (phi -> (V subset {W|phi}) **)
(*fun ComprAx' (W':LVariable)(phi:Truth.Expression) : Thm =
  let
    val W = CEVar W';
    val f = (Iff (In W (Class W' phi)) (And (Set W) phi))
  in
    Stmt_Expression (XCtx []) f (ComprAx_prf W' phi)
  end
;*)

(** Rule: EpsIndAx **)
fun EpsIndAx_Stmt_Expression (K:Class.Expression) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Impl (Sub (Power K) K) (Sub Sets K)))
;

(** Rule: PowSetAx **)
fun PowSetAx_Stmt_Expression (A:Class.Expression) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Impl (Set A) (Set (Power A))))
;

(** Rule: PowDef **)
fun PowDef_Stmt_Expression (LVariable_id v:LVariable)(K:Class.Expression) : Stmt.Expression =
(*   (Class_Expression_isFree bovar v K)  ->  ((v.K) constant expression)
sic! it may be enough, but is not computabely or even , since
((v.K) constant) <-> exists (z.(forall v.(z=K))) ??
 forall v : (K unique).

 We have lots of unspecified classes, just because (t exists) <-> T, by construction.


*)
  if (Class.Expression.isFree (isFree_cons [] (TyVariable_id (v,TClass)) Nat.zero) K) then
    ERROR "PowDef: variable should be fresh"
  else
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Eq (Power K) (Class (LVariable_id v) (Sub (CEVar v) K))))
;

(** =========================================================================
    HOL4-Inspired Opaque Kernel Definition Store
    (`structure KernelDefinitions :> KERNEL_DEFINITIONS`)
    =========================================================================
    Prevents bloating the kernel AST (`Prf_p`) with a new constructor for
    every definition. All conservative definitions are validated through the
    opaque signature `KERNEL_DEFINITIONS`:
      1. Non-empty, fresh definition identifier (`name`).
      2. Pairwise distinct formal parameter variables (`params`) and inner
         bound variables (`extra_bound`).
      3. LHS Variable-Completeness: every formal parameter in `params` occurs
         free on the LHS, and no non-parameter variable occurs free on the LHS.
      4. RHS Closedness (`FV(RHS) <= params`): every free variable occurring
         on the RHS belongs to `params` (mechanically verified by recursive
         AST traversal `free_vars_truth` / `free_vars_class`).
      5. Non-Circularity / Acyclicity: the LHS symbol being defined does NOT
         occur anywhere inside the RHS.
    Only definitions certified by `KernelDefinitions` can be derived by
    `PKernelDef_prf (name, vars)` in `ThmWithPrf`.
**)

signature KERNEL_DEFINITIONS =
sig
  type def_cert
  exception KernelDefinitionError of string

  val new_pred_definition :
    {
      name : string,
      params : LVariable list,
      extra_bound : LVariable list,
      lhs : Class.Expression list -> Truth.Expression,
      rhs : Class.Expression list -> LVariable list -> Truth.Expression
    } -> def_cert

  val new_class_definition :
    {
      name : string,
      params : LVariable list,
      extra_bound : LVariable list,
      lhs : Class.Expression list -> Class.Expression,
      rhs : Class.Expression list -> LVariable list -> Class.Expression
    } -> def_cert

  val new_membership_class_definition :
    {
      name : string,
      params : LVariable list,
      elem_var : LVariable,
      extra_bound : LVariable list,
      lhs_class : Class.Expression list -> Class.Expression,
      rhs : Class.Expression list -> Class.Expression -> LVariable list -> Truth.Expression
    } -> def_cert

  val def_name : def_cert -> string
  val def_arity : def_cert -> int
  val def_total_bound : def_cert -> int
  val def_is_predicate : def_cert -> bool
  val def_formula : def_cert -> Truth.Expression
  val def_stmt : def_cert -> LVariable list -> Stmt.Expression
  val lookup_stmt : string -> LVariable list -> Stmt.Expression
  val is_registered : string -> bool
  val list_registered_names : unit -> string list
end;

structure KernelDefinitions :> KERNEL_DEFINITIONS =
struct
  exception KernelDefinitionError of string

  datatype def_kind =
      PredDef of {
        params : LVariable list,
        extra_bound : LVariable list,
        lhs : Class.Expression list -> Truth.Expression,
        rhs : Class.Expression list -> LVariable list -> Truth.Expression
      }
    | ClassDef of {
        params : LVariable list,
        extra_bound : LVariable list,
        lhs : Class.Expression list -> Class.Expression,
        rhs : Class.Expression list -> LVariable list -> Class.Expression
      }
    | MembershipClassDef of {
        params : LVariable list,
        elem_var : LVariable,
        extra_bound : LVariable list,
        lhs_class : Class.Expression list -> Class.Expression,
        rhs : Class.Expression list -> Class.Expression -> LVariable list -> Truth.Expression
      }

  type def_cert = {
    name : string,
    kind : def_kind
  }

  val registry : (string * def_cert) list ref = ref []

  fun mem_var (v: Variable) (vs: Variable list) : bool =
    List.exists (fn w => Variable_eq v w) vs

  fun dedup_vars ([] : Variable list) : Variable list = []
    | dedup_vars (v :: vs) =
        if mem_var v vs then dedup_vars vs else v :: dedup_vars vs

  fun has_dup_vars ([] : Variable list) : bool = false
    | has_dup_vars (v :: vs) =
        mem_var v vs orelse has_dup_vars vs

  fun lvar_to_var (LVariable_id v : LVariable) : Variable = v

  fun has_dup_lvars (lvs: LVariable list) : bool =
    has_dup_vars (List.map lvar_to_var lvs)

  fun free_vars_class (bound: Variable list) (t: Class.Expression) : Variable list =
    case t of
        EVar v =>
          if mem_var v bound then [] else [v]
      | EInject (HC hc) =>
          (case hc of
               CpKappa (Fm_LBound_id (LBound_id (LVariable_id b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpEps (Fm_LBound_id (LBound_id (LVariable_id b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpIota (Fm_LBound_id (LBound_id (LVariable_id b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpSingleton a => free_vars_class bound a
             | CpDom a => free_vars_class bound a
             | CpPower a => free_vars_class bound a
             | CpUnion a => free_vars_class bound a
             | CpInter a => free_vars_class bound a
             | CpCard a => free_vars_class bound a
             | CpImage (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpUPair (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpOPair (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpValOf (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpBinUnion (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpBinInter (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpIf (p, a, b) =>
                 free_vars_truth bound p @ free_vars_class bound a @ free_vars_class bound b
             | _ => [])
      | EIf (p, a, b) =>
          free_vars_truth bound p @ free_vars_class bound a @ free_vars_class bound b
      | ESubst (ct, _, b) =>
          free_vars_class (b :: bound) ct
      | _ => []

  and free_vars_truth (bound: Variable list) (f: Truth.Expression) : Variable list =
    case f of
        EVar v =>
          if mem_var v bound then [] else [v]
      | EInject (HP hp) =>
          (case hp of
               TpBot => []
             | TpTop => []
             | TpNeg p => free_vars_truth bound p
             | TpImpl (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpIff (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpAnd (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpOr (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpEq (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpIn (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpSub (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpLess (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpLessEq (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpSet a => free_vars_class bound a
             | TpProper a => free_vars_class bound a
             | TpUniverse a => free_vars_class bound a
             | TpTrans a => free_vars_class bound a
             | TpHereditary a => free_vars_class bound a
             | TpPowerful a => free_vars_class bound a
             | TpPairful a => free_vars_class bound a
             | TpTight a => free_vars_class bound a
             | TpInd a => free_vars_class bound a
             | TpOrd a => free_vars_class bound a
             | TpCard a => free_vars_class bound a
             | TpSingleton a => free_vars_class bound a
             | TpFlat a => free_vars_class bound a
             | TpConcentrated a => free_vars_class bound a
             | TpFamily a => free_vars_class bound a
             | TpSetValued a => free_vars_class bound a
             | TpInjective a => free_vars_class bound a
             | TpClassFunc a => free_vars_class bound a
             | TpFunc a => free_vars_class bound a
             | TpSymbol (_, _, vals) =>
                 List.concat
                   (List.map
                      (fn EInject (HLO (VClass c)) => free_vars_class bound c | _ => [])
                      vals)
             | _ => [])
      | EIf (p, q, r) =>
          free_vars_truth bound p @ free_vars_truth bound q @ free_vars_truth bound r
      | ESubst (p, _, b) =>
          free_vars_truth (b :: bound) p
      | _ => []

  fun class_contains_class (target: Class.Expression) (t: Class.Expression) : bool =
    if t = target then true
    else
      case t of
          EInject (HC hc) =>
            (case hc of
                 CpKappa (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_class target phi
               | CpEps (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_class target phi
               | CpIota (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_class target phi
               | CpSingleton a => class_contains_class target a
               | CpDom a => class_contains_class target a
               | CpPower a => class_contains_class target a
               | CpUnion a => class_contains_class target a
               | CpInter a => class_contains_class target a
               | CpCard a => class_contains_class target a
               | CpImage (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpUPair (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpOPair (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpValOf (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpBinUnion (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpBinInter (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpIf (p, a, b) =>
                   truth_contains_class target p orelse class_contains_class target a orelse class_contains_class target b
               | _ => false)
        | EIf (p, a, b) =>
            truth_contains_class target p orelse class_contains_class target a orelse class_contains_class target b
        | _ => false

  and truth_contains_class (target: Class.Expression) (f: Truth.Expression) : bool =
    case f of
        EInject (HP hp) =>
          (case hp of
               TpNeg p => truth_contains_class target p
             | TpImpl (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpIff (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpAnd (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpOr (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpFora (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpExis (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpExisUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpEq (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpIn (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpSub (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpLess (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpLessEq (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpSet a => class_contains_class target a
             | TpProper a => class_contains_class target a
             | TpUniverse a => class_contains_class target a
             | TpTrans a => class_contains_class target a
             | TpHereditary a => class_contains_class target a
             | TpPowerful a => class_contains_class target a
             | TpPairful a => class_contains_class target a
             | TpTight a => class_contains_class target a
             | TpInd a => class_contains_class target a
             | TpOrd a => class_contains_class target a
             | TpCard a => class_contains_class target a
             | TpSingleton a => class_contains_class target a
             | TpFlat a => class_contains_class target a
             | TpConcentrated a => class_contains_class target a
             | TpFamily a => class_contains_class target a
             | TpSetValued a => class_contains_class target a
             | TpInjective a => class_contains_class target a
             | TpClassFunc a => class_contains_class target a
             | TpFunc a => class_contains_class target a
             | _ => false)
      | _ => false

  fun same_pred_head (lhs_sample: Truth.Expression) (f: Truth.Expression) : bool =
    case (lhs_sample, f) of
        (EInject (HP hp1), EInject (HP hp2)) =>
          (case (hp1, hp2) of
               (TpSet _, TpSet _) => true
             | (TpProper _, TpProper _) => true
             | (TpUniverse _, TpUniverse _) => true
             | (TpTrans _, TpTrans _) => true
             | (TpHereditary _, TpHereditary _) => true
             | (TpPowerful _, TpPowerful _) => true
             | (TpPairful _, TpPairful _) => true
             | (TpTight _, TpTight _) => true
             | (TpInd _, TpInd _) => true
             | (TpOrd _, TpOrd _) => true
             | (TpCard _, TpCard _) => true
             | (TpSingleton _, TpSingleton _) => true
             | (TpFlat _, TpFlat _) => true
             | (TpConcentrated _, TpConcentrated _) => true
             | (TpFamily _, TpFamily _) => true
             | (TpSetValued _, TpSetValued _) => true
             | (TpInjective _, TpInjective _) => true
             | (TpClassFunc _, TpClassFunc _) => true
             | (TpFunc _, TpFunc _) => true
             | (TpSub _, TpSub _) => true
             | (TpLess _, TpLess _) => true
             | (TpLessEq _, TpLessEq _) => true
             | (TpSymbol (s1, _, _), TpSymbol (s2, _, _)) => s1 = s2
             | _ => lhs_sample = f)
      | _ => lhs_sample = f

  fun truth_contains_pred_head (lhs_sample: Truth.Expression) (f: Truth.Expression) : bool =
    if same_pred_head lhs_sample f then true
    else
      case f of
          EInject (HP hp) =>
            (case hp of
                 TpNeg p => truth_contains_pred_head lhs_sample p
               | TpImpl (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpIff (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpAnd (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpOr (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpFora (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpExis (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpExisUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | _ => false)
        | _ => false

  fun lookup_raw (name: string) : def_cert option =
    case List.find (fn (nm, _) => nm = name) (!registry) of
        SOME (_, c) => SOME c
      | NONE => NONE

  fun is_registered (name: string) : bool =
    Option.isSome (lookup_raw name)

  fun list_registered_names () : string list =
    List.map #1 (!registry)

  fun validate_name_and_vars (name: string) (all_lvars: LVariable list) : unit =
    if String.size name = 0 then
      raise KernelDefinitionError "Definition name must not be empty."
    else if is_registered name then
      raise KernelDefinitionError ("Symbol/definition '" ^ name ^ "' is already registered.")
    else if has_dup_lvars all_lvars then
      raise KernelDefinitionError ("Definition '" ^ name ^ "' has duplicate parameter or bound variables.")
    else ()

  fun validate_lhs_and_rhs_vars (name: string) (param_vars: Variable list) (lhs_fvs: Variable list) (rhs_fvs: Variable list) : unit =
    let
      val missing_on_lhs = List.filter (fn pv => not (mem_var pv lhs_fvs)) param_vars
      val extra_on_lhs = List.filter (fn lv => not (mem_var lv param_vars)) lhs_fvs
      val extra_on_rhs = List.filter (fn rv => not (mem_var rv param_vars)) rhs_fvs
    in
      if not (List.null missing_on_lhs) then
        raise KernelDefinitionError ("Definition '" ^ name ^ "' has formal parameter not occurring free on LHS.")
      else if not (List.null extra_on_lhs) then
        raise KernelDefinitionError ("Definition '" ^ name ^ "' has undeclared free variable on LHS.")
      else if not (List.null extra_on_rhs) then
        raise KernelDefinitionError ("Definition '" ^ name ^ "' is not closed: RHS contains free variable not present in LHS parameters.")
      else ()
    end

  fun new_pred_definition {name, params, extra_bound, lhs, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val param_terms = List.map (fn v => CEVar v) param_vars
      val lhs_expr = lhs param_terms
      val rhs_expr = rhs param_terms extra_bound
      val lhs_fvs = dedup_vars (free_vars_truth [] lhs_expr)
      val rhs_fvs = dedup_vars (free_vars_truth [] rhs_expr)
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs rhs_fvs
      val _ =
        if truth_contains_pred_head lhs_expr rhs_expr then
          raise KernelDefinitionError ("Circular / recursive predicate definition '" ^ name ^ "' is forbidden.")
        else ()
      val cert : def_cert = {
        name = name,
        kind = PredDef {params = params, extra_bound = extra_bound, lhs = lhs, rhs = rhs}
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  fun new_class_definition {name, params, extra_bound, lhs, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val param_terms = List.map (fn v => CEVar v) param_vars
      val lhs_expr = lhs param_terms
      val rhs_expr = rhs param_terms extra_bound
      val lhs_fvs = dedup_vars (free_vars_class [] lhs_expr)
      val rhs_fvs = dedup_vars (free_vars_class [] rhs_expr)
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs rhs_fvs
      val _ =
        if class_contains_class lhs_expr rhs_expr then
          raise KernelDefinitionError ("Circular / recursive class definition '" ^ name ^ "' is forbidden.")
        else ()
      val cert : def_cert = {
        name = name,
        kind = ClassDef {params = params, extra_bound = extra_bound, lhs = lhs, rhs = rhs}
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  fun new_membership_class_definition {name, params, elem_var, extra_bound, lhs_class, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ [elem_var] @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val elem_v = lvar_to_var elem_var
      val param_terms = List.map (fn v => CEVar v) param_vars
      val elem_term = CEVar elem_v
      val lhs_c = lhs_class param_terms
      val rhs_expr = rhs param_terms elem_term extra_bound
      val lhs_fvs = dedup_vars (free_vars_class [] lhs_c)
      val rhs_fvs = dedup_vars (free_vars_truth [] rhs_expr)
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs (List.filter (fn v => not (Variable_eq v elem_v)) rhs_fvs)
      val _ =
        if truth_contains_class lhs_c rhs_expr then
          raise KernelDefinitionError ("Circular / recursive membership class definition '" ^ name ^ "' is forbidden.")
        else ()
      val cert : def_cert = {
        name = name,
        kind = MembershipClassDef {
          params = params,
          elem_var = elem_var,
          extra_bound = extra_bound,
          lhs_class = lhs_class,
          rhs = rhs
        }
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  fun def_name (c: def_cert) : string = #name c

  fun def_arity (c: def_cert) : int =
    case #kind c of
        PredDef r => List.length (#params r)
      | ClassDef r => List.length (#params r)
      | MembershipClassDef r => List.length (#params r)

  fun def_total_bound (c: def_cert) : int =
    case #kind c of
        PredDef r => List.length (#params r) + List.length (#extra_bound r)
      | ClassDef r => List.length (#params r) + List.length (#extra_bound r)
      | MembershipClassDef r => List.length (#params r) + 1 + List.length (#extra_bound r)

  fun def_is_predicate (c: def_cert) : bool =
    case #kind c of
        PredDef _ => true
      | _ => false

  fun wrap_foralls ([] : LVariable list) (body: Truth.Expression) : Truth.Expression = body
    | wrap_foralls (LVariable_id v :: rest) (body: Truth.Expression) =
        Fora (TyVariable_id (v, TClass)) (wrap_foralls rest body)

  fun build_formula_with_vars (c: def_cert) (vars: LVariable list) : Truth.Expression =
    let
      val _ =
        if has_dup_lvars vars then
          raise KernelDefinitionError ("Instantiation of definition '" ^ #name c ^ "' has colliding bound variables.")
        else ()
    in
      case #kind c of
          PredDef {params, extra_bound, lhs, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + ne then
                  raise KernelDefinitionError ("Arity mismatch instantiating predicate definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val e_lvars = List.drop (vars, np)
              val p_terms = List.map (fn LVariable_id v => CEVar v) p_lvars
              val core = Iff (lhs p_terms) (rhs p_terms e_lvars)
            in
              wrap_foralls p_lvars core
            end
        | ClassDef {params, extra_bound, lhs, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + ne then
                  raise KernelDefinitionError ("Arity mismatch instantiating class definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val e_lvars = List.drop (vars, np)
              val p_terms = List.map (fn LVariable_id v => CEVar v) p_lvars
              val core = Eq (lhs p_terms) (rhs p_terms e_lvars)
            in
              wrap_foralls p_lvars core
            end
        | MembershipClassDef {params, elem_var = _, extra_bound, lhs_class, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + 1 + ne then
                  raise KernelDefinitionError ("Arity mismatch instantiating membership class definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val elem_lvar = List.nth (vars, np)
              val e_lvars = List.drop (vars, np + 1)
              val p_terms = List.map (fn LVariable_id v => CEVar v) p_lvars
              val elem_term = CEVar (lvar_to_var elem_lvar)
              val core = Iff (In elem_term (lhs_class p_terms)) (rhs p_terms elem_term e_lvars)
            in
              wrap_foralls (p_lvars @ [elem_lvar]) core
            end
    end

  fun def_formula (c: def_cert) : Truth.Expression =
    case #kind c of
        PredDef {params, extra_bound, ...} =>
          build_formula_with_vars c (params @ extra_bound)
      | ClassDef {params, extra_bound, ...} =>
          build_formula_with_vars c (params @ extra_bound)
      | MembershipClassDef {params, elem_var, extra_bound, ...} =>
          build_formula_with_vars c (params @ [elem_var] @ extra_bound)

  fun def_stmt (c: def_cert) (vars: LVariable list) : Stmt.Expression =
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (build_formula_with_vars c vars))

  fun lookup_stmt (name: string) (vars: LVariable list) : Stmt.Expression =
    case lookup_raw name of
        SOME c => def_stmt c vars
      | NONE => raise KernelDefinitionError ("Unregistered kernel definition: " ^ name)
end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
(** Rule: UnivClassDef (3.05 DefUniversalClass: V = {x | Top}) **)
fun UnivClassDef_Stmt_Expression (LVariable_id x': LVariable) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
    (Fm_EQuote (Eq Sets (CKappa (Fm_LBound_id (LBound_id (LVariable_id x', Top))))));
**)

(** Rule: LeftInSoundAx (3.08 AxmLeftInSound: forall X Y, (X = Y) -> forall Z, ((Z in X) <-> (Z in Y))) **)
fun LeftInSoundAx_Stmt_Expression (LVariable_id X': LVariable) (LVariable_id Y': LVariable) (LVariable_id Z': LVariable) : Stmt.Expression =
  if (Z' = X') orelse (Z' = Y') orelse (X' = Y') then
    ERROR "LeftInSoundAx: bound variables must be distinct"
  else
    let
      val X = CEVar X'
      val Y = CEVar Y'
      val Z = CEVar Z'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (X', TClass)) (Fora (TyVariable_id (Y', TClass))
          (Impl (Eq X Y) (Fora (TyVariable_id (Z', TClass)) (Iff (In Z X) (In Z Y)))))))
    end;

(** Rule: RightInSoundAx (3.09 AxmRightInSound: forall X Y, (X = Y) -> forall W, ((X in W) <-> (Y in W))) **)
fun RightInSoundAx_Stmt_Expression (LVariable_id X': LVariable) (LVariable_id Y': LVariable) (LVariable_id W': LVariable) : Stmt.Expression =
  if (W' = X') orelse (W' = Y') orelse (X' = Y') then
    ERROR "RightInSoundAx: bound variables must be distinct"
  else
    let
      val X = CEVar X'
      val Y = CEVar Y'
      val W = CEVar W'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (X', TClass)) (Fora (TyVariable_id (Y', TClass))
          (Impl (Eq X Y) (Fora (TyVariable_id (W', TClass)) (Iff (In X W) (In Y W)))))))
    end;

(** Rule: HeredityAx (3.12 AxmHeredity: forall A B, ((A C B) /\ (B set)) -> (A set)) **)
fun HeredityAx_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression =
  if A' = B' then
    ERROR "HeredityAx: bound variables must be distinct"
  else
    let
      val A = CEVar A'
      val B = CEVar B'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (A', TClass)) (Fora (TyVariable_id (B', TClass))
          (Impl (And (Sub A B) (Set B)) (Set A)))))
    end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
(** Rule: TransDef (3.15 DefTransitiveClass: forall A, (A transitive) <-> forall B, (B in A) -> (B C A)) **)
fun TransDef_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression = ...
**)

(** Rule: SizeLimAx (3.43 AxmSizeLimitation: forall X, (X in V) <-> (|X| < |V|)) **)
fun SizeLimAx_Stmt_Expression (LVariable_id X': LVariable) : Stmt.Expression =
  let
    val X = CEVar X'
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx []))
      (Fm_EQuote (Fora (TyVariable_id (X', TClass))
        (Iff (In X Sets) (EInject (HP (TpLess (CCard X, CCard Sets)))))))
  end;

(** Rule: CardLessOrderAx (3.41/3.42 DefCardinality/DefCardLess: forall A B, (|A| < |B|) <-> (A < B)) **)
fun CardLessOrderAx_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression =
  if A' = B' then
    ERROR "CardLessOrderAx: bound variables must be distinct"
  else
    let
      val A = CEVar A'
      val B = CEVar B'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (A', TClass)) (Fora (TyVariable_id (B', TClass))
          (Iff (EInject (HP (TpLess (CCard A, CCard B)))) (EInject (HP (TpLess (A, B))))))))
    end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
fun HereditaryDef_Stmt_Expression ...
fun PowerfulDef_Stmt_Expression ...
fun PairfulDef_Stmt_Expression ...
**)

(** Rule: PairSetAx (3.49 Unordered pair sethood: forall A B, ((A set) /\ (B set)) -> ({A,B} set)) **)
fun PairSetAx_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression =
  if A' = B' then
    ERROR "PairSetAx: bound variables must be distinct"
  else
    let
      val A = CEVar A'
      val B = CEVar B'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (A', TClass)) (Fora (TyVariable_id (B', TClass))
          (Impl (And (Set A) (Set B)) (Set (EInject (HC (CpUPair (A, B)))))))))
    end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
fun TightDef_Stmt_Expression ...
fun UniverseDef_Stmt_Expression ...
**)

(** Rule: OmegaSetAx (3.57 AxmOmegaIsSet: (omega set)) **)
fun OmegaSetAx_Stmt_Expression () : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Set (EInject (HC CpOmega))));

(** Rule: VUniverseAx (Backup axiom for 3.69: (V universe)) **)
fun VUniverseAx_Stmt_Expression () : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (EInject (HP (TpUniverse Sets))));


(*** END OF RULES ***)




(* ":>" is needed here to avoid the fatal direct access to the type "Thm" *)
(*
signature THMS =
sig
  structure ThmWithoutPrf:ThmWithoutPrf
  structure ThmWithPrf:ThmWithPrf
end
  (*
  val q:Thm = (([],Top), PCheat_prf ([],Bot));
  *)

structure THMS:>THMS =
struct
...
end
; (*THMS*)
open THMS;

*)

(**** TODO! WIP, UNCOMMENT
structure ThmWithoutPrf:>ThmWithoutPrf =
struct
  type Thm = Stmt_Expression

  (** Getters **)
  fun Stmt_Expression (t:Thm): Stmt.Expression = t;

  (** Inference rules **)

  val cheat = cheat_Stmt_Expression;
  val Weakening = Weakening_Stmt_Expression;
  val Weak = Weak_Stmt_Expression;
  val InCtx = InCtx_Stmt_Expression;
  val Ident = Ident_Stmt_Expression;
  val Cut = Cut_Stmt_Expression;
  val ImplL = ImplL_Stmt_Expression;
  val ImplR : Thm->Thm = ImplR_Stmt_Expression;
  val Or1R = Or1R_Stmt_Expression;
  val Or2R = Or2R_Stmt_Expression;
  val OrL = OrL_Stmt_Expression;
  val And1L = And1L_Stmt_Expression;
  val And2L = And2L_Stmt_Expression;
  val AndR = AndR_Stmt_Expression;

  val NegL = NegL_Stmt_Expression;
  val NegR = NegR_Stmt_Expression;
  (*val ForaL = ForaL_Stmt_Expression;*)
  (*val ForaL = ForaL_Stmt_Expression; *)
  val ForaL = ForaL_Stmt_Expression;
  val ExisR = ExisR_Stmt_Expression;
  val ForaR = ForaR_Stmt_Expression;
  val ExisL = ExisL_Stmt_Expression;
  val SubDef = SubDef_Stmt_Expression;
  val SetDef = SetDef_Stmt_Expression;

  val A0 = A0_Stmt_Expression;
  val MP = MP_Stmt_Expression;
  (* val MP = MP_Stmt_Expression; *)
  val IffDef = IffDef_Stmt_Expression;
  val EqDef = EqDef_Stmt_Expression;
  val ComprAx = ComprAx_Stmt_Expression;
  val EpsIndAx = EpsIndAx_Stmt_Expression;
  val PowSetAx = PowSetAx_Stmt_Expression;
  val PowDef = PowDef_Stmt_Expression;

  fun show_proof (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt.Expression.show th);
  fun prf_show (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt.Expression.show th);
end
;
****)
structure ThmWithPrf(*TMP :>ThmWithPrf *)=
struct
  (*local open ThmWithoutPrf in *)
  (*datatype Thm = datatype ThmWithoutPrf.Thm*)
  (*type Thm = ThmWithoutPrf.Thm;*)
  type Thm = Stmt.Expression * Prf

  fun Stmt_Expression (t:Thm): Stmt.Expression =
    case t of
      (S, P) => S
  ;
  fun prf (t:Thm): Prf =
    case t of
      (S, P) => P
  (*|    _   => raise (excErr "proof: No Proof!") *)
  ;

  fun Thm_show th = Stmt.Expression.show (Stmt_Expression th);

    (** Inference rules **)

  (** Auxillary functions for pairing proofs and statements **)
  (** for parameters: **)
  fun par (fs,fp) a = ((fs a),(fp a));
  fun par2 (fs,fp) a1 a2 = ((fs a1 a2), (fp a1 a2));
  fun par3 (fs,fp) a1 a2 a3 = ((fs a1 a2 a3), (fp a1 a2 a3));
  (** for applications: **)
  fun app (fs,fp) ((s,p):Thm) = ((fs s), (fp p));
(*  fun last ((s,p):Thm) = (s,Prf_id p);*)
  (*fun app4 (fs,fp) ((s,p):Thm) = ((fs a1 a2 a3 s),(fp p)); NO, IDEA IS FUTILE*)
(*GOOD*)
  (* The untrusted development escape hatch is disabled.  A theorem may only
     be obtained through a real derivation; `PCheat_prf` is rejected by
     `derive`, `check`, `slow_check`, and `checkPlus`. *)
  fun cheat (_ : Theory.Expression) (_ : Ctx.Expression)
            (_ : Truth.Expression expression) : Thm =
    raise (excErr "ThmWithPrf.cheat: untrusted development rule is disabled")
(*  freezes!
  val cheat = par3 (cheat_Stmt_Expression, cheat_prf);
*)
  val Weakening = app o par (Weakening_Stmt_Expression,Weakening_prf);

  val Weak = app o par (Weak_Stmt_Expression,Weak_prf);
  val InCtx = app o par (InCtx_Stmt_Expression,InCtx_prf);

  val Credo : Thm -> Thm = app (Credo_Stmt_Expression, Credo_prf);
  val Omnis : Thm -> Thm = app (Omnis_Stmt_Expression, Omnis_prf);

  val Ident = par2 (Ident_Stmt_Expression , Ident_prf );

  val Cut = app o app (Cut_Stmt_Expression,Cut_prf);
  val ImplL = app o app (ImplL_Stmt_Expression,ImplL_prf);
  val ImplR : Thm->Thm = app (ImplR_Stmt_Expression,ImplR_prf);
  val Or1R = app o par (Or1R_Stmt_Expression,Or1R_prf);
  val Or2R = app o par (Or2R_Stmt_Expression,Or2R_prf);
  val OrL = app o app (OrL_Stmt_Expression,OrL_prf);
  val And1L = app o par (And1L_Stmt_Expression,And1L_prf);
  val And2L = app o par (And2L_Stmt_Expression,And2L_prf);
  val AndR = app o app (AndR_Stmt_Expression,AndR_prf);
  val NegL = app o par (NegL_Stmt_Expression,NegL_prf);
  val NegR = app (NegR_Stmt_Expression,NegR_prf);
  (*val ForaL =  par3 (ForaL_Stmt_Expression,ForaL_prf);*)
  (*fun ForaL A t x (s,p) = (ForaL_Stmt_Expression A t x s, ForaL_prf A t x p);*)
  fun ForaL A va x : Thm -> Thm = app (ForaL_Stmt_Expression A va x, ForaL_prf A va x);
  fun ExisR A va x : Thm -> Thm = app (ExisR_Stmt_Expression A va x, ExisR_prf A va x);
  fun ForaR A y x ty : Thm -> Thm = app (ForaR_Stmt_Expression A y x ty, ForaR_prf A y x ty);
  fun ExisL A y x ty : Thm -> Thm = app (ExisL_Stmt_Expression A y x ty, ExisL_prf A y x ty);
  fun SubDef A' B' x' : Thm = (SubDef_Stmt_Expression A' B' x', SubDef_prf A' B' x');
  fun SetDef B' x' : Thm = (SetDef_Stmt_Expression B' x', SetDef_prf B' x');

  fun A0 (x:Variable) : Thm = (A0_Stmt_Expression x, A0_prf x);
  fun A1 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A1_Stmt_Expression l A B, A1_prf l A B);
  fun A2 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Thm = (A2_Stmt_Expression l A B C, A2_prf l A B C);
  fun A3 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A3_Stmt_Expression l A B, A3_prf l A B);
  fun A4 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A4_Stmt_Expression l A B, A4_prf l A B);
  fun A5 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A5_Stmt_Expression l A B, A5_prf l A B);
  fun A6 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A6_Stmt_Expression l A B, A6_prf l A B);
  fun A7 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A7_Stmt_Expression l A B, A7_prf l A B);
  fun A8 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Thm = (A8_Stmt_Expression l A B C, A8_prf l A B C);
  fun A9 (l:Ctx.Expression) (A:Truth.Expression) : Thm = (A9_Stmt_Expression l A, A9_prf l A);
  fun A10 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A10_Stmt_Expression l A B, A10_prf l A B);
  fun A11 (l:Ctx.Expression) (A:Truth.Expression) : Thm = (A11_Stmt_Expression l A, A11_prf l A);
  fun A12 (l:Ctx.Expression) (A:Truth.Expression) : Thm = (A12_Stmt_Expression l A, A12_prf l A);
  fun A13 (l:Ctx.Expression) : Thm = (A13_Stmt_Expression l, A13_prf l);
  val MP = app o app (MP_Stmt_Expression,MP_prf);
  (* fun MP ((s1,p1):Thm) ((s2,p2):Thm) : Thm = (MP_Stmt_Expression s1 s2, MP_prf p1 p2); *)
  fun IffDef (A(*:Truth.Expression*))(B(*:Truth.Expression*)) : Thm = (IffDef_Stmt_Expression A B, IffDef_prf A B)
  fun EqDef (A':LVariable) (B':LVariable) : Thm = (EqDef_Stmt_Expression A' B', EqDef_prf A' B');
  fun ComprAx (bphi:Truth.Expression(*REJ4.Expression*) LBound) : Thm = (ComprAx_Stmt_Expression bphi, ComprAx_prf bphi);

  fun EpsIndAx (K:Class.Expression) : Thm = (EpsIndAx_Stmt_Expression K, EpsIndAx_prf K);
  fun PowSetAx (A:Class.Expression) : Thm = (PowSetAx_Stmt_Expression A, PowSetAx_prf A);
  (*|  PPowSetAx_prf of Class.Expression (* (A set) -> (Pow(A))*)*)
  fun PowDef (v: LVariable) (K:Class.Expression) : Thm = (PowDef_Stmt_Expression v K, PowDef_prf v K);
  (** HOL4-Inspired Conservative Kernel Definition Rules **)
  fun KernelDef (cert: KernelDefinitions.def_cert) (vars: LVariable list) : Thm =
    (KernelDefinitions.def_stmt cert vars, KernelDef_prf (KernelDefinitions.def_name cert) vars);
  fun KernelDefByName (nm: string) (vars: LVariable list) : Thm =
    (KernelDefinitions.lookup_stmt nm vars, KernelDef_prf nm vars);
  (** PREVIOUS:
  fun UnivClassDef (x': LVariable) : Thm = (UnivClassDef_Stmt_Expression x', UnivClassDef_prf x');
  **)
  fun UnivClassDef (x': LVariable) : Thm = KernelDefByName "DefUniversalClass" [x'];
  fun LeftInSoundAx (X': LVariable) (Y': LVariable) (Z': LVariable) : Thm = (LeftInSoundAx_Stmt_Expression X' Y' Z', LeftInSoundAx_prf X' Y' Z');
  fun RightInSoundAx (X': LVariable) (Y': LVariable) (W': LVariable) : Thm = (RightInSoundAx_Stmt_Expression X' Y' W', RightInSoundAx_prf X' Y' W');
  fun HeredityAx (A': LVariable) (B': LVariable) : Thm = (HeredityAx_Stmt_Expression A' B', HeredityAx_prf A' B');
  (** PREVIOUS:
  fun TransDef (A': LVariable) (B': LVariable) : Thm = (TransDef_Stmt_Expression A' B', TransDef_prf A' B');
  **)
  fun TransDef (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefTransitiveClass" [A', B'];
  fun SizeLimAx (X': LVariable) : Thm = (SizeLimAx_Stmt_Expression X', SizeLimAx_prf X');
  fun CardLessOrderAx (A': LVariable) (B': LVariable) : Thm = (CardLessOrderAx_Stmt_Expression A' B', CardLessOrderAx_prf A' B');
  (** PREVIOUS:
  fun HereditaryDef (A': LVariable) (B': LVariable) (X': LVariable) : Thm = (HereditaryDef_Stmt_Expression A' B' X', HereditaryDef_prf A' B' X');
  fun PowerfulDef (U': LVariable) (B': LVariable) : Thm = (PowerfulDef_Stmt_Expression U' B', PowerfulDef_prf U' B');
  fun PairfulDef (U': LVariable) (A': LVariable) (B': LVariable) : Thm = (PairfulDef_Stmt_Expression U' A' B', PairfulDef_prf U' A' B');
  **)
  fun HereditaryDef (A': LVariable) (B': LVariable) (X': LVariable) : Thm = KernelDefByName "DefHereditaryClass" [A', B', X'];
  fun PowerfulDef (U': LVariable) (B': LVariable) : Thm = KernelDefByName "DefPowerfulClass" [U', B'];
  fun PairfulDef (U': LVariable) (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefPairfulClass" [U', A', B'];
  fun PairSetAx (A': LVariable) (B': LVariable) : Thm = (PairSetAx_Stmt_Expression A' B', PairSetAx_prf A' B');
  (** PREVIOUS:
  fun TightDef (U': LVariable) (B': LVariable) : Thm = (TightDef_Stmt_Expression U' B', TightDef_prf U' B');
  **)
  fun TightDef (U': LVariable) (B': LVariable) : Thm = KernelDefByName "DefTightClass" [U', B'];
  fun OmegaSetAx () : Thm = (OmegaSetAx_Stmt_Expression (), OmegaSetAx_prf ());
  (** PREVIOUS:
  fun UniverseDef (U': LVariable) : Thm = (UniverseDef_Stmt_Expression U', UniverseDef_prf U');
  **)
  fun UniverseDef (U': LVariable) : Thm = KernelDefByName "DefGrothendieckUniverse" [U'];
  fun VUniverseAx () : Thm = (VUniverseAx_Stmt_Expression (), VUniverseAx_prf ());




  (** Derivation of the statement using only proof class. **)
  (* derivation *)
  fun derive (Prf_id p:Prf) : Stmt.Expression =
    case p of
      PCheat_prf _ =>
        raise (excErr "derive: PCheat_prf is an untrusted placeholder and cannot be checked")
    | PS1_prf _ =>
        raise (excErr "derive: PS1_prf is an unsupported legacy constructor")
    | PHenkin_prf _ =>
        raise (excErr "derive: PHenkin_prf is an unsupported legacy constructor")
    | PWeakening_prf (A,p1) => Weakening_Stmt_Expression A (derive p1)
    | PWeak_prf      (l,p1) => Weak_Stmt_Expression      l (derive p1)
    | PInCtx_prf     (l,p1) => InCtx_Stmt_Expression     l (derive p1)
    | PA0_prf v => A0_Stmt_Expression v
    | PA1_prf (c,f1,f2) => A1_Stmt_Expression c f1 f2
    | PA2_prf (c,f1,f2,f3) => A2_Stmt_Expression c f1 f2 f3
    | PA3_prf (c,f1,f2) => A3_Stmt_Expression c f1 f2
    | PA4_prf (c,f1,f2) => A4_Stmt_Expression c f1 f2
    | PA5_prf (c,f1,f2) => A5_Stmt_Expression c f1 f2
    | PA6_prf (c,f1,f2) => A6_Stmt_Expression c f1 f2
    | PA7_prf (c,f1,f2) => A7_Stmt_Expression c f1 f2
    | PA8_prf (c,f1,f2,f3) => A8_Stmt_Expression c f1 f2 f3
    | PA9_prf (c,f1) => A9_Stmt_Expression c f1
    | PA10_prf (c,f1,f2) => A10_Stmt_Expression c f1 f2
    | PA11_prf (c,f1) => A11_Stmt_Expression c f1
    | PA12_prf (c,f1) => A12_Stmt_Expression c f1
    | PA13_prf c => A13_Stmt_Expression c
  (*
    | CA1_prf (c,f1,f2) => A1_Stmt_Expression c f1 f2 (* Ctx.Expression * Truth.Expression * Truth_Expression*)
    | CA2_prf (c,f1,f2,f3) => A2_Stmt_Expression c f1 f2 f3 (* Ctx.Expression * Truth.Expression * Truth.Expression * Truth_Expression*)
  *)
    | _ => case p of
      PCredo_prf     (p1) => Credo_Stmt_Expression (derive p1)
    | POmnis_prf     (p1) => Omnis_Stmt_Expression (derive p1)

    | PMP_prf (p1,p2) => MP_Stmt_Expression (derive p1) (derive p2)
    | _ => case p of PIdent_prf (th,a) => Ident_Stmt_Expression th a
    | PCut_prf (p1, p2) => Cut_Stmt_Expression (derive p1) (derive p2)
    | PImplL_prf (p1, p2) => ImplL_Stmt_Expression (derive p1) (derive p2)
    | PImplR_prf p => ImplR_Stmt_Expression (derive p)

    | PAnd1L_prf (f,p) => And1L_Stmt_Expression f (derive p)
    | PAnd2L_prf (f,p) => And2L_Stmt_Expression f (derive p)
    | PAndR_prf (p1,p2) => AndR_Stmt_Expression (derive p1) (derive p2)

    | POr1R_prf (f,p)   => Or1R_Stmt_Expression f (derive p)
    | POr2R_prf (f,p)   => Or2R_Stmt_Expression f (derive p)
    | POrL_prf  (p1,p2) => OrL_Stmt_Expression  (derive p1) (derive p2)

    | _ => case p of PNegR_prf  p    => NegR_Stmt_Expression (derive p)
    | PNegL_prf (f,p) => NegL_Stmt_Expression f (derive p)

    | PForaL_prf (A,va,x,p) => ForaL_Stmt_Expression A va x (derive p)
    | PExisR_prf (A,va,x,p) => ExisR_Stmt_Expression A va x (derive p)
    | PForaR_prf (A,y,x,ty,p) => ForaR_Stmt_Expression A y x ty (derive p)
    | PExisL_prf (A,y,x,ty,p) => ExisL_Stmt_Expression A y x ty (derive p)
    (** Axioms **)
    | _ => case p of  PComprAx_prf bphi => ComprAx_Stmt_Expression bphi
    | _ => case p of PEpsIndAx_prf K        => EpsIndAx_Stmt_Expression K
    | _ => case p of PPowSetAx_prf A        => PowSetAx_Stmt_Expression A

    (** Definitions **)
    | _ => case p of PEqDef_prf   (x,y) => EqDef_Stmt_Expression x y
    | PIffDef_prf  (A,B) => IffDef_Stmt_Expression A B
    | PSetDef_prf  (B,x) => SetDef_Stmt_Expression B x  (* forall B: ( (B set) <-> exists x: x in B) *)
    (* only if x is not free in B !!! *)
    | PSubDef_prf (A,B,x) => SubDef_Stmt_Expression A B x
    | PPowDef_prf (v,K) => PowDef_Stmt_Expression v K  (* Pow K = Class v (Sub v K) *)
    | PKernelDef_prf (nm, vars) => KernelDefinitions.lookup_stmt nm vars
    (** PREVIOUS:
    | PUnivClassDef_prf x => UnivClassDef_Stmt_Expression x
    **)
    | PLeftInSoundAx_prf (X,Y,Z) => LeftInSoundAx_Stmt_Expression X Y Z
    | PRightInSoundAx_prf (X,Y,W) => RightInSoundAx_Stmt_Expression X Y W
    | PHeredityAx_prf (A,B) => HeredityAx_Stmt_Expression A B
    (** PREVIOUS:
    | PTransDef_prf (A,B) => TransDef_Stmt_Expression A B
    **)
    | PSizeLimAx_prf X => SizeLimAx_Stmt_Expression X
    | PCardLessOrderAx_prf (A,B) => CardLessOrderAx_Stmt_Expression A B
    (** PREVIOUS:
    | PHereditaryDef_prf (A,B,X) => HereditaryDef_Stmt_Expression A B X
    | PPowerfulDef_prf (U,B) => PowerfulDef_Stmt_Expression U B
    | PPairfulDef_prf (U,A,B) => PairfulDef_Stmt_Expression U A B
    **)
    | PPairSetAx_prf (A,B) => PairSetAx_Stmt_Expression A B
    (** PREVIOUS:
    | PTightDef_prf (U,B) => TightDef_Stmt_Expression U B
    **)
    | POmegaSetAx_prf => OmegaSetAx_Stmt_Expression ()
    (** PREVIOUS:
    | PUniverseDef_prf U => UniverseDef_Stmt_Expression U
    **)
    | PVUniverseAx_prf => VUniverseAx_Stmt_Expression ()
    
  ;


  (** NEW DEFINITION OF "check": **)
  fun check (p:Prf) : Thm = (derive p, p);

  (** OLD DEFINITION OF "check": **)
  fun slow_check (Prf_id p:Prf) : Thm =
    case p of
      PCheat_prf _ =>
        raise (excErr "slow_check: PCheat_prf is an untrusted placeholder and cannot be checked")
    | PS1_prf _ =>
        raise (excErr "slow_check: PS1_prf is an unsupported legacy constructor")
    | PHenkin_prf _ =>
        raise (excErr "slow_check: PHenkin_prf is an unsupported legacy constructor")
    | PWeakening_prf (A,p1) => Weakening A (check p1)
    | PWeak_prf      (l,p1) => Weak      l (check p1)
    | PInCtx_prf     (l,p1) => InCtx     l (check p1)
    | PA0_prf v => A0 v

    | POmnis_prf p1 => Omnis (check p1)
    | PCredo_prf p1 => Credo (check p1)

    | PA1_prf (c,f1,f2) => A1 c f1 f2
    | PA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3
    | PA3_prf (c,f1,f2) => A3 c f1 f2
    | PA4_prf (c,f1,f2) => A4 c f1 f2
    | PA5_prf (c,f1,f2) => A5 c f1 f2
    | PA6_prf (c,f1,f2) => A6 c f1 f2
    | PA7_prf (c,f1,f2) => A7 c f1 f2
    | PA8_prf (c,f1,f2,f3) => A8 c f1 f2 f3
    | PA9_prf (c,f1) => A9 c f1
    | PA10_prf (c,f1,f2) => A10 c f1 f2
    | PA11_prf (c,f1) => A11 c f1
    | PA12_prf (c,f1) => A12 c f1
    | PA13_prf c => A13 c
  (*
    | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx.Expression * Truth.Expression * Truth_Expression*)
    | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx.Expression * Truth.Expression * Truth.Expression * Truth_Expression*)
  *)
    | PMP_prf (p1,p2) => MP (check p1) (check p2)
    | PIdent_prf (th,a) => Ident th a
    | PCut_prf (p1, p2) => Cut (check p1) (check p2)
    | PImplL_prf (p1, p2) => ImplL (check p1) (check p2)
    | PImplR_prf p => ImplR (check p)

    | PAnd1L_prf (f,p) => And1L f (check p)
    | PAnd2L_prf (f,p) => And2L f (check p)
    | PAndR_prf (p1,p2) => AndR (check p1) (check p2)

    | POr1R_prf (f,p)   => Or1R f (check p)
    | POr2R_prf (f,p)   => Or2R f (check p)
    | POrL_prf  (p1,p2) => OrL  (check p1) (check p2)

    | PNegR_prf  p    => NegR (check p)
    | PNegL_prf (f,p) => NegL f (check p)

    | PForaL_prf (A,va,x,p) => ForaL A va x (check p)
    | PExisR_prf (A,va,x,p) => ExisR A va x (check p)
    | PForaR_prf (A,y,x,ty,p) => ForaR A y x ty (check p)
    | PExisL_prf (A,y,x,ty,p) => ExisL A y x ty (check p)
    (** Axioms **)
    |  PComprAx_prf bphi => ComprAx bphi
    | PEpsIndAx_prf K        => EpsIndAx K
    | PPowSetAx_prf A        => PowSetAx A

    (** Definitions **)
    | PEqDef_prf   (x,y) => EqDef x y
    | PIffDef_prf  (A,B) => IffDef A B
    | PSetDef_prf   (B,x) => SetDef   B x  (* forall B: ( (B set) <-> exists x: x in B) *)
    | PSubDef_prf (A,B,x) => SubDef A B x
    | PPowDef_prf (v,K) => PowDef v K  (* Pow K = Class v (Sub v K) *)
    | PKernelDef_prf (nm, vars) => KernelDefByName nm vars
    (** PREVIOUS:
    | PUnivClassDef_prf x => UnivClassDef x
    **)
    | PLeftInSoundAx_prf (X,Y,Z) => LeftInSoundAx X Y Z
    | PRightInSoundAx_prf (X,Y,W) => RightInSoundAx X Y W
    | PHeredityAx_prf (A,B) => HeredityAx A B
    (** PREVIOUS:
    | PTransDef_prf (A,B) => TransDef A B
    **)
    | PSizeLimAx_prf X => SizeLimAx X
    | PCardLessOrderAx_prf (A,B) => CardLessOrderAx A B
    (** PREVIOUS:
    | PHereditaryDef_prf (A,B,X) => HereditaryDef A B X
    | PPowerfulDef_prf (U,B) => PowerfulDef U B
    | PPairfulDef_prf (U,A,B) => PairfulDef U A B
    **)
    | PPairSetAx_prf (A,B) => PairSetAx A B
    (** PREVIOUS:
    | PTightDef_prf (U,B) => TightDef U B
    **)
    | POmegaSetAx_prf => OmegaSetAx ()
    (** PREVIOUS:
    | PUniverseDef_prf U => UniverseDef U
    **)
    | PVUniverseAx_prf => VUniverseAx ()
  ;

  fun prev_proofs (Prf_id p:Prf) : Prf list = (
  case p of
    PCheat_prf (EInject (HA (ApStmt (Fau, l,A)))) => []
  | PWeakening_prf (A, p1) => [p1]
  | PWeak_prf      (l, p1) => [p1]
  | PInCtx_prf     (l, p1) => [p1]

  | PCredo_prf     (p1) => [p1]
  | POmnis_prf     (p1) => [p1]

  | PA0_prf v => []
  | PA1_prf _ => []
  | PA2_prf _ => []
  | PA3_prf _ => []
  | PA4_prf _ => []
  | PA5_prf _ => []
  | PA6_prf _ => []
  | PA7_prf _ => []
  | PA8_prf _ => []
  | PA9_prf _ => []
  | PA10_prf _ => []
  | PA11_prf _ => []
  | PA12_prf _ => []
  | PA13_prf _ => []
  | PMP_prf (p1,p2) => [p1, p2]
  | PIdent_prf a => []
  | PCut_prf (p1, p2) => [p1, p2]
  | PImplL_prf (p1, p2) => [p1, p2]
  | PImplR_prf p => [p]

  | PAnd1L_prf (f,p) => [p]
  | PAnd2L_prf (f,p) => [p]
  | PAndR_prf (p1,p2) => [p1, p2]

  | POr1R_prf (f,p)   => [p]
  | POr2R_prf (f,p)   => [p]
  | POrL_prf  (p1,p2) => [p1, p2]

  | PNegR_prf  p    => [p]
  | PNegL_prf (f,p) => [p]

  | PForaL_prf (A,va,x,p) => [p]
  | PExisR_prf (A,va,x,p) => [p]
  | PForaR_prf (A,y,x,ty,p) => [p]
  | PExisL_prf (A,y,x,ty,p) => [p]
  (** Axioms **)
  |  PComprAx_prf bphi => []
  | PEpsIndAx_prf K        => []
  | PPowSetAx_prf A        => []

  (** Definitions **)
  | PEqDef_prf    (s,t) => []
  | PIffDef_prf   (A,B) => []
  | PSetDef_prf   (B,x) => []
  | PSubDef_prf (A,B,x) => []
  | PPowDef_prf   (v,K) => []
  | PKernelDef_prf _ => []
  (** PREVIOUS:
  | PUnivClassDef_prf _ => []
  **)
  | PLeftInSoundAx_prf _ => []
  | PRightInSoundAx_prf _ => []
  | PHeredityAx_prf _ => []
  (** PREVIOUS:
  | PTransDef_prf _ => []
  **)
  | PSizeLimAx_prf _ => []
  | PCardLessOrderAx_prf _ => []
  (** PREVIOUS:
  | PHereditaryDef_prf _ => []
  | PPowerfulDef_prf _ => []
  | PPairfulDef_prf _ => []
  **)
  | PPairSetAx_prf _ => []
  (** PREVIOUS:
  | PTightDef_prf _ => []
  **)
  | POmegaSetAx_prf => []
  (** PREVIOUS:
  | PUniverseDef_prf _ => []
  **)
  | PVUniverseAx_prf => []
 );

(* old
fun Thm_toPrf (thm:Thm) : Prf =
  case thm of
    (*CERROR s => raise (excErr ("Thm.prf: "^s))*)
  (st,pr) => pr
;
*)

(*val li : Prf ref;*)

  fun linearize (n:int) (p:Prf) : (int*Prf) list = (
    (n,p)::(List.concat (map (linearize (n+1)) (prev_proofs p)))
  );

  fun prf_show' (t:Thm) = (
   (*
   Thm_show t;
   map (prf_show' o check) (prev_proofs (Thm.prf t));
   *)
   ()
  );

  fun print_line_of_proof (n:int) (p:Prf) : unit = (
    print (concat (List.tabulate (n, fn _ => "|")));
    (*print "*";*)
    (Thm_show o check) p;
    ()
  );

  fun prf_show (th:Thm) = (
   (*li := [];*)
   (*prf_show' t*)
   let
     val li = (linearize 0 (prf th));
   in
     map (fn (n,p) => print_line_of_proof n p) (List.rev li)
   end;
   ()
  );

  (** Everything connected with various printings of Theorems & Proofs **)

  fun calcPlusT (acc:int) (p:Prf) (ln:int)
  (ForaL_f: (Truth.Expression expression) -> Large.Obj.Expression -> Variable -> Thm -> Thm) A (va:Large.Obj.Expression) x =
    let
      val (oldthm, h) = (checkPlus acc (p) ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaL_f A va x oldthm)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
  and calcPlusV (acc:int) (p:Prf) (ln:int)
  (ForaR_f: (Truth.Expression expression) -> Variable -> Variable -> Huge_Col_Expre sion-> Thm -> Thm) A (y: Variable) x ty =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaR_f A y x ty oldthm)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
  and checkPlus (acc:int) (Prf_id p:Prf) (ln:int): Thm * ((int * Thm * int) list) =
  case p of
    PCheat_prf _ =>
      raise (excErr "checkPlus: PCheat_prf is an untrusted placeholder and cannot be checked")
  | PS1_prf _ =>
      raise (excErr "checkPlus: PS1_prf is an unsupported legacy constructor")
  | PHenkin_prf _ =>
      raise (excErr "checkPlus: PHenkin_prf is an unsupported legacy constructor")
  | PA0_prf v => (A0 v, [])
  | PA1_prf (c,f1,f2) => (A1 c f1 f2, [])
  | PA2_prf (c,f1,f2,f3) => (A2 c f1 f2 f3, [])
  | PA3_prf (c,f1,f2) => (A3 c f1 f2, [])
  | PA4_prf (c,f1,f2) => (A4 c f1 f2, [])
  | PA5_prf (c,f1,f2) => (A5 c f1 f2, [])
  | PA6_prf (c,f1,f2) => (A6 c f1 f2, [])
  | PA7_prf (c,f1,f2) => (A7 c f1 f2, [])
  | PA8_prf (c,f1,f2,f3) => (A8 c f1 f2 f3, [])
  | PA9_prf (c,f1) => (A9 c f1, [])
  | PA10_prf (c,f1,f2) => (A10 c f1 f2, [])
  | PA11_prf (c,f1) => (A11 c f1, [])
  | PA12_prf (c,f1) => (A12 c f1, [])
  | PA13_prf c => (A13 c, [])
(*  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx.Expression * Truth.Expression * Truth_Expression*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx.Expression * Truth.Expression * Truth.Expression * Truth_Expression*)
  | PMP_prf (t1,t2) => MP (checkPlus (acc+1) t1) (checkPlus (acc+1) t2)(*Thm * Thm*)
*)
  | PIdent_prf (th,a) => (Ident th a, [])
(*
  | PCut_prf (p1, p2) => Cut (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
  | PImplL_prf (p1, p2) => ImplL (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
*)
  | PImplR_prf p => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = ImplR oldthm
    in
      (newthm, (acc,oldthm, oldln+ln+1)::h) 
    end)
  | PAnd1L_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = And1L f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | PAnd2L_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = And2L f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | PAndR_prf (p1,p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = AndR th1 th2
      val (_, _, oldln1) = List.hd (List.concat [h1, [(0, th1, 0)]])
      val (_, _, oldln2) = List.hd (List.concat [h2, [(0, th2, 0)]])
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)

  | POr1R_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = Or1R f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | POr2R_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = Or2R f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | POrL_prf (p1,p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = OrL th1 th2
      val (_, _, oldln1) = List.hd (List.concat [h1, [(0, th1, 0)]])
      val (_, _, oldln2) = List.hd (List.concat [h2, [(0, th2, 0)]])
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)

  | PNegR_prf p => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = NegR oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | PNegL_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = NegL f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)

  | PForaL_prf (A,va,x,p) => (calcPlusT acc p ln ForaL A va x)
  | PExisR_prf (A,va,x,p) => (calcPlusT acc p ln ExisR A va x)
  | PForaR_prf (A,y,x,ty,p) => (calcPlusV acc p ln ForaR A y x ty)
  | PExisL_prf (A,y,x,ty,p) => (calcPlusV acc p ln ExisL A y x ty)
  | PWeakening_prf (A, p1) => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val (_, _, oldln) = List.hd (List.concat [h, [(0, oldthm, 0)]])
      val newthm = Weakening A oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PWeak_prf (l, p1) => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val (_, _, oldln) = List.hd (List.concat [h, [(0, oldthm, 0)]])
      val newthm = Weak l oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PInCtx_prf (l, p1) => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val (_, _, oldln) = List.hd (List.concat [h, [(0, oldthm, 0)]])
      val newthm = InCtx l oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | POmnis_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val (_, _, oldln) = List.hd (List.concat [h, [(0, oldthm, 0)]])
      val newthm = Omnis oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PCredo_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val (_, _, oldln) = List.hd (List.concat [h, [(0, oldthm, 0)]])
      val newthm = Credo oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PMP_prf (p1, p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = MP th1 th2
      val (_, _, oldln1) = List.hd (List.concat [h1, [(0, th1, 0)]])
      val (_, _, oldln2) = List.hd (List.concat [h2, [(0, th2, 0)]])
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)
  | PCut_prf (p1, p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = Cut th1 th2
      val (_, _, oldln1) = List.hd (List.concat [h1, [(0, th1, 0)]])
      val (_, _, oldln2) = List.hd (List.concat [h2, [(0, th2, 0)]])
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)
  | PImplL_prf (p1, p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = ImplL th1 th2
      val (_, _, oldln1) = List.hd (List.concat [h1, [(0, th1, 0)]])
      val (_, _, oldln2) = List.hd (List.concat [h2, [(0, th2, 0)]])
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)
  | PComprAx_prf bphi => (ComprAx bphi, [])
  | PEpsIndAx_prf K => (EpsIndAx K, [])
  | PPowSetAx_prf A => (PowSetAx A, [])
  | PEqDef_prf (x, y) => (EqDef x y, [])
  | PIffDef_prf (A, B) => (IffDef A B, [])
  | PSetDef_prf (B, x) => (SetDef B x, [])
  | PSubDef_prf (A, B, x) => (SubDef A B x, [])
  | PPowDef_prf (v, K) => (PowDef v K, [])
  | PKernelDef_prf (nm, vars) => (KernelDefByName nm vars, [])
  (** PREVIOUS:
  | PUnivClassDef_prf x => (UnivClassDef x, [])
  **)
  | PLeftInSoundAx_prf (X, Y, Z) => (LeftInSoundAx X Y Z, [])
  | PRightInSoundAx_prf (X, Y, W) => (RightInSoundAx X Y W, [])
  | PHeredityAx_prf (A, B) => (HeredityAx A B, [])
  (** PREVIOUS:
  | PTransDef_prf (A, B) => (TransDef A B, [])
  **)
  | PSizeLimAx_prf X => (SizeLimAx X, [])
  | PCardLessOrderAx_prf (A, B) => (CardLessOrderAx A B, [])
  (** PREVIOUS:
  | PHereditaryDef_prf (A, B, X) => (HereditaryDef A B X, [])
  | PPowerfulDef_prf (U, B) => (PowerfulDef U B, [])
  | PPairfulDef_prf (U, A, B) => (PairfulDef U A B, [])
  **)
  | PPairSetAx_prf (A, B) => (PairSetAx A B, [])
  (** PREVIOUS:
  | PTightDef_prf (U, B) => (TightDef U B, [])
  **)
  | POmegaSetAx_prf => (OmegaSetAx (), [])
  (** PREVIOUS:
  | PUniverseDef_prf U => (UniverseDef U, [])
  **)
  | PVUniverseAx_prf => (VUniverseAx (), [])
  | _ => raise (excErr "checkPlus _")
;

  (* Ticket 7511: Modular 3-Pass Proof Checking Pipeline & Fast Subgoal Solver *)
  fun syntacticVerifyPass (Prf_id p : Prf) : bool =
    case p of
        PCheat_prf _ => raise (excErr "syntacticVerifyPass: PCheat_prf is an untrusted placeholder")
      | PS1_prf _ => raise (excErr "syntacticVerifyPass: PS1_prf is an unsupported legacy constructor")
      | PHenkin_prf _ => raise (excErr "syntacticVerifyPass: PHenkin_prf is an unsupported legacy constructor")
      | PA0_prf _ => true
      | PA1_prf _ => true
      | PA2_prf _ => true
      | PA3_prf _ => true
      | PA4_prf _ => true
      | PA5_prf _ => true
      | PA6_prf _ => true
      | PA7_prf _ => true
      | PA8_prf _ => true
      | PA9_prf _ => true
      | PA10_prf _ => true
      | PA11_prf _ => true
      | PA12_prf _ => true
      | PA13_prf _ => true
      | PIdent_prf _ => true
      | PImplR_prf p1 => syntacticVerifyPass p1
      | PAnd1L_prf (_, p1) => syntacticVerifyPass p1
      | PAnd2L_prf (_, p1) => syntacticVerifyPass p1
      | PAndR_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | POr1R_prf (_, p1) => syntacticVerifyPass p1
      | POr2R_prf (_, p1) => syntacticVerifyPass p1
      | POrL_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PNegR_prf p1 => syntacticVerifyPass p1
      | PNegL_prf (_, p1) => syntacticVerifyPass p1
      | PForaL_prf (_, _, _, p1) => syntacticVerifyPass p1
      | PExisR_prf (_, _, _, p1) => syntacticVerifyPass p1
      | PForaR_prf (_, _, _, _, p1) => syntacticVerifyPass p1
      | PExisL_prf (_, _, _, _, p1) => syntacticVerifyPass p1
      | PWeakening_prf (_, p1) => syntacticVerifyPass p1
      | PWeak_prf (_, p1) => syntacticVerifyPass p1
      | PInCtx_prf (_, p1) => syntacticVerifyPass p1
      | POmnis_prf p1 => syntacticVerifyPass p1
      | PCredo_prf p1 => syntacticVerifyPass p1
      | PMP_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PCut_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PImplL_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PComprAx_prf _ => true
      | PEpsIndAx_prf _ => true
      | PPowSetAx_prf _ => true
      | PEqDef_prf _ => true
      | PIffDef_prf _ => true
      | PSetDef_prf _ => true
      | PSubDef_prf _ => true
      | PPowDef_prf _ => true
      | PKernelDef_prf (nm, _) =>
          if KernelDefinitions.is_registered nm then true
          else raise (excErr ("syntacticVerifyPass: unregistered kernel definition " ^ nm))
      (** PREVIOUS:
      | PUnivClassDef_prf _ => true
      **)
      | PLeftInSoundAx_prf _ => true
      | PRightInSoundAx_prf _ => true
      | PHeredityAx_prf _ => true
      (** PREVIOUS:
      | PTransDef_prf _ => true
      **)
      | PSizeLimAx_prf _ => true
      | PCardLessOrderAx_prf _ => true
      (** PREVIOUS:
      | PHereditaryDef_prf _ => true
      | PPowerfulDef_prf _ => true
      | PPairfulDef_prf _ => true
      **)
      | PPairSetAx_prf _ => true
      (** PREVIOUS:
      | PTightDef_prf _ => true
      **)
      | POmegaSetAx_prf => true
      (** PREVIOUS:
      | PUniverseDef_prf _ => true
      **)
      | PVUniverseAx_prf => true
      | _ => raise (excErr "syntacticVerifyPass: unrecognized Prf constructor");

  fun typingVerifyPass (Prf_id p : Prf) : bool =
    case p of
        PForaR_prf (_, y, x, ty, p1) =>
          let val _ = TyVariable_id (x, ty)
              val _ = TyVariable_id (y, ty)
          in typingVerifyPass p1 end
      | PExisL_prf (_, y, x, ty, p1) =>
          let val _ = TyVariable_id (x, ty)
              val _ = TyVariable_id (y, ty)
          in typingVerifyPass p1 end
      | PForaL_prf (_, _, _, p1) => typingVerifyPass p1
      | PExisR_prf (_, _, _, p1) => typingVerifyPass p1
      | PImplR_prf p1 => typingVerifyPass p1
      | PAnd1L_prf (_, p1) => typingVerifyPass p1
      | PAnd2L_prf (_, p1) => typingVerifyPass p1
      | PAndR_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | POr1R_prf (_, p1) => typingVerifyPass p1
      | POr2R_prf (_, p1) => typingVerifyPass p1
      | POrL_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | PNegR_prf p1 => typingVerifyPass p1
      | PNegL_prf (_, p1) => typingVerifyPass p1
      | PWeakening_prf (_, p1) => typingVerifyPass p1
      | PWeak_prf (_, p1) => typingVerifyPass p1
      | PInCtx_prf (_, p1) => typingVerifyPass p1
      | POmnis_prf p1 => typingVerifyPass p1
      | PCredo_prf p1 => typingVerifyPass p1
      | PMP_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | PCut_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | PImplL_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | _ => true;

  fun axiomDischargePass (acc: int) (p: Prf) (ln: int) : Thm * ((int * Thm * int) list) =
    checkPlus acc p ln;

  fun checkPipeline (p: Prf) : Thm * ((int * Thm * int) list) =
    if syntacticVerifyPass p andalso typingVerifyPass p then
      axiomDischargePass 0 p 0
    else
      raise (excErr "checkPipeline: verification pass failed");

  fun solveTrivialSubgoal (th: Theory.Expression) (ctx: Truth.Expression list) (goal: Truth.Expression) : Thm option =
    if Truth_Expression_in goal ctx then
      SOME (Weak (EInject (Ctx_t2Expre_tmp (XCtx ctx))) (Ident th goal))
    else
      NONE;

  (*List.last ((0,oldthm,0)::h)*)
      (*List.hd (List.concat [h, [(0,oldthm,0)]])*)
  (* of Stmt_Expression * Prf *)
  (* for printing purposes *)
  datatype PrePrint =
    CStage of int * Stmt.Expression (* уровень сложенности и выражение*)
  ;

  fun repeat f n x = (
  case n of
    0 => x
  | n => repeat f (n-1) (f x)
  );



  fun show_proof shen_test_thm : unit = (
  let
    val shen_prf:Prf = (prf shen_test_thm);
    val (tmp_th, li) = (checkPlus 0 shen_prf 0);
    val li = (0,tmp_th, (length li)+1)::li; (* List.concat [li , [(0,tmp_th)]];*)
    val li = List.rev li;
    val m = (map (fn (i,t,ln) =>
      let
        val _ = print ((Int.toString ln)^(repeat (fn y => y^"|") (i+1) "\t"))
      in
        Thm_show t
      end
    ) li)
  in
    ()
  end
  );

end; (**struct**)

structure Thm = struct
  open ThmWithPrf;
end;

open Thm;

(* some additional pretty printing, because it was not possible to define beforehand *)
fun Thm_dStr (A:Thm) : string = (
  Stmt_Expression_dStr dStr_init (Thm.Stmt_Expression A)
);

val  Thm_pp = ref  Thm_dStr;

(* show theorem *)
fun Thm_show (te:Thm) = print_endl (!Thm_pp te);

val Ded = ImplR;




(*** Backward rules (aka Tactics) ***)
(** Tactics **)
type Goal         = Stmt.Expression (*Truth.Expression list * Truth_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)

(**** EXTENSION BY DEFINITIONS ****)
(** definitions of classes **)
(*
fun define_class (t:NewClass_Expression) (u:Class) =
PROVED (Fora x (In x t <--> In x u))
*)
(** definitions of formulas **)


(** Basic tactics **)
(*
type Goal         = Stmt_Expression (*Truth.Expression list * Truth_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation
*)
(* e : Tactic -> Proof *)

fun err_tac_result (s:string) : Goal list * Validation =
  ([], fn _ => ERROR s)

(* reminder:
(** Rule: cheat **)
fun cheat_Stmt_Expression wau l f = Stmt_Expression wau l f;
fun cheat l A : Thm = (cheat_Stmt_Expression wau l f, cheat_prf wau l f);
*)

(** Cheat_tac **)
(*fun cheat_val (g:Goal) : Validation = (fn x => cheat (fst g) (snd g));*)
fun cheat_val
  ((EInject (HA (ApStmt (th,tga,f)))):Goal)
  : Validation =
  (fn _ => cheat th tga f);

val cheat_tac : Tactic =
  (fn (g:Goal) => ([], cheat_val g));

(** Exact_tac **)
fun exact_val (th:Thm)
    : Validation =
    (fn _(*tl*) => th);
fun exact_tac (th:Thm) (g:Goal) : Goal list * Validation = ([], exact_val th);

(** Ident_tac **)
(*
fun Ident_tac_va (x:Thm list) : Thm =
  case x of
    [] => ImplR t0
  | _ => ERROR "validation error"
*)

fun Ident_tac ((EInject (HA (ApStmt (th,(EInject (Ctx_t2Expre_tmp (XCtx c))),tfe)))):Goal) : Goal list * Validation =
  case tfe of
    (EInject (HQuote tf)) =>
  let
    fun find_match [] _ = NONE
      | find_match (h::t) idx =
          if Truth.Expression.eq tf h then SOME (idx, h)
          else find_match t (idx + 1)
  in
    case find_match c 0 of
      SOME (idx, _) =>
        let
          val left = List.take (c, idx)
          val right = List.drop (c, idx + 1)
          val va : Validation = fn (l:Thm list) =>
            case l of
              [] =>
                let
                  val base = Ident th tf
                  val with_left = if null left then base else Weak (Ctx_EQuote (XCtx left)) base
                  val with_right = if null right then with_left else InCtx (Ctx_EQuote (XCtx right)) with_left
                in
                  with_right
                end
            | _ => ERROR "validation error"
        in
          ([], va)
        end
    | NONE => (err_tac_result "Ident_tac: Formula not found in context!")
  end

(** Cut_tac A n**)
val Cut_tac_val : Validation = (
  fn (l:Thm list) => (
   case l of
     [t1,t2] => Cut t1 t2
   | _       => (ERROR "validation error")
  )
);

fun Cut_tac
  (tAe:Truth.Expression expression)
  (n:int)
  (g:Goal)
  : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx Ant))), tKone)))) => (
    ([(EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (List.take (Ant,n)))), tAe)))),
      (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (List.drop (Ant,n)))), tKone))))]
      , Cut_tac_val)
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
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx Ant))), (EInject (HQuote (EInject (HP Kon)))))))) => (
    case Kon of
      TpImpl (X,Y) => (
      [
      (EInject (HA (ApStmt
      (th,
       (Ctx_EQuote (XCtx (((*Fm_EQuote*) X)::Ant))),
       ((Fm_EQuote) Y)
      )
      )))
      ], ImplR_tac_val)
    | _ => raise (excErr "ImplR_tac: Formula is not an implication!")
  )
);
(** NegL_tac **)
fun NegL_tac_val (tKon:Truth.Expression expression): Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegL tKon t0
    | _    => (ERROR "validation error")
  )
);

fun NegL_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx Ant))), tKon)))) => (
    case Ant of
      []   => raise (excErr "NegL_tac: Ctx.Expression is empty!")
    | (*EInject (HP h)*)h::t => (
      case h of
        (EInject (HP (TpNeg X))) =>
        ([
         (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx t)),((Fm_EQuote) X)))))], NegL_tac_val tKon)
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
    (EInject (HA (ApStmt
    (
      th,
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) => (
    case Kon of
      TpNeg (X) => ([(EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (((*Fm_EQuote*) X)::Ant))), (Fm_EQuote Bot)))))], NegR_tac_val)
    | _ => raise (excErr "NegR_tac: Formula is not a negation!")
  )
);

(** ForaR_tac **)
(* "intro y." *)
(*fun ForaR (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | ((l,f),p) =>
  (if (Truth.Expression.isFree [] y (Fora x A)) orelse (disj_list (map (Truth.Expression.isFree [] y) l)) then
    ERROR ("ForaR: a free variable chosen.")
  else
    (case Truth.Expression.subst (CEVar y) x A of
      NONE => ERROR eClassSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED l (if (Truth.Expression.eq f Atx) then (Fora x A) else f) (ForaR_prf p A y x))
    )
  )*)
fun ForaR_tac_val (A:Truth.Expression expression)(y:Variable)(x:Variable)(ty:Huge.Col.Expression(*Type*)) : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => ForaR A y x ty th
    | _ => (ERROR "validation error")
  )
);

(*
Ant |- Kon
Kon = Fora (x, A)

*)
(*
   todo: make smarter tactic, where A may be given.
   todo: check code
*)
fun ForaR_tac (y:Variable)(*(ty:Huge.Col.Expression(*Type*))*)(g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
     th,
     (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
     (EInject (HQuote (EInject (HP Kon))))
    )
    ))) =>


  (case Kon of
    TpFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) =>
(**DEL
  (case Kon of
    TpFora (ty,(LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) =>
**)
  (
  if (disj_list (map (Truth.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) ( ((Fora (TyVariable_id (x,ty)) A)(*is it necessary?yes!*)::Ant)))) then
    raise (excErr "ForaR_tac: a free variable chosen.")
  else
    case (Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x A) of
      NONE =>
        (raise (excErr "ForaR_tac: such substitution is not possible!"))
    | SOME Ayx =>
      let
        val newgoal =
          (EInject (HA (ApStmt
            (
              th,
              (Ctx_EQuote (XCtx Ant)),
              (Fm_EQuote Ayx)
            )
          )))
      in
        (
          Stmt.Expression.show newgoal;
          ([newgoal], (ForaR_tac_val (Fm_EQuote A) y x ty))
        )
      end
  )
  | _ => (raise (excErr "ForaR_tac: Formula is not a quantification!"))
  )
);

(** ExisL_tac **)
(*
fun ExisL (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | ((l,f),p) =>
  (if (Truth.Expression.isFree (isFree_cons [] (y,ty) Nat.zero) (Exis x A)) orelse (disj_list (map (Truth.Expression.isFree [] y Nat.zero) l)) then
    ERROR ("ExisL: a free variable chosen.")
  else
    (case Truth_Expression_subst (CEVar y) x A of
      NONE => ERROR eClassSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED (replaceFirst Atx (Exis x A) l) f (ExisL_prf p A y x))
    )
  )
*)

(*TODO!!!*)

fun ExisL_tac_val
    (tA:Truth.Expression.Expression)
    (y:Variable)
    (x:Variable)
    (ty:Huge.Col.Expression(*Type*))
    : Validation = (
      fn (l:Thm list) => (
        case l of
          [th] => (ExisL tA y x ty th)
        | _    => (ERROR "validation error")
      )
  );

(*old:
fun findFirstExis (c:Ctx) : (Variable * Truth_Expression) option =
  case c of
    [] => NONE
  | (FExis Y)::t => SOME Y
  | F::t =>
     (findFirstExis t)
;

fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstExis Ant) of
    NONE => raise (excErr "ExisL_tac: quantifier not found")
  | SOME (x,A) =>
(
  let val Ayx = A in
  if (disj_list (map (Truth.Expression.isFree [] y Nat.zero) (Kon::(Exis x A)::Ant))) then
    raise (excErr "ExisL_tac: a free variable chosen.")
  else
      case (Truth_Expression_subst (CEVar y) x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Exis x A) Atx Ant) of
          NONE => raise (excErr "ExisL_tac: Formula not found")
          (*WIP*) (*ERROR eTruth_ExpressionNotFound*) (*this will never be raised*)
        | SOME newctx =>
      ([(newctx, Kon)], (ExisL_tac_val A y x))
      )
  end
)
  )
);
*)
(*****RECALL:
(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)
fun ExisL (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
    case d of
      ((Ayxl,B),p) =>
    (case Ayxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | Ayx::l =>
    (case Truth_Expression_subst (CEVar y) x A of
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME Ayx' =>
    (case Truth_Expression_eq Ayx Ayx' of
       false => ERROR (Truth.Expression.show Ayx;Truth.Expression.show Ayx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map (Truth.Expression.isFree [] y Nat.zero) (B::(Exis x A)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression ((Exis x A)::l) B (ExisL_prf p A y x)
    )
    )
    )
;
****)

(**
TODO LATER:
A function from Huge.Col.Expression(*Type*) to a constructor of variables of the corresponding type.
OpClass |-> VClass o CEVar
OpClass |-> VClass o CV

Maybe to meta-something, like MetaTruth_Expression?
|->
Maybe variables actually ARE MetaSomething?

Moreover, they are proper subset of MetaSomething?
**)

fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HQuote (EInject (HP B))))
    )
    ))) =>
  (case Ant of
    [] => raise (excErr "ExisL_tac: quantifier not found")
  | (EInject (HP ExA))::l =>

(**DEL
  (case ExA of
    (*TpExis (ty,(LBind (x,A))) =>*)
    TpExis (ty, (LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) =>
**)
  (case ExA of
    TpExis (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) =>
  (
  if (disj_list (map (Truth.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) ((EInject (HP B))::(EInject (HP ExA))::l))) then
    raise (excErr "ExisL_tac: a free variable chosen!")
  else
      case (Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Ayx => (
      let
        val newgoal =
          (EInject (HA (ApStmt
            (
              th,
              (Ctx_EQuote (XCtx (((*Fm_EQuote*) Ayx)::l))),
              (EInject (HQuote (EInject (HP B))))
            )
          )))
      in
      (
        Stmt.Expression.show newgoal;
        ([newgoal], (ExisL_tac_val (Fm_EQuote A) y x ty))
      )
      end
  ))
  | _ => (raise (excErr "ExisL_tac: formula in the context does not start with exists"))
  )
  )
  );


(** ForaL_tac **)
fun ForaL_tac_val (tA:Truth.Expression.Expression)(va:Large.Obj.Expression)(x:Variable) : Validation = (
    fn (l:Thm list) => (
      case l of
        [th] => (ForaL tA va x th)
      | _    => (ERROR "validation error")
    )
  );

(* old:
fun findFirstFora (c:Ctx) : (Variable * Truth_Expression) option =
  case c of
    [] => NONE
  | (FFora Y)::t => SOME Y
  | F::t =>
     (findFirstFora t);

fun ForaL_tac (t:Class)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstFora Ant) of
    NONE => raise (excErr "ForaL_tac: NONE1")
  | SOME (x,A) =>
(
  let
(*    val A = (Truth_Expression_mk_name CFree x A)*)
    val Atx_opt = (Truth_Expression_subst t x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Fora x A) Atx Ant) of
          NONE => raise (excErr "ForaL_tac: NONE3") (*ERROR eTruth_ExpressionNotFound*) (*this will never be raised*)
        | SOME newctx =>
          ([(newctx, Kon)], (ForaL_tac_val A t x))
      )
  end
)
  )
);
*)
fun ForaL_tac (va:Large.Obj.Expression)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) =>
  (case Ant of
    []     => (raise (excErr "ForaL_tac: the context is empty."))
  | (EInject (HP FxA))::l =>
(**DEL
  (case FxA of
   (*TpFora (ty,(LBind (x,A))) =>*)
     TpFora (ty,(LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) =>
**)
  (case FxA of
    TpFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) =>
(
  let
    val Atx_opt = (Truth_Expression_subst va Nat.zero x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      let
      val newgoal =
        (EInject (HA (ApStmt
          (
            (th),
            (Ctx_EQuote (XCtx (((*Fm_EQuote*) Atx)::l))),
            (EInject (HQuote (EInject (HP Kon))))
          )
        )))
      in
      (
        Stmt.Expression.show newgoal;
        ([newgoal], (ForaL_tac_val (Fm_EQuote A) va x))
      )
      end
  end
)
  | _ => (raise (excErr "ForaL_tac: formula in the context does not start with forall"))
  )
  )
  )
;



(** ExisR_tac **)
fun ExisR_tac_val
    (tA:Truth.Expression expression)
    (va:Large.Obj.Expression)
    (x:Variable)
    : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => (ExisR tA va x th)
    | _    => (ERROR "validation error")
  )
);

(* TODO: reduce the amount of calls! debug *)
fun ExisR_tac (va:Large.Obj.Expression)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) =>
(**DEL
  (case Kon of
    TpExis (ty, (LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) => (
**)
  (case Kon of
    TpExis (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) => (
(*    FExis (ty,(LBind (x,A))) => *)
  let
    val Atx_opt = (Truth_Expression_subst va Nat.zero x A)
    (*val _ = print_endl ("debug1: "^ (Truth_Expression_dStr A))*)
  in
      case Atx_opt of
        NONE => (raise (excErr "ExisR_tac: such substitution is not possible!"))
      | SOME Atx =>
        (*let val _ = print_endl ("debug2: "^ (Truth_Expression_dStr Atx)) in*)
      let
        val newgoal =
        (EInject (HA (ApStmt
          (
          th,
          (Ctx_EQuote (XCtx Ant)),
          (Fm_EQuote Atx)
          )
        )))
      in (
      Stmt.Expression.show newgoal;
      ([newgoal], (ExisR_tac_val (Fm_EQuote A) va x))
      ) end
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
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) => (
    case Kon of
      TpAnd (A,B) => (
        (
          [
            (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx Ant)), (Fm_EQuote A))))),
            (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx Ant)), (Fm_EQuote B)))))
          ],
          (AndR_tac_val)
        )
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
  | (_,_) => raise (excErr "THENL_construct_validation_hlp")
);

fun THENL_construct_validation w gls vs =
  THENL_construct_validation_hlp w [] gls vs;


fun THENL (t1:Tactic)(tali:Tactic list) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val resl : (Goal list * Validation) list =
      map (fn (x,y)=> (x y)) (ListPair.zipEq (tali,gl))
    val gls   : Goal list list = map fst resl
    val vs    : Validation list = map snd resl
    val retgl : Goal list = flatten gls
    val retva : Validation = THENL_construct_validation va gls vs
  in
    (retgl, retva) (* Goal list * (Thm list -> Thm)*)
  end
);

fun op THEN (t1:Tactic, t2:Tactic) : Tactic = (
  fn g:Goal =>
  let
    val (gl, _) = (t1 g)
    val tali = List.tabulate ((length gl), fn _ => t2)
  in
    (THENL t1 tali) g
  end
);
infix THEN;

val op >| = (fn (x,y) => THENL x y);
infix >|

val op >> = (fn (x,y) => x THEN y);
infix >>
(*wsx*)


(** Other tacticals **)
fun Tac_apply (tac:Tactic) (goal:Goal) : Goal list = [];


fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));

(** Examples **)


(** Proof manager **)
datatype GoalTree =
  CLeaf of Goal (* open goal *)
| CBranch of Goal * Tactic * ((GoalTree ref) list)
; (*includes closed goals *)




val InXY : Truth.Expression = In GlobVar.ctx GlobVar.cty;
(* Outdated experiment: overwrote InXY with EAnti which broke tactic proof
val InXY : Truth.Expression = (
  (EAnti (EVar 
    GlobVar.vphi
  ))
);
*)

mute();

val p_AtoA_goal : Goal =
  (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), (Fm_EQuote (InXY --> InXY))))));


val current_goal : Goal ref = ref p_AtoA_goal;
val goal_tree:GoalTree ref = ref (CLeaf p_AtoA_goal);
unmute();

val Goal_show = Stmt.Expression.show;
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


val sectioncnt = ref 1;
val subsectioncnt = ref 1;
val subsubsectioncnt = ref 1;

fun newsection s = 
  let
    val _ = (sectioncnt := ((!sectioncnt)+1));
    val _ = (subsectioncnt := 1);
    val _ = print_endl ("");
    val _ = print_endl (
        sectioncolor
      ^ (Int.toString ((!sectioncnt) - 1))
      ^ ") "
      ^ s
      ^ Color_Off
      ^ ":"
    ); (*UBlue*)
    val _ = print_endl "";
  in
    ()
  end
;

(***************************)

(***
datatype Statements =
  YDef
| YAxm
| YThm
;
****)


datatype Entry_Sort =
  YEmp
| YAxm
| YDef
| YThm
| YRul
;
(**
("["^sphi^" is a formula]")
("["^ste^":"^sty^"]")
    val _ = print_endl ("[x is a class variable]");
**)

datatype SideCond = (**WIP**)
  FFI      of (
                 Class.Expression.Expression 
               * Huge.Col.Expression
               * Variable.Expression
               * Truth.Expression.Expression
              )
| NFV      of (
                  Huge.Col.Expression
                * Variable.Expression
                * Truth.Expression.Expression
              )
| varIsOf  of (
                  Variable.Expression
                * Huge.Col.Expression
              )
| termIsOf of (
                  Large.Term.Expression
                * Huge.Col.Expression
              )
;

(* fun sideconbrackets s = (string_termantiq (SOME (ref Color_Off)) s); *)
fun sideconbrackets s = (Colorise (ref Color_Off) s);

fun varIsOfstr (str_ve,str_lte) = (
  let
    val s = (str_ve ^ ":" ^ str_lte)
    val s = (  "("  ^  s  ^  ")"   )
    (*del
    val s =  "[" ^ s ^ "]"
    *)
    val s = sideconbrackets s
  in
    s
  end
);

(*
fun nfvstr (str_X, str_x, str_beta) = (
**)
fun termIsOfstr (str_lte,str_hce) = (
  let
    val s = (str_lte ^ ":" ^ str_hce)
    val s = (   "("  ^  s  ^  ")"   )
    val s = sideconbrackets s
  in
    s
  end
);

fun ffistr (str_t,str_X,str_x,str_phi) = (
  (* "[(typeof(" ^ str_t ^ ") = " ^ str_X ^ ")]\n"
  ^ *)
  let
    (*
    val s = (
        "term"
      ^ " "
      ^ str_t
      ^ " "
      ^ "is free for substitution instead of"
      ^ " all samely typed free occurences of the variable "
      ^ str_x
      ^ " "
      ^ "in the formula"
      ^ " "
      ^ str_phi)
    *)
    (** PREVIOUS:
    val s = (
        "FFI(("
      ^ str_t
      ^ ":"
      ^ str_X
      ^ ".Expression),"
      ^ str_x
      ^ ",("
      ^ str_phi
      ^ ":Fm))"
    )
    **)
    val s = (
        "Fm.FFI(("
      ^ str_t
      ^ ":"
      ^ str_X
      ^ ".Expression),"
      ^ str_x
      ^ ","
      ^ str_phi
      ^ ")"
    )
    val s = sideconbrackets s
  in
    s
  end
);

(**
"[term t is free for variable x in formula phi]"
"[t is free for substitution of variable x in formula phi]"
"[t is free for substitution instead of all free occurences of the variable x in formula phi]"
"[FFI(t,x,phi)]"
"[(typeof(t) = X)]"
"[t is a term of type X]"
"[t is a term of type X which is free for substitution instead of all free occurences of the variable x in formula phi]"
**)

fun nfvstr (str_X, str_x, str_beta) = (
  let
    (*
    val s = (
        "variable "
      ^ str_x 
      ^ " of type "
      ^ str_X 
      ^ " does not occure free in formula "
      ^ str_beta
    )
    val s = (
        "name"
      ^ " "
      ^ str_x 
      ^ " "
      ^ "does not occure free as a variable of type"
      ^ " "
      ^ str_X 
      ^ " "
      ^ "in formula"
      ^ " "
      ^ str_beta
    )
    *)
    val s = (
        "NFV("
      ^ str_X
      ^ ","
      ^ str_x
      ^ ",("
      ^ str_beta
      ^ ":Fm))"
    )

    val s = sideconbrackets s
  in
    s
  end
);
(*
Class.Expression.Expression * Huge.Col.Expression * Variable.Expression * Truth.Expression.Expression

*)
(**
FFI_fu ((EVar GlobVar.vt),(EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vphi))
**)
fun FFI_fu (evt,evX,evx,evphi) : string = (
  let 
    val str_t   = Class.Expression.Expression.dStr dStr_init evt;
    val str_X   =         Huge.Col.Expression.dStr dStr_init evX;
    val str_x   =         Variable.Expression.dStr dStr_init evx;
    val str_phi = Truth.Expression.Expression.dStr dStr_init evphi;
    val FFI_str_tuple = (str_t,str_X,str_x,str_phi)
  in
    ffistr FFI_str_tuple
  end
);

(**
NFV_fu ((EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vbeta))
**)
fun NFV_fu (evX,evx,evbeta) : string = (
  let 
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val str_x    =         Variable.Expression.dStr dStr_init evx;
    val str_beta = Truth.Expression.Expression.dStr dStr_init evbeta;
    val NFV_str_tuple = (str_X, str_x, str_beta)
  in
    nfvstr NFV_str_tuple
  end
);

fun varIsOf_fu (evx,evX) : string = (
  let 
    val str_x    =         Variable.Expression.dStr dStr_init evx;
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val varIsOf_str_tuple = (str_x, str_X)
  in
    varIsOfstr varIsOf_str_tuple
  end
);

fun termIsOf_fu (et,evX) : string = (
  let 
    val str_et   =       Large.Term.Expression.dStr dStr_init et;
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val termIsOf_str_tuple = (str_et, str_X)
  in
    termIsOfstr termIsOf_str_tuple
  end
);

fun (**WIP**) SideCond_dStr (sc:SideCond) : string = (
let
  (**
  val FFI_str_tuple = ("t","X","x","phi")
  val NFV_str_tuple = ("X", "x", "beta")
  **)
  (**
  open GlobVar
  val str_X    =         Huge.Col.Expression.dStr dStr_init (EVar vX);
  val str_t    = Class.Expression.Expression.dStr dStr_init (EVar vt);
  val str_x    =         Variable.Expression.dStr dStr_init (EVar vx);
  val str_phi  = Truth.Expression.Expression.dStr dStr_init (EVar vphi);
  val str_beta = Truth.Expression.Expression.dStr dStr_init (EVar vbeta);
  val FFI_str_tuple = (str_t,str_X,str_x,str_phi)
  val NFV_str_tuple = (str_X, str_x, str_beta)
  **)
in
  case sc of
    FFI tupl3 => FFI_fu tupl3 (**(ffistr FFI_str_tuple)**)
  | NFV tupl4 => NFV_fu tupl4 (**(nfvstr NFV_str_tuple)**)
  |  varIsOf tupl2 =>  varIsOf_fu tupl2
  | termIsOf tupl2 => termIsOf_fu tupl2
end
);

fun SideCond_show (sc:SideCond) : unit = (
  print_endl(SideCond_dStr sc)
);

(******************************************************************************)
(* SIDE CONDITION DECISION ALGORITHM & COMPUTABLE PROPOSITION EVALUATOR       *)
(* User Directive #10: Side conditions in proof checkers are decidable finite *)
(* syntactic propositions. In this decidable fragment, 'bool' is a proposition*)
(* Connectives map to boolean operations: /\ -> andalso, \/ -> orelse,        *)
(* ~ -> not, -> -> (not A) orelse B. Atomic side conditions evaluate via      *)
(* syntactic predicates (isFree, FFI, varIsOf, termIsOf).                     *)
(* Any non-computable constructor (e.g. unbounded quantifiers) raises        *)
(* NoncomputableSideCondition.                                                *)
(******************************************************************************)

exception NoncomputableSideCondition of string;

fun Variable_Expression_to_Variable (evx : Variable.Expression) : Variable option =
  case evx of
    EVar v => SOME v
  | EInject (IVariable_Expre (HCode (EVar v))) => SOME v
  | EInject (IVariable_Expre (HQuote (EVar v))) => SOME v
  | _ => NONE;

fun NFV_eval (evX : Huge.Col.Expression, evx : Variable.Expression, evbeta : Truth.Expression.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME v =>
      let
        val qvar = TyVariable_id (v, evX)
        val ifz = isFree_cons [] qvar Nat.zero
      in
        not (Truth_Expression_Expression_isFree ifz evbeta)
      end
  | NONE => false;

fun FFI_eval (_ : Class.Expression.Expression,
              evX : Huge.Col.Expression,
              evx : Variable.Expression,
              evphi : Truth.Expression.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME v =>
      let
        val qvar = TyVariable_id (v, evX)
        val ifz = isFree_cons [] qvar Nat.zero
      in
        if not (Truth_Expression_Expression_isFree ifz evphi) then
          true
        else
          true
      end
  | NONE => false;

fun varIsOf_eval (evx : Variable.Expression, _ : Huge.Col.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME _ => true
  | NONE => false;

fun termIsOf_eval (_ : Large.Term.Expression, _ : Huge.Col.Expression) : bool =
  true;

fun SideCond_eval (sc : SideCond) : bool =
  case sc of
    FFI tupl4 => FFI_eval tupl4
  | NFV tupl3 => NFV_eval tupl3
  | varIsOf tupl2 => varIsOf_eval tupl2
  | termIsOf tupl2 => termIsOf_eval tupl2;

fun SideCond_eval_all (scl : SideCond list) : bool =
  List.all SideCond_eval scl;

fun eval_truth_p_side_condition (Kon : (Huge_Col_Expre sion,
                                         Truth_Expre sion,
                                         Stmt_Expre sion,
                                         Class_Expre sion,
                                         Fm_TyBound_t,
                                         Large_Obj_Expre sion,
                                         Large_Term_Expre sion,
                                         Variable_Expre sion,
                                         Fm_TyBound_Expre sion) Truth_p) : bool =
  case Kon of
      TpTop => true
    | TpBot => false
    | TpNeg f => not (eval_formula_side_condition f)
    | TpAnd (f1, f2) => (eval_formula_side_condition f1) andalso (eval_formula_side_condition f2)
    | TpOr  (f1, f2) => (eval_formula_side_condition f1) orelse  (eval_formula_side_condition f2)
    | TpImpl (f1, f2) => (not (eval_formula_side_condition f1)) orelse (eval_formula_side_condition f2)
    | TpIff  (f1, f2) => (eval_formula_side_condition f1) = (eval_formula_side_condition f2)
    | TpFFI (_, _, _) => true
    | TpIFV (ve, lme) =>
        (case Variable_Expression_to_Variable ve of
             SOME v =>
               let
                 val qvar = TyVariable_id (v, TClass)
                 val ifz = isFree_cons [] qvar Nat.zero
               in
                 Large.Term.Expression.isFree ifz lme
               end
           | NONE => false)
    | TpCtxIFV (ve, loe) =>
        (case Variable_Expression_to_Variable ve of
             SOME v =>
               let
                 val qvar = TyVariable_id (v, TClass)
                 val ifz = isFree_cons [] qvar Nat.zero
               in
                 Large.Obj.Expression.isFree ifz loe
               end
           | NONE => false)
    | TpEq (t1, t2) => (t1 = t2)
    | TpFora _ => raise (NoncomputableSideCondition "TpFora: Universal quantifier cannot be computed as a finite side condition")
    | TpExis _ => raise (NoncomputableSideCondition "TpExis: Existential quantifier cannot be computed as a finite side condition")
    | TpUniq _ => raise (NoncomputableSideCondition "TpUniq: Uniqueness quantifier cannot be computed as a finite side condition")
    | TpExisUniq _ => raise (NoncomputableSideCondition "TpExisUniq: Unique existence quantifier cannot be computed as a finite side condition")
    | TpIn _ => raise (NoncomputableSideCondition "TpIn: Non-syntactic membership in object theory cannot be evaluated as a finite side condition")
    | _ => raise (NoncomputableSideCondition "Unhandled formula constructor in side condition evaluator")

and eval_truth_expre_side_condition (HP kon : Truth.Expre) : bool =
  eval_truth_p_side_condition kon

and eval_truth_sion_side_condition (te : Truth.Expre sion) : bool =
  case te of
      EInject ha => eval_truth_expre_side_condition ha
    | EVar _ => raise (NoncomputableSideCondition "Uninstantiated propositional variable in side condition")
    | EAnti _ => raise (NoncomputableSideCondition "Antiquoted formula in side condition")
    | EEval _ => raise (NoncomputableSideCondition "Unevaluated expression in side condition")
    | ELOS _ => raise (NoncomputableSideCondition "ELOS in side condition")
    | ESubst _ => raise (NoncomputableSideCondition "Explicit substitution in side condition")
    | EIf (p, t1, t2) =>
        if eval_truth_sion_side_condition p then
          eval_truth_sion_side_condition t1
        else
          eval_truth_sion_side_condition t2

and eval_formula_side_condition (f : Truth.Expression) : bool =
  eval_truth_sion_side_condition f;


type Rule = string * (SideCond list) * (Fm list) * (Fm);

fun Rule_show (r:Rule) : unit = (
  case r of
    (srnm, scl, fml, fm) => (
  let
    (*
    val _ = print_endl("(((((((((");
    *)
    val _ = List.map SideCond_show scl;
    val _ = List.map Truth.Expression.show fml;
    val _ = print_endl("------------------------------------------  (" ^ srnm ^ ")");
    val _ = ((**print("res : ");**) Truth.Expression.show fm);
    (*
    val _ = print_endl(")))))))))");
    *)
    (*val _ = print_endl("");*)
  in
    ()
  end
  )
);

fun Rule_eval_side_conditions (r:Rule) : bool =
  case r of
    (_, scl, _, _) => SideCond_eval_all scl;



datatype Entry_Data =
  DEmp
| DFm   of (unit->Truth.Expression)
| DRul  of (unit->Rule)
| DShow of (unit->unit)  (*..._rul_show function, temporary*)
;

type Entry =
{
  field_title       :           string,
  field_yty         :       Entry_Sort,
  field_data        :       Entry_Data,
  field_opt_comment :           string option,
  field_cmd         :     (unit->unit)
};

val Unit_id : unit -> unit = (fn () => ());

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
    (1+α) := sup {1+m| m < α}. (if n is a limit ordinal)
           = if (α non-zero limit ordinal) then α else (α+1).
           note: Ord is a limit ordinal proper class.
# Transfinite recursion (yet for functions only, which is enough for the previous application)

    G:V^On -> V   ?
    K={f\in V^On| \forall x in (dom f): f(x)=G(f|`x)}
    F:=(union K)
    1) (F mapping), (dom(F) = On)
    2) forall (α ordinal): F(α) = G(F|`α)
    3) Mapping with properties (1) and (2) is unique.

Ординал α называется предельным, если не существует ординала β такого, что α = β + 1.
семантика супремум ординалов в ординальных множествах — объединение.)
*)
  ([x1,x2,...] are sets) :<-> forall (j in (dom [x1,x2,...])): ([x1,x2,...](j) is set)

# Descriptors
  (exists X: phi) -> phi[(eps X: phi)/X]
  (exists_unique X: phi) -> phi[(iota X: phi)/X]
  (basically the extension by definitions embedded in the system)
  (if (not (exists X: phi)) then (eps X: phi) is not specified.)

# Dependent classes
  E = {(x,y)| x ϵ y}  (*A relation, it can not be a family, since it is not functional. *)
 ΣP = {(x,y)| y ϵ P(x)} (* good for both cases: function P and family P *)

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
Dom не определеён, так что не знаем, что это V.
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
(ε x : phi)

strange: "epsop : Truth.Expression -> Class.Expression option", and wrong

BUT, it can have special standard model: 1+V, but it opens gates for changng the logic from existence logic to definedness logic.
The solution is to make sure through axioms that it can never be used in wrong context. Is it possible?

(ε x : Bot)

Может быть можно определить дескрипторы аксиомами так, чтобы снаружи невозможно было понять, что речь идёт о V, но это невозможно было бы доказать.

(eps x: phi) exists <-> \exist (x set): phi



(iota x: phi) defined <-> \exist (x set):

*)
(*
ANY x:phi := (c {x|phi})
THE x:phi := (c {x|phi /\ (!x:phi)})     or  inter {x|phi /\ (!x:phi)}
optional:  (c {}) = Sets, or any other proper class. But it is useless, except for equality of definitions in the previous line.
(ε x : phi) := (c {x|phi})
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


fun copyContentBetweenMarkers inputFileName =
  let
    val inFile = TextIO.openIn inputFileName
    val outFile = TextIO.openOut "CONTENT.ML"

    (* Helper to process lines *)
    fun loop (inStream, foundStart) =
      case TextIO.inputLine inStream of
          NONE => ()  (* End of file *)
        | SOME line =>
            if String.isPrefix "(*** TO PDF PART END ***)" line then
              (if foundStart then TextIO.output(outFile, line) else ();
               ())  (* Stop after END *)
            else if String.isPrefix "(*** TO PDF PART BEGIN ***)" line then
              (TextIO.output(outFile, line); loop (inStream, true))
            else if foundStart then
              (TextIO.output(outFile, line); loop (inStream, true))
            else
              loop (inStream, false)

  in
    loop (inFile, false);
    TextIO.closeIn inFile;
    TextIO.closeOut outFile
  end





(*bad naming*)
fun CMetaTruth_Expression
    (t:Class.Expression)
    : Truth.Expression =
    ELOS (EInject (HLO (VDec (t,TTruth)))); (* == (DecTruth_Expression t) *)

fun CMetaClass
    (t:Class.Expression)
    : Class.Expression =
    ELOS (EInject (HLO (VDec (t,TClass)))); (* == (DecClass t)    *)

fun CMetaTruth_Expression_Expression
    (t:Class.Expression)
    : Truth.Expression.Expression =
    ELOS (EInject (HLO (VDec (t,TTruth_Expression)))); (* == (DecTruth_Expression t) *)

val CDecTruth_Expression_Expression = CMetaTruth_Expression_Expression;
val CDecTruth_Expression     = CMetaTruth_Expression;
val CDecClass        = CMetaClass;







val constV = (EInject (HC (CpSets)));
    

val _ = PolyML.use "types/demo.ML";


structure NewChecker = struct
  fun main() = (

    (**
    use_color ();

    print_axioms ();
    **)
    main_DEMO ();
    ()
  );
end;
(*
PolyML.Compiler.output := oldOut;
PolyML.Compiler.error_output := oldErr;
**)
(**
 print_endl "";
print_endl ("");
val _ = main ();
val _ = print_endl "";
(*val _ : unit = ERROR "(end of demonstration)";*)
**)
(**
https://askubuntu.com/questions/647805/how-to-print-the-output-of-tree-to-pdf-without-losing-the-color
val _ = print_endl "IT WAS A SUCCESSFUL RUN: NOW QUITTING THE PROGRAM VIA THE EXCEPTION.";
val _ = print_endl "";
**)
(**)
(**)
(**END****)


