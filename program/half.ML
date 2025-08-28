(** rlwrap poly --use half.ML **)
PolyML.use "libs/000_use_all_libs.ML";

PolyML.Compiler.reportUnreferencedIds := true;
PolyML.Compiler.reportDiscardFunction := true;
PolyML.Compiler.reportDiscardNonUnit  := true;

val eClassSubst  = "Variables in the class are bounded by a quantifier.";
val ePropTermNotFound  = "Formula not found in ctx.";
val eBadSimSubst = "Bad simultaneous substitution.";

val show_tests  = false;
val default_depth = 1000;

fun   mute () = PolyML.print_depth 1;
fun unmute () = PolyML.print_depth default_depth;

val _ = unmute ();

fun print_endl s = print (s^"\n");



(*-----------------------------*)
type ('s, 'a) lens = {
  field_get : 's -> 'a,
  field_set : 'a -> 's -> 's
}


type pp_state =
{
  field_already_quoted   : bool,
  field_already_variable : bool
(*
  field_cur   : Nat.t,
  field_bound : BOUND,
  field_cnt   : int
  field_Value_upp_st : (Value -> string) ref
*)
};

val pp_init : pp_state =
{
  field_already_quoted   = false,
  field_already_variable = false
};


val aqLens : (pp_state, bool) lens = {
  field_get = fn p => #field_already_quoted p,
  field_set = fn new_already_quoted => fn p => {
    (*
    field_cur   = #field_cur   p,
    field_bound = #field_bound p,
    field_cnt   = new_cnt
    *)
    field_already_quoted   = new_already_quoted,
    field_already_variable = #field_already_variable p
  }
}

val avLens : (pp_state, bool) lens = {
  field_get = fn p => #field_already_variable p,
  field_set = fn new_already_variable => fn p => {
    field_already_quoted   = #field_already_quoted p,
    field_already_variable = new_already_variable
  }
}

fun alqu    st = (#field_set aqLens) (true ) st;
fun aqreset st = (#field_set aqLens) (false) st;(*change name*)

fun alva    st = (#field_set avLens) (true ) st;
fun nova    st = (#field_set avLens) (false) st;
(*-----------------------------*)
(* Loading alphabet: *)
PolyML.use "types/PreChar.ML";



(* Preparation for defining lists: *)
datatype ('Char_Expre___sion, 'Char_Expre___erpxE_list_Expre___sion)
  Pre_erpxE_list_Expre =
  HNil
| HCons of ('Char_Expre___sion) * ('Char_Expre___erpxE_list_Expre___sion)
;

(*** Intended type: it is defined later. ***)
(**

datatype 'Char_Expre erpxE_list_Expre =
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_list_Expre sion)
;

type 'Char_Expre erpxE_list_Expre =
  ('Char_Expre sion, 'Char_Expre___erpxE_list_Expre___sion) Pre_erpxE_list_Expre
;

**)

(*-----------------------------*)
(*
Expre |-> T
sion |-> rm
Expression |-> T_rm
*)
(***** OUTDATED
datatype Variable =
  namelvl     of string * nat * (nat option) (* actual variable *)
;


type Variable_Expre = unit; (* todo later *)

fun name s = namelvl (s,Nat.zero,NONE);
val vx = name "x";
*****)
(*

This definition is different from others in the following sense:
constructors "Inject" are used trasparently: it is pretended that the type has all constructors
from the type which is being injected.
It is done in this way, because otherwise with each additional suffix "-Expression" the amount
of constructors would have grown parabolically: k, k+2, k+5, k+8, ... , k + (3m - 1), ... .

The idea is to pretend that code of this program is written a bit differently, without
actually writing lots of duplicating code for every possible amount of the suffix "-Expression".

There is no type xxxExpre in the theory of the proof assistant, it exists only in implementation.
Such invisible types and functions are called "transparent".
There are only simulated types in the theory: xxxExpression, xxxExpressionExpression, ... .

*)
(*
Есть у типа A какие-то конструкторы.
Консттрукторы типа A_Expre -- такие же, только принимают на вход экспрешены.
Осталось к ним только добавить переменные и антиквотации. Для этого есть политип sion.
Канструкторы типа
*)

(*
====
*)
(*
type 'Char_Expre erpxE_list_Expre =
  ('Char_Expre sion, 'Char_Expre erpxE_list_Expre sion) Pre_erpxE_list_Expre
;

type String   = Char_Expre erpxE_list_Expre sion;

type Variable = String Expression;
*)
(*
Variable =
String Expression =
String Expre sion =
(Char_Expre erpxE_list_Expre) sion Expre sion =

(('Char_Expre sion, 'Char_Expre erpxE_list_Expre sion) Pre_erpxE_list_Expre) sion Expre sion

*)
(*
====
*)
(*

String_Expre === 'Char list_Expre  === 'Char_Expre erpxE_list_Expre

*)
(*
type String = Char list;
*)

type 'a List = 'a list; (*todo more?*)
fun List2list l = l;
fun list2List l = l;

type Char_List            = Char List;

datatype String  =
  stri of Char_List
;

fun string2Char_List s = List.map char2Char (String.explode s);
fun Char_List2string l = String.implode (List.map Char2char l);

fun string2String (s         : string) : String = stri (string2Char_List s);
fun String2string ((stri cl) : String) : string = Char_List2string cl      ;


datatype Type =
  YVoid
| YUnit
| YBool
| YNat
| YChar
| YString
(*...*)
| YExpression of Type
| YList       of Type
(*| YFun        of Type*Type (*independent functiions*)*)
| YLBound     of Type
| YTyBound    of Type
;

datatype 'Char_expre erpxE_list_Expre = (*transparent*)
    HNil
  | HCons of ('Char_expre sion) * ('Char_expre erpxE_list_Expre sion)
and
  String_Expre  = (*transparent?*)
    strih of Char_Expre erpxE_list_Expre sion (*transparent?*)
and
(*
  Variable = (*transparent? no*)
    vari  of String_Expre sion (*transparent? no*) (* TODO? fix *)
and
  Variable_Expression = (*transparent*)
    varie of String_Expre sion Expre sion (*transparent*)   (* TODO: fix *)
and (*datatype*)
  Variable_Expre  =
    Hvari  of String_Expre sion Expre sion
*)
  Variable =
    vari  of String
and
  Variable_Expre =
    Hvari of String_Expre sion
and
  'a_expre sion = (** Type that adds variables and delayed computations. **)
(*Variable: (EVar "х") represents (x:'a Expression)*)
    EVar    of Variable
  (*
  ((Char_Expre sion, Char_Expre erpxE_list_Expre sion) Pre_erpxE_list_Expre) sion Expre sion
  *)
  (* aka Variable *)
  (*
  Variable (* Variables for expressions! (not for 'a). *)
  *)
  (* Transparent injection of expressions 'a *)
  | EInject of 'a_expre (* It injects all constants of the type 'a_Expre. *)
  (*Lazy and the rest*)
  | ELazy   of 'a_expre sion Expre sion  (*Antiquote*)
  (* Function-related things *)
  (*| EApp of *)
  (**| EVal    of 'Value**)
and (* The type of semiexpression of the type of expressions of type 'a. *)
(** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_expression Expre = (* this polytype must be a transformation of Expr polytype *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
    HVar    of  Variable_Expre sion
  | HInject of 'a_expression (*Expre sion*) (*transparent?*)
  | HLazy   of 'a_expression Expre sion Expre sion
and (*
     The amount of places reserved for arguments of a instructor is called a "valency".
     A constructor of zero valency is called a "constant constructor".
     An inductive type with only constant constructors is called a "scoped enumeration".
     (It is effectively the same as "enum class" from C++11.)
     It is called just "enumeration" or even "enum" for brevity. 
     If a is an enumeration, then the type a_Expre of primitive expressions of 'a 
     is equivalent to a. So to avoid the repetition of the code,
      the following polytype is introduced.
     The naming of the type variables:
     "'a_enum" means that it is expected to be an enumeration,
     "'a_expression" requires it to be an expression,
     "'a_expre"      requires it to be "semiexpression".     
    *)
  'a_enum Enumeration_Expre =
    numeral of 'a_enum (**) (* Injectit is kinda "H of 'a" *)
(*
and
  'b_Expression Fun =
  | Abs of Variable * Type * 'b_Expression
*)
(* alternative implementation?
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_Expre sion_Expre = (* this polytype must be a transformation of Expr polytype *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
  HVar    of                 Variable_Expre sion
| HInject of            'a_Expre sion (*Expre sion*) (*transparent?*)
| HLazy   of 'a_Expression Expre sion_Expre sion
;
*)
;
(**
Apply the following polytype only on Expressions.
**)
(*
type 'a_Expression Expre =  (Value, a_Expression) gExpre 

-- too bad, since it need Value to be defined or as a parammeter.
Better if EVal appear in "more advanced expression". ViExpression

*)
type 'a_Expression Expression = 'a_Expression Expre sion; (* two steps to make a type of expressions *)

(* Note:
Variable is not just an expression, (partially?) because it is better if it has different printer than it would have if it was an alias for a String_Expression type, which printer would give `<"v">` for EVERY variable.
*)

(*
Maybe introduce a "Enumeration" type, so there is no need in duplication of, e.g. Char and Char_Expre, Digit and Digit_Expre, etc. The enumeration type is just more primite variant of an expression type.)
*)
type Char_Expression = Char_Expre sion;
PolyML.use "types/PreString.ML";



(* TRUE BUT OUTDATED
type Variable_Expression = Variable_Expre sion; (* special case (repeat for every basic type)*)
*)

type   String_Expression =   String_Expre sion;

(*
type Variable_Expre      = Variable Expre; (*??? no!*)
*)


type Variable_Expression = Variable_Expre sion;

(*
TODO:
WHAT: forbid the use of function HInject and type Expre.
 HOW: via Opaque signature
 WHY: the type 'a_Expression must be an expression for real.
*)
fun EQuote (x:'a_Expre sion) : 'a_Expre sion Expression = EInject (HInject x); (*suspicious! -_-*)

fun AList_HInject (A_HInject:'Char -> 'Char_Expre)
(cl: 'Char list) : 'Char_Expre erpxE_list_Expre = (
  case cl of
      []   => HNil
  | he::ta => HCons (
      (EInject (A_HInject he)),
      (EInject ((AList_HInject A_HInject) ta))
    )
);

fun String_HInject      ((stri al):String) : String_Expre =
  strih (EInject (AList_HInject Char_HInject al));

fun StringExpression_EInject (s:String) : String_Expression =
  EInject (String_HInject s); (*unnecessary function?*)


val sx :String       = string2String "x";
val vx :Variable     = vari sx;
(*
val sxh:String_Expre = String_HInject sx;
val vx :Variable     = vari (EInject sxh);

fun name (s:string) : Variable  =
  vari (EInject (String_HInject (string2String s)));

*)
fun name (s:string) : Variable  =
  vari (string2String s);


(*
fun name s = vari (EInject (stri s));
val vx = name "x";

*)

(*
datatype 'Char_Expre erpxE_list_Expre = (*transparent*)
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_list_Expre sion)
and
  String_Expre  = (*transparent*)
  stri of Char_Expre erpxE_list_Expre sion (*transparent*)
;
*)

(* Tests: synonyms of types' names *)
val _ =
  let
    val    EVar_test1 :                  Variable  ->  'a sion        = EVar   ;
    val   ELazy_test1 : ('a_Expre sion Expression) -> ('a_Expre sion) = ELazy  ;
    val   ELazy_test2 : ('a Expre sion Expression) -> ('a Expre sion) = ELazy  ;
    val   ELazy_test3 : ('a Expression Expression) -> ('a Expression) = ELazy  ;
    val EInject_test1 :                  'a_Expre  ->  'a_Expre sion  = EInject;
    val EInject_test2 :                  'a Expre  ->  'a Expression  = EInject;
  in
    ()
  end;

fun sur0 (f:string->string) (pp:pp_state) (g_pp_a:string) : string = (
  let
    val alreadyq : bool = (#field_already_quoted pp)
  in
    if alreadyq then (g_pp_a) else (f (g_pp_a))
  end
);


fun surr (f:string->string) (g_pp:'a->string) (pp:pp_state) (a:'a) : string = (
  let
    val alreadyq : bool = (#field_already_quoted pp)
  in
    if alreadyq then (g_pp a) else (f (g_pp a))
  end
);


fun surroundnew_upp (f:string->string) (g:pp_state->'a->string) (pp:pp_state) (a:'a) : string = (
  let
    val alreadyq : bool = (#field_already_quoted pp)
  in
    if alreadyq then (g pp a) else (f (g pp a))
  end
);

fun condquotenew pp g a = surroundnew_upp string_termquote g pp a;

fun Expression_surround pp g_pp_a = sur0 string_termquote pp g_pp_a;
(* OK
fun surround (f:string->string) (pp:pp_state) (between:string) : string = (
  let
    val alreadyq : bool = (#field_already_quoted pp)
  (*  val between = (sion_upp_hlp gr f (alqu pp:pp_state) w) *)
  in
    if alreadyq then between else (f between)(*("<"^between^">")*)
  end
);


fun condquote pp between = surround string_termquote pp between;
*)

(*
fun condquote222 (pp:pp_state) (between:string) : string = (
let
  val alreadyq : bool = (#field_already_quoted pp)
(*  val between = (sion_upp_hlp gr f (alqu pp:pp_state) w) *)
in
  if alreadyq then between else ("\""^between^"\"")
end
);
*)




(*
list of chars has special printer.
*)
val blank : pp_state -> 'a -> string = (fn _ => (fn _ => "(not yet implemented)"));




(*
    HVar w => "todo later111" (*a variable of a variable*)
  | HInject (stri s) => (Char_list_toString s)
  | HLazy _ => "todo later222"

fun Char_list_upp (:Char_Expre sion) : string =
  case of

*)





type Char_List_Expre      = Char_Expre erpxE_list_Expre;
type Char_List_Expression = Char_List_Expre sion;
(*

'Char list_Expre  === 'Char_Expre erpxE_list_Expre
String_Expre === 'Char list_Expre sion === 'Char_Expre erpxE_list_Expre sion

String_Expre
datatype 'Char_Expre erpxE_list_Expre = (*transparent*)
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_list_Expre sion)
;

*)

(*

and Expression_Expre_upp (*...*)
(ae_upp:(pp_state) -> 'a_Expression -> string)
(pp:pp_state) (aeh:'a_Expression Expre) : string = (*transparent*)
  case aeh of
*)

val general_Char_Expression_upp_ref : (pp_state->(Char_Expre sion)->string) ref =
  ref blank;
fun general_Char_Expression_upp pp ce = !general_Char_Expression_upp_ref pp ce;

val general_Char_Expression_Expression_upp_ref : (pp_state->(Char_Expre sion Expression)->string) ref =
  ref blank;
(*...*)

val special_Char_Expression_upp_ref : (pp_state->(Char_Expre sion)->string) ref =
  ref blank;
fun special_Char_Expression_upp pp ce = !special_Char_Expression_upp_ref pp ce;

val special_Char_Expression_Expression_upp_ref : (pp_state->(Char_Expre sion Expression)->string) ref =
  ref blank;
(*...*)


val general_Char_List_Expression_upp_ref : (pp_state->(Char_List_Expre sion)->string) ref =
  ref blank;
fun general_Char_List_Expression_upp pp ce = !general_Char_List_Expression_upp_ref pp ce;

val general_Char_List_Expression_Expression_upp_ref : (pp_state->(Char_List_Expre sion Expression)->string) ref =
  ref blank;
(*...*)

val special_Char_List_Expression_upp_ref : (pp_state->(Char_List_Expre sion)->string) ref =
  ref blank;
fun special_Char_List_Expression_upp pp ce = !special_Char_List_Expression_upp_ref pp ce;

val special_Char_List_Expression_Expression_upp_ref : (pp_state->(Char_List_Expre sion Expression)->string) ref =
  ref blank;
(*...*)

val String_Expression_upp_ref : ((pp_state)->(String_Expression)->string) ref = ref blank;
fun String_Expression_upp (pp:pp_state) (se:String_Expression) : string =
  !String_Expression_upp_ref pp se;

val String_Expression_Expression_upp_ref : (pp_state->(String_Expression Expression)->string) ref = ref blank;
(*...*)

val Variable_Expression_upp_ref : ((pp_state)->(Variable_Expression)->string) ref = ref blank;
fun Variable_Expression_upp (pp:pp_state) (se:Variable_Expression) : string =
  !Variable_Expression_upp_ref pp se;

val Variable_Expression_Expression_upp_ref : (pp_state->(Variable_Expression Expression)->string) ref = ref blank;
(*...*)

(* Char_List_Expre_upp:
1) It is a prototype for A_List_Expre_upp, not for String_Expre_upp.
2) change _upp to something else later, since it is intended not only for Unicode anymore.
*)
(* GENERAL FUNCTION *)
fun general_Char_List_Expre_upp (pp:pp_state) (clh:Char_Expre erpxE_list_Expre) : string =
(*
Char_List_Expre === (Char_Expre erpxE_list_Expre)
"todo"
*)
  case clh of
    HNil  => "[]"
  | HCons ((ce,ta):(Char_Expre sion) * (Char_Expre erpxE_list_Expre sion)) =>
      (general_Char_Expression_upp (aqreset pp) ce)
      ^"::"^
      (general_Char_List_Expression_upp (alqu pp) ta)
(* this is not good, but works:
      (Char_Expression_upp pp ce)
      ^
      (general_Char_List_Expression_upp (alqu pp) ta)
*)
;
(* SPECIAL FUNCTION FOR THE TYPE STRING *)
fun special_Char_List_Expre_upp (pp:pp_state) (clh:Char_Expre erpxE_list_Expre) : string =
(*
Char_List_Expre === (Char_Expre erpxE_list_Expre)
"todo"
*)
  case clh of
    HNil  => ""
  | HCons ((ce,ta):(Char_Expre sion) * (Char_Expre erpxE_list_Expre sion)) =>
      (special_Char_Expression_upp ((*aqreset!*)alqu pp) ce)
      ^
      (special_Char_List_Expression_upp (alqu pp) ta)
;
(*
val Char_List_Expre_upp = general_Char_List_Expre_upp;
*)
(*
*)
(*FIRST: something different*)
(*fun surr (f:string->string) (g_pp:'a->string) (pp:pp_state) (a:'a) : string = *)

fun Char_upp       (pp:pp_state) (c :Char      ) : string =
  str (Char2char c)
(* good
  surr string_charquote str pp (Char2char c)
*)
;

fun general_Char_Expre_upp (pp:pp_state) (ce:Char_Expre) : string =
  surr string_charquote str pp (Char2char (Char_Expre2Char ce)) (*todo refact*)
(*Char_upp ((aqreset) pp) ce*)
;

fun special_Char_Expre_upp (pp:pp_state) (ce:Char_Expre) : string =
   (str (Char2char (Char_Expre2Char ce)))
(*Char_upp ((aqreset) pp) ce*)
;
(*
fun Char_List_upp (pp:pp_state) (c:Char_List) : string =
  surr string_listquote str pp (Char2char c)
(*   string_charquote (str (Char2char c))*)
;
*)
fun Char_List_upp (pp:pp_state) (cl:Char_List) : string =
  let
    val sl  = (List.map (Char_upp (aqreset pp)) (List2list cl))
    val cct = (String.concatWith ";" sl)
    val ret = (surr string_list (fn x=>x) (aqreset pp) cct) (*???*)
    (*val ret = ("["^cct^"]")*)
  in
    ret
  end
;



(*SECOND: something related*)
(*type String = Char list; is too simple*)

fun String_upp (pp:pp_state) (s:String) : string =
  case s of
    stri cl => (*Char_List2string cl*)
      ("("^(surr string_textquote (Char_List2string) (aqreset pp) cl)^":String)")
(*
      surroundnew_upp string_textquote Char_List_upp (alqu pp) cle  (*wrong!*)
*)
;


fun String_Expre_upp (pp:pp_state) (sh:String_Expre) : string = (*transparent? no? yes or no?*)
  case sh of
    strih cle =>
      (*cond pp*)
      (* ("stri("^( *)  (*sic! stri, not strih. Yes or no? *)
        surroundnew_upp string_textquote special_Char_List_Expression_upp ((*alqu*) pp) cle
      (* )^")") *)

(* OK, but too verbose
  case sh of
    strih cle =>
      (*cond pp*)
      ("stri("^(  (*sic! stri, not strih. Yes or no? *)
        surroundnew_upp string_textquote Char_List_Expre_upp (alqu pp) cle
      )^")")
*)


(* OK
      surround string_termquote pp between
           (Char_List_Expre_upp (alqu pp) cle)
*)
(*
      (Char_List_Expre_upp (alqu pp) cle)
*)
;
(*
  case sh of
    HVar    (ev:Variable_Expression) => Variable_Expression_upp (aqreset pp:pp_state) ev (
  | HInject (ec:'a_Expression (*Expression*)) =>
      (
        ae_upp (pp:pp_state) ec
      )
  | HLazy   (ey:'a_Expression Expression Expression) => "dfghj"
*)
(* String == Char_List
and String_Expre_upp = Char_List
*)
(****DEL
(* todo: make it a reference *)
 String_Expression_upp (pp:pp_state) (se:String_Expression) : string =
(* Imitate the following:
  "String_Expre (!sion_upp_ref)"
*)
  case se of
    EVar w => "todo later111" (*a variable of a variable*)
  | EInject sh => (*condquote222 (pp:pp_state)*) (String_Expre_upp ((*alqu*) pp) sh)
  | ELazy _ => "todo later222"
****)


fun alvafu (pp:pp_state) (st:string) : string =
  (if (#field_already_variable pp) then ("var("^st^")") else st)
;

fun Variable_upp (pp:pp_state) (v:Variable  ) : string = (
  case v of
    (vari (es:String(*_Expression*))) => (
  let
     val st = (*smart_*)(*String_Expression_upp*)String_upp ((*aqreset*) pp) es  (*aqreset here is temporary*)
  in
    (*if (#field_already_variable pp) then ("var("^st^")") else st*)
    st
  end
  )
);

fun Variable_Expre_upp      (pp:pp_state) (_:Variable_Expre          ) : string = "todo later";

(* DELETE
fun Variable_Expression_upp (pp:pp_state) (_:Variable_Expression     ) : string = "todo later";
*)

(*
and Variable_Expression_upp : (pp_state) -> Variable_Expression -> string =
  first_upp Unit_Expression_Expression_upp_ref Unit_Expre_upp;


and Variable_Expression_Expression_upp : (pp_state) -> Unit_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_Expression_upp_ref Unit_Expression_upp;

val _ = Unit_Expression_Expression_upp_ref := Unit_Expression_Expression_upp;

val Unit_Expression_upp : (pp_state) -> Unit_Expression -> string =
  first_upp Unit_Expression_Expression_upp_ref Unit_Expre_upp;


val Unit_Expression_Expression_upp : (pp_state) -> Unit_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_Expression_upp_ref Unit_Expression_upp;

val _ = Unit_Expression_Expression_upp_ref := Unit_Expression_Expression_upp;
*)
(**
When xxxExpre is defined manually, thenn xxxExpression must also be defined manually.
**)
(*
todo?: make expressions store it's type
*)
(* it does nothing!
fun stillva (pp:pp_state) : pp_state =
  if (#field_already_variable pp) then pp else nova pp
;
*)

fun sion_upp(*_hlp*) (*a_upp:'a -> string*)
(a_EE_upp_ref : (pp_state -> ('a_Expre sion Expre sion) -> string) ref )
(a_Expre_upp  : pp_state -> 'a_Expre -> string)
(pp:pp_state) (ae:'a_Expre sion) : string =
(* print <...> not here! *)
  case (ae:'a_Expre sion) of
    EVar    (v:Variable) =>
      (*"var("^*)
      (
      alvafu (pp:pp_state) (
        (Variable_upp ((*aqreset; why alqu*)alqu (alva pp):pp_state) v)
      )
      )
      (*^")"*)(*^":(_)sion" ,":Var)"*)
  | EInject (c:'a_Expre) =>
(* OK
      condquote (pp:pp_state) (a_Expre_upp ((*alqu*)(*aqreset*) pp:pp_state) c)
*)
      ((*condquotenew*) a_Expre_upp ((*alqu*)(*aqreset*)nova pp:pp_state) c)
      (* print <...>, but not here! *)
  | ELazy   (y:'a_Expre sion Expre sion) =>
      (string_termantiq (*"[|"^*)(
    let
(*
      fun a_Expression_upp (**) b = sion_upp_hlp (pp:pp_state) a_Expre_upp b;
      fun a_Expression_Expre_upp (pp:pp_state) q = Expression_Expre_upp a_Expression_upp (pp:pp_state) q;
*)
    in
    (*sion_upp a_Expre_upp (Expre_upp a_Expre_upp) y*)
    (*"(not implemented)"*)
    (
      !a_EE_upp_ref (aqreset (nova pp):pp_state) y
    )
    end
  )^
  (*sion_upp' a_Expre_upp (Expre_upp' ah_upp) y*)
  ""(*^"|]"*))
and Expression_Expre_upp (*...*)
(ae_upp:(pp_state) -> 'a_Expression -> string)
(pp:pp_state) (aeh:'a_Expression Expre) : string = (*transparent*)
(* ("<"^( *)
(Expression_surround (aqreset pp)
(
  case aeh of
    HVar    (ev:Variable_Expression) => Variable_Expression_upp ((*aqreset*)alva pp:pp_state) ev (*sion_upp'' Variable_upp Variable_Expre_upp ev*)
  | HInject (ec:'a_Expression (*Expression*)) =>
      (
      let
        (*fun q x = sion_upp (Expression_Expre_upp ae_upp) x*)
        fun f x = x
      in
        (*""*)
        ae_upp ((*aqreset*)(*alqu*)(nova pp):pp_state) ec
      (*
        (sion_upp'' ae_upp(*remove*) (Expression_Expre_upp ae_upp) ec)   (*TODO*)
      *)
      end
      )
  | HLazy   (ey:'a_Expression Expression Expression) =>
let
  fun ah_upp (pp:pp_state) (ah:'a_Expression Expre) : string = Expression_Expre_upp ae_upp (aqreset (nova pp):pp_state) aeh
  (*
  fun ae_upp (ae:'a_Expre sion) = (sion_upp'' a_upp ah_upp) ae
  *)
in
  ""(*sion_upp'' ae_upp (Expre_upp'' aeh_upp)  ey*)
end
))
(* )^">") *)
(*
and sion_upp gr f (pp:pp_state) w =
let
  val alreadyq : bool = (#field_already_quoted pp)
  val between = (sion_upp_hlp gr f (alqu pp:pp_state) w)
in
  if alreadyq then between else ("<"^between^">")
end
*)

val _ : unit =
  (
  (general_Char_Expression_upp_ref : ((pp_state) -> (Char_Expre sion) -> string) ref)
  :=
  (sion_upp general_Char_Expression_Expression_upp_ref general_Char_Expre_upp)
  );

val _ : unit =
  (
  (special_Char_Expression_upp_ref : ((pp_state) -> (Char_Expre sion) -> string) ref)
  :=
  (sion_upp special_Char_Expression_Expression_upp_ref special_Char_Expre_upp)
  );

val _ : unit =
  (
  (general_Char_List_Expression_upp_ref : ((pp_state) -> (Char_List_Expre sion) -> string) ref)
  :=
  (sion_upp general_Char_List_Expression_Expression_upp_ref general_Char_List_Expre_upp)
  );

val _ : unit =
  (
  (special_Char_List_Expression_upp_ref : ((pp_state) -> (Char_List_Expre sion) -> string) ref)
  :=
  (sion_upp special_Char_List_Expression_Expression_upp_ref special_Char_List_Expre_upp)
  );

val _ : unit =
  (
  (String_Expression_upp_ref : ((pp_state) -> (String_Expre sion) -> string) ref)
  :=
  (sion_upp String_Expression_Expression_upp_ref String_Expre_upp)
  );

val _ : unit =
  (
  (Variable_Expression_upp_ref : ((pp_state) -> (Variable_Expre sion) -> string) ref)
  :=
  (sion_upp Variable_Expression_Expression_upp_ref Variable_Expre_upp)
  );

(*
TODO: later add somehow the functions with "(():unit)" as an argument, so the reference is always the fully developed one.
*)


(*
and (*?*)
  Expression_Expre_qupp a1 = (fn s => ("<"^(s)^">")) o (Expression_Expre_upp a1 (pp:pp_state))
*)

(* There is no need in the following:
fun Expression_Expression_upp ? ? ? = ... ;
*)


(* (a_EE_upp_ref : ('a_Expre sion Expre sion -> string) ref ) *)
fun  first_upp g a_Expre_upp (pp:pp_state) ea = sion_upp g           a_Expre_upp (pp:pp_state) ea;
fun higher_upp XEER  XE = sion_upp XEER (Expression_Expre_upp XE);



val _ = print_endl ("----");
val _ = print_endl (Variable_upp pp_init vx);
val _ = print_endl ("----");

(*-----------------------------*)
(*PolyML.use "types/Char.ML";*)
(*PolyML.use "types/List.ML";*)

(*
type Char_Expression = Char_Expre sion;
*)

PolyML.use "types/Void.ML";
PolyML.use "types/Unit.ML";
PolyML.use "types/Bool.ML";
PolyML.use "types/Nat.ML";




(*-----------------------------*)



type LVariable = Variable;

datatype 'at LBound =
    LBind of LVariable * 'at
;


val    EEAsterisk = EQuote    EAsterisk;
val   EEEAsterisk = EQuote   EEAsterisk;
val  EEEEAsterisk = EQuote  EEEAsterisk;
(*
val as0:Value =                    VUnit ( Asterisk)  ;
val as1:Value = VInject (EInject (HVUnit (EAsterisk)));
*)


(* Examples: *)
val nZero : Nat = Zero;
(*
Def.: nZero is zero, a natural number. *)
(**
A variable is not a number.
There are variables of type Nat, but they are not natural numbers themselves.
%There are
%For any type
**)
val enZero : Nat_Expression = EInject HZero;
(*
Def.: enZero is "0" (or <0> in my notation), a term of natural numbers.
Prop.: enZero is constant. (The word "constant" here is adjective)
I.e. it's valuation under assignment doesn't depend on assignment of values to variables.
It is so, because it has no variables.
*)
val enm : Nat_Expression = EVar (name "abc");


(*  <tests> *)


val       EEZero = EQuote       EZero;

val _ = meta_test "print (Nat_Expression_upp pp_init en1plus2)";
val _ = meta_test "print (Nat_Expression_upp pp_init EZero)";
val _ = meta_test "print (Nat_Expression_Expression_upp pp_init EEZero)";

PolyML.print_depth 1;
val      REEZero = ELazy       EEZero;
val     EREEZero = EQuote     REEZero;
val    REREEZero = ELazy     EREEZero;
val   EREREEZero = EQuote   REREEZero;
val  REREREEZero = ELazy   EREREEZero;
val EREREREEZero = EQuote REREREEZero;
PolyML.print_depth default_depth;



val    EEAsterisk = EQuote    EAsterisk;
val   REEAsterisk = ELazy    EEAsterisk;
val  EREEAsterisk = EQuote  REEAsterisk;
val REREEAsterisk = ELazy  EREEAsterisk;



val _ = meta_test "print (Nat_Expression_upp pp_init REEZero)";
val _ = meta_test "print (Nat_Expression_upp pp_init REREREEZero)";
val _ = meta_test "print (Nat_Expression_Expression_upp pp_init EREREREEZero)";

val _ = meta_test "print (Unit_Expression_upp pp_init EAsterisk)";
val _ = meta_test "print (Unit_Expression_Expression_upp pp_init EEAsterisk)";
val _ = meta_test "print (Unit_Expression_upp pp_init REREEAsterisk)";
(* </tests> *)

(*
About "type Nat_Expression = Nat_Expre sion;"
Note: (* quote marks use is enforced here for the readability *)
Use only the type named "Nat_Expression" for natural number expressionns.
Do _not_ use the type named "Nat Expression" for that.
The polytype Expression expects a parameter which is an expression.
For any type "'aExpr" the type "'a_Expre  Expression".
The polytype named "Expression" contains not all expressions:
it contains only expressions of expressions.
Moreover, Expr
*)




val _ = meta_test "print (Nat_Expression_upp pp_init enZero)";
val _ = meta_test "print (Nat_Expression_upp pp_init enm)";
val _ = meta_test "print (Nat_Expression_upp pp_init en1plus2)";

val _ = meta_test "print (Nat_Expression_upp pp_init uio)";

val s1 = string2String "qwertyuiop";
val _ = meta_test "print (String_upp pp_init s1)";

fun String2Char_List (s:String) : Char_List =
  case s of
    stri cl => cl
;

fun Char_List2String (cl:Char_List) : String = stri cl;

(*
datatype 'Char_Expre erpxE_list_Expre = (*transparent*)
    HNil
  | HCons of ('Char_Expre sion) * ('Char_Expre erpxE_list_Expre sion)

*)
(* todo: generalise it *)
fun Char_List2Char_List_Expre (cl:Char_List) : Char_List_Expre =
  case cl of
    []     => HNil
  | he::ta => HCons (EInject (Char2Char_Expre he), EInject (Char_List2Char_List_Expre ta))
;

fun String2String_Expre (s:String) : String_Expre =
  case s of
    stri cl => strih (EInject (Char_List2Char_List_Expre cl))
;


val  lc1 : Char_List            = String2Char_List s1;
PolyML.print_depth 1;
val hlc1 : Char_List_Expre      = Char_List2Char_List_Expre lc1;
val elc1 : Char_List_Expre sion = EInject hlc1;
PolyML.print_depth default_depth;
(*
val ecl1 = EInject (HInject lc1);
*)
val _ = meta_test "print (general_Char_List_Expression_upp pp_init elc1)";

(* todo
val es1 = EInject (HInject s1);
*)
PolyML.print_depth 1;
val hs1 = String2String_Expre s1;
val es1 = EInject hs1;
PolyML.print_depth default_depth;

val _   = meta_test "print (String_Expression_upp pp_init es1)";



(*
Def.: enm is "m", also a term of natural numbers.
Prop.: enm is variable. (The word "variable" here is adjective.)
*)

(*
 Zero is a number
HZero is a symbol of a number
EZero is a term of a number
*)

(*-----------------------------*)

(*-----------------------------*)

fun main_DEMO() = ();

fun main() = (
  (*use_color();*)
  (*main_DEMO ();*)

  ()
);

