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
  field_Value_dstr_st : (Value -> string) ref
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

PolyML.use "types/typetheory.ML";
(*
type Variable = qVariable;
*)

fun AList_HInject (A_HInject:'Char -> 'Char_Expre)
(cl: 'Char list) : 'Char_Expre erpxE_List_Expre = (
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
datatype 'Char_Expre erpxE_List_Expre = (*transparent*)
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_List_Expre sion)
and
  String_Expre  = (*transparent*)
  stri of Char_Expre erpxE_List_Expre sion (*transparent*)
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


fun surroundnew_dstr (f:string->string) (g:pp_state->'a->string) (pp:pp_state) (a:'a) : string = (
  let
    val alreadyq : bool = (#field_already_quoted pp)
  in
    if alreadyq then (g pp a) else (f (g pp a))
  end
);

fun condquotenew pp g a = surroundnew_dstr string_termquote g pp a;

fun Expression_surround pp g_pp_a = sur0 string_termquote pp g_pp_a;
(* OK
fun surround (f:string->string) (pp:pp_state) (between:string) : string = (
  let
    val alreadyq : bool = (#field_already_quoted pp)
  (*  val between = (sion_dstr_hlp gr f (alqu pp:pp_state) w) *)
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
(*  val between = (sion_dstr_hlp gr f (alqu pp:pp_state) w) *)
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

fun Char_list_dstr (:Char_Expre sion) : string =
  case of

*)





type Char_List_Expre      = Char_Expre erpxE_List_Expre;
type Char_List_Expression = Char_List_Expre sion;
(*

'Char list_Expre  === 'Char_Expre erpxE_List_Expre
String_Expre === 'Char list_Expre sion === 'Char_Expre erpxE_List_Expre sion

String_Expre
datatype 'Char_Expre erpxE_List_Expre = (*transparent*)
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_List_Expre sion)
;

*)

(*

and Expression_Expre_dstr (*...*)
(ae_dstr:(pp_state) -> 'a_Expression -> string)
(pp:pp_state) (aeh:'a_Expression Expre) : string = (*transparent*)
  case aeh of
*)

val general_Char_Expression_dstr_ref : (pp_state->(Char_Expre sion)->string) ref =
  ref blank;
fun general_Char_Expression_dstr pp ce = !general_Char_Expression_dstr_ref pp ce;

val general_Char_Expression_Expression_dstr_ref : (pp_state->(Char_Expre sion Expression)->string) ref =
  ref blank;
(*...*)

val special_Char_Expression_dstr_ref : (pp_state->(Char_Expre sion)->string) ref =
  ref blank;
fun special_Char_Expression_dstr pp ce = !special_Char_Expression_dstr_ref pp ce;

val special_Char_Expression_Expression_dstr_ref : (pp_state->(Char_Expre sion Expression)->string) ref =
  ref blank;
(*...*)


val general_Char_List_Expression_dstr_ref : (pp_state->(Char_List_Expre sion)->string) ref =
  ref blank;
fun general_Char_List_Expression_dstr pp ce = !general_Char_List_Expression_dstr_ref pp ce;

val general_Char_List_Expression_Expression_dstr_ref : (pp_state->(Char_List_Expre sion Expression)->string) ref =
  ref blank;
(*...*)

val special_Char_List_Expression_dstr_ref : (pp_state->(Char_List_Expre sion)->string) ref =
  ref blank;
fun special_Char_List_Expression_dstr pp ce = !special_Char_List_Expression_dstr_ref pp ce;

val special_Char_List_Expression_Expression_dstr_ref : (pp_state->(Char_List_Expre sion Expression)->string) ref =
  ref blank;
(*...*)

val String_Expression_dstr_ref : ((pp_state)->(String_Expression)->string) ref = ref blank;
fun String_Expression_dstr (pp:pp_state) (se:String_Expression) : string =
  !String_Expression_dstr_ref pp se;

val String_Expression_Expression_dstr_ref : (pp_state->(String_Expression Expression)->string) ref = ref blank;
(*...*)

val Variable_Expression_dstr_ref : ((pp_state)->(Variable_Expression)->string) ref = ref blank;
fun Variable_Expression_dstr (pp:pp_state) (se:Variable_Expression) : string =
  !Variable_Expression_dstr_ref pp se;

val Variable_Expression_Expression_dstr_ref : (pp_state->(Variable_Expression Expression)->string) ref = ref blank;
(*...*)

(* Char_List_Expre_dstr:
1) It is a prototype for A_List_Expre_dstr, not for String_Expre_dstr.
2) change _dstr to something else later, since it is intended not only for Unicode anymore.
*)
(* GENERAL FUNCTION *)
fun general_Char_List_Expre_dstr (pp:pp_state) (clh:Char_Expre erpxE_List_Expre) : string =
(*
Char_List_Expre === (Char_Expre erpxE_List_Expre)
"todo"
*)
  case clh of
    HNil  => "[]"
  | HCons ((ce,ta):(Char_Expre sion) * (Char_Expre erpxE_List_Expre sion)) =>
      (general_Char_Expression_dstr (aqreset pp) ce)
      ^"::"^
      (general_Char_List_Expression_dstr (alqu pp) ta)
(* this is not good, but works:
      (Char_Expression_dstr pp ce)
      ^
      (general_Char_List_Expression_dstr (alqu pp) ta)
*)
;
(* SPECIAL FUNCTION FOR THE TYPE STRING *)
fun special_Char_List_Expre_dstr (pp:pp_state) (clh:Char_Expre erpxE_List_Expre) : string =
(*
Char_List_Expre === (Char_Expre erpxE_List_Expre)
"todo"
*)
  case clh of
    HNil  => ""
  | HCons ((ce,ta):(Char_Expre sion) * (Char_Expre erpxE_List_Expre sion)) =>
      (special_Char_Expression_dstr ((*aqreset!*)alqu pp) ce)
      ^
      (special_Char_List_Expression_dstr (alqu pp) ta)
;
(*
val Char_List_Expre_dstr = general_Char_List_Expre_dstr;
*)
(*
*)
(*FIRST: something different*)
(*fun surr (f:string->string) (g_pp:'a->string) (pp:pp_state) (a:'a) : string = *)

fun Char_dstr       (pp:pp_state) (c :Char      ) : string =
  str (Char2char c)
(* good
  surr string_charquote str pp (Char2char c)
*)
;

fun general_Char_Expre_dstr (pp:pp_state) (ce:Char_Expre) : string =
  surr string_charquote str pp (Char2char (Char_Expre2Char ce)) (*todo refact*)
(*Char_dstr ((aqreset) pp) ce*)
;

fun special_Char_Expre_dstr (pp:pp_state) (ce:Char_Expre) : string =
   (str (Char2char (Char_Expre2Char ce)))
(*Char_dstr ((aqreset) pp) ce*)
;
(*
fun Char_List_dstr (pp:pp_state) (c:Char_List) : string =
  surr string_listquote str pp (Char2char c)
(*   string_charquote (str (Char2char c))*)
;
*)
fun Char_List_dstr (pp:pp_state) (cl:Char_List) : string =
  let
    val sl  = (List.map (Char_dstr (aqreset pp)) (List2list cl))
    val cct = (String.concatWith ";" sl)
    val ret = (surr string_list (fn x=>x) (aqreset pp) cct) (*???*)
    (*val ret = ("["^cct^"]")*)
  in
    ret
  end
;



(*SECOND: something related*)
(*type String = Char list; is too simple*)

fun String_dstr (pp:pp_state) (s:String) : string =
  case s of
    stri cl => (*Char_List2string cl*)
      ("("^(surr string_textquote (Char_List2string) (aqreset pp) cl)^":String)")
(*
      surroundnew_dstr string_textquote Char_List_dstr (alqu pp) cle  (*wrong!*)
*)
;


fun String_Expre_dstr (pp:pp_state) (sh:String_Expre) : string = (*transparent? no? yes or no?*)
  case sh of
    strih cle =>
      (*cond pp*)
      (* ("stri("^( *)  (*sic! stri, not strih. Yes or no? *)
        surroundnew_dstr string_textquote special_Char_List_Expression_dstr ((*alqu*) pp) cle
      (* )^")") *)

(* OK, but too verbose
  case sh of
    strih cle =>
      (*cond pp*)
      ("stri("^(  (*sic! stri, not strih. Yes or no? *)
        surroundnew_dstr string_textquote Char_List_Expre_dstr (alqu pp) cle
      )^")")
*)


(* OK
      surround string_termquote pp between
           (Char_List_Expre_dstr (alqu pp) cle)
*)
(*
      (Char_List_Expre_dstr (alqu pp) cle)
*)
;
(*
  case sh of
    HVar    (ev:Variable_Expression) => Variable_Expression_dstr (aqreset pp:pp_state) ev (
  | HInject (ec:'a_Expression (*Expression*)) =>
      (
        ae_dstr (pp:pp_state) ec
      )
  | HLazy   (ey:'a_Expression Expression Expression) => "dfghj"
*)
(* String == Char_List
and String_Expre_dstr = Char_List
*)
(****DEL
(* todo: make it a reference *)
 String_Expression_dstr (pp:pp_state) (se:String_Expression) : string =
(* Imitate the following:
  "String_Expre (!sion_dstr_ref)"
*)
  case se of
    EVar w => "todo later111" (*a variable of a variable*)
  | EInject sh => (*condquote222 (pp:pp_state)*) (String_Expre_dstr ((*alqu*) pp) sh)
  | ELazy _ => "todo later222"
****)


fun alvafu (pp:pp_state) (st:string) : string =
  (if (#field_already_variable pp) then ("var("^st^")") else st)
;

fun Variable_dstr (pp:pp_state) (v:Variable  ) : string = (
  case v of
    (vari (es:String(*_Expression*))) => (
  let
     val st = (*smart_*)(*String_Expression_dstr*)String_dstr ((*aqreset*) pp) es  (*aqreset here is temporary*)
  in
    (*if (#field_already_variable pp) then ("var("^st^")") else st*)
    st
  end
  )
);

fun Variable_Expre_dstr      (pp:pp_state) (_:Variable_Expre          ) : string = "todo later";

(* DELETE
fun Variable_Expression_dstr (pp:pp_state) (_:Variable_Expression     ) : string = "todo later";
*)

(*
and Variable_Expression_dstr : (pp_state) -> Variable_Expression -> string =
  first_dstr Unit_Expression_Expression_dstr_ref Unit_Expre_dstr;


and Variable_Expression_Expression_dstr : (pp_state) -> Unit_Expression_Expression -> string =
  higher_dstr Unit_Expression_Expression_Expression_dstr_ref Unit_Expression_dstr;

val _ = Unit_Expression_Expression_dstr_ref := Unit_Expression_Expression_dstr;

val Unit_Expression_dstr : (pp_state) -> Unit_Expression -> string =
  first_dstr Unit_Expression_Expression_dstr_ref Unit_Expre_dstr;


val Unit_Expression_Expression_dstr : (pp_state) -> Unit_Expression_Expression -> string =
  higher_dstr Unit_Expression_Expression_Expression_dstr_ref Unit_Expression_dstr;

val _ = Unit_Expression_Expression_dstr_ref := Unit_Expression_Expression_dstr;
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

fun sion_dstr(*_hlp*) (*a_dstr:'a -> string*)
(a_EE_dstr_ref : (pp_state -> ('a_Expre sion Expre sion) -> string) ref )
(a_Expre_dstr  : pp_state -> 'a_Expre -> string)
(pp:pp_state) (ae:'a_Expre sion) : string =
(* print <...> not here! *)
  case (ae:'a_Expre sion) of
    EVar    (v:Variable) =>
      (*"var("^*)
      (
      alvafu (pp:pp_state) (
        (Variable_dstr ((*aqreset; why alqu*)alqu (alva pp):pp_state) v)
      )
      )
      (*^")"*)(*^":(_)sion" ,":Var)"*)
  | EInject (c:'a_Expre) =>
(* OK
      condquote (pp:pp_state) (a_Expre_dstr ((*alqu*)(*aqreset*) pp:pp_state) c)
*)
      ((*condquotenew*) a_Expre_dstr ((*alqu*)(*aqreset*)nova pp:pp_state) c)
      (* print <...>, but not here! *)
  | ELazy   (y:'a_Expre sion Expre sion) =>
      (string_termantiq (*"[|"^*)(
    let
(*
      fun a_Expression_dstr (**) b = sion_dstr_hlp (pp:pp_state) a_Expre_dstr b;
      fun a_Expression_Expre_dstr (pp:pp_state) q = Expression_Expre_dstr a_Expression_dstr (pp:pp_state) q;
*)
    in
    (*sion_dstr a_Expre_dstr (Expre_dstr a_Expre_dstr) y*)
    (*"(not implemented)"*)
    (
      !a_EE_dstr_ref (aqreset (nova pp):pp_state) y
    )
    end
  )^
  (*sion_dstr' a_Expre_dstr (Expre_dstr' ah_dstr) y*)
  ""(*^"|]"*))
and Expression_Expre_dstr (*...*)
(ae_dstr:(pp_state) -> 'a_Expression -> string)
(pp:pp_state) (aeh:'a_Expression Expre) : string = (*transparent*)
(* ("<"^( *)
(Expression_surround (aqreset pp)
(
  case aeh of
    HVar    (ev:Variable_Expression) => Variable_Expression_dstr ((*aqreset*)alva pp:pp_state) ev (*sion_dstr'' Variable_dstr Variable_Expre_dstr ev*)
  | HInject (ec:'a_Expression (*Expression*)) =>
      (
      let
        (*fun q x = sion_dstr (Expression_Expre_dstr ae_dstr) x*)
        fun f x = x
      in
        (*""*)
        ae_dstr ((*aqreset*)(*alqu*)(nova pp):pp_state) ec
      (*
        (sion_dstr'' ae_dstr(*remove*) (Expression_Expre_dstr ae_dstr) ec)   (*TODO*)
      *)
      end
      )
  | HLazy   (ey:'a_Expression Expression Expression) =>
let
  fun ah_dstr (pp:pp_state) (ah:'a_Expression Expre) : string = Expression_Expre_dstr ae_dstr (aqreset (nova pp):pp_state) aeh
  (*
  fun ae_dstr (ae:'a_Expre sion) = (sion_dstr'' a_dstr ah_dstr) ae
  *)
in
  ""(*sion_dstr'' ae_dstr (Expre_dstr'' aeh_dstr)  ey*)
end
))
(* )^">") *)
(*
and sion_dstr gr f (pp:pp_state) w =
let
  val alreadyq : bool = (#field_already_quoted pp)
  val between = (sion_dstr_hlp gr f (alqu pp:pp_state) w)
in
  if alreadyq then between else ("<"^between^">")
end
*)

val _ : unit =
  (
  (general_Char_Expression_dstr_ref : ((pp_state) -> (Char_Expre sion) -> string) ref)
  :=
  (sion_dstr general_Char_Expression_Expression_dstr_ref general_Char_Expre_dstr)
  );

val _ : unit =
  (
  (special_Char_Expression_dstr_ref : ((pp_state) -> (Char_Expre sion) -> string) ref)
  :=
  (sion_dstr special_Char_Expression_Expression_dstr_ref special_Char_Expre_dstr)
  );

val _ : unit =
  (
  (general_Char_List_Expression_dstr_ref : ((pp_state) -> (Char_List_Expre sion) -> string) ref)
  :=
  (sion_dstr general_Char_List_Expression_Expression_dstr_ref general_Char_List_Expre_dstr)
  );

val _ : unit =
  (
  (special_Char_List_Expression_dstr_ref : ((pp_state) -> (Char_List_Expre sion) -> string) ref)
  :=
  (sion_dstr special_Char_List_Expression_Expression_dstr_ref special_Char_List_Expre_dstr)
  );

val _ : unit =
  (
  (String_Expression_dstr_ref : ((pp_state) -> (String_Expre sion) -> string) ref)
  :=
  (sion_dstr String_Expression_Expression_dstr_ref String_Expre_dstr)
  );

val _ : unit =
  (
  (Variable_Expression_dstr_ref : ((pp_state) -> (Variable_Expre sion) -> string) ref)
  :=
  (sion_dstr Variable_Expression_Expression_dstr_ref Variable_Expre_dstr)
  );

(*
TODO: later add somehow the functions with "(():unit)" as an argument, so the reference is always the fully developed one.
*)


(*
and (*?*)
  Expression_Expre_qupp a1 = (fn s => ("<"^(s)^">")) o (Expression_Expre_dstr a1 (pp:pp_state))
*)

(* There is no need in the following:
fun Expression_Expression_dstr ? ? ? = ... ;
*)


(* (a_EE_dstr_ref : ('a_Expre sion Expre sion -> string) ref ) *)
fun  first_dstr g a_Expre_dstr (pp:pp_state) ea = sion_dstr g           a_Expre_dstr (pp:pp_state) ea;
fun higher_dstr XEER  XE = sion_dstr XEER (Expression_Expre_dstr XE);



val _ = print_endl ("----");
val _ = print_endl (Variable_dstr pp_init vx);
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

val _ = meta_test "print (Nat_Expression_dstr pp_init en1plus2)";
val _ = meta_test "print (Nat_Expression_dstr pp_init EZero)";
val _ = meta_test "print (Nat_Expression_Expression_dstr pp_init EEZero)";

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



val _ = meta_test "print (Nat_Expression_dstr pp_init REEZero)";
val _ = meta_test "print (Nat_Expression_dstr pp_init REREREEZero)";
val _ = meta_test "print (Nat_Expression_Expression_dstr pp_init EREREREEZero)";

val _ = meta_test "print (Unit_Expression_dstr pp_init EAsterisk)";
val _ = meta_test "print (Unit_Expression_Expression_dstr pp_init EEAsterisk)";
val _ = meta_test "print (Unit_Expression_dstr pp_init REREEAsterisk)";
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




val _ = meta_test "print (Nat_Expression_dstr pp_init enZero)";
val _ = meta_test "print (Nat_Expression_dstr pp_init enm)";
val _ = meta_test "print (Nat_Expression_dstr pp_init en1plus2)";

val _ = meta_test "print (Nat_Expression_dstr pp_init uio)";

val s1 = string2String "qwertyuiop";
val _ = meta_test "print (String_dstr pp_init s1)";

fun String2Char_List (s:String) : Char_List =
  case s of
    stri cl => cl
;

fun Char_List2String (cl:Char_List) : String = stri cl;

(*
datatype 'Char_Expre erpxE_List_Expre = (*transparent*)
    HNil
  | HCons of ('Char_Expre sion) * ('Char_Expre erpxE_List_Expre sion)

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
val _ = meta_test "print (general_Char_List_Expression_dstr pp_init elc1)";

(* todo
val es1 = EInject (HInject s1);
*)
PolyML.print_depth 1;
val hs1 = String2String_Expre s1;
val es1 = EInject hs1;
PolyML.print_depth default_depth;

val _   = meta_test "print (String_Expression_dstr pp_init es1)";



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

