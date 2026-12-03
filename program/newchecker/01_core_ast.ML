(**
  program/newchecker/01_core_ast.ML
  Component lines 163..2530 of newchecker architecture.
**)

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
  | ELet _ =>
    (ERROR "liftUpNameExpression: ELet, WIP")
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

  
fun ESubst__sion_dStr (is_let:bool) iae_str dsz (iae,loe,v) = (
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
        (* [WHY] Same printer as binders (withtyp_variable_dStr): a spliced metavariable name
           prints as {|x|} here as in {{|x|} | ...}, so one variable has one form (#8102). *)
        val v_str = withtyp_variable_dStr false NONE (flagoff (mkbound v_dsz)) v
      in
        (*parenf flag*) (
          (*string_termantiq*) (  
              (*Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe*)
            (* [WHY] Explicit substitution e(|t/x|) (ESubst) and the explicit let-binder
               (let x = t in e) (ELet) are different constructs and print differently;
               e[t/x] is reserved for the implicit (metatheoretic) substitution. *)
            if not is_let then
              iae_str
            ^ gZNotationLeftImageBracket
            ^ loe_str
            ^ "/"
            ^ v_str
            ^ gZNotationRightImageBracket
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
        (ESubst__sion_dStr false iae_str orig_dsz (iae,loe,v))
      end
    )
  | ELet (iae,loe,v) => (
      let
        val iae_str = (
          sion_dStr isBinder stoty a_EE_dStr a_Expre_dStr orig_dsz iae
        )
      in
        (ESubst__sion_dStr true iae_str orig_dsz (iae,loe,v))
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
(* [WHY] HCode retired (typetheory.ML); its printer arm is kept as history:
      HCode  (ec:'a_Expression) => (
          "code"
        ^ "("
        ^ (
ae_dStr ((flagoff (innerflagoff dsz)):dStr.state) ec
          )
        ^ ")"
        )
*)
      HQuote (ec:'a_Expression) =>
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

(* Constants (Stage 1b: Class.Expre): *)
val CHc        : Class.Expre = HC Cpc       ;
(* [WHY] D3, docs/decisions.txt "symbol-names": a defined class operator is the generic head
   CpSymbol with an ASCII name; its meaning is its registry definition (06_definitions.ML) and its
   look comes from symbol_notation in libs/notation.ML. Each name is spelled only in this block.
   destCH* recognise a head built here. *)
fun CHSymClass (name : string) (args : Class.Expression list) : Class.Expre =
  HC (CpSymbol (name, false, List.map (fn x => EInject (HLO (VClass x))) args));
fun destCHSymClass (name : string) (h : Class.Expre) : Class.Expression list option =
  case h of
      HC (CpSymbol (n, _, vals)) =>
        if n <> name then NONE
        else List.foldr (fn (EInject (HLO (VClass x)), SOME acc) => SOME (x :: acc) | _ => NONE)
                        (SOME []) vals
    | _ => NONE;
fun destCH1 name h = case destCHSymClass name h of SOME [x] => SOME x | _ => NONE;
fun destCH2 name h = case destCHSymClass name h of SOME [a, b] => SOME (a, b) | _ => NONE;
val CHEmptySet : Class.Expre = CHSymClass "EmptySet" [];
val CHSets : Class.Expre = CHSymClass "Sets" [];
val CHOn : Class.Expre = CHSymClass "On" [];
val CHOmega : Class.Expre = CHSymClass "Omega" [];

(* Functional & Binder symbols (Stage 1b: Class.Expre): *)
(* [WHY] D4 (docs/PLAN_4_BINDERS.md): comprehension, eps and iota carry the same binder payload as
   the quantifiers, a typed variable and a body; an untyped binder is the case of type Class.
   FmClassBound builds that payload from the untyped form (x, body) still used by most callers;
   LBoundOfFm reads it back. *)
fun FmClassBound (LBound_id (LVariable_id x, phi)) : Fm_TyBound_t =
  Fm_TyBound_id (TyBound_id (TyVariable_id (x, TClass), phi));
fun LBoundOfFm (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), phi)) : Fm_TyBound_t) =
  LBound_id (LVariable_id x, phi);

val CHKappa    : Fm_TyBound_t -> Class.Expre = HC o CpKappa;
val CHEps      : Fm_TyBound_t -> Class.Expre = HC o CpEps;
(* D11 option 2: iota is the binder symbol Description, defined by DefDescription *)
val CHIota     : Fm_TyBound_t -> Class.Expre = fn b => HC (CpBinder ("Description", b));
fun CHBinder (name : string) (b : Fm_TyBound_t) : Class.Expre = HC (CpBinder (name, b));
val CHPower : Class.Expression -> Class.Expre = fn x => CHSymClass "Power" [x];
val destCHPower = destCH1 "Power";
val CHDom : Class.Expression -> Class.Expre = fn x => CHSymClass "Dom" [x];
val destCHDom = destCH1 "Dom";
val CHSingleton : Class.Expression -> Class.Expre = fn x => CHSymClass "Singleton" [x];
val destCHSingleton = destCH1 "Singleton";
val CHImage : Class.Expression * Class.Expression -> Class.Expre = fn (a, b) => CHSymClass "Image" [a, b];
val destCHImage = destCH2 "Image";
val CHUPair : Class.Expression * Class.Expression -> Class.Expre = fn (a, b) => CHSymClass "UPair" [a, b];
val destCHUPair = destCH2 "UPair";
val CHOPair : Class.Expression * Class.Expression -> Class.Expre = fn (a, b) => CHSymClass "OPair" [a, b];
val destCHOPair = destCH2 "OPair";
val CHValOf : Class.Expression * Class.Expression -> Class.Expre = fn (a, b) => CHSymClass "ValOf" [a, b];
val destCHValOf = destCH2 "ValOf";
val CHBinInter : Class.Expression * Class.Expression -> Class.Expre = fn (a, b) => CHSymClass "BinInter" [a, b];
val destCHBinInter = destCH2 "BinInter";
val CHBinUnion : Class.Expression * Class.Expression -> Class.Expre = fn (a, b) => CHSymClass "BinUnion" [a, b];
val destCHBinUnion = destCH2 "BinUnion";
val CHInter : Class.Expression -> Class.Expre = fn x => CHSymClass "Inter" [x];
val destCHInter = destCH1 "Inter";
val CHUnion : Class.Expression -> Class.Expre = fn x => CHSymClass "Union" [x];
val destCHUnion = destCH1 "Union";
val CHCard : Class.Expression -> Class.Expre = fn x => CHSymClass "Cardinality" [x];
val destCHCard = destCH1 "Cardinality";
val CHEnc      : Large.Obj.Expression -> Class.Expre = HC o CpEnc;
val CHFV       : Large.Term.Expression -> Class.Expre = HC o CpFV;
val CHCtxFV    : Ctx.Expression -> Class.Expre = HC o CpCtxFV;

(* Constants (Level 1: Class.Expression): *)
val Cc        : Class.Expression = CEInject ( CHc       );
val CEmptySet : Class.Expression = CEInject ( CHEmptySet);
val CSets     : Class.Expression = CEInject ( CHSets    );
val COn       : Class.Expression = CEInject ( CHOn      );
val COmega    : Class.Expression = CEInject ( CHOmega   );

(* Functional & Binder symbols (Level 1: Class.Expression): *)
val CKappa     : Fm_TyBound_t -> Class.Expression = CEInject o CHKappa;
val CEps       : Fm_TyBound_t -> Class.Expression = CEInject o CHEps  ;
val CIota      : Fm_TyBound_t -> Class.Expression = CEInject o CHIota ;
val CPower     : Class.Expression -> Class.Expression = CEInject o CHPower;
val CDom       : Class.Expression -> Class.Expression = CEInject o CHDom;
val CSingleton : Class.Expression -> Class.Expression = CEInject o CHSingleton;
(* [WHY] The class conditional is the polymorphic EIf (CpIf / CHIf retired, typetheory.ML). *)
val CIf        : Truth.Expression * Class.Expression * Class.Expression -> Class.Expression = EIf;
val CImage     : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHImage;
val CUPair     : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHUPair;
val COPair     : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHOPair;
val CValOf     : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHValOf;
val CBinInter  : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHBinInter;
val CBinUnion  : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHBinUnion;
val CInter     : Class.Expression -> Class.Expression = CEInject o CHInter;
val CUnion     : Class.Expression -> Class.Expression = CEInject o CHUnion;
val CCard      : Class.Expression -> Class.Expression = CEInject o CHCard ;
val CEnc       : Large.Obj.Expression -> Class.Expression = CEInject o CHEnc;
val CFV        : Large.Term.Expression -> Class.Expression = CEInject o CHFV;
val CCtxFV     : Ctx.Expression -> Class.Expression = CEInject o CHCtxFV;

(* Canonical type-postfixed Class.Expression constructors:
   Formula: C<Stem>[_<ArgType1>_..._<ArgTypeN>]_Class_Expression *)
val CEmptySet_Class_Expression : Class.Expression = CEmptySet;
val CSets_Class_Expression     : Class.Expression = CSets;
val COn_Class_Expression       : Class.Expression = COn;
val COmega_Class_Expression    : Class.Expression = COmega;
val CPower_Class_Class_Expression     : Class.Expression -> Class.Expression = CPower;
val CDom_Class_Class_Expression       : Class.Expression -> Class.Expression = CDom;
val CSingleton_Class_Class_Expression : Class.Expression -> Class.Expression = CSingleton;
val CInter_Class_Class_Expression     : Class.Expression -> Class.Expression = CInter;
val CUnion_Class_Class_Expression     : Class.Expression -> Class.Expression = CUnion;
val CCard_Class_Class_Expression      : Class.Expression -> Class.Expression = CCard;
val CBinUnion_Class_Class_Class_Expression : Class.Expression * Class.Expression -> Class.Expression = CBinUnion;
val CBinInter_Class_Class_Class_Expression : Class.Expression * Class.Expression -> Class.Expression = CBinInter;
val CUPair_Class_Class_Class_Expression    : Class.Expression * Class.Expression -> Class.Expression = CUPair;
val COPair_Class_Class_Class_Expression    : Class.Expression * Class.Expression -> Class.Expression = COPair;
val CImage_Class_Class_Class_Expression    : Class.Expression * Class.Expression -> Class.Expression = CImage;
val CValOf_Class_Class_Class_Expression    : Class.Expression * Class.Expression -> Class.Expression = CValOf;
val CIf_Truth_Class_Class_Class_Expression : Truth.Expression * Class.Expression * Class.Expression -> Class.Expression = CIf;
val CKappa_FmLBound_Class_Expression       : Fm_TyBound_t -> Class.Expression = CKappa;
val CEps_FmLBound_Class_Expression         : Fm_TyBound_t -> Class.Expression = CEps;
val CIota_FmLBound_Class_Expression        : Fm_TyBound_t -> Class.Expression = CIota;
val CEnc_LargeObj_Class_Expression         : Large.Obj.Expression -> Class.Expression = CEnc;
val CFV_LargeTerm_Class_Expression         : Large.Term.Expression -> Class.Expression = CFV;
val CCtxFV_Ctx_Class_Expression            : Ctx.Expression -> Class.Expression = CCtxFV;

(* Descriptive & conservative-symbol Stage 1a/1b/1c Class.Expression constructors: *)
val CHUnivClass : Class.Expre = CHSets;
val CUnivClass  : Class.Expression = CSets;
val CUnivClass_Class_Expression : Class.Expression = CSets_Class_Expression;

val CHOrdinals : Class.Expre = CHOn;
val COrdinals  : Class.Expression = COn;
val COrdinals_Class_Expression : Class.Expression = COn_Class_Expression;

val CCond  : Truth.Expression * Class.Expression * Class.Expression -> Class.Expression = CIf;
val CCond_Truth_Class_Class_Class_Expression : Truth.Expression * Class.Expression * Class.Expression -> Class.Expression = CIf_Truth_Class_Class_Class_Expression;

val CHZero : Class.Expre = CHEmptySet;
val CZero  : Class.Expression = CEmptySet;
val CZero_Class_Expression : Class.Expression = CEmptySet_Class_Expression;
val CHOne  : Class.Expre = CHSingleton CZero;
val COne   : Class.Expression = CSingleton CZero;
val COne_Class_Expression  : Class.Expression = COne;
val CHTwo  : Class.Expre = CHUPair (CZero, COne);
val CTwo   : Class.Expression = CUPair (CZero, COne);
val CTwo_Class_Expression  : Class.Expression = CTwo;

fun class_expr_to_large_obj (x : Class.Expression) : Large.Obj.Expression =
  EInject (HLO (VClass x));

val CpVStageGraph : (Large.Obj.Expression, Class.Expression, Fm_TyBound_t, Large.Obj.Expression, Truth.Expression, Ctx.Expression, Large.Term.Expression) Class_p =
  CpSymbol ("VStageGraph", false, []);
val CHVStageGraph : Class.Expre = HC CpVStageGraph;
val CVStageGraph  : Class.Expression = CEInject CHVStageGraph;
val CVStageGraph_Class_Expression : Class.Expression = CVStageGraph;

val CpSetRankGraph : (Large.Obj.Expression, Class.Expression, Fm_TyBound_t, Large.Obj.Expression, Truth.Expression, Ctx.Expression, Large.Term.Expression) Class_p =
  CpSymbol ("SetRankGraph", false, []);
val CHSetRankGraph : Class.Expre = HC CpSetRankGraph;
val CSetRankGraph  : Class.Expression = CEInject CHSetRankGraph;
val CSetRankGraph_Class_Expression : Class.Expression = CSetRankGraph;

val CHPr1 : Class.Expression -> Class.Expre =
  fn L => HC (CpSymbol ("pr1", false, [class_expr_to_large_obj L]));
val CPr1 : Class.Expression -> Class.Expression = CEInject o CHPr1;
val CPr1_Class_Class_Expression : Class.Expression -> Class.Expression = CPr1;

val CHPr2 : Class.Expression -> Class.Expre =
  fn L => HC (CpSymbol ("pr2", false, [class_expr_to_large_obj L]));
val CPr2 : Class.Expression -> Class.Expression = CEInject o CHPr2;
val CPr2_Class_Class_Expression : Class.Expression -> Class.Expression = CPr2;

val CHTransfiniteRec : Class.Expression -> Class.Expre =
  fn G => HC (CpSymbol ("TransfiniteRec", false, [class_expr_to_large_obj G]));
val CTransfiniteRec : Class.Expression -> Class.Expression = CEInject o CHTransfiniteRec;
val CTransfiniteRec_Class_Class_Expression : Class.Expression -> Class.Expression = CTransfiniteRec;

val CHVonNeumannStepG : Class.Expression -> Class.Expre =
  fn f => HC (CpSymbol ("VonNeumannStepG", false, [class_expr_to_large_obj f]));
val CVonNeumannStepG : Class.Expression -> Class.Expression = CEInject o CHVonNeumannStepG;
val CVonNeumannStepG_Class_Class_Expression : Class.Expression -> Class.Expression = CVonNeumannStepG;

val CHSigma : Class.Expression -> Class.Expre =
  fn B => HC (CpSymbol ("Sigma", false, [class_expr_to_large_obj B]));
val CSigma : Class.Expression -> Class.Expression = CEInject o CHSigma;
val CSigma_Class_Class_Expression : Class.Expression -> Class.Expression = CSigma;

val CHPi : Class.Expression -> Class.Expre =
  fn B => HC (CpSymbol ("Pi", false, [class_expr_to_large_obj B]));
val CPi : Class.Expression -> Class.Expression = CEInject o CHPi;
val CPi_Class_Class_Expression : Class.Expression -> Class.Expression = CPi;

val CHOPairKuratowski : Class.Expression * Class.Expression -> Class.Expre =
  fn (a, b) => HC (CpSymbol ("opairK", false, [class_expr_to_large_obj a, class_expr_to_large_obj b]));
val COPairKuratowski : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHOPairKuratowski;
val COPairKuratowski_Class_Class_Class_Expression : Class.Expression * Class.Expression -> Class.Expression = COPairKuratowski;

val CHMark : Class.Expression * Class.Expression -> Class.Expre =
  fn (A, n) => HC (CpSymbol ("mark", false, [class_expr_to_large_obj A, class_expr_to_large_obj n]));
val CMark : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHMark;
val CMark_Class_Class_Class_Expression : Class.Expression * Class.Expression -> Class.Expression = CMark;

val CHRestrict : Class.Expression * Class.Expression -> Class.Expre =
  fn (F, A) => HC (CpSymbol ("Restrict", false, [class_expr_to_large_obj F, class_expr_to_large_obj A]));
val CRestrict : Class.Expression * Class.Expression -> Class.Expression = CEInject o CHRestrict;
val CRestrict_Class_Class_Class_Expression : Class.Expression * Class.Expression -> Class.Expression = CRestrict;

val CHSubstVar : Class.Expression * Class.Expression * Class.Expression -> Class.Expre =
  fn (t, x, v) => HC (CpSymbol ("SubstVar", false, [class_expr_to_large_obj t, class_expr_to_large_obj x, class_expr_to_large_obj v]));
val CSubstVar : Class.Expression * Class.Expression * Class.Expression -> Class.Expression = CEInject o CHSubstVar;
val CSubstVar_Class_Class_Class_Class_Expression : Class.Expression * Class.Expression * Class.Expression -> Class.Expression = CSubstVar;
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
