(** this works for quotable types: **)
(*
datatype 'a Term =
  EVar       of Variable (* variables for terms, like x t phi *)
| EQuote     of 'a
| EAntiquote of 'a Term Term
;
datatype 'a Term =
  EVar       of Variable (* variables for terms, like x t phi *)
| EQuote     of 'a
| EAntiquote of 'a Term Term
;
fun printTerm f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm f (EAntiquote t) = "Antiquote(" ^ printTerm (printTerm f) t ^ ")"

*)

(*
datatype 'a TermF =
  EVar       of string (*Variable*) (* variables for terms, like x t phi *)
(*| EQuote     of 'a*)
| EAntiquote of 'a TermF
;

fun printTermF f (EVar s) = "Var(" ^ s ^ ")"
  | printTermF f (EAntiquote t) = "Antiquote(" ^ printTermF (printTermF f) t ^ ")"


datatype 'b Term = 
  EQuote of 'b
| In of ('b Term) TermF


fun printTerm f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm f (In t) = "Antiquote(" ^ printTermF (printTermF) t ^ ")"
*)
(*
datatype 'a Term =
  EVar       of string (*Variable*) (* variables for terms, like x t phi *)
| EQuote     of 'a            (* "quote" *)
| EAntiquote of 'a Term Term  (* " cite" *)
;
*)
(*
datatype 'aTerm Obj =
  JVar       of string (*Variable*) (* variables for terms, like x t phi *)
| JQuote     of 'aTerm Obj   (* "quote" *)
| JAntiquote of 'aTerm Term  (* " cite" *)
and 'a Term = (* "'a" here is _not_ a term of a type. It is "the first term" *)
  EVar       of string (*Variable*) (* variables for terms, like x t phi *)
| EQuote     of 'a   (* "quote" *)
| EAntiquote of ('a Term) Term (* " cite" *)
;
*)

(* IDEA:*)

(* For printing EQuote *)
fun printTermQuote f (EQuote x) = "Quote(" ^ f x ^ ")"

(* For printing EAntiquote *)
fun printTermAntiquote f (EAntiquote t) = "Antiquote(" ^ f t ^ ")"

(* errr
(* Main printer: pass itself and recursive printers explicitly *)
fun printTerm3 (f: 'a -> string) (self: 'a Term -> string) (at: 'a Term) =
  case at of
    EVar s => "Var(" ^ s ^ ")"
  | EQuote x => printTermQuote f (EQuote x)
  | EAntiquote t => printTermAntiquote (printTerm3 f self) (EAntiquote t)

val rec printTerm3_main =
  printTerm3 (fn x => "<base>") printTerm3_main;
*)

(*#2
fun printTerm3 (f : 'a -> string) (recf : 'a Term -> string) (t : 'a Term) =
  case t of
      EVar s => "Var(" ^ s ^ ")"
    | EQuote x => "Quote(" ^ f x ^ ")"
    | EAntiquote t' => "Antiquote(" ^ recf t' ^ ")"
;


fun fixPrintTerm3 f =
  let
    fun recf (t : 'a Term) =
      printTerm3 f recf t
  in
    rec
  end
;

val printBase = fn (s: string) => s
val printTerm3_main = fixPrintTerm3 printBase

val _ = printTerm3_main (EVar "x")

val example = EAntiquote (EQuote "hello")
val _ = printTerm3_main example
*)
(*#3
(* printTerm3 takes a base printer and a recursive printer *)
fun printTerm3 (f : 'a -> string) (recf : 'a Term -> string) (t : 'a Term) =
  case t of
      EVar s => "Var(" ^ s ^ ")"
    | EQuote x => "Quote(" ^ f x ^ ")"
    | EAntiquote t' =>
        let
          val deeperRec = fixPrintTerm3 recf  (* this works because f = recf *)
        in
          "Antiquote(" ^ deeperRec t' ^ ")"
        end

(* fixPrintTerm3 returns the recursive printer for a given base printer *)
and fixPrintTerm3 (f : 'a -> string) : 'a Term -> string =
  let
    fun recf t = printTerm3 f recf t
  in
    recf
  end
*)

(* => Antiquote(Quote(hello)) *)

(* BEST!

fun printTermQuote f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTermQuote f _ = "ERROR"
;

fun printTermAntiquote f (EAntiquote x) = "Antiuote(" ^ f x ^ ")"
  | printTermAntiquote f _ = "ERROR"
;

fun printTerm1 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm1 f (EQuote x) = printTermQuote f (EQuote x)
  | printTerm1 f (EAntiquote t) = "<max depth reached>"
;

val w1 = (printTerm1:('a -> string) -> 'a Term -> string);
val w2 = (printTerm1:('a Term -> string) -> 'a Term Term -> string);

fun printTerm2 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm2 f (EQuote x) = printTermQuote f (EQuote x)
  | printTerm2 f (EAntiquote t) = (printTermAntiquote (w2 (w1 f)) (EAntiquote t))
;


fun printTerm3 (f:('a -> string)) (at:'a Term) =
let
  val w1 = (printTerm3:('a -> string) -> 'a Term -> string)
  val w2 = (printTerm3:('a Term -> string) -> 'a Term Term -> string)
in
  case at of
    (EVar s) => "Var(" ^ s ^ ")"
  | (EQuote x) => printTermQuote f (EQuote x)
  | (EAntiquote t) => (printTermAntiquote (w2 (w1 f)) (EAntiquote t))
end
;

*)
val test0 = EQuote true;
val test1 = (EAntiquote (EQuote test0));


(*


fun printTerm2 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm2 f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm2 f (EAntiquote t) = "Antiquote(" ^ (printTerm1 (printTerm1 f) t) ^ ")"


fun printTerm1 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm1 f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm1 f (EAntiquote t) = "Antiquote(" ^ "?" ^ ")"
;

fun printTerm2 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm2 f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm2 f (EAntiquote t) = "Antiquote(" ^ (printTerm1 (printTerm1 f) t) ^ ")"
;
*)
(**)
(*
datatype ('b,'a) TermF =
  EVar       of string (*Variable*) (* variables for terms, like x t phi *)
| EQuote     of 'a
| EAntiquote of ('b,'a) TermF

(*type 'c Term = ('c Term,'c) TermF*)

datatype 'c Term = 
  In of ('c Term,'c) TermF



fun printTerm1 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm1 f (EQuote x) = "Quote(" ^ (printTerm1 f) x ^ ")"
  | printTerm1 f (EAntiquote t) = "Antiquote(" ^ "?" ^ ")"
;

fun printTerm2 f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm2 f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm2 f (EAntiquote t) = "Antiquote(" ^ (printTerm1 f t) ^ ")"
;
*)
(*
val test0 = EVar "qwe";
val test1 = EQuote (EAntiquote test0);
*)
printTerm1 test0;
printTerm2 test1;

exit;
(*
datatype 'b Obj =
(*  JVar       of Variable
|*) JAntiquote of 'b Term
;
*)

datatype Pa =
  Ni
| Qu of Pa
| An of Pa
;

fun printTerm f (EVar s) = "Var(" ^ s ^ ")"
  | printTerm f (EQuote x) = "Quote(" ^ f x ^ ")"
  | printTerm f (EAntiquote t) = "Antiquote(" ^ printTerm (printTerm f) t ^ ")"

fun Term_upp (ty:ConglomerateTerm) (a_upp:pp_state -> 'a -> string)
(st:pp_state) (at:'a Term) : string 
= case at of 
    EVar       v   => (VarOc_toString ty) (st:pp_state) v
  | EQuote     a   => String_Quote     (a_upp (cntinc st) a )
;

(* 
fun Obj_upp (ty:ConglomerateTerm) (a_upp:pp_state -> 'a -> string)
(st:pp_state) (at:'a Obj) : string 
= case at of 
    JAntiquote     a   => String_Antiquote  (a_upp (cntinc st) a )
;
  
fun Term_simpl (q:'a Obj Term) : 'a = 
  case q of
*) 
  
(*  
  
  | EAntiquote att => String_Antiquote (att_upp (cntdec st) att)



fun ext_at_upp (ty:ConglomerateTerm) (a_upp:pp_state -> 'a -> string)
(att_upp:pp_state -> 'a Term Term -> string)
(st:pp_state) (at:'a Term) : string = (
  case at of 
    EVar       v   => (VarOc_toString ty) (st:pp_state) v
  | EQuote     a   => String_Quote     (a_upp (cntinc st) a )
  | EAntiquote att => String_Antiquote (att_upp (cntdec st) att)
)
;

fun Term_upp (ty:ConglomerateTerm) (a_upp:pp_state -> 'a -> string)
(st:pp_state) (at:'a Term) : string 
=
let
  val ty'     = (OSmall (STTerms ty))
  val at_upp  = ((Term_upp ty   a_upp):pp_state -> ('a Term     ) -> string)
  val att_upp = ((Term_upp ty' at_upp):pp_state -> ('a Term Term) -> string)
in
  ext_at_upp ty a_upp  at
end
;

(Term_upp ty at_upp)
fun Term_upp (ty:ConglomerateTerm) (a_upp:pp_state -> 'a -> string)
(st:pp_state) (at:'a Term) : string = (
  case at of 
    EVar       v   => (VarOc_toString ty) (st:pp_state) v
  | EQuote     a   => String_Quote     (a_upp (cntinc st) a )
  | EAntiquote att =>
let
  val ty'     = (OSmall (STTerms ty))
  val  at_upp = ((Term_upp ty   a_upp):pp_state -> ('a Term     ) -> string)
(*  val att_upp = ((Term_upp ty' at_upp):pp_state -> ('a Term Term) -> string) *)
in 
  String_Antiquote (""(*att_upp (cntdec st) att*))
end
)
and att_upp (ty:ConglomerateTerm) (at_upp:pp_state -> 'a Term -> string)
(st:pp_state) (att:'a Term Term) : string = 
  ((Term_upp ty' at_upp) st att)
;
(*(Term_upp ty' at_upp st (at:'a Term Term))*)
*)


