
(*
(* Types *)
datatype Typ =
    TFm
  | TTerm
  | TCtx
  | TTheory
  | TPrf
  | TRestr
  | TStmt
(* ------- *)
  | TVal
  | TTyp
;
(** too complicated   | TFun of Stmt (*(Typ list) * Typ*) **)
(* Enc, Code, Value*)
(*and Ctx = (Fm list)*)
(*  | CMetaTyp of Term *)
*)

(**** new above ****)
(*
datatype ''ty Variable =
  name of string
;

fun Variable_eq x y = (x=y);
*)


(* Meaning:
0 free variable (or it's not yet normalised)
n+1 bound by (n+1)th CBind
*)

(*
It means that THE TYPE OF THE VARIABLE IS AN ELEMENT OF SML TYPE "''ty" . 
Usually ''ty is either "Typ" or "'a Mono", like "Term Mono" or "Fm Mono"
*)
(*
'Typ is for storing info
''ty is for writing better code, so it is obvious, what is sent.
*)
(*ggoood*)


(* also ok!
datatype ''ty Variable =
  name of string * Typ (* * nat *) 
| meta of  ''ty Variable  
;
*)
(* this should be hidden via opaque sigmature *)

signature SYNTAX =
sig
  eqtype Fm;
  eqtype Term;
  eqtype Ctx;
  eqtype Theory;
  eqtype Prf;
  eqtype Restr;
  eqtype Stmt;
  eqtype Val;
  eqtype Typ;
end;

(*
structure SYNTAX =
struct
  type Fm;
  type Term;
  type Ctx;
  type Theory;
  type Prf;
  type Restr;
  type Stmt;
  type Val;
  type Typ;
end;
*)
signature MONO = 
sig
  include SYNTAX;
(*  type Fm;
  type Term;
  type Ctx;
  type Theory;
  type Prf;
  type Restr;
  type Stmt;
  type Val;
  type Typ;
*)  
(** no need
  type  'ty t;
  val MFm : Fm t;
  val MTerm : Term t;
  val MCtx : Ctx t;
  val MTheory : Theory t;
  val MPrf : Prf t;
  val MRestr : Restr t;
  val MStmt : Stmt t;
  val MVal :  Val t; 
  val MTyp : Typ t;   
**)
  val Fm : Fm;
  val Term : Term;
  val Ctx : Ctx;
  val Theory : Theory;
  val Prf : Prf;
  val Restr : Restr;
  val Stmt : Stmt;
  val Val :  Val; 
  val Typ : Typ;
  
  eqtype Unspecified; 
  (** Basically it is "void *" type conversion from C, but it saves type. **)
  
  val unspecify : (''Typ, ''a) Variable -> ((''Typ, Unspecified) Variable); (* make unspecify_term etc later *)
  val specify_hlp : ''Typ -> (''Typ, Unspecified) Variable -> (''Typ, Term) Variable;

end;

(*('Fm, 'Term, 'Ctx, 'Theory, 'Prf, 'Restr, 'Stmt, 'Val, 'Typ)*)

(*
structure RawMono 
:> ('Fm, 'Term, 'Ctx, 'Theory, 'Prf, 'Restr, 'Stmt, 'Val, 'Typ) MONO
= 
*)
(*('Fm, 'Term, 'Ctx, 'Theory, 'Prf, 'Restr, 'Stmt, 'Val, 'Typ)*)

(*
functor RawMono (s:SYNTAX): MONO = 
struct

  datatype  'ty t = 
    create of 'Typ;

  val MTerm : 'Term t = create TTerm;  
end;
*)

(**
Only names are needed! That's why "unit".
Mono.Term
**)
structure Mono :> MONO = 
struct
  type Fm = unit;
  type Term = unit;
  type Ctx = unit;
  type Theory = unit;
  type Prf = unit;
  type Restr = unit;
  type Stmt = unit;
  type Val = unit;
  type Typ = unit;
  
  val Fm : Fm = ();
  val Term : Term = ();
  val Ctx : Ctx = ();
  val Theory : Theory = ();
  val Prf : Prf = ();
  val Restr : Restr = ();
  val Stmt : Stmt = ();
  val Val :  Val = ();
  val Typ : Typ = ();
  
  type Unspecified = unit;

  fun unspecify (v:(''Typ, ''ty) Variable) : (''Typ, Unspecified) Variable = 
    case v of 
      name (s,typ) => name (s,typ)
    | meta w => meta (unspecify w)
  ;

(* (name: string * (''b Variable) -> Unspecified Variable) (s,ty)*)
  fun unspecify_term (mtv:(''Typ,Term) Variable) = unspecify mtv;

  fun specify_hlp (chk:''Typ) (v:(''Typ, Unspecified) Variable) : (''Typ, ''montyp) Variable = 
    case v of 
      name (s,typ) => if typ = chk then name (s,typ) else raise (ERROR "type conversion!")
    | meta w => meta (specify_hlp chk w)
  ;


end;
 

 
val convert = Mono.unspecify;

(*
datatype Mono =
 mon of (Fm, Term, Ctx, Theory, Prf, Restr, Stmt, Val, Typ) RawMono.t
*)





  (****)

(*
fun convert (v : ''a Variable) : ''b Variable = 
case v of 
  name s => name s
| meta w => meta (convert w)
;
*)

(**
fun Variable_eq x y = (x = y);
**)


fun Variable_eq vx vy =
    case (vx,vy) of 
      (name (xs,xtyp),name (ys,ytyp)) => (xs=ys) andalso (xtyp = ytyp)
    | (meta wx,meta wy) => Variable_eq wx wy
    | _ => false
;

(*
fun Variable_oldeq x y = (x=y);

fun level (x : ''a Variable): int =
  case x of 
    name s => 0
  | meta y => 1 + (level y)  (*low priority ToDo: accumulator instead*)
;


fun varcompare (x : ''a Variable) (v : ''a Variable) = (
     let
       val vlev = (level v)
       val xlev = (level x)
     in
       (
       if vlev > xlev then
         raise (excErr "Incorrect request: either metalevel of variable is too low, or not all metaaavariable are quoted in a term/formula")
       else
         if (vlev < xlev) then false else (Variable_oldeq x v)  
       )
     end
     )
    (** if MORE meta, then UNCERTAINTY, so RAISE EXC **)
;

fun Variable_eq x y = varcompare x y;
*)

