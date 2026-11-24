PolyML.use "errorhandling";

(** Error strings **)
val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution.";

(*PolyML.cd "../examples";*)
PolyML.use "set";

(*
This will attempt to read the file myfile. If myfile does not exist, it will read myfile.ML instead (and if that doesn't exist, it will try myfile.sml). Included files may also contain nested calls to use. File names are interpreted with respect to the current working directory. Initially, the current working directory is the same as the Unix directory in which the Poly/ML session was started. The current working directory may be changed using PolyML.cd, for example:
*)

PolyML.use "unicodedefs";


datatype nat =
  ze
| su of nat
;
fun nat_toInt_acc (acc:int) (n : nat): int =
case n of
  ze => acc
| su x => nat_toInt_acc (acc+1) x
;

val nat_toInt = nat_toInt_acc 0;


(*
datatype Expr = (* de Brujin (to avoid alpha-conversion) *)
  nom of nat * Type
| con of Value
| abs of nat * Expr
| app of Expr * Expr
*)



(** todo later**)
type Name = string;
type 'type Vari = Name  * 'type;

datatype ('value,'type) GExpr =
  var of 'type Vari
| con of 'value
| abs of ('type Vari) * ('value,'type) GExpr
| app of (('value,'type) GExpr) * (('value,'type) GExpr)
;

(* All variable/binder names occurring in a term.  Used only to choose a
   fresh name, so over-approximating is harmless. *)
fun namesG (e:('value,'type) GExpr) : Name list =
  case e of
    var (s,_) => [s]
  | con _ => []
  | abs ((s,_),body) => s :: namesG body
  | app (e1,e2) => namesG e1 @ namesG e2
;

(* Free typed variables of a term.  A binder removes only the occurrences
   with the same name *and* the same type. *)
fun freeVarsG (e:(''value,''type) GExpr) : (''type Vari) list =
  case e of
    var (s,ty) => [(s,ty)]
  | con _ => []
  | abs ((s,ty),body) =>
      List.filter
        (fn (n,t) => not (n=s andalso t=ty))
        (freeVarsG body)
  | app (e1,e2) => freeVarsG e1 @ freeVarsG e2
;

fun freshName (base:string) (avoid:Name list) : Name =
  let
    fun loop i =
      let val n = base ^ Int.toString i
      in
        if List.exists (fn m => m = n) avoid then loop (i+1) else n
      end
  in
    loop 0
  end
;

fun substitute (w,ty) x u = (
  case u of
    var (s,ty') => if (w=s) andalso (ty=ty') then x else var (s,ty')
  | con va => con va
  | abs ((s,ty'),e) => (
    if (w=s) andalso (ty=ty') then
      abs((s,ty'),e)
    else if List.exists (fn (n,t) => n=s andalso t=ty') (freeVarsG x) then
      (* [x] has a free occurrence of the binder, so renaming is needed to
         avoid capturing it.  The fresh name avoids every name in both the
         replacement and the whole term. *)
      let
        val avoid = namesG x @ namesG u
        val s' = freshName (s ^ "'") avoid
        val e' = substitute (s,ty') (var (s',ty')) e
      in
        abs((s',ty'), substitute (w,ty) x e')
      end
    else
      abs((s,ty'),substitute (w,ty) x e)
    )
  | app (e1,e2) => app (substitute (w,ty) x e1, substitute (w,ty) x e2)
);


fun computeG (*(get_expr : ''value -> (''value,''type) GExpr)*)
      (e: (''value,''type) GExpr) : (''value,''type) GExpr =
  case e of
    var (st,ty) => var (st,ty)
  | con va => con va
  | abs ((st,ty),w) => (* todo: try eta-reduction here *)
          (abs ((st,ty), computeG (*get_expr*) w)) (* going "in depth" will be more efficient *)
  | app (e1, e2) =>
     let
       val e1' = computeG (*get_expr*) e1
       val e2' = computeG (*get_expr*) e2
     in
       case e1' of
         abs ((st,ty),w) => computeG (substitute (st,ty) e2' w)
       | _ => app (e1', e2')
     end
;

(*
...

type TVar = Type Var;
*)

(**
datatype Expr =
  var of (string * Type)
| con of Value
| abs of (string * Type) * Expr
| app of Expr * Expr
(*
and Fam =
| FAM of Type * nat (* universe number n *)
*)
and
**)



(** In this file, the following is used:
type Expr = (Term, Term) GExpr;
**)

datatype Term =
(** 0) variable **)
  VAR of string * Term

(** 1) usual data types **)
| UNIT
| BOOL
| STRING
(** 2) higher-order functions **)

| PI of (Term, Term) GExpr
(** 3) the types are also values, and the universes are types of types.
The type of any universe is also some another universe.
**)
(*| TYPE  (* leads to contradictions, use universes instead *) *)
| U of nat
(** 4) user-defined constants? **)
(*| VALUE (* no need for such container of itself yet *) *)

(** 5) uncalculated lambda expression **)
| RAW of (Term, Term) GExpr (* types are also depend on global and local context of other named types and values *)(**!!**)
(** no need anymore:
and Value =
  Var of string
**)

(** 1) usual data constructors (Can the be used for skipping some boring steps?) **)
| Unit
| Bool of bool
| String of string

(** 2) higher-order functions **)
| Fun of (Term, Term) GExpr
(* | DepPair of ... (deliberately not included) *)
(** no need anymore:
(** 3) types are also data **)
| Type of Type
**)
(** 4) user-defined constants? **)
| User of (string * Term)
(*
| RAWE of (Value, Type) GExpr
*)
(*
first approach:
a) let global variables be user-defined constants
b) try to store computational rules somehow if it is possible
second approach:
if it doesn't work, maybe parametrise Expr or Value somehow
*)
(*
| Value of Value
*)
;

(*type CTX = ((string * Expr) list);*)

(*val employee : {name : string, salary : int} *)


(** End of type definition **)

type Value = Term;
type Type  = Term;
type Univ  = Term;

type Expr = (Term, Term) GExpr;
type TExpr = Expr;


type CTX = {
  vvar : ((string * Type) list),
  tvar : ((string * Univ) list),
  uvar : string list
};


fun get_nondepfuntype_opt_dummy (r: Expr) : (Term * Term) option = NONE;

fun typeof_dummy (v:Term) : Term  = Unit;



val arrows_enabled: bool ref = ref true;
val get_nondepfuntype_opt_ref = ref get_nondepfuntype_opt_dummy;
val typeof_ref = ref typeof_dummy;


val compute = computeG;

fun GExpr_toString (GValue_toString: 'value -> string)
(GType_toString: 'type -> string)
(e:('value, 'type) GExpr) : string =
  case e of
    var (st,ty) => st^":"^(GType_toString ty) (*!*)
  | con va => GValue_toString va
  | abs ((st,ty),w) => paren(paren(st^":"^(GType_toString ty))^sMaps^(GExpr_toString GValue_toString GType_toString w))
  | app (e1, e2) => paren((GExpr_toString GValue_toString GType_toString e1)^" "^(GExpr_toString GValue_toString GType_toString e2))
;
(*
fun Expr_toString (e:Expr) : string =
  case e of
    var (st,ty) => st(**)
  | con va => Value_toString va
  | abs ((st,ty),w) => paren(paren(st^":"^(Type_toString ty))^sMaps^(Expr_toString w))
  | app (e1, e2) => paren((Expr_toString e1)^" "^(Expr_toString e2))

and*)


fun Expr_toString e = GExpr_toString Term_toString Term_toString e

and Term_toString (t:Type) : string = (
  case t of
  (** Unknown: **)
    VAR (st,ty) => st
  | RAW e => "<"^(Expr_toString e)^">"
  | User (st,ty) => st (** todo: add later a notation **)
  (** Types: **)
  | UNIT => "UNIT"
  | BOOL => "BOOL"
  | STRING => "STRING"
  | PI r =>
    (let
    val opa = !get_nondepfuntype_opt_ref r
  in
    if (!arrows_enabled) andalso (isSome opa) then
      case opa of
        NONE => raise (excErr "Impossible exception.")
      | SOME (ty1,ty2) => paren((Term_toString ty1)^sImpl^(Term_toString ty2))
    else
      sPi^(Expr_toString r)
  end)
  | U n => "U"^(Int.toString (nat_toInt n))
  (** Values: **)
  | Unit => "()"
  | Bool b => (if b then "true" else "false")
  | String s => "\"" ^ (String.toString s) ^ "\""
  | Fun e => Expr_toString e

);

fun TypedValue_toString(v:Value) : string = (
  (Term_toString v)^":"^(Term_toString (!typeof_ref v))
);
PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(TypedValue_toString v));
fun enable_arrows () = (arrows_enabled:=true; print_endl "The arrow printing is now enabled.");
fun disable_arrows () = (arrows_enabled:=false; print_endl  "The arrow printing is now disabled.");






(** User-defined constants: **)
val user_consts : (string * Type) list ref = ref [];



(*val idX = abs (("x",STRING), var ("x",STRING));*)


val consts : (string * Value) list = [];

fun lookupConst name =
    case List.find (fn (n, _) => n = name) consts of
        SOME (_, v) => v
      | NONE => raise (excErr "There are no such constant!")

fun max_hlp (n1:nat) (n2:nat) : bool = (
 case n1 of
   ze => false
 | su x1 => (
   case n2 of
     ze => true
   | su x2 => max_hlp x1 x2
 )
);
fun max (n1:nat) (n2:nat) : nat = (if (max_hlp n1 n2) then n1 else n2);

val test32 = max (su(su(su ze))) (su(su ze));
val test12 = max (su ze) (su(su ze));

(**TODO!**)
fun get_expr (v:Value) : Expr =
  case v of
    Fun e => e
  | _ => (print_endl ("PROBLEM: "^(Term_toString v)); raise (excErr "This value is not a function!"))
;


fun get_absG (e:('value, 'type) GExpr) =
case e of
  abs ((st,ty),w) => ((st,ty),w)
| _ => raise (excErr "This expression is not an abstraction!")
;
(**???*)
fun get_abs (e:Expr) = get_absG e;




fun domainG (e:(''value, ''type) GExpr) : ''type =
  case (computeG e) of
    var (st,ty) => raise (excErr "Only functions have domain! (not variables)")
  | con va => raise (excErr "Constant of type 'v cannot have domain? or via its type...")
  (* domain (get_expr va) (** retrieving a value. It can raise an exc. **)*)
  | abs ((st,ty),w) => ty (** successful result **)
  | app (e1, e2) => raise (excErr "The domain of the expression is not computed.")
;

fun domain (e:Expr) : Type = domainG e;

type 'a ctx = (string * 'a) list;

fun lookupVariable (context: 'a ctx) (name:string) =
    case List.find (fn (n, _) => n = name) context of
        SOME (_, v) => v
      | NONE => raise (excErr ("Error: There is no such variable: "^name^"."));


fun isFreeG (isFreeValueY) (isFreeTypeY)
  (x',ty') (e: (''value, ''type) GExpr) : bool =
  case e of
    var (x,ty) => ((x'=x) andalso (ty'=ty))
  | con va => (isFreeValueY (x',ty') va)
  | abs ((x,ty),w) => if (x=x') andalso (ty=ty') then false else
  (
   (isFreeG (isFreeValueY) (isFreeTypeY) (x',ty') w)  (** TODO: ! **)
     orelse
   (isFreeTypeY (x',ty') ty)
  )
  | app (e1, e2) =>
  (
    (isFreeG (isFreeValueY) (isFreeTypeY) (x',ty') e1)
      orelse
    (isFreeG (isFreeValueY) (isFreeTypeY) (x',ty') e2)
  )
;

fun max_universe (u1:Type) (u2:Type) : Type =
  case (u1,u2) of
    (U n1, U n2) => U (max n1 n2)
  | _ => raise (excErr "Both args must be universes.")
;

fun inc_universe (u:Type) : Type =
  case u of
    U n => U (su n)
  | _ => raise (excErr "The arg must be a universe.")
;
(*get_nondepfuntype*)

(***** TODOO *)
fun get_nondepfuntype_opt (r:Expr) : (Type * Type) option =
  let
    val  ((st,ty1),w) = get_abs r (** todo: it may be better **)
    (*val famtype = typeofexpr r *)
    val ty2 = typeofexpr w; (*WRONG?*)
    (*val ty2 = typeofexpr (RAW w);*)
  in
    if isFree (st,ty1) w then NONE else SOME (ty1,ty2)
  end

and isFreeTerm (x',ty')(v:Value) : bool =
  case v of
  (** Unknown **)
    VAR (st,ty) => (x'= st) (**!!! it is not that simple! **)
  | RAW e => (isFree (x',ty') e)
  | User (st,ty) => false (**! (isFreeType (x',ty') ty) **)
  (** Values **)
  | Unit => false
  | Bool _ => false (*const, but later a reflection will be developed *)
  | String _ => false
  | Fun e => isFree (x',ty') e
  (** Types **)
  | UNIT => false
  | BOOL => false
  | STRING =>false
  | PI r => (isFree (x',ty') r) (**! false **) (** orelse (isFreeType (x',ty') (typeofexpr r)) **)
  | U n => false

and isFree x : (Value, Type) GExpr -> bool = (isFreeG (isFreeTerm) (isFreeTerm) x)

and obtain_univ (t:Term) : Type =
  (case (isuniv t) of
     NONE => (typeofterm t)
   | SOME false => (typeofterm t)
   | SOME true => t
  )
and typeofterm (t:Term) : Type =
  case t of
  (** Unknown **)
    VAR (st,ty) => ty
  | RAW e => (typeofterm(evalexpr e))
  | User (st,ty) => ty
  (** Types **)
  | UNIT => U ze
  | BOOL => U ze
  | STRING => U ze
  | PI r => (* the type of r must not be depended *)
    let
      val ((st,ty1), w) = get_abs r;
      val ty2 = w; (*typeofexpr w;*)
    in
      print_endl ("POI: "^(PolyML.makestring ty1)^"  "^(PolyML.makestring ty2));
      max_universe (obtain_univ (ty1)) (obtain_univ (evalexpr ty2))
    end
  | U n => U (su n)
  (** Values **)
  | Unit => UNIT
  | Bool _ => BOOL
  | String _ => STRING
  | Fun e => (typeofexpr e)
and isuniv (t:Term) : bool option =
  case t of
  (** Unknown: **)
    VAR (st,ty) => NONE (*raise (excErr "isuniv: It is variable!")*)
  (**TODO: VAR (nm, (ty, un)), TVAR (ty, un),  **)
  | User (st,ty) => NONE
  | RAW e => isuniv (evalexpr e)
  (** Known: **)
  | U n => SOME true
  | _ => SOME false
and istype (t:Term) : bool option =
  case t of
  (** Unknown: **)
    VAR s => NONE(*raise (excErr "istype: It is variable!") *)
  | User (st,ty) => NONE
  | RAW e => istype (evalexpr e)
  (** Known: **)
  | UNIT => SOME true
  | BOOL => SOME true
  | STRING => SOME true
  | PI e => SOME true
  | _ => SOME false
and isval (t:Term) : bool option =
  case t of
  (** Unknown: **)
    VAR s => NONE(*raise (excErr "isval: It is variable!") *)
  | User (st,ty) => NONE
  | RAW e => isval (evalexpr e)
  (** Known: **)
  | Unit => SOME true
  | Bool _ => SOME true
  | String _ => SOME true
  | Fun e => SOME true
  | _ => SOME false
and typeofapp ((e1, e2)) : Type =
  let
    val tye1 = typeofexpr(e1)
    val tye2 = typeofexpr(e2)
  in
    case tye1 of (****!!Attention!! (evalexpr tye1)****)
    (** Unknown: **)
    (** Known: **)
      PI r => (*if domain(r) = typeofexpr(e2) then*)
 (let
   val ty = (evalexpr (app (r,e1)))
 in
   case (istype ty) of
     NONE => (raise (excErr "WIP: variable as an expression..."))
   | SOME false => (raise (excErr "Value of a family is not a type!"))
   | SOME true => ty
 end)

     | _ => raise (excErr "Expression is not a function!")
  end
and typeofexpr (*(l:(string * Expr) list)*) (e:Expr) : Type =
  case e of
    var (st,ty) => ty
  | con va => typeofterm va
  | abs ((st,ty),w) => PI (abs ((st,ty), con (typeofexpr w)))
  | app (e1, e2) => typeofapp (e1, e2)
and evalexpr (e:Expr) : Value =
  case (compute e) of
    var (st,ty) => VAR (st,ty)
  | con va      => va
  | abs ((st,ty),w) => (Fun (abs ((st,ty),w)))
  | app (e1, e2) => (RAW (app (e1, e2)))  (* ? rename constructor Fun to Exp maybe *)
and computeterm (ty:Term) : Term = (** it tries to simplify the type **)
  case ty of
  (** Unknown **)
    VAR s => VAR s
  | RAW e => (evalexpr e)
  | User (st,ty) => User (st,ty) (** todo: add somewhere a lookup for a computation **)
  (** Types **)
  | UNIT => UNIT
  | BOOL => BOOL
  | STRING => STRING
  | PI r => PI (compute r)
  | U n => U n
  (** Values **)
  | Unit => Unit
  | Bool x => Bool x
  | String s => String s
  | Fun e => Fun (compute e) (*evalexpr e??*)


;

val _ = get_nondepfuntype_opt_ref := get_nondepfuntype_opt;
val _ = typeof_ref := typeofterm;

fun APP (f:Value) (x:Value) : Value =
  case f of
    Fun fe => Fun (app (fe,(con x)))
  | _ => raise (excErr "error: application to non-function attempt")
;







(**
Problem: not everything is of type "value". It must be uniform...

**)

(*fun IMP (A:Type) (B:Type) : Type = PI (abs (("_", A), con (Type B) ));*)
val Pi = PI;
val computetype = computeterm;
val typeoftype = typeofterm;
val typeof = typeofterm;
val eval = computeterm (*evalexpr*);
fun value_to_type a = a;


(*
fun Pi' (x:string) (A:Type) (Bx:Type) : Type = Pi (abs ((x, A), con (Bx)));
*)
fun PI' (a:string) (u:Type) (Ba:Type) : Type = PI (abs ((a, u), con (Ba)));

(*
fun Imp (A:Type) (B:Type) : Type = Pi' "_" A B;
*)
fun IMP (u:Type) (B:Type) : Type = PI' "_" u B;

(*
fun Pi'' (x:string) (A:Type) (Bx:Expr) : Type = Pi (abs ((x, A), Bx));
*)
fun PI'' (a:string) (u:Type) (Ba:TExpr) : Type = PI (abs ((a, u), Ba));

(** Sigma **)


(** Formation **)

  val s4 = (VAR ("A", U ze));
  computetype s4;
  val s3 = PI' "F" s4 (U ze);
  val s2 : Type = Pi (abs (("G", s3), con (U ze) ));
  val s1 : Type = PI (abs (("A", U ze), con ( s2)));
  (*val Sigma : string ="Sigma"*)
  val res = (sSigma, s1);
  user_consts := res :: (!user_consts);
  res;

val Sigma : Value = User res;


(**
fun SIGMA (A:Type) (B:Expr): Value = APP (APP Sigma (Fun (con (Type A)))) (Fun (abs (("x", A), B) ) );

(** Introduction **)
let

  val s : Type = PI (abs (("B", (RAW (var ("A", U ze)))), con (Type (U ze)) ));
  val s : Type = PI (abs (("A", U ze), con (Type s)));
in
 ()
end;

val s4 = IMP (APP (var ("B", U ze)) (var ("x", U ze)))  ()
val s3 = PI' "x" (var ("A", U ze)) (s4)
val s2 = PI' "B" (IMP (var ("A", U ze)) (U ze)) (s3)
val s1 = PI' "A" (U ze) (s2)

**)





val idX = abs (("x",STRING), var ("x",STRING));
val idX_type = typeofexpr idX; (* "X->X" , or sth like "Pi (x:X) X" *)
val res = evalexpr (app (idX,(con (String "test"))));

val idF = abs (("y",idX_type), var ("y",idX_type));

val res = evalexpr (app ((app (idF,idX)),(con (String "test"))));

val idF_type = typeofexpr idF;
val idF_type_type = typeoftype idF_type;
val idF_type_type_type = typeoftype idF_type_type;
(**)


val idX = Fun (abs (("x",STRING), var ("x",STRING)));
val idX_type = typeof idX;
val res = eval (APP idX (String "test"));

val vy = ("y",value_to_type (idX_type));
val idF = Fun (abs (vy, var vy));

val res0 = (APP idF idX);
val res1 = eval (APP idF idX);


val _ = print_endl "======================";
val () = disable_arrows ();
val idX = idX;
val idX_type = typeof idX;
val res = eval (APP idX (String "test"));

val res = eval (APP (APP idF idX) (String "test"));
val idF_type = typeof idF;
val idF_type_type = typeof idF_type;
val idF_type_type_type = typeof idF_type_type;

val sigma_form = Sigma;
val _ = print_endl "======================";
val _ = enable_arrows ();
val idX = idX;
val idX_type = typeof idX;
val res = eval (APP idX (String "test"));

val res = eval (APP (APP idF idX) (String "test"));
val idF_type = typeof idF;
val idF_type_type = typeof idF_type;
val idF_type_type_type = typeof idF_type_type;


val _ = print_endl "======================";
val _ = print_endl "Demonstration of a dependent type.";
val sigma_form = Sigma;

(*val f = *)

(*
fun compute : Value
*)
(*
P: A -> U;


*)


