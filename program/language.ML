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



(*structure FmAtom =
struct
datatype 'a t =
   CAtom of string
 | Ext of 'a
end;*)

(*datatype void = ;*)






(*
structure Expr =
struct
  datatype t =
    var of string
  | con of string
  | abs of string * t
  | app of t * t
end
*)
(*
wrapping of application

fun eval f x = 
(
case f of
  abs w s => substitute w x s
| _ => error
)
*)
(*
(** untyped **)
datatype 'a Expr =
  var of string
| con of 'a
| abs of string * 'a Expr
| app of 'a Expr * 'a Expr
;

fun substitute w x u = ( 
  case u of 
    var s => var (if w=s then x else s)
  | con s => con s
  | abs (s,e) => if w=s then abs(s,e) else abs(s,substitute w x e)
  | app (e1,e2) => app (substitute w x e1,substitute w x e2)
);
*)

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

fun substitute (w,ty) x u = (
  case u of 
    var (s,ty') => if (w=s) andalso (ty=ty') then x else var (s,ty')
  | con va => con va
  | abs ((s,ty'),e) => (
    if (w=s) andalso (ty=ty') then
      abs((s,ty),e)
    else 
      abs((s,ty),substitute (w,ty) x e)
    (* todo: raise exception if variables of different type have the same name *)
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
         abs ((st,ty),w) => substitute (st,ty) e2' w
       | con va => app (e1', e2') (*get_expr va (**!**)*)
       |  _ => raise (excErr "terra incognito")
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
datatype Type =
(** 0) variable **)
  VAR of string
(** 1) usual data **)
| UNIT
| BOOL
| STRING
(** 2) higher-order functions **)
(*| IMP of Type * Type (* too simple non-dependent variant *) *)
| Pi of (Value, Type) GExpr
| PI of (Type, Type) GExpr
(** 3) the types are also values, and the universes are types of types.
The type of any universe is also some another universe. 
**)
(*| TYPE  (* leads to contradictions, use universes instead *) *)
| U of nat
(** 4) user-defined constants? **)
(*| VALUE (* no need for such container of itself yet *) *)
(*
(** 5) uncalculated lambda expression **)
| RAWT of (Type, Type) GExpr (* types are also depend on global and local context of other named types and values *)(**!!**)
*)
and Value =
(** **)
  Var of string
(** 1) usual data **)
| Unit
| Bool of bool
| String of string
(** 2) higher-order functions **)
| Fun of (Value, Type) GExpr
| FUN of (Type, Type) GExpr
(* | DepPair of ... (deliberately not included) *)
(** 3) types are also data **)
| Type of Type
(** 4) user-defined constants? **)
| User of (string * Type)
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
(** End of type definition **)

type Expr = (Value, Type) GExpr;
type TExpr = (Type, Type) GExpr;

fun get_nondepfuntype_opt_dummy (r: Expr) : (Type * Type) option = NONE;
fun get_nondepfuntypeT_opt_dummy (r: TExpr) : (Type * Type) option = NONE;
fun typeof_dummy (v:Value) : Value  = Unit;



val arrows_enabled: bool ref = ref true;
val get_nondepfuntype_opt_ref = ref get_nondepfuntype_opt_dummy;
val get_nondepfuntypeT_opt_ref = ref get_nondepfuntypeT_opt_dummy;
val typeof_ref = ref typeof_dummy;


val computeE = computeG;
val computeT = computeG;

fun GExpr_toString (GValue_toString: 'value -> string) 
(GType_toString: 'type -> string) 
(e:('value, 'type) GExpr) : string =
  case e of
    var (st,ty) => st(**)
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
fun Expr_toString e = GExpr_toString Value_toString Type_toString e
and TExpr_toString te = GExpr_toString Type_toString Type_toString te
and Type_toString (ty:Type) : string =
  case ty of
    VAR s => s
  | UNIT => "UNIT"
  | BOOL => "BOOL"
  | STRING => "STRING"
(*| IMP (A,B) => IMP (A,B) *)
(*
  | RAWE e => (Expr_toString e)
  | RAWT e => (TExpr_toString e)
*)
  | Pi r =>
    (let 
    val opa = !get_nondepfuntype_opt_ref r
  in
    if (!arrows_enabled) andalso (isSome opa) then
      case opa of
        NONE => raise (excErr "Impossible exception.")
      | SOME (ty1,ty2) => paren((Type_toString ty1)^sImpl^(Type_toString ty2))
    else
      sPi^(Expr_toString r) (*compute r*)
  end)
  | PI r => 
  (let 
    val opa = !get_nondepfuntypeT_opt_ref r
  in
    if (!arrows_enabled) andalso (isSome opa) then
      case opa of
        NONE => raise (excErr "Impossible exception.")
      | SOME (ty1,ty2) => paren((Type_toString ty1)^sImpl^(Type_toString ty2))
    else
      sPi^(TExpr_toString r) (*compute r*)
  end)
  | U n => "U"^(Int.toString (nat_toInt n))

and Value_toString (v:Value) : string = (
  case v of
    Var s => s
  | Unit => "()"
  | Bool b => (if b then "true" else "false")
  | String s => "\"s\""
  | Fun e => Expr_toString e
  | FUN e => TExpr_toString e
  | Type ty => Type_toString ty
  | User (st,ty) => st (** todo: add later a notation **)
);

fun TypedValue_toString(v:Value) : string = (
  (Value_toString v)^":"^(Value_toString (!typeof_ref v))
);
PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(TypedValue_toString v));
fun enable_arrows () = (arrows_enabled:=true; print_endl "The arrow printing is now enabled.");
fun disable_arrows () = (arrows_enabled:=false; print_endl  "The arrow printing is now disabled.");
(**)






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
  | _ => (print_endl ("PROBLEM: "^(Value_toString v)); raise (excErr "This value is not a function!"))
;

fun value_to_type (v:Value) : Type =
  case v of
    Type ty => ty 
  | _ => (
    print_endl ("PROBLEM: "^(Value_toString v)); 
    raise (excErr "This value is not a type!")
  )
;
(** WRONG:!
fun get_type (v:Value) : Type =
  case v of
    Type ty => ty 
  | User (st, ty) => ty
  | _ => raise (excErr "This value is not a type!")
;
*)

fun get_absG (e:('value, 'type) GExpr) =
case e of
  abs ((st,ty),w) => ((st,ty),w)
| _ => raise (excErr "This expression is not an abstraction!")
;

fun get_absE (e:Expr) = get_absG e;
fun get_absT (e:TExpr) = get_absG e;



fun domainG (e:(''value, ''type) GExpr) : ''type =
  case (computeG e) of
    var (st,ty) => raise (excErr "Only functions have domain! (not variables)")
  | con va => raise (excErr "Constant of type 'v cannot have domain? or via its type...")
  (* domain (get_expr va) (** retrieving a value. It can raise an exc. **)*)
  | abs ((st,ty),w) => ty (** successful result **)
  | app (e1, e2) => raise (excErr "The domain of the expression is not computed.")
;

fun domainE (e:Expr) : Type = domainG e;
fun domainT (e:TExpr) : Type = domainG e;

fun isFreeG (isFreeValueY) (isFreeTypeY)
(x',ty')(e: (''value, ''type) GExpr):bool =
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
 
(**)
(***** TODOO *)
fun get_nondepfuntype_opt (r:Expr) : (Type * Type) option =
  let
    val  ((st,ty1),w) = get_absE r (** todo: it may be better **)
    (*val famtype = typeofexpr r *)
    (*val ty2 = typeofexpr w; (*WRONG?*)*)
    val ty2 = typeofexpr (*RAWE w*);
  in
    if isFree (st,ty1) w then NONE else SOME (ty1,ty2)
  end
and get_nondepfuntypeT_opt (r:TExpr) : (Type * Type) option =
  let
    val  ((st,ty1),w) = get_absT r
    val ty2 = RAWT w;
  in
    if isFreeT (st,ty1) w then NONE else SOME (ty1,ty2)
  end

*)

(*and get_nondepfuntype (r:TExpr) : Type * Type =
  let
    val  ((st,ty1),w) = get_abs r
    (*val famtype = typeofexpr r *)
    val _ = if isFreeT (st,ty1) w then raise (excErr "Family of types must not be dependent function!") else ()
    val ty2 = typeofexpr w;
  in
    (ty1,ty2)
  end
*)
fun isFreeValue (x',ty')(v:Value):bool =
  case v of
    Var s => (x'= s)
  | Unit => false
  | Bool _ => false (*const, but later a reflection will be developed *)
  | String _ => false
  | Fun e => isFree (x',ty') e
  | FUN te => false (* maybe not , later *)
  | Type ty => false (**! (isFreeType (x',ty') ty) **)
  | User (st,ty) => false (**! (isFreeType (x',ty') ty) **)
and isFreeType (x',ty')(ty:Type):bool = (* Is the variable free in this type ?*)
  case ty of
    VAR s => false (**! (x'= s) **)
  | UNIT => false
  | BOOL => false
  | STRING =>false
  | Pi r => (isFree (x',ty') r) (**! false **) (** orelse (isFreeType (x',ty') (typeofexpr r)) **)
  | PI tr => false
  | U n => false
(*  | RAW e => false (**! (isFree (x',ty') e)**) *)
  (*isFreeType (x',ty') (computetype(RAW e)) it had error!*)
(** MOVED:
and
 isFreeVar (x',ty') (x,ty):bool =
    ((x'=x) andalso (ty'=ty)) 
(**!    orelse
    (isFreeType (x',ty') (ty))
**)

and isFree (x',ty')(e: ('value, 'type) GExpr):bool =
  case e of
    var (x,ty) => isFreeVar (x',ty') (x,ty)
  | con va => (isFreeValue (x',ty') va)
  | abs ((x,ty),w) => if (x=x') andalso (ty=ty') then false else
  (
   (isFree (x',ty') w)  (** TODO: ! **)
   orelse
   (isFreeType (x',ty') ty)  
  )
  | app (e1, e2) => ((isFree (x',ty') e1) orelse (isFree (x',ty') e2))
  
**)
and isFree x : (Value, Type) GExpr -> bool = isFreeG (isFreeValue) (isFreeType) x
and isFreeT x : (Type, Type) GExpr -> bool = isFreeG (isFreeType) (isFreeType) x
(**
and 
domain (e:Expr) : Type =
  case (compute e) of
    var (st,ty) => raise (excErr "Only functions have domain! (not variables)")
  | con va => domain (get_expr va) (** retrieving a value. It can raise an exc. **)
  | abs ((st,ty),w) => ty
  | app (e1, e2) => raise (excErr "The domain of the expression is not computed.")
**)
and typeoftype (ty:Type) : Type =
  case ty of
    VAR s => raise (excErr "todo: add type to VAR")
  | UNIT => U ze
  | BOOL => U ze
  | STRING => U ze
  | Pi r => (* the type of r must not be depended *) U ze(**
  let
    val (ty1,ty2) = get_nondepfuntype r
    val _ = (case ty2 of U _ => () | _ => raise (excErr "The range of a family of types must be a universe."))
  in 
    max_universe (typeoftype (domain r)) (ty2) (* todo: type of domain of r (minimal universe) *)
  end**)
  | PI r => (* the type of r must not be depended *) U ze(**
  let
    val (ty1,ty2) = get_nondepfuntypeT r
    val _ = (case ty2 of U _ => () | _ => raise (excErr "The range of a family of types must be a universe."))
  in 
    max_universe (typeoftype (domain r)) (ty2) (* todo: type of domain of r (minimal universe) *)
  end**)
  | U n => U (su n)
(*  | RAW e => typeoftype(computetype(RAW e))(*evalexpr*)   *)
(**?  | _ => U ze **)
and typeofvalue (v:Value) : Type =
  case v of
    Var s => raise (excErr "todo: add type to Var")
  | Unit => UNIT
  | Bool _ => BOOL
  | String _ => STRING
  | Fun e => typeofexpr e
  | FUN te => typeoftexpr te
  | Type ty => typeoftype ty 
  | User (st,ty) => ty 
(**?  | _ => U ze **)
and typeofapp (e1, e2) : Type =
  let 
    val tye1 = typeofexpr(e1)
    val tye2 = typeofexpr(e2)
  in
    case tye1 of
 Pi r => (*if domain(r) = typeofexpr(e2) then*)(** TODO: add a check that a type is obtained **) (case (evalexpr (app (r,e1))) of
       Type ty => ty
     | _ => raise (excErr "Value of a family is not a type!")
    )
    (*else raise (excErr "Illegal function argument (PI)!")*)
 (**| IMP (X,Y) => if tye2=X then Y else raise (excErr "Illegal function argument!")**)
    | _ => raise (excErr "Expression is not a function!")
  end
and typeofappt (te1, te2) : Type =
  let 
    val tyte1 = typeoftexpr(te1)
    val tyte2 = typeoftexpr(te2)
  in
    case tyte1 of
 PI r => (evaltexpr (app (r,te1))) 
  (*case (evaltexpr (app (r,te1))) of
       Type ty => ty
     | _ => raise (excErr "Value of a family is not a type!")
    *)
    | _ => raise (excErr "Expression is not a function!")
  end
and typeofexpr (e:Expr) : Type =
  case e of
    var (st,ty) => ty
  | con va => typeofvalue va
  | abs ((st,ty),w) => Pi (abs ((st,ty), con (Type (typeofexpr w)))) 
  (** For non-dependent case: IMP (ty, typeofexpr w) **)
  | app (e1, e2) => typeofapp (e1, e2)
and typeoftexpr (e:TExpr) : Type =
  case e of
    var (st,ty) => ty
  | con va => typeoftype va
  | abs ((st,ty),w) => PI (abs ((st,ty), con (typeoftexpr w))) 
  (** For non-dependent case: IMP (ty, typeofexpr w) **)
  | app (e1, e2) => typeofappt (e1, e2)

and evalexpr (e:Expr) : Value = (** it is assumed that the output is a term **)
  case (computeE e) of
    var (st,ty) => Var st (*(st,ty)*)
     (** TODO: lookup in the global context "user_consts" first to checjk if it is there **)
     (*user_consts*)
     (*
     raise (excErr "That value is just a variable!") (** ? **)
     *)
     (*User (st, ty) (** need fix?! **) *)
  | con va => va  (* retrieving value. ??? cheking its type??? todo *)
  | abs ((st,ty),w) => (Fun (abs ((st,ty),w)))
  | app (e1, e2) => (Fun (app (e1, e2)))  (* ? rename constructor Fun to Exp maybe *)
and evaltexpr (e:TExpr) : Type = (** it is assumed that the output is a term **)
  case (computeT e) of
    var (st,ty) => VAR st (*(st,ty)*)
  | con va => va
  | abs ((st,ty),w) => 
      (raise (excErr "Can type be a lambda abstraction?.. not yet "))
  (*Fun (abs ((st,ty),w))*)
  | app (e1, e2) => 
      (raise (excErr "The type was not computed."))
    (** or return (RAW (app (e1, e2)))  maybe?  **)

(**
and 
compute (e:Expr) : Expr =
  case e of
    var (st,ty) => var (st,ty)
  | con va => con va
  | abs ((st,ty),w) => (* todo: try eta-reduction here *) 
          (abs ((st,ty), compute w)) (* going "in depth" will be more efficient *)
  | app (e1, e2) => 
     let
       val e1' = compute e1
       val e2' = compute e2
     in
       case e1' of
         abs ((st,ty),w) => substitute (st,ty) e2' w
       | con va => get_expr va (**!**)
       |  _ => raise (excErr "terra incognito")
     end
and substitute (w,ty) x u = (
  case u of 
    var (s,ty') => if (w=s) andalso (ty=ty') then x else var (s,ty')
  | con va => con va
  | abs ((s,ty'),e) => if (w=s) andalso (ty=ty') then abs((s,ty),e) else abs((s,ty),substitute (w,ty) x e)  (* todo: raise exception if variables of different type have the same name *)
  | app (e1,e2) => app (substitute (w,ty) x e1,substitute (w,ty) x e2)
)
**)

and computetype (ty:Type) : Type = (** it tries to simplify the type **)
  case ty of
    VAR s => VAR s
  | UNIT => UNIT
  | BOOL => BOOL
  | STRING => STRING
(*| IMP (A,B) => IMP (A,B) *)
  | Pi r => Pi (computeE r)
  | PI r => PI (computeT r)
  | U n => U n
(*
(*  | RAWE e => (evalexpr e) *)
  | RAWT e => (evaltexpr e)  (** check for errors! The result should not be "RAW" **)
  (* *)
*)
;
(*
val _ = (get_nondepfuntype_opt_ref := get_nondepfuntype_opt);
val _ = (get_nondepfuntypeT_opt_ref := get_nondepfuntypeT_opt);
*)

(**
The type "Value" is the main type. Every entity is in it.
**)
fun typeof (v:Value) : Value = Type (typeofvalue v);
val _ = (typeof_ref := typeof);

fun eval (v:Value) : Value =
  case v of
    Var s => Var s
  | Unit => Unit
  | Bool x => Bool x
  | String s => String s
  | Fun e => evalexpr e
  | FUN e => Type (evaltexpr e)
  | Type ty => Type (computetype ty)
  | User (st,ty) => User (st,ty) (** todo: add somewhere a lookup for a computation **)
;

fun APP (f:Value) (x:Value) : Value =
  case f of
    Fun fe => Fun (app (fe,(con x)))
  | _ => raise (excErr "error: application to non-function attempt")
; 







(**
Problem: not everything is of type "value". It must be uniform...

**)

(*fun IMP (A:Type) (B:Type) : Type = PI (abs (("_", A), con (Type B) ));*)

fun Pi' (x:string) (A:Type) (Bx:Type) : Type = Pi (abs ((x, A), con (Type Bx)));
fun PI' (a:string) (u:Type) (Ba:Type) : Type = PI (abs ((a, u), con (Ba)));

fun Imp (A:Type) (B:Type) : Type = Pi' "_" A B;
fun IMP (u:Type) (B:Type) : Type = PI' "_" u B;


fun Pi'' (x:string) (A:Type) (Bx:Expr) : Type = Pi (abs ((x, A), Bx));
fun PI'' (a:string) (u:Type) (Ba:TExpr) : Type = PI (abs ((a, u), Ba));

(** Sigma **)
(* con (Type (U ze)) *)



(** Formation **)
(*
val res =
let
*) 
(*
  val s3 : Type = PI (abs (("F", (VAR ("A", U ze))), con (Type (U ze)) )); (* a bit strange but ok*)
*)
(**
  val s4 = (VAR ("A", U ze));
**)
  val s4 = (VAR "A");  
  computetype s4;
  print_endl "qwwe";
  val s3 = PI' "F" s4 (U ze);
  val s2 : Type = Pi (abs (("G", s3), con (Type (U ze)) ));
  val s1 : Type = PI (abs (("A", U ze), con ( s2)));
  (*val Sigma : string ="Sigma"*)
  val res = (sSigma, s1);
(*
in
*)
  user_consts := res :: (!user_consts);
  res;
(*
end;
*)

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


