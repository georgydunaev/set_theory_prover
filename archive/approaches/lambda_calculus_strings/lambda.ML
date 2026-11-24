PolyML.use "fun";
PolyML.use "errorhandling";
PolyML.use "unicodedefs";
PolyML.use "nat";
PolyML.use "main";
PolyML.use "devhelpers";

(*** Completely new: **)

(** Trying to make a "natural numbers" types, to make n-ary functional symbols **)

(*
datatype 'a ZE = ZE;
datatype 'a SU = SU of 'a;
*)
(* same as list ...
datatype 'a NAT =
  ZE
| SU of 'a;

  datatype ZE = ZE;
  datatype t SU = SU;

*)


(*
struct NAT
  datatype t =

  datatype ZE = ZE;
  datatype t SU = SU;
end;*)


(*
struct PredSymb

  datatype 'n t =
    eZE of Term
  | eSU of
  val eZE : ZE t -> Term
  val eSU : Term * ('a SU) t -> 'a t

  val ZE : Term -> t

  val SU : (Term -> X PredSymb.t) -> (X SU) PredSymb.t

  datatype t =
  | fa of nat * (Term list -> Fm)

  (*Term list val valency*)

  val ab : (Term -> X PredSymb.t) -> (X SU) PredSymb.t
  val ap : (S N) PredSymb.t * Term -> N PredSymb.t

  type q = Term list;



  type t
end;
*)
(*
type PredSymb = nat * string
how to do static matching?..
datatype 'a SU =
SU of 'a  ;
TOO COMPLICATED: it is easier to implement dependent types
*)

(*datatype ZE = ZE;
datatype 'a SU = SU of 'a;
*)

(*
ap : (S N) PredSymb * Term -> N PredSymb

ap : 1 PredSymb * Term -> Term

datatype ZE = construct of Term list -> Term. ?


=

*)





(* type as part of variiable name...? *)

(*


type Name = string;
type 'type Vari = Name  * 'type;



signature ATOM =
sig
  type t
  val eq : t * t -> bool
  val isFree : t * t -> bool
  val isFreeCon : t * t -> bool
end;


structure Atom : ATOM =
struct
  type t = string
  val eq = (op =)
  val isFree = eq
  val isFreeCon = eq
end;
*)

(**********
signature ATOM =
sig
  type ''a t
  val eq : ''a t -> ''a t -> bool
  (*val isFree : ''a t -> ''a t -> bool*)
  (*val isFree : ''y t -> ''y t -> (''y t -> ''y -> bool ) -> bool*)
  val typeof : 'a t -> 'a;
end;


structure Atom : ATOM =
struct
  type ''y t = (string * (unit -> ''y));
  fun typeof (a:''y t) : ''y = (case a of (nm, f) => (f ()))
  fun eq (x1:''y t) (x2:''y t) =
    ((fst x1)=(fst x2)) andalso (eq (typeof x1) (typeof x2));



(*
  (** todo: functor **)
  fun isFree (isFreeExpr:''y t -> ''y -> bool ) (a:''y t) (e:''y t)  : bool = (
    (eq a e)
      orelse
    (case e of (nm, f) => (isFreeExpr a (f ())))
  );
*)


  (*(a:Atom.t) (e:Expr) : bool =*)
end;
***********)
(*((fst a)=(fst e))val eq = equ;

  type ''a t = (string * (unit -> ''a));

Maybe delayed computation of the type

 : unit -> ''a

U n : U (n+1)

fun U (n:nat) : Atom = ("U_"^(nat_toString n), (fn () => (fn m => U (su m)) );
(* old: type ''a t = (string * (''a option));*)
(string * (unit -> ''a))
*)

(**
datatype re =
  rc of (string * (unit -> re))
;


fun U (n:nat) : re =
  rc ("U_"^(nat_toString n), (fn () => U (su n) ))
;

fun typeof (r:re) : re = case r of rc (_,f) => (f ());

val U0 = U ze;
val U1 = typeof U0;
val U2 = typeof U1;
**)

(**NO NEED
signature ATOM =
sig
  type 'Expr t
  val intro: string * 'Expr -> 'Expr t;
  val destr: 'Expr t -> string * 'Expr
  (*
  val nameofa: 'Expr Atom -> string;
  val typeofa: 'Expr Atom -> 'Expr;
  *)
end

**)

signature LAZY =
sig
  eqtype 'a t
  val eager : 'a -> ('a t)
  val lazy : (unit -> 'a) -> ('a t)
  val force : 'a t -> 'a
  val force2 : 'a t * 'a t -> 'a * 'a
  val effequal : ((''a t)*(''a t)) -> bool
(*
  val eq : ((''a t)*(''a t)) -> bool
  val EQ : ((''a t)*(''a t)) -> bool
  val EQUAL : ((''a t)*(''a t)) -> bool
*)
end

structure Lazy :> LAZY =
struct
    (** Having parameter is better than having another "type a", because there is no need to choose between type and eqtype **)
    datatype 'a lazy_val =
      Unevaluated of (unit -> 'a)
    | Evaluated   of 'a

    type 'a t = 'a lazy_val ref

    (* Creates an eager value from a value *)
    fun eager v = ref (Evaluated v);

    (* Creates a lazy value from a function *)
    fun lazy f = ref (Unevaluated f);

    (* Forces evaluation of the lazy value *)
    fun force r =
      case !r of
        Evaluated v => v
      | Unevaluated f =>
          let
            val v = f ()
          in
            r := Evaluated v;
            v
          end;

    fun force2 (r1,r2) = ((force r1),(force r2));

    (* Effective equality. Unfortunately it does not overrides primitive comparison. *)
    fun effequal p = (op =) (force2 p)
(*
    val eq = equal
    val EQ = equal
    val EQUAL = equal
*)
end;

print_endl "TEST EFF";
(Lazy.eager 0) = (Lazy.lazy (fn _ => 0));

curry Lazy.effequal (Lazy.eager 0) (Lazy.lazy (fn _ => 0));


(* good but thereis better
signature LAZY =
sig
  type 'ty t
  val intro: 'ty -> 'ty t;
  val destr: 'ty t -> 'ty
end

structure Lazy:>LAZY =
struct
  type 'ty t = (unit -> 'ty)
  fun intro (e:'ty  ) = (fn (_:unit) => e);
  fun destr (f:'ty t) = (f ());
end;
*)
  (** good, no need
structure Atom:>ATOM =
struct
  (*type 'Expr Atom = Atom*)
  datatype 'Expr t =
    atom of string * (unit -> 'Expr)
  fun intro (s,e) = atom (s, fn (_:unit) => e);
  fun destr (a:'Expr t) = case a of atom (s,f) => (s,(f ()));
  (*
  fun nameofa (a:Atom) : string = case a of atom (s,_) => s;
  fun typeofa (a:Atom) : Expr = case a of atom (_,f) => (f ());
  *)
end;
**)
(*888888*)
signature ATOM =
sig
  eqtype Atom
  eqtype Expr
  eqtype BExpr
  (*
  val intro: string * 'Expr -> 'Expr t;
  val destr: 'Expr t -> string * 'Expr
  *)
  (*
  val nameofa: 'Expr Atom -> string;
  val typeofa: 'Expr Atom -> 'Expr;
  *)
  val atom : string * Expr -> Atom;
  val mota : Atom -> string * Expr;
  val nameof_Atom : Atom -> string;
  val typeof_Atom : Atom -> Expr;
  val equal_Atom : Atom->Atom -> bool

  val Atom_toString : bool -> Atom -> string;
end;
(*
structure Atom:>ATOM =
struct
end;
*)
signature EXPR =
sig
(*
  eqtype Atom
  eqtype Expr
  eqtype BExpr

  val atom : string * Expr -> Atom;
  val nameof_Atom : Atom -> string;
  val typeof_Atom : Atom -> Expr;


  val Atom_toString : bool -> Atom -> string;
*)
  include ATOM

  val typeof : Expr -> Expr;

  (** General **)
  val var : Atom -> Expr;
  val con : Atom -> Expr;
  val abs : BExpr -> Expr;
  val app : Expr * Expr -> Expr;
  val bind : Atom * Expr -> BExpr;
  (** Terms **)
  val Unit : Expr;
  val Bool : bool -> Expr;
  val String : string -> Expr;
  (** Types **)
  val UNIT : Expr;
  val BOOL : Expr;
  val STRING : Expr;
  val PI : BExpr -> Expr
  (** Universes **)
  val UN : nat -> Expr;
  (** Pretty-printing **)
  val Expr_toString : bool -> Expr -> string;
  val BExpr_toString : bool -> BExpr -> string;
  val compute : Expr -> Expr
end;


structure Expr :> EXPR =
struct
  datatype Atom =
    latom of string * (Expr Lazy.t)
  and Expr =
  (** General **)
    var of Atom (*Expr Atom.t*)
  | con of Atom (*Expr Atom.t*)
  | abs of BExpr
  | app of Expr * Expr
  (** Terms **)
  | Unit
  | Bool   of bool
  | String of string
  (** Types **)
  | UNIT
  | BOOL
  | STRING
  | PI of BExpr
  (** Universes **)
  | UN of nat
  and BExpr =
    bind of Atom * Expr
  ;

  type Term = Expr
  type Type = Expr
  type Judgment = Term * Type

  (*
  type Atom = Expr Atom.t;
  fun nameofa (a:Atom) : string = fst (Atom.destr a);
  fun typeofa (a:Atom) : Expr   = snd (Atom.destr a);
  *)
  fun atom (s,ty) = (latom (s, Lazy.eager ty));
  fun mota (latom (n,lt):Atom) = (n,Lazy.force lt);
  fun nameof_Atom (latom p:Atom)       : string = fst p;
  fun typeof_Atom (latom p:Atom)       : Expr   = Lazy.force (snd p);
  fun equal_Atom (latom (n1,lt1):Atom) (latom (n2,lt2):Atom) : bool =
    ((n1=n2) andalso (Lazy.effequal (lt1,lt2)));

  (**!!! fix it **)fun compute_Atom (latom (na,lty):Atom) : Atom   = (Lazy.force lty; latom (na, lty));

(*  fun toString (f:Expr) : string =
    case f of
      var of Atom (*Expr Atom.t*)
    | con of Atom (*Expr Atom.t*)
    | abs of BExpr
    | app of Expr * Expr
    | PI of BExpr
    | UN of nat*)

  fun prpa s1 s2 = paren (s1^""^s2);

  (* TODO*)
  fun get_nondepfuntype_opt (r:BExpr) : (Type * Type) option =
    let
      val (bind (a,w)) = r  (*get_absE r*)
      val (x,ty1) = mota a
      val ty2 = w (*typeof w *)
    in
      (*print_endl "A";*)
      (if isFree a w then NONE else SOME (ty1,ty2))
    end
  and
    (** "itiste" is true for term, and false for type **)
    isFreeB (a:Atom) (be:BExpr) : bool = (
      (*print_endl "B";*)
      (case be of
        bind (a', e) =>
          if (equal_Atom a a') then
            false
          else
            (
              (isFree a e)
            orelse
              (isFree a (typeof_Atom a'))
            )
       )
    )
  and isFree (a:Atom) (v:Expr) : bool = (
        (*print_endl "C";*)
        case v of
        (** General **)
          var a' => (equal_Atom a a')
        | con a' => isFree a (typeof_Atom a')
        | abs be => isFreeB a be
        | app (e1, e2) => ((isFree a e1) orelse (isFree a e2))
        (** Terms **)
        | Unit => false
        | Bool _ => false (*const, but later a reflection will be developed *)
        | String _ => false
        (** Types **)
        | UNIT => false
        | BOOL => false
        | STRING =>false
        | PI r => (isFreeB a r) (**!false**) (**orelse (isFreeType (x',ty') (typeofexpr r)) **)
        (** Universes **)
        | UN n => false
      )
  and Judgment_toString ((e,ty):Judgment) : string = (paren
      (
        (Expr_toString false e)
      ^":"^
        (Expr_toString false ty)
      )
    )
  and Atom_toString (itiste:bool) (a:Atom) : string =
    case a of
      latom (s,le) => (
        if itiste then
          (paren (s^":"^(Expr_toString false (Lazy.force le))))
        else
          s
      )
  and Expr_toString (itiste:bool) (e:Expr) : string =
    case e of
    (** General **)
      var a  => (if itiste then prpa "var " (Atom_toString itiste a) else (Atom_toString itiste a))
    | con a  => (if itiste then prpa "con " (Atom_toString itiste a) else (Atom_toString itiste a))
    | abs be => ((prpa sLam (BExpr_toString itiste be))^(if itiste then ":"^(Expr_toString false (typeof e)) else ""))
    | app (e1, e2) => paren((Expr_toString itiste e1)^" "^(Expr_toString itiste e2))
    (** Terms **)
    | Unit => "()"
    | Bool b => (if b then "true" else "false")
    | String s => "\""^s^"\""
    (** Types **)
    | UNIT => "UNIT"
    | BOOL => "BOOL"
    | STRING => "STRING"
    | PI be => (
      case (get_nondepfuntype_opt be) of
        NONE => sPi ^ (paren(BExpr_toString itiste be))
      | SOME (ty1,ty2) => paren((Expr_toString itiste ty1)^sImpl^(Expr_toString itiste ty2))
     )
    (** Universes **)
    | UN n =>   Atom_toString itiste (atom ("U"^(Nat.toString n), UN (su n)))
  and BExpr_toString (itiste:bool) (be:BExpr) : string =
    case be of
      bind (a, e) => paren((Atom_toString true a)^sMaps^(Expr_toString false e))
  and typeof  (e:Expr) : Expr = (
    case e of
    (** General **)
      var a' => typeof_Atom a'
    | con a' => typeof_Atom a'
    | abs be => PI (case be of bind (a, e) => bind (a, typeof e))
    | app (e1, e2) => (
      let
        val tye1 = typeof(e1)
        val tye2 = typeof(e2)
      in
        case tye1 of
          PI r => ( UN ze (** TODO **)
            (*case (evalexpr (app (r,e1))) of
              Type ty => ty
            | _       => raise (excErr "Value of a family is not a type!")*)
          )
        | _ => raise (excErr "Expression is not a function!")
      end)
    (** Terms **)
    | Unit => UNIT
    | Bool b => BOOL
    | String s => STRING
    (** Types **)
    | UNIT => (UN ze)
    | BOOL => (UN ze)
    | STRING => (UN ze)
    | PI be =>

    (UN ze) (**TODO!**)
    (** Universes **)
    | UN n => UN (su n)
  );
  (* con (latom ("U_"^(nat_toString n), Lazy.lazy (fn () => U (su n) )))*)





  (** l list of atoms "above" , i.e context! **)
  fun substitute l a x e = (
    case e of
      var a' => (
        if eq_Atom a a' then
          (* only if x has no free occurences of any variable from l *)
          if
            (List.foldr (fn (ne,b) => (b orelse (isFree a x))) false l)
          then
            raise (excErr "illegal subst")
          else
            x
        else
          (
            let
              val (na,ty) = mota a'
              val a'' = atom (na, substitute l a x ty)
            in
              var a''
            end
          )
      )
    | con va => con va
    | abs be => abs (bsubstitute l a x be)
    | app (e1,e2) => app (substitute l a x e1, substitute l a x e2)
  )
  and bsubstitute l a x be = (
    case be of
      bind (a',e) => (bind (a', if eq_Atom a a' then e else (substitute (a'::l) a x e)))
  )
  and compute (e: Expr) : Expr =
    case e of
    (** General **)
      var a => var (compute_Atom a)
    | con a => con (compute_Atom a)
    | abs be => abs (compute_BExpr be)
    | app (e1, e2) =>
       let
         val e1' = compute e1
         val e2' = compute e2
       in
         case e1' of
           abs (bind (a',w)) => substitute [] a' e2' w
         | con va => app (e1', e2') (*get_expr va (**!**)*)
         |  _ => raise (excErr "terra incognito")
       end
    (** Terms **)
    | Unit => Unit
    | Bool b => Bool b
    | String s => String s
    (** Types **)
    | UNIT => UNIT
    | BOOL => BOOL
    | STRING => STRING
    | PI be => PI (compute_BExpr be)
    (** Universes **)
    | UN n => UN n
  and compute_BExpr (be:BExpr) : BExpr = (
    case be of
      bind (a',e) => (* todo: try eta-reduction here *)
        (bind (compute_Atom a', compute e)) (* going "in depth" may be more efficient *)
  )
  and eq_Expr (e1:Expr) (e2:Expr) = ((compute e1) = (compute e2))

  and eq_Atom (x1:Atom) (x2:Atom) =
    ((nameof_Atom x1) = (nameof_Atom x2)) andalso (eq_Expr (typeof_Atom x1) (typeof_Atom x2));


  (** lazy evaluation are needed to avoid infinite descend
  fun U (n:nat) : Expr =
    con (Atom.intro ("U_"^(Nat.toString n), U (su n) ))
  ;
  *)
(** No need anymore
  (** Universes **)
  fun U (n:nat) : Expr =
    con (latom ("U_"^(Nat.toString n), Lazy.lazy (fn () => U (su n) )))
  ;
**)
  (*fun isFree_Atom (a:Atom) (e:Atom)  : bool = (
    (eq_Atom a e)
      orelse
    (case e of atom (nm, ty) => (isFreeExpr a (f ())))
  )
  and*)
   (*** REPEATED CODE
  fun isFree (a:Atom) (e:Expr) : bool =
    case e of
      var a' => (eq_Atom a a') orelse (isFree a (typeof_Atom a')) (**sic!**)
    | con va => isFree a (typeof_Atom va)
    | abs be => bisFree a be
    | app (e1, e2) =>
    (
      (isFree a e1)
        orelse
      (isFree a e2)
    )
  and bisFree (a:Atom) (be:BExpr) : bool = (
    case be of
     bind (a',e) => (if eq_Atom a a' then false else isFree a e)
  )
  ****)

end;

open Expr;

PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(Atom_toString true v));
PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(Expr_toString true v));
PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(BExpr_toString true v));

(**
This code must fail here despite being ok, because it must not possible to define lazy constructions outside of structure of expressions.
  fun U (n:nat) : Expr =
    con (latom ("U_"^(nat_toString n), Lazy.lazy (fn () => U (su n) )))
  ;
**)
(*val U0 = U ze;*)
val U0 = UN ze;
val U1 = typeof U0;
val U2 = typeof U1;
print_endl "0";
val s0 : string * Expr = ("x",STRING);
(*fun s0 () : string * Expr = ("x",STRING);*)
print_endl "1";
val s1 = atom s0;
print_endl "2";
val s2 = var s1;
val s3 = bind (s1,s2);
val s4 = abs s3;

val idX = abs (bind ((atom ("x",STRING)), var (atom ("x",STRING))));
val idX_type = typeof idX; (* "X->X" , or sth like "Pi (x:X) X" *)



(*!*)
val res = compute (app (idX, (String "test")));
val idF = abs (bind (atom ("y",idX_type), var (atom ("y",idX_type))));

val idF_type = typeof idF;
val idF_type_type = typeof idF_type;
val idF_type_type_type = typeof idF_type_type;


(** TESTS in older lang
val idX = abs (bind ((atom ("x",STRING)), var (atom ("x",STRING))));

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


*)





(*
functor make_expr (structure Atom : ATOM) (*: ... *) =
struct

structure Expr =
struct
  datatype 'a t =
    var of 'a
  | con of 'a
  | abs of 'a b
  | app of ('a t) * ('a t)
  and 'a b =
    bind of 'a * ('a t)

end;


fun isFree (a:Atom.t) (e:Expr.t) : bool =
  case e of
    var a' => (Atom.eq a a') orelse (isFree a (Atom.typeof a'))
    (*Atom.isFree isFree a va (*Atom.eq a a'*)*)
  | con a' => (isFree a (Atom.typeof a')) (*Atom.isFree isFree a va (**?**)*)
  | abs be => bisFree a be
  | app (e1, e2) =>
  (
    (isFree a e1)
      orelse
    (isFree a e2)
  )
and bisFree (a:Atom.t) (be:BExpr) : bool = (
  case be of
   bind (a',e) => if Atom.eq (a,a') then false else

);

end;
*)



(**
Atom's type is an expression.
Expression is made of atoms.
**)
(****
datatype collect =
  co of (collect Atom.t) Expr.t

val UU = co (Expr.con ("U", NONE));
****)

(*********************

(*
\208\144\209\130\208\190\208\188 \208\183\208\176\208\178\208\184\209\129\208\184\209\130 \208\190\209\130 \208\178\209\139\209\128\208\176\208\182\208\181\208\189\208\184\209\143, \208\191\208\190\209\141\209\130\208\190\208\188\209\131 'a.
\208\161\208\189\208\176\209\135\208\176\208\187\208\176 \208\191\208\190 \208\191\208\176\209\128\208\176\208\188\208\181\209\130\209\128\208\184\208\183\208\190\208\178\208\176\208\189\208\189\208\190\208\188\209\131 \208\176\209\130\208\190\208\188\209\131 \208\191\208\190\208\187\209\131\209\135\208\184\208\188 \208\191\208\176\209\128\208\176\208\188\208\181\209\130\209\128\208\184\208\183\208\190\208\178\208\176\208\189\208\189\209\139\208\181 \208\178\209\139\209\128\208\176\208\182\208\181\208\189\208\184\209\143.
...

datatype collect =
  co of (collect Atom.t) Expr.t


\208\154\208\176\208\186 \208\184\208\183\208\177\208\181\208\182\208\176\209\130\209\140 \208\183\208\176\209\134\208\184\208\186\208\187\208\184\208\178\208\176\208\189\208\184\209\143? \209\130\208\190\208\187\209\140\208\186\208\190 \208\183\208\176 \209\129\209\135\209\145\209\130 \209\131\208\189\208\184\208\178\209\145\209\128\209\129\208\190\208\178, \208\186\208\190\209\130\208\190\209\128\209\139\208\181 \208\189\208\181 \208\183\208\176\208\178\208\184\209\129\209\143\209\130 \208\189\208\184 \208\190\209\130 \209\135\208\181\208\179\208\190.
*)

(*
fun eq (w,ty) (s,ty') = ((w=s) andalso (ty=ty');
*)


functor make_expr (structure Atom : ATOM) (*: ... *) =
struct

datatype Expr =
  var of Atom.t
| con of Atom.t
| abs of BExpr
| app of Expr * Expr
and BExpr =
  bind of Atom.t * Expr
;

(*a = (x',ty') *)

fun isFree (a:Atom.t) (e:Expr) : bool =
  case e of
    var a' => Atom.eq (a,a')
  | con va => Atom.isFreeCon a va (**?**)
  | abs be => bisFree a be
  | app (e1, e2) =>
  (
    (isFree a e1)
      orelse
    (isFree a e2)
  )
and bisFree (a:Atom.t) (be:BExpr) : bool = (
  case be of
   bind (a',e) => if Atom.eq (a,a') then false else

);

;



(* l list of atoms "above" , i.e context! *)
fun substitute l a x u = (
  case u of
    var a' => (
      if Atom.eq (a,a') then
       (if notbad l x then x else raise (excErr "illegal subst"))
      else
       (var a')
    )
  | con va => con va
  | abs be => abs (bsubstitute l a x be)
  | app (e1,e2) => app (substitute a x e1, substitute a x e2)
)
and bsubstitute l a x be = (
  case be of
   bind (a',e) => (bind (a', if Atom.eq (a,a') then e else (substitute (a'::l) a x e)))
);

(*
fun substitute a x u = (
  case u of
    var a' => if Atom.eq (a,a') then x else var a'
  | con va => con va
  | abs be => abs (bsubstitute a x be)
  | app (e1,e2) => app (substitute a x e1, substitute a x e2)
)
and bsubstitute a x be = (
  case be of
   bind (a',e) => (bind (a', if Atom.eq (a,a') then e else (substitute a x e)))
);
*)


end


datatype 'atom GExpr =
  var of 'atom
| con of 'atom
| abs of 'atom GBExpr
| app of ('atom GExpr) * ('atom GExpr)
and 'atom GBExpr =
  bind of 'atom * 'atom GExpr
;



(*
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


  datatype Atom =
    atom of string * (unit -> Expr)
  and Expr =
    var of Atom
  | con of Atom
  | abs of BExpr
  | app of Expr * Expr
  | PI of BExpr
  and BExpr =
    bind of Atom * Expr

*)
**********************)
