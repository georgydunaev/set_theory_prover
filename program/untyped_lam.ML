(** UNTYPED LAMBDA CALCULUS **)

datatype nat =
  zero
| succ of nat
;

datatype pos =
  one
| suc of pos
;
(*| FV  of string*) (*free variable?*)

datatype 'v rExp =
  Var of ('v)
| Lam of ('v rExp)
| App of (('v rExp) * ('v rExp))
;

type Exp = pos rExp;

(*
datatype Exp =
  Var of pos
| Lam of Exp
| App of Exp * Exp
;
*)


fun i2n (x:int) : nat =
  case x of
    0   => zero
  | x => if (0 < x) then (i2n (x-1)) else (ERROR "negative number")
;

fun i2p (x:int) : pos =
  if (x = 1) then one
  else if (1 < x) then (suc (i2p (x-1)))
  else (ERROR "non-positive number")
;

fun p2i (p:pos) : int =
  case p of
    one   => 1
  | suc x => (1+(p2i x))
;

(**
Substitution 

The substitution in De Bruijn lambda term is simply changing free variable with some lambda expressions...

**)
(* *)

val abc = ["x","y","z","a","b","c","d","e","f","g","h","i","j"];

fun i2s pos i = List.nth (abc,pos-i);

fun p2s pos p = i2s pos (p2i p);

fun Exp2s (pos:int) (e:Exp) : string =
  case e of
    Var v => (p2s pos v)
  | Lam w => "(L "^(i2s pos 0)^"."^(Exp2s (pos+1) w)^")"
  | App (e1,e2) => "("^(Exp2s pos e1) ^ " " ^ (Exp2s pos e2)^")"
;

val a1 = (App ((Var (i2p 3)),(Var (i2p 1))));
val a2 = (App ((Var (i2p 2)),(Var (i2p 1))));

val combS : Exp = Lam (Lam (Lam (App (a1, a2)) ));

val sS = Exp2s 0 combS;

print_endl sS;

(**

(L M) N
**)
 
fun beta (M:Exp) (N:Exp) = M
;
 


(*
structure LambdaExp :
signature
end
=
struct
datatype Exp =
  Var of string
| Lam of (string * Exp)
| App of (Exp * Exp)
;
end
*)
(*datatype Exp =
  Var of string
| Lam of (string * Exp)
| App of (Exp * Exp)
;*)
(*
(*fun combI (x:Exp) : Exp = x; *)
(** Ix = x **)
val combI = Lam ("x",(Var "x"));
(** Kxy = x **)
val combK = Lam ("x",Lam ("y",(Var "x")));
(** Sxyz = ((xz)(yz)) **)
val combS = Lam ("x",Lam ("y",Lam ("z",App ((App ((Var "x"),(Var "z")), (App ((Var "y"),(Var "z"))))))));
*)
(*
fun substitute (v:string) (M:Exp) (N:Exp) =
  case N of
    Var s => if s=v then N
  | Lam (s,e) => if s=v then (s,e) else (if )  

https://en.wikipedia.org/wiki/De_Bruijn_index
https://en.wikipedia.org/wiki/De_Bruijn_notation

https://en.wikipedia.org/wiki/Let_expression
*)

(**

To see the output of lists fully, use "PolyML.print_depth 1000;".


https://stackoverflow.com/questions/37517526/inspect-values-in-a-structure-in-poly-ml

(#allStruct PolyML.globalNameSpace) ();

https://www.polyml.org/documentation/Reference/PolyMLNameSpace.html#nameSpace

val uuu = Option.valOf ((#lookupStruct PolyML.globalNameSpace) "List");


PolyML.NameSpace.Structures.content uuu;

PolyML.NameSpace.Structures.name uuu;
val it = "List": string
PolyML.NameSpace.Structures.code uuu;
val it = ?: PolyML.CodeTree.codetree
PolyML.CodeTree.pretty (PolyML.NameSpace.Structures.code uuu);
val it = PrettyString "LIT <long word data>": PolyML.pretty

???
PolyML.prettyPrint (output, width) (PolyML.CodeTree.pretty (PolyML.NameSpace.Structures.code uuu));

**)

(**
fun  : string -> Exp =
*)

(*
val uuu = Option.valOf ((#lookupStruct PolyML.globalNameSpace) "List");
val uuu = ?: PolyML.NameSpace.Structures.structureVal
PolyML.NameSpace.Structures.contents uuu;
val it =
   {allFix = fn, allFunct = fn, allSig = fn, allStruct = fn, allType = fn,
    allVal = fn, enterFix = fn, enterFunct = fn, enterSig = fn, enterStruct =
    fn, enterType = fn, enterVal = fn, lookupFix = fn, lookupFunct = fn,
    lookupSig = fn, lookupStruct = fn, lookupType = fn, lookupVal = fn}:
   PolyML.NameSpace.nameSpace
(#allVal (PolyML.NameSpace.Structures.contents uuu)) ();
val it =
   [("map", ?), ("drop", ?), ("tl", ?), ("collate", ?), ("Empty", ?),
    ("null", ?), ("::", ?), ("@", ?), ("foldr", ?), ("all", ?), ("foldl", ?),
    ("length", ?), ("nil", ?), ("getItem", ?), ("nth", ?), ("filter", ?),
    ("revAppend", ?), ("concat", ?), ("exists", ?), ("last", ?), ("app", ?),
    ("partition", ?), ("find", ?), ("hd", ?), ("rev", ?), ("tabulate", ?),
    ("take", ?), ("mapPartial", ?)]:
   (string * PolyML.NameSpace.Values.value) list
*)
(*
val uuu = Option.valOf ((#lookupStruct PolyML.globalNameSpace) "String");
val uuu = ?: PolyML.NameSpace.Structures.structureVal
(#allVal (PolyML.NameSpace.Structures.contents uuu)) ();
val it =
   [("isSubstring", ?), ("compare", ?), ("map", ?), ("toString", ?),
    ("fromCString", ?), ("substring", ?), ("str", ?), ("size", ?),
    ("explode", ?), ("translate", ?), ("isSuffix", ?), ("collate", ?),
    (">", ?), ("<", ?), ("toCString", ?), ("sub", ?), ("fields", ?),
    ("concatWith", ?), ("^", ?), ("concat", ?), ("tokens", ?),
    ("isPrefix", ?), (">=", ?), ("scan", ?), ("<=", ?), ("fromString", ?),
    ("maxSize", ?), ("extract", ?), ("implode", ?)]:
   (string * PolyML.NameSpace.Values.value) list
*)

(*
val li = Option.valOf ((#lookupStruct PolyML.globalNameSpace) "List");

val pp = PolyML.NameSpace.Structures.print (li,40,NONE);
PolyML.prettyPrint (print, 40) pp;

ALMOST!

val LI = (Option.valOf ((#lookupSig PolyML.globalNameSpace) "LIST"));
val PP = PolyML.NameSpace.Signatures.print (LI,40,NONE);
PolyML.prettyPrint (print, 40) PP;

(#allSig PolyML.globalNameSpace) ();
*)


