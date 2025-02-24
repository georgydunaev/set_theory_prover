(*
Here the mechanism of theories will be implemented.

https://github.com/polyml/polyml/tree/master/basis
*)

(*
polyc program.ML ; ./a.out
sed -i 's/[[:blank:]]*$//' program.ML

polyc program.ML & ./a.out
rlwrap poly --use program.ML

*)

PolyML.print_depth 1000;
fun print_endl s = print (s^"\n")
exception excErr of string
fun ERROR s = (raise (excErr s));
(** Error strings **)
val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution."

signature SET =
sig
  eqtype 'a t
  val empty: ('a t)
  val contains: (''a t) * ''a -> bool
  val insert: (''a t) * ''a -> (''a t)
  val isEmpty: ('a t) -> bool
  val toList: ('a t) -> 'a list 
end;

structure Set :> SET =
struct
  (* Explicitly require 'a to be an equality type *)
  type 'a t = 'a list 
  val empty = ([] : 'a t)
  fun contains(s:''a t, n:''a) = List.exists (fn (elem:''a) => elem = n) s
  fun insert(s:''a t, n:''a) = if contains (s,n) then s else (n :: s)
  fun isEmpty(s) = List.null s
  fun toList(s) = s
end;

Set.empty;

(* Just a simple implicational part of propositional formulas.
I'm trying to make contexts derivable. And then add them in a "complexity-free" way. 
Also it is for development of theories mechanism.
*)
datatype Fm =
  CAtom of string
| CImpl of (Fm * Fm)
;

fun Atom s     = CAtom s;
fun Impl f1 f2 = CImpl (f1, f2);

fun   Fm_eq (f1:Fm  ) (f2:Fm  ) : bool = (f1 = f2)

infix -->
val op --> = CImpl

val A = Atom "A";
val B = Atom "B";
val C = Atom "C";
(A --> B);

(** PLAN: make functor without type of the output, which will "forget" the type, but preserve fields *)
(*
  datatype w = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of w * w
  | use_axiom of Fm
*)
signature DERIVATION =
sig
(*  datatype t = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of t * t
  | use_axiom of Fm

  type t = w*)
(** original, works:**)
  type t

  val A1 : Fm * Fm -> t
  val A2 : Fm * Fm * Fm -> t
  val MP : t * t -> t

  val use_axiom : Fm -> t (* adds an axiom regardless whether it's alreaddy added *)  
(**)
  val toString : t -> string  (* For debugging purposes *)
  
  (*val make_pp : unit -> unit*)
end;

fun paren s = "("^s^")"
(*fun parenf s flag = if flag then paren s else s*)
val sImpl = "\226\134\146 " (*→*)
val sDerives = "\226\138\162 "

fun Fm2str (f:Fm) : string =
  case f of
    CAtom s => s
  | CImpl (f1, f2) => paren ((Fm2str f1)^sImpl^(Fm2str f2))
;


fun Fm_show (f:Fm) = print_endl (Fm2str f)
;

fun A1_fm ((A:Fm),(B:Fm)) : Fm = (
 A-->(B-->A)
);
fun A2_fm ((A:Fm),(B:Fm),(C:Fm)) : Fm = (
 (A-->(B-->C))-->((A-->B)-->(A-->C))
);
(*fun MP_fm (A:Fm)(B:Fm)(B:Fm) : Fm = (
 (A-->(B-->C))-->((A-->B)-->(A-->C))
);*)

fun MP_fm ((FA1:Fm),(FAtoB:Fm)) : Fm =
  case FAtoB of
    CImpl (FA2,FB) =>
        if (Fm_eq FA1 FA2) then
          FB (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print "FA1 := ";
          Fm_show FA1;
          print "FA2 := ";
          Fm_show FA2;
          ERROR ("MP: antecedental formula FA1 is different from FA2.")
          (*ERROR ("MP: antecedental formula "^Fm2str(FA1)^" is different from "^Fm2str(FA2)^".")*)
        )
  | _ => ERROR "MP: not even an implication."
;

(*
fun FmBase_toString (f:Fm) = (
"["^(List.map Fm2str ) ^"]"
^sDerives^(Fm2str f)
);
*)

(** cannot be used.
fun make_pp toStr =
let 
  fun prettyStruct _ _ v = PolyML.PrettyString(toStr v);
in 
 PolyML.addPrettyPrinter prettyStruct
end;
**)

structure FmBase:>DERIVATION =
struct
  type t = Fm

  val A1 = A1_fm
  val A2 = A2_fm
  val MP = MP_fm
  
  (*val toString = FmBase_toString (*Fm2str*)*)
  (*
  fun toString (f:Fm) = 
  ( "["^(String.concatWith "," (List.map Fm2str (Set.toList (!axioms)))) ^"]"^sDerives^(Fm2str f))
  *)
  
  fun use_axiom (f:Fm) : t = f
  
  fun toString (f:t) : string  = (Fm2str f)

(*
fun make_pp () =
let 
  fun prettyStruct _ _ v = PolyML.PrettyString(toString v);
in 
 PolyML.addPrettyPrinter prettyStruct
end;
*)

end
;

(*val () = make_pp FmBase.toString;*)
(*FmBase.make_pp ();*)

(**
PolyML.PrettyString: string -> PolyML.pretty
PolyML.addPrettyPrinter: (int -> 'a -> 'b -> PolyML.pretty) -> unit
**)

(* good
fun prettyFmBase _ _ v = PolyML.PrettyString(FmBase.toString v);
val () = PolyML.addPrettyPrinter prettyFmBase;
*)

(*
val () =
let 
  fun prettyFmBase _ _ v = PolyML.PrettyString(FmBase.toString v);
in 
 PolyML.addPrettyPrinter prettyFmBase
end;
*)

PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(FmBase.toString v));

(* It should be a functor which bookshelves axioms, or, losely speaking, adds setoid "context"*)
signature Stmt =  (*Axms?*)
sig
  include DERIVATION

  
(* good  
  val axioms : (Fm list) ref (* Reference to the list of used axioms *)
*)

  val axioms : (Fm Set.t) ref (* Reference to the list of used axioms *)
  
end;


(** common functions **)
val fst = (fn (x,_)=>x)
val snd = (fn (_,y)=>y)

functor Axms (M : DERIVATION) : Stmt =
struct
  open M
(*  type Thm = M.Thm * unit *)

(* GOOD 
  val axioms = ref [];
  val use_axiom = (fn (f:Fm) => (axioms:= f::(!axioms); f) )
*)

  val axioms = ref (Set.empty : Fm Set.t);
  val use_axiom = (fn (f:Fm) => (axioms:= Set.insert ((!axioms), f); M.use_axiom f) );

  val toString = (fn (f:t) => 
  ( "["^(String.concatWith "," (List.map Fm2str (Set.toList (!axioms)))) ^"]"^sDerives^(M.toString f)));

end;

structure Stmt = Axms(FmBase);



(** Idea: to do a structure that creates a pretty printer function for every structure with contains at least field toString **)

(*signature
toString*)

functor MakePP (M : sig type t; val toString: t -> string end) : sig val pp:unit->unit end = 
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(M.toString v));
end;



(*functor MakePP (M : FmBase) : Stmt =*)

(* it works
structure ThmAxms_pp =
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(ThmAxms.toString v));
end;

ThmAxms_pp.pp ();
*)
(*** noneed
signature ThmAxmsPrf =
sig
  include ThmAxms
(*
  val prf : Thm -> Prf
  val derive : Prf -> Stmt
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
*)
end;
**)

(*
For the deduction theorem I need a proof object.
*)


structure Prf:DERIVATION =
struct
  datatype t = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of t * t
  | use_axiom of Fm

  (*type t = Prf*)
  
  fun toString p = (case p of
    A1 (f1,f2) => "A1("^(Fm2str f1)^","^(Fm2str f2)^")"
  | A2 (f1,f2,f3) => "A2("^(Fm2str f1)^","^(Fm2str f2)^","^(Fm2str f3)^")"
  | MP (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom f => "AX("^(Fm2str f)^")"
  );
(* also good!
  datatype Prf = 
    A1_prf of Fm * Fm
  | A2_prf of Fm * Fm * Fm
  | MP_prf of Prf * Prf
  | use_axiom_prf of Fm

  type t = Prf
  
  val A1 = A1_prf
  val A2 = A2_prf
  val MP = MP_prf
  val use_axiom = use_axiom_prf
  fun toString p = (case p of
    A1_prf (f1,f2) => "A1("^(Fm2str f1)^","^(Fm2str f2)^")"
  | A2_prf (f1,f2,f3) => "A2("^(Fm2str f1)^","^(Fm2str f2)^","^(Fm2str f3)^")"
  | MP_prf (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom_prf f => "AX("^(Fm2str f)^")"
  );
*)
end;

fun times (f:'a->'b) (g:'x->'y) : ('a * 'x) -> ('b * 'y) = (fn (a,x) => (f(a),g(x))); 
fun delta x = (x,x);
fun swap ((a,b),(c,d)) = ((a,c),(b,d));

(*functor Product (structure M1 : DERIVATION structure M2 : DERIVATION) : DERIVATION =*)

functor Product (structure M1 : DERIVATION structure M2 : DERIVATION) :> DERIVATION =
(*functor Product (structure M1 structure M2 ) =*)
struct
  type t = M1.t * M2.t

  val A1 = ((times M1.A1 M2.A1) o delta)
  val A2 = ((times M1.A2 M2.A2) o delta)
  val MP =  (times M1.MP M2.MP) o swap
  
(*  val use_axiom = (fn (f:Fm) => (axioms:= Set.insert ((!axioms), f); f) ) *)
  val use_axiom = ((times M1.use_axiom M2.use_axiom ) o delta)


  val axioms = ref (Set.empty : Fm Set.t); (*= M1.axioms = M2.axioms , it's the same in both structures, since it doesn't depend on Thm *)
  
  
  val toString = ( (fn (s1,s2) => (s1^":"^s2)) o (times M1.toString M2.toString) ) (*(op ^)*)
  
  (*val make_pp = M1.make_pp*)
end;


(*
structure ThmWithPrf:>ThmWithPrf =
struct
  type t = Fm * Prf

(*
  ...
  fun deduction : Thm -> Thm  = ...
*)
end;
*)


(*open ThmBase;*)
(*open ThmAxms;*)


structure S = struct end;

structure S = FmBase;
structure S = Stmt; (*axioms are "Shelve"d*)

structure S = Product(structure M1 = Prf structure M2 = Stmt);

(** Demonstration: **)
(*val step1 = (A1 C C);*)

structure RRR = MakePP(S); RRR.pp ();

val step1 = S.use_axiom (A1_fm (C,C));
val step2 = (S.A2 (C,(C-->C),C));
val step3 = (S.A1 (C,(C-->C)));
val step4 = (S.MP (step3,step2));
val step5 = (S.MP (step1,step4));

fun CtoC (C:Fm) = (
let
  val step1 = (S.A1 (C,C));
  val step2 = (S.A2 (C,(C-->C),C));
  val step3 = (S.A1 (C,(C-->C)));
  val step4 = (S.MP (step3,step2));
  val step5 = (S.MP (step1,step4));
in 
  step5
end
);

CtoC C;

print_endl "Compilation was successful.";
(*
module type Monad = sig
  type 'a t
  val return : 'a -> 'a t
  val ( >>= ) : 'a t -> ('a -> 'b t) -> 'b t
end
*)
(** FOR DEBUG: **)
(** https://artemis.polyml.org/documentation/Reference/PolyMLNameSpace.html **)
fun mysigprint s = ( 
let
 val LI = (Option.valOf ((#lookupSig PolyML.globalNameSpace) s));
 val PP = PolyML.NameSpace.Signatures.print (LI,40,NONE);
in
 PolyML.prettyPrint (print, 40) PP
end
);


fun mystructprint s = ( 
let
 val li = (Option.valOf ((#lookupStruct PolyML.globalNameSpace) s));
 val pp = PolyML.NameSpace.Structures.print (li,40,NONE);
in
 PolyML.prettyPrint (print, 40) pp
end
);

(* mystructprint "PolyML"; *)


(** example of use:
mysigprint  "LIST"

(#allSig PolyML.globalNameSpace) ();
(#allType PolyML.globalNameSpace) ();
(#allFix PolyML.globalNameSpace) ();


I need any different Namespace other than global... 
(For example NameSpace that is called "PolyML.NameSpace"... I can Open it...)
Do I need to update it somehow?

PolyML.make "program.ML";

PolyML.Compiler.typeNames ();

https://github.com/polyml/polyml/blob/cebe545d2304d583f107d391fab41c270bd88d07/basis/FinalPolyML.sml#L1220

"
  structure Structures:
          sig
            val code = fn: structureVal -> CodeTree.codetree
            val contents = fn: structureVal -> nameSpace
           
"

contents

val PolyML_struct = (Option.valOf ((#lookupStruct PolyML.globalNameSpace) "PolyML"));
val PolyML_namespace = PolyML.NameSpace.Structures.contents PolyML_struct;


(#allStruct PolyML_namespace) ();

#1(ListPair.unzip ((#allStruct PolyML_namespace) ()));

    val foldl:
       ('a * 'b -> 'b) ->
         'b -> 'a list -> 'b

foldl (fn (a,b)=> (print_endl a; ()))
**)


fun myfor (f:'a->'b) (l:'a list) : unit = foldl (fn (a,b)=> (f a; ())) () l

fun showALL (prefix:string) (ns: PolyML.NameSpace.nameSpace) = (
let
  val lt = #1(ListPair.unzip ((#allType ns) ()));
  val l = #1(ListPair.unzip ((#allStruct ns) ())); (* mandatory *)
in
(*  print_endl (PolyML.makestring ns);*)
  print_endl (PolyML.makestring lt);
  myfor (
  fn a => (print_endl (prefix^a);
  (showALL (prefix^a^".") (PolyML.NameSpace.Structures.contents (Option.valOf ((#lookupStruct ns) a))  )); (* the recursive call*)
  
  ()
  )
  ) l
  (*PolyML.NameSpace.Structures.contents*)
end
);


(*
fun showALL (prefix:string) (ns: PolyML.NameSpace.nameSpace) = (
let
  val l = #1(ListPair.unzip ((#allStruct ns) ()));
in
  foldl (fn (a,b)=> (print_endl (prefix^a); ())) () l
  (*PolyML.NameSpace.Structures.contents*)
end
);
GOOD*)

(** GOOD!
showALL "|" (PolyML.globalNameSpace);
**)


(**  TASK: PRINT ALL CONTENT OF POLYML


(#allStruct PolyML.globalNameSpace) ();
("PolyML", ?),

mysigprint "PolyML";

**)

signature Monad =
sig
  type 'a t
  val return : 'a -> 'a t  (* eta *)
  val bind : 'a t -> ('a -> 'b t) -> 'b t
  (*
    id  ===  (fn x => (bind x return))
    
    
    'a := ('b t)
    bind : ('b t) t -> (('b t) -> 'b t) -> 'b t
    mu x = bind x id
  *)
end
;

signature MonadExtended =
sig
  include Monad
  val map : ('a -> 'b) -> ('a t -> 'b t)
  val join  : ('b t) t -> 'b t  (* mu *)
  (*
  
  map1 : ('a t -> 'b) -> ('a t t -> 'b t)
  map2 : ('a -> 'b t) -> ('a t -> 'b t t)
  bind at f := mu (map2 f at)
  
  
  return a := ...
  *)
end
;

functor Extend (M : Monad) : MonadExtended =
struct
  open M
  fun map f at = (bind at (return o f));
  fun join btt = (bind btt (fn bt => bt)); (* true? *)
end;


val optionreturn = SOME;
val optionbind = (fn v => fn f => case v of NONE => NONE | SOME x => f x);

(*val tt : bool option = SOME true;*)

structure optionMonad : Monad =
struct
  type 'a t = 'a option
  val return = optionreturn
  val bind = optionbind
end;

structure optionME = Extend(optionMonad);

(*structure optionME = Extend(structure M = optionMonad);

structure Combinator = COMBINATOR(structure L = List);
*)


val trueoo = (optionME.return (optionME.return true));

val test1 = optionME.join trueoo;

(**

val listreturn : 'a -> 'a list = (fn a => [a]);
val listbind : 'a list -> ('a -> 'b list) -> 'b list
 = (fn v => fn f => case v of NONE => NONE | SOME x => f x);

**)

val w = optionMonad.return 0;

(**)


fun main() = (
  print_endl "main_begin";
  (let
  in
    ()
  end) handle
    excErr msg => print ("Caught exception: " ^ msg ^ "\n");
  print_endl "main_end";
  ()
);

(*
signature ThmBase =
sig
  type Thm
  val stmt : Thm -> Stmt

  (* Inference rules' signatures: *)
  val cheat : Fm list -> Fm -> Thm
  val Weakening : Fm -> Thm -> Thm
  val Weak : Ctx -> Thm -> Thm
  val InCtx : Ctx -> Thm -> Thm
  val Ident : Fm -> Thm
  val Cut : Thm -> Thm -> Thm
  val ImplL : Thm -> Thm -> Thm
  val ImplR : Thm -> Thm
  val Or1R : Fm -> Thm -> Thm
  val Or2R : Fm -> Thm -> Thm
  val OrL : Thm -> Thm -> Thm
  val And1L : Fm -> Thm -> Thm
  val And2L : Fm -> Thm -> Thm
  val AndR : Thm -> Thm -> Thm
  val NegL : Fm -> Thm -> Thm
  val NegR : Thm -> Thm
  val ForaL : Fm -> Term -> Variable -> Thm -> Thm
  val ExisR : Fm -> Term -> Variable -> Thm -> Thm
  val ForaR : Fm -> Variable -> Variable -> Thm -> Thm
  val ExisL : Fm -> Variable -> Variable -> Thm -> Thm
  val SubDef : Variable -> Variable -> Variable -> Thm
  val SetDef : Variable -> Variable -> Thm

  val A0 : Variable -> Thm
  val MP : Thm -> Thm -> Thm
  val IffDef : Fm -> Fm -> Thm
  val EqDef : Variable -> Variable -> Thm
  val ComprAx : (Fm Bound) -> Thm
  val EpsIndAx : Term -> Thm
  val PowSetAx : Term -> Thm
  val PowDef : Variable -> Term -> Thm

  val show_proof : Thm -> unit; (* it shows IF it can *)
  val prf_show : Thm -> unit; (* it shows IF it can *)
end;

signature ThmWithPrf =
sig
  include ThmBase
  val prf : Thm -> Prf
  val derive : Prf -> Stmt
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
end;


signature THMS =
sig
  structure ThmBase:ThmBase
  structure ThmWithPrf:ThmWithPrf
end
  (*
  val q:Thm = (([],Top), Ccheat_prf ([],Bot));
  *)
(***
structure THMS:>THMS =
struct
...
end
; (*THMS*)
open THMS;
***)

*)

