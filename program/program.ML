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


fun paren s = "("^s^")"
(*fun parenf s flag = if flag then paren s else s*)
val sImpl = "\226\134\146 " (*→*)
val sDerives = "\226\138\162 "


(* Just a simple implicational part of propositional formulas.
I'm trying to make contexts derivable. And then add them in a "complexity-free" way. 
Also it is for development of theories mechanism.
*)

structure Fm =
struct
datatype Fm =
  CAtom of string
| CImpl of (Fm * Fm)
;

fun Atom s     = CAtom s;
fun Impl f1 f2 = CImpl (f1, f2);

fun   Fm_eq (f1:Fm  ) (f2:Fm  ) : bool = (f1 = f2)


val A = Atom "A";
val B = Atom "B";
val C = Atom "C";

fun Fm_toString (f:Fm) : string =
  case f of
    CAtom s => s
  | CImpl (f1, f2) => paren ((Fm_toString f1)^sImpl^(Fm_toString f2))
;

end;

open Fm
infix -->
val op --> = CImpl


(*the correctly written*)
(** IMPORTANT: The criterium that the signature "DERIVATION" has not too much fields is that 
the (opaque) structure "Prf" with datatype of proofs "t" satisfies it. But the signature may not have enough of them! This problem is solved later with metaprogramming aand functors. **)
signature DERIVATION = (*PRF_OPAQUE*)
sig
  eqtype t

  val A1 : Fm * Fm -> t
  val A2 : Fm * Fm * Fm -> t
  val MP : t * t -> t
  val use_axiom : Fm -> t

(** ONLY CONSTRUCTORS OF THE TYPE t!
  NO: val toString : t -> string  (* For debugging purposes: it prints everything *)
  
  NO: (*val make_pp : unit -> unit*)
**)
end;

signature PRINTABLE_DERIVATION =
sig
  include DERIVATION
  val toString : t -> string  (* For debugging purposes: it prints everything *)
  
  (*val make_pp : unit -> unit*)
end;


(** this _structure_ with no elements except datypes is used to avoid namespace errors **)
(** It is important _NOT TO WRITE ANY SIGNATURE HERE_
(neither with ":" nor with ":>"), because its type will be used explicitlty for the pattern matching in general, and for printing or for the deduction theorem in particular. **)
structure PrfDataType (** DON'T WRITE ": DERIVATION" ! **) = 
struct
  datatype t = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of t * t
  | use_axiom of Fm
end;


(** and this is similar _signature_ **)
signature TRANSPARENT_PRF = 
sig
  datatype t = datatype PrfDataType.t
end;

(**
The following code TESTS that PrfDataType.t has a constructors for each field of DERIVATION...
But it can done esier via using a signature
**)

structure PrfOpaqueType : DERIVATION = PrfDataType;

(*   
structure Test001 =
struct
  structure PrfDataType_has_not_less_amount_of_constructors_than_amount_of_fields_in_DERIVATION 
   : DERIVATION = PrfDataType;
end;
*)

(*so no need anymore!
functor FUNK1(I : TRANSPARENT_PRF) : DERIVATION =
struct
  open I  
  (*fun toString p = (case p of
    A1 (f1,f2) => "A1("^(Fm_toString f1)^","^(Fm_toString f2)^")"
  | A2 (f1,f2,f3) => "A2("^(Fm_toString f1)^","^(Fm_toString f2)^","^(Fm_toString f3)^")"
  | MP (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom f => "AX("^(Fm_toString f)^")"
  );*) 
end;
*)

functor FUNK1(I : TRANSPARENT_PRF) : PRINTABLE_DERIVATION =
struct
  open I  
  fun toString p = (case p of
    A1 (f1,f2) => "A1("^(Fm_toString f1)^","^(Fm_toString f2)^")"
  | A2 (f1,f2,f3) => "A2("^(Fm_toString f1)^","^(Fm_toString f2)^","^(Fm_toString f3)^")"
  | MP (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom f => "AX("^(Fm_toString f)^")"
  ); 
end;

(*
functor FUNK2(I : TRANSPARENT_PRF) : TRANSPARENT_PRF where type t = I.t =
struct
  structure S: DERIVATION where type t = I.t = FUNK1(I);
  open S;
end;
*)




(** Q: How to check that the signature has enough fields?
    A: It is possible to do it by running this intentionally erroneous code:

""
functor FUNK2(I : TRANSPARENT_PRF) : TRANSPARENT_PRF where type t = I.t =
struct
  structure S: DERIVATION where type t = I.t = FUNK1(I)

  open S
end;
""


If there is an error containing "Structure: Not present", then we don't have enough fields in the signature. (just comment out the "MP:..." field in "signature DERIVATION" to test it )
Potentially, it can be done via Exceptions! Only if meta-compiled
*)

(**GOOD BUT IN STD STREAM
(

(***************
functor FUNK2(I : TRANSPARENT_PRF) : TRANSPARENT_PRF where type t = I.t =
struct
  structure S: DERIVATION where type t = I.t = FUNK1(I)

  open S
end;
***************)

(PolyML.use "/home/user/000/GITHUB/set_theory_prover/program/funk.ML");
()

) handle
  e => print ("I caught an exception: " ^(PolyML.makestring e) ^"\n")
;
*)


	val out_stream = TextIO.openOut("myoutstream.txt");
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");

	
	(**saving the stream via:  getOutstream: outstream -> StreamIO.outstream)**)
	val sast = TextIO.getOutstream(TextIO.stdOut);

	print_endl "To SCREEN";	
	val _ = TextIO.setOutstream(TextIO.stdOut, TextIO.getOutstream(out_stream));
	print_endl "To FILE";
	(** TFAE:
	val _ = TextIO.output(TextIO.stdOut, "SAME RESULT\n");
	print_endl "SAME RESULT\n";
	**)
	
(**** The file "funk.ML" contains just the following:
"
functor FUNK2(I : TRANSPARENT_PRF) : TRANSPARENT_PRF where type t = I.t =
struct
  structure S: DERIVATION where type t = I.t = FUNK1(I)

  open S
end;
"
****)


(** Futile attempt of compiling the file: **)
(
(PolyML.use "funk.ML");
()
) handle
  e => print ("I caught an exception: " ^(PolyML.makestring e) ^"\n")
;	
	
	

	val _ = TextIO.setOutstream(TextIO.stdOut, sast); (** recovering the stream **)
	
	
        val _ = TextIO.closeOut(out_stream);

(** Now checking that there is no "Not present" substring **)

fun file_contains_string filename search_string =
    let
        val inStream = TextIO.openIn filename
        fun search_lines () =
            case TextIO.inputLine inStream of
                NONE => (TextIO.closeIn inStream; false)
              | SOME line => if String.isSubstring search_string line
                             then (TextIO.closeIn inStream; true)
                             else search_lines ()
    in
        search_lines ()
    end;

(* Example usage *)
val filename = "myoutstream.txt";
val search_string = "Not present";
(* val search_string = "Value is "; (** use for testing purposes only **) *)


if file_contains_string filename search_string then
    (print ("BAD: Found the string \"Not present\" in the file \"myoutstream.txt\"\n"); raise (excErr "Not enough fields in the signature DERIVATION! Cf. signature PrfDataType.")) (** bad outcome **)
else
    print ("GOOD: It seems to be enough fields in the signature DERIVATION.\n"); (** good outcome **)







(**
A proof object (i.e. an object of typee Prf.t) is also needed for the proof transformation used by deduction theorem.
**)
(* (* it is replaced with one line *)
structure Prf : DERIVATION = (** both ":" and ":>" are okay **)
struct
  (*datatype t = datatype PrfDataType.t*)
  open PrfDataType
  
  fun toString p = (case p of
    A1 (f1,f2) => "A1("^(Fm_toString f1)^","^(Fm_toString f2)^")"
  | A2 (f1,f2,f3) => "A2("^(Fm_toString f1)^","^(Fm_toString f2)^","^(Fm_toString f3)^")"
  | MP (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom f => "AX("^(Fm_toString f)^")"
  );
end;
*)

structure Prf = FUNK1(PrfDataType);



fun Fm_show (f:Fm) = print_endl (Fm_toString f)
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
          (*ERROR ("MP: antecedental formula "^Fm_toString(FA1)^" is different from "^Fm_toString(FA2)^".")*)
        )
  | _ => ERROR "MP: not even an implication."
;

(*
fun FmDer_toString (f:Fm) = (
"["^(List.map Fm_toString ) ^"]"
^sDerives^(Fm_toString f)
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

(** Structure for basic calculus without shelving axioms, without proof object etc **)
structure FmDer:>PRINTABLE_DERIVATION =
struct
  type t = Fm

  val A1 = A1_fm
  val A2 = A2_fm
  val MP = MP_fm
  

  fun use_axiom (f:Fm) : t = f
  
  fun toString (f:t) : string  = (Fm_toString f)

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

(*val () = make_pp FmDer.toString;*)
(*FmDer.make_pp ();*)

(**
PolyML.PrettyString: string -> PolyML.pretty
PolyML.addPrettyPrinter: (int -> 'a -> 'b -> PolyML.pretty) -> unit
**)

(* good
fun prettyFmDer _ _ v = PolyML.PrettyString(FmDer.toString v);
val () = PolyML.addPrettyPrinter prettyFmDer;
*)

(*
val () =
let 
  fun prettyFmDer _ _ v = PolyML.PrettyString(FmDer.toString v);
in 
 PolyML.addPrettyPrinter prettyFmDer
end;
*)

PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(FmDer.toString v));



(****** CONTEXT *******)
type Ctx = Fm list;
type Stmt = Ctx * Fm;

(*signature DERCTX =
sig
  include PRINTABLE_DERIVATION
end*)

(*
structure DerCtx =
struct
  
  type t = Stmt
end;


structure DerCtx = make_Ctx(FmDer);
*)
(******** Shelf ***********)


(** It should be a functor which bookshelves axioms, as a set. **)
signature SHELF =
sig
  include PRINTABLE_DERIVATION
  val axioms : (Fm Set.t) ref (* Reference to the list of used axioms *)
end;


(** common functions **)
val fst = (fn (x,_)=>x)
val snd = (fn (_,y)=>y)

functor make_SHELF (M : PRINTABLE_DERIVATION) : SHELF =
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
  ( "{"^(String.concatWith "," (List.map Fm_toString (Set.toList (!axioms)))) ^"}"^sDerives^(M.toString f)));

end;

structure Shelf = make_SHELF(FmDer);





(** Idea: to do a structure that creates a pretty printer function for every structure with contains at least field toString **)

(*signature
toString*)

functor make_PP (M : sig type t; val toString: t -> string end) : sig val pp:unit->unit end = 
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(M.toString v));
end;



(*functor make_PP (M : FmDer) : SHELF =*)

(* it works
structure ThmAxms_pp =
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(ThmAxms.toString v));
end;

ThmAxms_pp.pp ();
*)
(*** no need yet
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


fun times (f:'a->'b) (g:'x->'y) : ('a * 'x) -> ('b * 'y) = (fn (a,x) => (f(a),g(x))); 
fun delta x = (x,x);
fun swap ((a,b),(c,d)) = ((a,c),(b,d));

(*functor Product (structure M1 : PRINTABLE_DERIVATION structure M2 : PRINTABLE_DERIVATION) : PRINTABLE_DERIVATION =*)

functor Product (structure M1 : PRINTABLE_DERIVATION structure M2 : PRINTABLE_DERIVATION) :> PRINTABLE_DERIVATION =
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


structure Thm = struct end;

structure Thm = FmDer;
structure Thm = Shelf; (*axioms are "Shelve"d*)

structure NewShelf = Product(structure M1 = Prf structure M2 = Shelf);

structure Thm = Product(structure M1 = Prf structure M2 = Shelf);

(** Demonstration: **)
(*val step1 = (A1 C C);*)

structure RRR = make_PP(Thm); RRR.pp ();

(*val step1 = Thm.use_axiom (A1_fm (C,C));*)
val step1 = (Thm.A1 (C,C));
val step2 = (Thm.A2 (C,(C-->C),C));
val step3 = (Thm.A1 (C,(C-->C)));
val step4 = (Thm.MP (step3,step2));
val step5 = (Thm.MP (step1,step4));

fun CtoC (C:Fm) = (
let
  val step1 = (Thm.A1 (C,C));
  val step2 = (Thm.A2 (C,(C-->C),C));
  val step3 = (Thm.A1 (C,(C-->C)));
  val step4 = (Thm.MP (step3,step2));
  val step5 = (Thm.MP (step1,step4));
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

