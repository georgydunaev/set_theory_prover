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




structure Fm =
struct

(**
Just a simple implicational part of propositional formulas.
I'm trying to make contexts derivable. And then add them in a "complexity-free" way. 
Also it is for development of theories mechanism.
**)
datatype t =
  CAtom of string
| CImpl of (t * t)
;

fun Atom s     = CAtom s;
fun Impl f1 f2 = CImpl (f1, f2);

fun   eq (f1:t  ) (f2:t  ) : bool = (f1 = f2)


fun toString (f:t) : string =
  case f of
    CAtom s => s
  | CImpl (f1, f2) => paren ((toString f1)^sImpl^(toString f2))
;

fun show (f:t) = print_endl (toString f);

infix -->
val op --> = CImpl


fun A1 ((A:t),(B:t)) : t = (
 A-->(B-->A)
);

fun A2 ((A:t),(B:t),(C:t)) : t = (
 (A-->(B-->C))-->((A-->B)-->(A-->C))
);

fun MP ((FA1:t),(FAtoB:t)) : t =
  case FAtoB of
    CImpl (FA2,FB) =>
        if ((*Fm.*)eq FA1 FA2) then
          FB (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print "FA1 := ";
          show FA1;
          print "FA2 := ";
          show FA2;
          ERROR ("MP: antecedental formula FA1 is different from FA2.")
          (*ERROR ("MP: antecedental formula "^Fm.toString(FA1)^" is different from "^Fm.toString(FA2)^".")*)
        )
  | _ => ERROR "MP: not even an implication."
;
end;

(*open Fm*)
infix -->; (** fixities are not importer automatically **)
val op --> = Fm.CImpl

(**
Now the pretty printer for formulas will be added, because the code
" A-->(B-->A);" 
gives te output
"val it = CImpl (CAtom "A", CImpl (CAtom "B", CAtom "A")): Fm".
**)

(** Idea: to do a structure that creates a pretty printer function for every structure with contains at least field toString **)


functor make_PP (M : sig type t; val toString: t -> string end) : sig val pp:unit->unit end = 
struct
  fun pp () = PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(M.toString v));
end;


val A = Fm.Atom "A";
val B = Fm.Atom "B";
val C = Fm.Atom "C";
val D = Fm.Atom "D";

Fm.A2(A,B,C);
structure Tmp = make_PP(Fm);
Tmp.pp ();
Fm.A2(A,B,C);


(** IMPORTANT: The criterium that the signature "DERIVATION" has not too much fields is that 
the (opaque) structure "Prf" with datatype of proofs "t" satisfies it. But the signature may not have enough of them! This problem is solved later with metaprogramming aand functors. **)
signature DERIVATION (*where local type Fm = Fm.t*) = (*PRF_OPAQUE*)
sig
  eqtype t
  val A1 : Fm.t * Fm.t -> t
  val A2 : Fm.t * Fm.t * Fm.t -> t
  val MP : t * t -> t
  val use_axiom : Fm.t -> t
(*  val assume : Fm.t -> t*)
(** this signature must contain only types of constructors of the type PrfDataType: no more, no less **)
end;

(** this _structure_ with no elements except datypes is used to avoid namespace errors **)
(** It is important _NOT TO WRITE ANY SIGNATURE HERE_
(neither with ":" nor with ":>"), because its type will be used explicitlty for the pattern matching in general, and for printing or for the deduction theorem in particular. **)
structure PrfDataType (** DON'T WRITE ": DERIVATION" ! **) = 
struct
  local
    type Fm = Fm.t
  in 
  datatype t = 
    A1 of Fm * Fm
  | A2 of Fm * Fm * Fm
  | MP of t * t
  | use_axiom of Fm
(*  | assume of Fm *)
  end
end;


(** and this is similar _signature_ **)
signature TRANSPARENT_PRF = 
sig
  datatype t = datatype PrfDataType.t
end;

(**
The following structure is used later, but its mere presence also TESTS that PrfDataType.t has a constructors for each field of DERIVATION at least.
**)
structure PrfOpaqueType : DERIVATION = PrfDataType;





(** Q: How to check that the signature has enough fields?
    A: It is possible to do it by running this intentionally erroneous code:

If there is an error containing "Structure: Not present", then we don't have enough fields in the signature.
(just comment out the "MP:..." field in "signature DERIVATION" and see what happens)
**)

(** The output of the doomed code is stored in file. **)
val outstreamfilename = "myoutstream.txt";

	val out_stream = TextIO.openOut(outstreamfilename);
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");
	
	(** saving the stream via:  getOutstream: outstream -> StreamIO.outstream)**)
	val sast = TextIO.getOutstream(TextIO.stdOut);

	print_endl "To SCREEN";	
	val _ = TextIO.setOutstream(TextIO.stdOut, TextIO.getOutstream(out_stream));
	print_endl "To FILE";

(** Futile attempt of compiling the file: **)
(
(PolyML.use "funk.ML");
()
) handle
  e => print ("The exception is successfully caught: " ^(PolyML.makestring e) ^"\n")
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


val search_string = "Not present"; (** exactly this string is necessary **)

if file_contains_string outstreamfilename search_string then
    (print ("BAD: Found the string \"Not present\" in the file \""^outstreamfilename^"\"\n"); raise (excErr "Not enough fields in the signature DERIVATION! Cf. signature PrfDataType."))
    (** bad outcome **)
else
    print ("GOOD: It seems to be enough fields in the signature DERIVATION.\n");
    (** good outcome **)

;






(**

For the previous check of signatures it was better to keep methods separately.
The following functors are adding functionality.

**)

functor make_PRINTABLE (I : TRANSPARENT_PRF) =
struct
  open I 
  fun toString p = (case p of
    A1 (f1,f2) => "A1("^(Fm.toString f1)^","^(Fm.toString f2)^")"
  | A2 (f1,f2,f3) => "A2("^(Fm.toString f1)^","^(Fm.toString f2)^","^(Fm.toString f3)^")"
  | MP (p1,p2) => "MP("^(toString p1)^","^(toString p2)^")"
  | use_axiom f => "AX("^(Fm.toString f)^")"
  ); 
end;

signature PRINTABLE_DERIVATION =
sig
  include DERIVATION
  val toString : t -> string  (* For debugging purposes: it prints everything *)
  
  (*val make_pp : unit -> unit*)
end;

(**
A proof object (i.e. an object of typee Prf.t) is also needed for the proof transformation used by deduction theorem.
**)
structure Prf = make_PRINTABLE(PrfDataType);







(** cannot be used.
fun make_pp toStr =
let 
  fun prettyStruct _ _ v = PolyML.PrettyString(toStr v);
in 
 PolyML.addPrettyPrinter prettyStruct
end;
**)

(****** CONTEXT *******)
type Ctx = Fm.t list;
type Stmt = Ctx * Fm.t;

(** Structure for basic calculus without shelving axioms, without proof object etc **)
structure DerFm:PRINTABLE_DERIVATION =
struct
  type t = Fm.t

  val A1 = Fm.A1
  val A2 = Fm.A2
  val MP = Fm.MP
  

  fun use_axiom (f:Fm.t) : t = f
  
  fun toString (f:t) : string  = (Fm.toString f)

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

(*val () = make_pp DerFm.toString;*)
(*DerFm.make_pp ();*)

(**
PolyML.PrettyString: string -> PolyML.pretty
PolyML.addPrettyPrinter: (int -> 'a -> 'b -> PolyML.pretty) -> unit
**)

(* good
fun prettyDerFm _ _ v = PolyML.PrettyString(DerFm.toString v);
val () = PolyML.addPrettyPrinter prettyDerFm;
*)

(*
val () =
let 
  fun prettyDerFm _ _ v = PolyML.PrettyString(DerFm.toString v);
in 
 PolyML.addPrettyPrinter prettyDerFm
end;
*)

PolyML.addPrettyPrinter (fn _ => fn _ => fn v => PolyML.PrettyString(DerFm.toString v));





(*signature DERCTX =
sig
  include PRINTABLE_DERIVATION
end*)

(*
structure DerCtx =
struct
  
  type t = Stmt
end;


structure DerCtx = make_Ctx(DerFm);
*)
(******** Shelf ***********)


(** It should be a functor which bookshelves axioms, as a set. **)
signature SHELF =
sig
  include PRINTABLE_DERIVATION
  val axioms : (Fm.t Set.t) ref (* Reference to the list of used axioms *)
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

  val axioms = ref (Set.empty : Fm.t Set.t);
  val use_axiom = (fn (f:Fm.t) => (axioms:= Set.insert ((!axioms), f); M.use_axiom f) );

  val toString = (fn (f:t) => 
  ( "{"^(String.concatWith "," (List.map Fm.toString (Set.toList (!axioms)))) ^"}"^sDerives^(M.toString f)));

end;

structure Shelf = make_SHELF(DerFm);








(*functor make_PP (M : DerFm) : SHELF =*)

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

signature CONTAINER =
sig
    type elem
    type collection
end

signature ITERABLE =
sig
    include CONTAINER
    val next : collection -> (elem * collection) option
end

signature FOLD =
sig
    include CONTAINER
    val fold : (elem * 'b -> 'b) -> 'b -> collection -> 'b
end

functor FoldFunctor(Iter : ITERABLE) :> FOLD =
struct
    type elem = Iter.elem
    type collection = Iter.collection

    fun fold f e xs =
        case Iter.next xs of
            NONE => e
          | SOME (x, xs') => fold f (f (x, e)) xs'
end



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


  val axioms = ref (Set.empty : Fm.t Set.t); (*= M1.axioms = M2.axioms , it's the same in both structures, since it doesn't depend on Thm *)
  
  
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

(** ignore it:
structure Thm = struct end;
structure Thm = DerFm;
structure Thm = Shelf; (*axioms are "Shelve"d*)

(*experimental*)structure NewShelf = Product(structure M1 = Prf structure M2 = Shelf);
*)

structure Thm = Product(structure M1 = Prf structure M2 = Shelf);

(** Demonstration: **)
(*val step1 = (A1 C C);*)

structure RRR = make_PP(Thm); RRR.pp ();

(* Thm_
fun CtoC (C:Fm.t) = (
let
  val step1 = (Thm.A1 (C,C));
  val step2 = (Thm.A2 (C,(C-->C),C));
  val step3 = (Thm.A1 (C,(C-->C)));
  val step4 = (Thm.MP (step3,step2));
  val step5 = (Thm.MP (step1,step4));
in 
  step5
end);
*)

local 
  (*val C = Fm.C*)
in
  (*val _ = CtoC C;*)
end;
(*
  val step1 = (Thm.A1 (C,C));
  val step1 = Thm.use_axiom (Fm.A1 (C,C));
  val step2 = (Thm.A2 (C,(C-->C),C));
  val step3 = (Thm.A1 (C,(C-->C)));
  val step4 = (Thm.MP (step3,step2));
  val step5 = (Thm.MP (step1,step4));
*)


functor make_transform (structure X : TRANSPARENT_PRF structure Y : DERIVATION) =
struct
fun transform (p:X.t) : Y.t =
  case p of
    X.A1 (f1,f2) => Y.A1 (f1,f2)
  | X.A2 (f1,f2,f3) => Y.A2 (f1,f2,f3)
  | X.MP (p1,p2) => Y.MP (transform(p1),transform(p2))
  | X.use_axiom f => Y.use_axiom f
;
end;

structure checker = make_transform(structure X = PrfDataType structure Y = DerFm);
structure checker2 = make_transform(structure X = PrfDataType structure Y = Thm);
structure checker3 = make_transform(structure X = PrfDataType structure Y = Shelf);

print_endl "\n=================================\n";
(*local *)
  open PrfDataType
(* in *)
fun CtoC (C:Fm.t) :PrfDataType.t = (
let
  val step1 = (A1 (C,C));
  val step2 = (A2 (C,(C-->C),C));
  val step3 = (A1 (C,(C-->C)));
  val step4 = (MP (step3,step2));
  val step5 = (MP (step1,step4));
in 
  step5
end);


val _ = print_endl "\nOK1!\n";
  val step1 = use_axiom (Fm.A1 (C,C));
  val step2 = (A2 (C,(C-->C),C));
  val step3 = (A1 (C,(C-->C)));
  val step4 = (MP (step3,step2));
  val step5 = (MP (step1,step4));
val _ = print_endl "\nOK2!\n";
(*
fun Prf_to_Fm (p:PrfDataType.t) : DerFm.t = (* todo: generalise *)
  case p of
    A1 (f1,f2) => DerFm.A1 (f1,f2)
  | A2 (f1,f2,f3) => DerFm.A2 (f1,f2,f3)
  | MP (p1,p2) => DerFm.MP (Prf_to_Fm(p1),Prf_to_Fm(p2))
  | use_axiom f => DerFm.use_axiom f
;*)
(*DerFm:PRINTABLE_DERIVATION*)
val f_thm = checker2.transform step5;


(** TODO **)
fun helper (ax:Fm.t) (p:PrfDataType.t) : PrfDataType.t = 
  let
    val AAA = (checker.transform p)
    val BBB = ax
  in
    MP (p, A1 (AAA,BBB))
  end;
val Q= PrfDataType.A1 (A,B);
val Q_thm = checker.transform Q;
val test0 = helper D (PrfDataType.A1 (A,B));
val test0_thm = checker2.transform test0;
val _ = print_endl "\nOK3!\n";

fun MP_dep (dp1,dp2) : PrfDataType.t = 
  let
    (** dp1 proves  (phi--> psi) **)    
    (** dp2 proves  (phi--> (psi-->chi)) **)
    val dp2_fm = checker.transform dp2;
    val (Fm.CImpl (phi, Fm.CImpl (psi, chi))) = dp2_fm;
    (*val phi =
    val psi = 
    val chi =*)    
    val st3 = MP (dp2, A2 (phi,psi,chi))  (** proves ((psi-->phi) --> (psi-->chi)) **)
    val st4 = MP (dp1, st3)               (** proves (psi-->chi) **)
  in
    st4
  end;
val _ = print_endl "\nOK4!\n";
val test1 = MP_dep (CtoC B, PrfDataType.A1 (B,B));
val test1_fm = checker.transform test1;
val _ = print_endl "\nOK5!\n";

fun ded (ax:Fm.t) (p:PrfDataType.t) : PrfDataType.t =
  case p of
    A1 (f1,f2) => helper ax (A1 (f1,f2))
  | A2 (f1,f2,f3) => helper ax (A2 (f1,f2,f3))
  | MP (p1,p2) => MP_dep (ded ax p1, ded ax p2)
  | use_axiom f => if f = ax then (CtoC f) else (helper ax (use_axiom f))
;

val result = ded (Fm.A1 (C,C)) step5;
val result_thm = checker2.transform result;
(* end; *)
print_endl "\n=================================\n";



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

