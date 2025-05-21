(** Defining an opaque empty type Void.t without constructors.
It is needed to have both a "ground" type theory(without shifts) and a type theory with shifts. 
*)

(** In order to forbid unquoted antiquotation, it would be necessary to sacrifice too much: either ... or no! 
(*** no good due to problems
datatype 'Fm AFm =
  Antiquote of 'Fm
| Quote of ('Fm AFm) AFm
| BOT
| ISSET of 'Term Term
;
***)
(*datatype 'a AFm =*)


datatype ('x,'y) Shift  =   
  Quote of 'x        (* Object-level shift / descent *)
| Antiquote of 'y    (*   Meta-level shift /  ascent *)
;

| ShiftFm of ((('a AFm) AFm),'a) Shift
(** not possible in SML
datatype ('b 'f,'a) Shift  =   
  Quote of 'a       (* Object-level shift / descent *)
| Antiquote of ((('a 'f) 'f),'a)     (*   Meta-level shift /  ascent *)
;*)

(*  Antiquote of 'a
| Quote of ('a AFm) AFm
|*)

(** breaks on ISSET (Antiquote ZERO)
datatype 'a AFm =
  BOT
| ISSET of ('a ATerm)
| ShiftFm of ((('a AFm) AFm),'a) Shift
and 'b ATerm =
  ZERO
| ShiftTerm of ((('b ATerm) ATerm),'b) Shift
;
*)
(*** DEAD END
datatype ('a,'Term) AFm =
  BOT
| ISSET of 'Term
| ShiftFm of ((('a AFm) AFm),'a) Shift
;

datatype ('b,'Fm) ATerm =
  ZERO
| ShiftTerm of (((('b,'Fm) ATerm) ATerm),('b,'Fm)) Shift
;
*)


datatype Fm = AFm Void.t;

(*
GroundFm = Void.t AFm; (*no meta here*)

OneFm = GroundFm AFm; (* with one quotation *)
Fm = Void.t AFm;
**)

(*
datatype 'a Shift  =   
  Quote of 'a        (* Object-level shift / descent *)
| Antiquote of 'a    (*   Meta-level shift /  ascent *)
;
*)


signature VOID =
sig
  eqtype t
end;
 
structure Void :> VOID =
struct
  type t = unit;
end;

