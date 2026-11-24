

(** for unquotable types, type of terms is implememted manually: e.g. for Class
datatype ClassTerm =
  CEVar       of Variable (* variables for terms, like x t phi *)
(* ... some constructors here ... *)
(* there is no quotation constructor for an unquotable type "| EQuote     of Class" *)
| CEAntiquote of ClassTerm Term
;
**)

  
(*| QuoteVar of Variable *)
(** Quote is needed for the minus first substitution 
Amount of Quotes and the level are compensate each other.
Maybe it is posible to require the amount of quoter to be minimal for easier comparison,
but better do it during the comparison.
 **)
(*
(** Defined to explain *)
datatype TypedVariable =
  Judgement of Variable * ConglomerateTerm
;
*)
(*
| IVar    of Variable (** variable of a variable: OPPOSITE NEEDED
It is for e.g. changing bounded variable's names.
It may be obsolete after moving to De Bruijn notation,
but it is good to have it.
**)
(*| VVal2Fm  of Value*)
(*| VfromVal of Value*)
*)
;

(**
Variable is constructed out of a string name and a metalevel.
The type of the variable is understood from its position in the formula.
It is possible to have several variables with the same name, but different type.
The color is used to display variable's type and whether it is bounded.
**)



(** sml-type of typed bindings: **)
(*
datatype ('ty,'e) Bound =
    CBind of Variable * 'ty * 'e
;

The only use case are quantifiers,
in the rest of the cases it is known what type is expected.
*)
=================================


datatype 'a Bound =
    CBind of Variable * 'a
 (*NO! | CAntiquote of ('a Bound) Term
 datatype 'a BoundTerm =
    CBind of (Variable Term) * 'a
 (* Uncertainity HERE!*)
 *)
(*
(*
Universe of all sets, maximally "inductively" defined.
(so here will be no need for a quotient type)
*)
datatype Set =
    SEmptySet
  | SNat
  | STarski of Set (*intersection of all universes that the argument is in. *)

(*hmmm... not possible?..*)

*)


