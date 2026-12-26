(*************************
It seems like there is no need: there is already polytypes for defining Small_Term_Expre and Large_Term_Expre.
(but they must be treated a little bit differently
Actually, it is the opposite: it is 
Small_Obj_Expre and Large_Obj_Expre 
which were developed first
must be displayed and treated differently: in particular no displaying of the constructors.
)

But the code below is kept just to show what was the motivation behind it.


(**
A datatype for all syntactic objects, because
It is needed, because FV and FFI are not defined on non-syntactic objects.

"Term" 

Also this datatype is for storing the programs.

Unit_Expression ~ Unit_Term

LargeTerm_intro : \forall 'a, 'a.Expression -> LargeTerm

**)


datatype
  (
    'Small_Col_Expression_EXPRESSION,
    'Class_Expression_EXPRESSION,
    'Ctx_Expression_EXPRESSION,
    'Theory_Expression_EXPRESSION,
    'Unit_Expression_EXPRESSION,
    'Bool_Expression_EXPRESSION,
    'String_Expression_EXPRESSION,
    'Prf_Expression_EXPRESSION,
    'Restr_Expression_EXPRESSION,
    'Stmt_Expression_EXPRESSION
(*    'Large_Obj_EXPRESSION,
    'Large_Obj_Expression_EXPRESSION
*)
  )  Small_Term_p =
  (**    SDp_WIP       of    unit  **)
  (**  | SDpVoid       of    Void  **)
    LMpUnit       of   'Unit_Expression_EXPRESSION
  | LMpBool       of   'Bool_Expression_EXPRESSION
  (**  | SDpNat       of    'Nat  **)
  (**  | SDpChar      of    'Char **)
  | LMpString     of 'String_Expression_EXPRESSION
  
  | LMpCtx        of    'Ctx_Expression_EXPRESSION
  | LMpPrf        of    'Prf_Expression_EXPRESSION
  | LMpRestr      of  'Restr_Expression_EXPRESSION

  | LMpStmt       of   'Stmt_Expression_EXPRESSION
  | LMpTheory     of 'Theory_Expression_EXPRESSION
(* ?
  | LMpTruth      of   'Truth_Expression_EXPRESSION
*) 
(* Not yet decided:
  | LMpSmall_Col of 'Small_Col_Expression_EXPRESSION
  | LMpExpression of 'Large_Obj_Expression_EXPRESSION
*)
;

(**
"LargeTerm"

Constructors must be displayed.

**)

datatype
  (
    'Class_Expression_EXPRESSION,
    'Truth_Expression_EXPRESSION,
    'Family_Expression_EXPRESSION,
    'Large_Col_Expression_EXPRESSION,
    (** and the extender: **)
    'Small_Term_EXPRESSION
  ) Large_Term_p =
    GMClassExpression    of   'Class_Expression_EXPRESSION
  | GMFamilyExpression   of  'Family_Expression_EXPRESSION
  | GMTruthExpression    of   'Truth_Expression_EXPRESSION
  (** The following case is specially treated: **)
  | GMSmallTerm          of         'Small_Term_EXPRESSION
;

*****************)
