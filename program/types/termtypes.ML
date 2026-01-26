(**
A datatype for all syntactic objects, because
It is needed, because FV and FFI are not defined on non-syntactic objects.

"Term" 

Also this datatype is for storing the programs.

Unit_Expression ~ Unit_Term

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
  )  SmallTerm_p =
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
**)

datatype
  (
    'Class_Expression_EXPRESSION,
    'Truth_Expression_EXPRESSION,
    'Family_Expression_EXPRESSION,
    'Large_Col_Expression_EXPRESSION,
    'Small_Obj_Expression_EXPRESSION
  ) LargeTerm_p =
    GMClassExpression    of   'Class_Expression_EXPRESSION
  | GMFamilyExpression   of  'Family_Expression_EXPRESSION
  | GMTruthExpression    of   'Truth_Expression_EXPRESSION
  (** The following case is specially treated: **)
  | GMSmallTerm          of         'Small_Term_EXPRESSION
;

