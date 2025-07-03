and Kind =
    KSmall    (** ((Set Fm):U0) ((Set Fm)::Small)   "(Small:Kind)", "(Large:Kind)" **)
  | KLarge    (** Kind "Small" contains only types which are sets in interpretation. 
                  Kind "Large" contains a type of Classes. *)
(** "TinyType" is a SML-type of the most basic types of the theory F.
    All such types are interpreted as sets contained in the lowest universe. 
    The embedding of "TinyType" is a class of all sets: Emb(TinyType) = V.
**)
(* commented out for simplification BEGIN: *)
(*
and TinyType = 
  YT (* todo later; prefix is Y *)
( **
   "SmallType" is a SML-type of those types of the theory F,
    which may or may not be interpreted as proper classes.
** )
*)


small type ....here


  (* it is commented to avoid paradoxes in the future:
  | TType ( ** It is a label of the type Type. ** )
  ( **
      Q: Is Type in Type?
      A: No. The label TType is in Type. 
  ** )
  | TValue
  *)
  (**
  quite complicated to do, no need yet
  | TFun of (Type list) * Type 
  **)
(**
   "MediumType" is a SML-type of those types of the theory F,
    which are "interpreted" as properties of proper classes.
    Examples of a property of a class: "to be a family", "be non-empty", etc.
    Its terms can be interpreted as proper classes.
    
**)
and MediumType =
      MV (* just as an example: medium types are interpreted as proper classes, e.g. V *)
    (** If MPi takes a family as an argument, it makes a dependent product type out of it: **)
    | MPi    of Class (* Family or (Type * (Class Bound)) *)
    (** If MSigma takes a family as an argument, it makes a dependent sum out of it: **)
    | MSigma of Class (* Family *)
    (** If MW takes a family as an argument, it makes a well-found type out of it: **)
    | MW     of Class (* Family *)
  (*| MM     of Class*)
(**
Example of a use case: a term that has a medium type may be interpreted as a class-function.
Even though it's not a set, it still have a type in a different meaning than for small types.
**)
(**
"LargeType" is something completely different:
(a syntactic thing)
**)
and LargeType =
      LClass (** large type of classes      **)
    | LTerm  (** large type of terms        **)
    | LType  (** large type of medium types, a subtype of LTerm (sic!?) **)
  (*| LFamily *)
    (** LargeType contains names of some of the SML-types. **)
(* commented out for simplification END *)
 
 
 
 and Type =
  (** Prefix "K" means "Kind"; "Type" contains both kinds of types: small types & large types. **)
  (** Kinds do not depend on anything, so Girard's paradox is avoided. **)
  (** Kinds are protected -- do not add or change it: it has the only purpose -- to provide paradox-free large quantification(of class variables). **)
  (**
  Prefix of the construstor indicates the sml type of the expression which it returns. 
  SML-Types have no prefix.
  Simple enumerations may not have prefix. (e.g. labels of types in a theory).
  **)
    TTiny   of   TinyType  (* types which are sets themselves (interpreted as sets) *)
  | TSmall  of  SmallType  (* types which contain only sets (interpreted as classes)*)
  | TMedium of MediumType  (* contain sets and proper classes (interpreted as properties)*)
  | TLarge  of  LargeType  (* types that would be conglomerates(not interpreted, just checked)*)
  (** Quotation and antiquotation for Type: (new) **)
  | TShift of Type Shift

and Value = (** The SML-type of the class theory's syntax, extended with VDec. **)
  (** Syntactic entities: **) (** Note: VValue and VType must not be included. **)
  (** i.e. it is an sml type of arbitrary "terms" *)
  (** **)
  (**** Arbitrary, potentially large objects: ****)
    VClass     of Class
  (**** Tiny objects: ****)
  | VVariable  of Variable
  | VFm        of Fm
  | VCtx       of Ctx
  | VTheory    of Theory
  | VPrf       of Prf
  | VRestr     of Restr
  | VStmt      of Stmt
  (** (inheritance of some standard SML types as small objects...) **)
  | VUnit
  | VBool      of bool
  | VString    of string
  (**** All types up to medium are also values. ****)
  (*| VTinyType  of TinyType *)
  | VSmallType of SmallType
  (**** All terms up to medium are also values. ****)
  (*todo...*)
  (* ------- *)
  
  
  
  
  
    (* Each type has own variables: *)
  | STVari of Type (* For each type T gives a type of a set of variables, which
                     used only for that particular type T. *)
  (** if necessarry, the following may be added later to combat size issues:
  "
  | STVariSmall of SmallType
  | STVariType
  "
  **)
  (* ------- *)


and SmallType = (**  Its role is to be a "subtype"(in context of SML types) of Type. **)
    SVar of Variable (** Variables for small types. **)
  (** Q: Must they be (lazy-)typed?                                   A: Not here.   **)
  (** Q: "Cumulative hierarchy" OR "Universes don't share variables"? A: The second. **)
  (**** Theory-related types: ****)
  (*| STTypedVariable (** The small type of typed variables. **)*)
  | STFm
  
  
  
  
  fun typeof (va:Value) : Type =
  case va of
  (* Large types: *)
    VClass    t => TClass
  (* Small types: *)    
  | VVariable v => TVariable
  | VFm       f => TFm
  | VCtx      c => TCtx
  | VTheory  th => TTheory
  | VPrf      p => TPrf
  | VRestr    r => TRestr
  | VStmt     s => TStmt
(* ------- *)
(* it is commented to avoid paradoxes in the future:
  | VValue  v => TValue
  | VType ty => TType  
( ** if the type system is more complex, then raise an exception here! or no? ** )
*)
(*
  | VDec (t,ty) => (print_endl ("typeof: problem with "^(!Class_upp_ref  [] t)^"...");(ERROR "(typeof problem)"))
*)
(** POTENTIAL SOLUTIONS:
1)  | VDec t => TTypeOf (VDec t); (** sic! types depend on class... **)
2)  
**)
  | VDec (t,ty) => ty; (* is colored as an expected type *)
;  


