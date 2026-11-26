(**
  program/newchecker/03_printers.ML
  Component lines 3227..6383 of newchecker architecture.
**)

(**** PRETTY PRINTERS ****)

(** common functions **)

val fst = (fn (x,_)=>x);
val snd = (fn (_,y)=>y);


(*
fun display_metalevel (s:string) (l:Nat.t) : string =
  s ^ (String.concat (List.tabulate ((Nat.toInt l), fn _ => "'")))
;

fun Variable_toString (cur:Nat.t) (v:Variable) : string =
  case v  of
    namelvl (s,l,ho) => (display_metalevel (s^(
  case ho of
    NONE   => ""
  | SOME h => (if true then "" else (Nat.toString h))
  )) l)
;
*)

fun Variable_toString dsz w = Variable.dStr dsz w;


(*todo:
fun Variable_toColoredString (cur:Nat.t) (v:Variable) (COLOR:string ref) : string =
  Colorise COLOR (Variable_toString cur v);
*)
(** Temporary **)
fun Variable_toColoredString _ dsz w = Variable.dStr dsz w;

(*
CEInject (CHVar v)
|->
CEVar v
*)

fun Class_Expression_to_Variable (t:Class.Expression) : LVariable option =
  case t of
    EVar v  => SOME (LVariable_id v)
  | _       => NONE
;
(* todo?: get rid of option? *)
(*
fun Class_Expression_to_Variable (t:Class.Expression) : LVariable option =
  case t of
    CFS (v,li) => SOME v
    | _ => NONE (*todo:check*)
*)


fun Variable_eq x y = (x=y);

fun List_in (x:TyVariable) (l:BoundVars) : bool = (
  case x of
    TyVariable_id (v,ty) => (
  case l of
    []     => false
  | he::ta => if (he = x) then true else (List_in x ta)
));

(*
fun xcvb ( : Small_Type) : Small_Col_Expre =
*)

fun Small_Type_color_freevar (x:Small_Col_Expre sion) = (
  case x of
    (EInject (HSI (SYpConstructor smty))) => (
  case smty of
    UCtx        => FREE_OBJ_VAR_COLOR (*todo*)
  | UTheory     => FREE_OBJ_VAR_COLOR
  | UPrf        => FREE_OBJ_VAR_COLOR
  | URestr      => FREE_OBJ_VAR_COLOR
  | UStmt       => FREE_OBJ_VAR_COLOR
(**)
  | UTruth      => FREE_FM_VAR_COLOR
(**)
  | _           => FREE_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
  )
  | _ => ERROR "match: Small_Type_color_freevar"
);

fun Large_Type_color_freevar (x:Huge_Col_Expre sion) = (
  case x of
    (EInject (HHI ty)) => (
  case ty of
(*todo
  | OpSmallType smty => Small_Type_color_freevar smty
*)
    OpClass          => FREE_OBJ_VAR_COLOR
  | OpSet            => FREE_OBJ_VAR_COLOR
  | OpFamily         => FREE_OBJ_VAR_COLOR
  | OpConstructor UTruth => FREE_FM_VAR_COLOR
  | _                => FREE_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
  )
  | _ => ERROR "match: Large_Type_color_freevar"
);

fun Small_Type_color_boundvar (x:Small_Col_Expre sion) = (
  case x of
    (EInject (HSI smty)) => (
  case smty of
  (*** WRONG!
  (*
  SYpStmt = (smaf UStmt)
          = (EInject (HSI (SYpConstructor UStmt)))
  *)
    SYpCtx        => BOUND_OBJ_VAR_COLOR (*todo*)
  | SYpTheory     => BOUND_OBJ_VAR_COLOR
  | SYpPrf        => BOUND_OBJ_VAR_COLOR
  | SYpRestr      => BOUND_OBJ_VAR_COLOR
  | SYpStmt       => BOUND_OBJ_VAR_COLOR
  ***)
(*
  | SYpTruth       => BOUND_FM_VAR_COLOR
*)
    _            => BOUND_OBJ_VAR_COLOR (*TODO CHANGE COLOR*)
  )
  | _ => ERROR "match: Small_Type_color_boundvar"
);

fun Large_Type_color_boundvar (e:Huge_Col_Expre sion) =
  case e of
    EInject (HHI ty) => (
      case ty of
        OpClass         => BOUND_OBJ_VAR_COLOR
      | OpSet           => BOUND_OBJ_VAR_COLOR
      | OpFamily        => BOUND_OBJ_VAR_COLOR
      | OpConstructor UTruth => BOUND_FM_VAR_COLOR
      | _               => BOUND_OBJ_VAR_COLOR
    )
  | _ => BOUND_OBJ_VAR_COLOR
;

(*-----------------------------*)


fun addbind ar(*(TyVariable_id (v,ty))*) dsz = (
  (#field_set boundLens)
  (ar::(#field_bound dsz))
  dsz
);

(*-----------------------------*)
(*
val Large_Obj_Expression_dStr_ref : (dStr.state -> Large.Obj.Expression -> string) ref =
  ref (fn _ => (fn _ => "(Large_Obj_Expression_dStr is not yet declared)"))
;


val Large_Type_dStr_ref  =
  ref (fn (dsz:dStr.state) => fn (ty:Huge.Col.Expression(*Type*)) => "[Large_Type_pp is defined later in the code]");

(ty:Huge.Col.Expression(*Type*))
(EInject (HHI ty):Huge_Col_Expre sion)
*)
(***todo
fun VariabOc_toString (dsz:dStr.state) ((w,ltey):TyVariable) : string =

  case w of
    (Name se) =>
(*  (namelvl (na,lvl,h)) => *)
  (
    (Variable.dStr dsz w)
    (*todo!
    Variable_toColoredString ((#field_cur dsz):Nat.t) w

 if false (*GOOD: (Nat.toInt lvl) - (#field_cnt dsz) < 0 *) then
      (ref BWhite)
     else
      (
       if List_in (w,ty) (#field_bound dsz) then
         Large_Type_color_boundvar ty
       else
         Large_Type_color_freevar ty
      )
    *)
    (*(case oc of CFree => FREE_OBJ_VAR_COLOR | CBound => BOUND_OBJ_VAR_COLOR) *)
    (*^(case oc of CFree => "" | CBound => "$")*)
  )
;

fun TyVariable_toString (dsz:dStr.state) ((w,ty):TyVariable): string =
  case w of (namelvl (na,lvl,h)) =>
  string_paren (
  (
  VariabOc_toString (dsz:dStr.state) ((w,ty):TyVariable)
  )
  ^ (*type printing section*)
  (
  ":" ^ (!Huge_Col_Expression_dStr_ref dsz ty)
  )
  )
;

***)

fun   VariabOc_toString dsz vy =   Variable.dStr dsz vy;
(****
fun TyVariable_toString dsz vy = TyVariable.dStr dsz vy;

fun SemanticTyVariable_toString dsz vy = TyVariable.dStr dsz vy;
fun SyntacticTyVariable_toString dsz vy = TyVariable.dStr dsz vy;
****)
(*
type Judgement = TyVariable;
val Judgement_toString = TyVariable_toString;
*)


(*
fun VarOc_toString (ty:Huge.Col.Expression(*Type*)) (suppressz:bool) (dsz:dStr.state) (w:Variable) : string =
  if suppress then
    ( VariabOc_toString (ty:Huge.Col.Expression(*Type*)) (dsz:dStr.state) (w:Variable))
  else
    (TyVariable_toString (dsz:dStr.state) (w:Variable) (ty:Huge.Col.Expression(*Type*)))
;
*)
(**** DEPRECATED, UNUSED, DEL
fun TyVariableCond_toString (dsz:dStr.state) (vty:TyVariable) : string =
  (*
  if !show_types then
    TyVariable_toString
  else
      VariabOc_toString
  *)
  DisplayedTyVariable_dStr (dsz:dStr.state) (vty:TyVariable)
;
*****)

(*
val Class_ExpressionVarOc_toString = VarOc_toString TClass;
val  Truth_ExpressionVarOc_toString = VarOc_toString TTruth;
*)

(*
(** SYNTAX: Embedding types as constants **)
| CTruth_Expression (* the Truth.Expression set *)   (** CEncTruth_Expression f \in CTruth_Expression **)
| CTheory_Expression (* the _set_ of Theory.Expressions *)
| CKappa (* the Class set itself *)
(* the general form is too abstract: | CEmb of Small_Obj_Expression*)
(** ANTIQUOTATION: Meta **)
| CMetaClass of Class.Expression
(** QUOTATION: Encoding the syntactic entities **)
| CEncClass of Class.Expression
(* returns the object inside theory, describing the class.
 For example, V is not a set, but (CEncClass V) is an element of Syntax set.
 (Syntax set is a disjoint union of Class.Expression,Truth.Expression,...)
*)
| CEncTruth_Expression of Truth.Expression
| CEncCtx of (Truth.Expression list)
(** Encoded Theories (as syntactic objects) **)
| CEncTau
| CEncFau (* CEncFau in CTheory_Expression *)
*)


(*
fun Shift_dStr (pp:dStr.state->'a->string) (dsz:dStr.state) (sh:'a Shift) : string =
  case sh of
    Quote     a =>  string_termquote     (pp (cntinc dsz)(*(cur:Nat.t) bound (cnt+1)*) a)
  | Antiquote a =>  string_termantiq (pp (cntdec dsz)(*(cur:Nat.t) bound (cnt-1)*) a)
;
*)

val Class_Expression_dStr_ref =
  ref (fn (dsz:dStr.state) => fn (t:Class.Expression) => "[CMetaType case is not yet defined]");


(* ORIGINALLY:
fun Small_Type_pp (dsz:dStr.state) (smty:Small_Type) : string =
  case smty of
    SYpTruth_Expression   => "Truth.Expression"
  | SYpCtx_Expression    => "Ctx.Expression"
  | SYpTheory_Expression => "Theory"
  | SYpPrf_Expression    => "Prf"
  | SYpRestr_Expression  => "Restr"
  | SYpStmt   => "Stmt.Expression"
  | _       => "?"
(* ------- *)
(*
  | TValue => "Value"
  | OType => "Huge.Col.Expression(*Type*)"
*)
(* del, use variable instead
  | CMetaType t => !Class_Expression_dStr_ref bound t
*)
(* todo | CLOS2Type => *)
;
*)

(*
val TLarge_TypeTerms = OpSmallType o SYpLarge_TypeTerms;
(* val SYpFm = SYpLarge_TypeTerms OpTruth; no need for it *)
val TFm = TLarge_TypeTerms OpTruth;
*)

(****)

(*
(* the difference is only in amount of "Term" *)
fun ExpressionTerm_pp (ty:Huge.Col.Expression(*Type*)) (a_pp:dStr.state -> 'a expression -> string)
(dsz:dStr.state) (at:'a ExpressionTerm) : string = (
let
  (*
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty))) (*MAYBE need attention*)
  val att_dStr = ExpressionTerm_dStr tty a_dStr
  *)
in
  case at of
    EEVar       v   => (VarOc_toString ty false) (dsz:dStr.state) v
  | EEQuote     a   => string_termquote (a_pp (cntinc dsz) a )
(*
| EEAnti att => string_termantiq (TermTermTerm_dStr tty att_dStr (cntdec dsz) att )
*)
end
);


fun Expression_pp (ty:Huge.Col.Expression(*Type*)) (a_pp:dStr.state -> 'a -> string)
(dsz:dStr.state) (at:'a expression) : string = (
let
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty)))
  val att_dStr = Expression_dStr tty a_dStr
in
  case at of
    EVar       v   => (VarOc_toString ty false) (dsz:dStr.state) v
  | EQuote     a   => string_termquote     (a_pp (cntinc dsz) a )
  | EAnti att => string_termantiq (TermTerm_dStr tty att_pp (cntdec dsz) att )
end
);
*)
(****)

fun isSmall (e:Huge_Col_Expre sion) : bool =
  case e of
    EInject (HHI ty) => (
      case ty of
        _ => false
    )
  | _ => false
;

fun type2color (lty:Huge_Col_Expre sion) =
  if (isSmall lty) then SMALL_TYPE_COLOR else TYPE_COLOR;

(*
Printing the application of a syntactic functional symbol or of a semantical function-like entity:
*)
fun fofx (f:string) (x:string) : string =
  f ^ "(" ^ x ^ ")"
;

fun colfofx col (f:string) (x:string) : string =
  fofx (Colorise col f) x
;

fun Small_Type_Expression_pp (_:dStr.state) (_ : Small_Col_Expre sion expre sion) : string =
  "Small_Type_Expression_pp:WIP";

(** with term-to-type shift: **)
fun Small_Type_pp (_:dStr.state) (e:Small_Col_Expre sion) : string =
  case e of
    EInject (HSI smty) => (
      case smty of
        _ => "(Small_Type?)"
    )
  | _ => "(Small_Type?)"
(** with term-to-type shift: **)
(* TODO: check that everything is okay with encoding-decoding of large types *)
and
(**
todo:
Update to Large_Type_pp later.
**)
  Huge_Col_Expre_pp
    (dsz:dStr.state)
    (lih:Huge_Col_Expre) : string =
  case lih of
    (HHI x) => (
  case x of
(*todo
  | OpSmallType smty => (Small_Type_pp (dsz:dStr.state) smty) (* silent SML-subtyping *)
*)
    OpConstructor UTruth  => (*"Bool"*)("Truth")
  | OpClass  => "Class"
  | OpSet    => "Set" (*this type has b*)
  | OpFamily => "Family"
  | _        => "(Huge.Col.Expression(*Type*)?)"
  )
and
  Large_Type_pp dsz li =
    case li of
      EVar       v   => (Variable_toColoredString (TYPE_COLOR) dsz (*(#field_cur dsz):Nat.t*) v )
    | EInject lih =>
    (*if true then*)
        (Huge_Col_Expre_pp dsz (*cntinc st*) lih)^""^"Term"
(*    else
      colfofx TYPE_COLOR "Term" (!Huge_Col_Expression_dStr_ref (cntinc dsz ) a) *)

  (*
  ( * string_termquote * ) (Large_Type_pp (cntinc dsz ) a ) ^ "Term"
  *)
    | EAnti att => (ERROR "WIP: Large_TypeTerm_pp: EAnti")
    | EEval att => (ERROR "WIP: Large_TypeTerm_pp: EEval")
    | ELOS  va  => (ERROR "WIP: Large_TypeTerm_pp: ELOS")
    | ESubst _  => (ERROR "WIP: Large_TypeTerm_pp: ESubst")
    | ELet _    => (ERROR "WIP: Large_TypeTerm_pp: ELet")
    | EIf _     => (ERROR "WIP: Large_TypeTerm_pp: EIf")
  (*string_termantiq (TermTerm_dStr tty att_pp (cntdec dsz ) att )*)
;

(*(s:udStr.state)*)

(*todo:
fun Large_Type_dStr (dsz:dStr.state) (ty:Huge_Col_Expre sion) : string =
let
  val s = (Large_Type_p_pp (dsz:dStr.state) ty)
in
  Colorise (type2color ty) s
end
*)
(****
fun Huge_Col_Expression_dStr dsz ty =
  Huge_Col.Expression.dStr dsz ty;
****)
(** Naming? **)
fun Constructors_dStr_mk f_Huge_Col_Expre_dStr dsz co =
  let
(**DEL
    fun sco s = Colorise SMALL_TYPE_COLOR s
    fun lco s = Colorise       TYPE_COLOR s
**)
  in
  case co of
    U_WIP s  => ("WIP("^s^")")
    (** temporary "work in progress" type
              for debug purposes only **)
  (** stored: **)
  | UVoid   => sco "Void"
  | UUnit   => sco "Unit"
  | UBool   => sco "Bool"
(**
  | UTruth   => sco "Truth"
  | UFm      => sco "Fm"
**) 
  | UNat    => sco "Nat"
  | UChar   => sco "Char"
  | UString => sco "String"
  (*...*)
  | UCtx    => sco "Ctx"
  | UPrf    => sco "Prf"
  | URestr  => sco "Restr"
  (* etc... *)
  (** non-stored: **)
  | UStmt   => sco "Stmt"
  | UTheory => sco "Theory"
  | UUn (n:Nat_t) => sco ("U" ^ (Nat.dStr dsz n))

  | UList          (cole(*:'Col*)) =>
      (f_Huge_Col_Expre_dStr dsz cole)
      ^ "." ^ (sco "List")

  | UBinaryProduct (ce1,ce2)(*of 'Col * 'Col*) =>
    (
    (f_Huge_Col_Expre_dStr dsz ce1)
      ^"*"^
    (f_Huge_Col_Expre_dStr dsz ce2)
    )
  | UExpression  (lce)  (*of 'Huge_Col*) (** special case **)
   =>
   (
     (*apply_synonym*)
     (* todo? Keep 2 strings simulatenuously? *)
     let
       val s1 = (Huge.Col.Expression.dStr dsz lce)
       val s2 = (sco "Expression")
     in
       if 
         (lce = TTruth) orelse (lce = TBool)
       then
         (sco "Fm")
       else
       (
         s1
         ^"."^
         s2
       )
       
     end
   )
  | UVariable => (sco "Variable")
  | UTyVariable => (sco "TyVariable")
  | Us_Variable  (lce)  (*of 'Huge_Col*) (** special case **)
   =>
   (
     (*apply_synonym*)
     (* todo? Keep 2 strings simulatenuously? *)
     (
       (Huge.Col.Expression.dStr dsz lce)
         ^"."^
       (sco "Variable")
     )
   )
  | UType (** it is a small type, because it contains precisely the expressions of types of the CURRENT system **)
   =>
   (
     (
       (sco "Type") (*not ""Type_Expression""*)
     )
   )
  | UTerm (** it is a small type, because it contains precisely the expressions of terms of the CURRENT system **)
   =>
   (
     (
       (sco "Term") (*not ""Term_Expression""*)
     )
   )
  | ULOE (** it is a small type, because it contains precisely the expressions of terms of the CURRENT system **)
   =>
   (
     (
       (sco "LOE") (*not ""Term_Expression""*)
     )
   )
  | UName => (sco "Name")
  | _ => ERROR "match: Constructors_dStr"
  end
;


fun Huge_Col_Expre_dStr dsz lch = (
  let
(**DEL
    val LARGE_TYPE_COLOR = TYPE_COLOR
    val  HUGE_TYPE_COLOR = TYPE_COLOR

    fun sco s = Colorise SMALL_TYPE_COLOR s
    fun lco s = Colorise LARGE_TYPE_COLOR s
    fun hco s = Colorise  HUGE_TYPE_COLOR s
**)
  in
  case lch of
    HHI lcp => (
  case lcp of
    OpWoInPr => lco "Term.Expression" (** previously: lco "LCEWIP" **)
  | OpLOST   => lco "THE TYPE IS LOST!"
  | OpConstructor UTruth  => (sco "Truth")(*sco "Truth"*)(*sco "Bool"*)(* lco "STruth"*)(*symbolic computation bool two bin *)
  | OpSet    => lco "Set"
  | OpClass  => hco "Class"
  | OpFamily => hco "Family"
  | OpSmall (sce:Small.Col.Expression) =>
    (Small.Col.Expression.dStr dsz sce)
    (** IS "OpSmall" OBSOLETE? **)
  | OpConstructor co =>
    Constructors_dStr_mk Huge.Col.Expression.dStr dsz co
(*  of ('Huge_Col,'Huge_Col) Constructors *)
  )
  end
);
Huge.Col.Expre.dStr_ref := Huge_Col_Expre_dStr;


(** it used to be "val THuge_Col = TWoInPr;" **)

Huge.Col.Expression.dStr_ref := 
(fn dsz =>
sion_dStr false (*THuge_Col_Expression*)TType Huge.Col.Expression.Expression.dStr(*_ref*) Huge.Col.Expre.dStr (set_stored_typ  ( TType)(*NONE*)(*THuge_Col*)(*TWoInPr*)(*TTheory*) dsz));


(**
Huge.Col.Expression.Expression.dStr_ref := sion_dStr Huge.Col.Expression.Expression.Expression.dStr(*_ref*) Huge.Col.Expression.Expre.dStr;
**)

(*DELDELDEL
fun Huge_Col_Expression_dStr dsz lch = (
HHI
Huge_Col_p
Huge.Col.Expression.dStr_ref := Huge_Col_Expression_dStr;
val Huge_Col_Expression_dStr = ();
*)
(*
fun Large_Type_dStr (dsz:dStr.state) (ty:Huge.Col.Expression(*Type*)) : string =
let
  val s = (Large_Type_pp (dsz:dStr.state) ty)
in
  case ty of
    OpSmallType smty    => Colorise SMALL_TYPE_COLOR s
  | (*TLarge _*) _     => Colorise       TYPE_COLOR s
end
;
*)
(*
fun Large_Type_dStr (dsz:dStr.state) (ty:Huge.Col.Expression(*Type*)) : string =
  case ty of
    OpSmallType smty    => Colorise SMALL_TYPE_COLOR (Small_Type_pp (dsz:dStr.state) smty)
  | (*TLarge _*) _ => Colorise TYPE_COLOR ("(Class?)"                      )
;
*)
(*
fun smalltypeof (sva:Small_Obj_Expression) : Small_Type =
  case sva of
 (* SDpVariable v i => SYpVariable *)
    SDpTruth    f => SYpTruth
  | SDpCtx     c => SYpCtx
  | SDpTheory th => SYpTheory
  | SDpPrf     p => SYpPrf
  | SDpRestr   r => SYpRestr
  | SDpStmt    s => SYpStmt
;
*)
(**
smalltypeof === Small.Obj.Expression.typeof
**)
fun smalltypeof (sva:Small.Obj.Expression) : Small.Col.Expression =
  case sva of
    (EInject (HSO hsva)) => (
(**   (EInject (HSI (   **)
  case hsva of
 (* SDpVariable v i => SYpVariable *)
    SDpCtx     c => SYpCtx
  | SDpTheory th => SYpTheory
  | SDpPrf     p => SYpPrf
  | SDpRestr   r => SYpRestr
  | SDpStmt    s => SYpStmt

  | SDpSmall_Col x (*of 'Small_Col*) => (SYpUn (Nat_id (pZ)))
  
  | SDpExpression y (*of 'Large_Obj*) => (SYpExpression (typeof y))
  

(*
  | SDpTruth    f => SYpTruth
*)
(*
  | VClass_Expression    t => OpClass_Expression
the next is better
*)
(*
  | VQuote va' => TTermsOf (typeof va')
*)
  | _       => (ERROR "Small.typeof: unknown Small_Type")
(**   )))   *)
  )
  | _  => (ERROR "smalltypeof: not implemented yet")
;

(*
 "<Set>"
*)

fun
 half_typeof
 (hva:Large.Obj.Expre)
 : Huge.Col.Expression = (
  case hva of
    HLO pva => (
  case pva of
  (** Large types: **)
    VFamily   _ => TFamily
  | VClass    _ => TClass
  (* Deprecated VTyVa match arm retired in-place (Issue #1):
  | VTyVa (ve,hce) => hce
  *)

  (***)
  | VClass_Expression _ => TClass_Expression
  (***)
  (** Small types: **)
(*todo:*)
  | VSmall_Obj s => 
    
    (EInject (HHI (OpSmall(*Type*)
      (smalltypeof s)
    )))
(**)
  (*
  | VVariable v => TVariable (*obsolete*)
  *)
(*    OpSmallType smty => (Small_Type_pp (dsz:dStr.state) smty) (*silent including*)*)
(**TODO*)
  | VTruth     _ => TTruth
(***)

(*  | VFamily   _ => TFamily *)
  | VDec (t,ty) => ty (* is colored as an expected type *)
  )
);

fun
 typeof_fn (va:Large.Obj.Expression) : Huge.Col.Expression = (
  case va of
     EVar (v:Variable.t) =>
     (*ERROR "typeof: WIP. (Huge.Col) or (pr2 vty) or error? (pr2 vty)? Because...? "*)
     (**(TWoInPr (*"typeof_fn"*))**)
     (ERROR ("typeof: "^(Variable.dStr dStr_init v)^" is a variable for an arbitrary large object has no fixed large type"))
  | (EInject hva) => half_typeof hva
  | EAnti  _(* :'a_expre sion expre sion*) =>
      (ERROR "typeof: EAnti (not implemented yet)")
  (* [WHY] Typing rule of evaluation (#8102, operator decision 2026-11-26):
       u : A.Expression  ==>  eval(u) : A.
     For a literal quotation u = <e> the sort A is the sort of e. For any other u (a variable,
     an antiquotation) the sort of u is fixed only by the context, as for EVar. *)
  | EEval (EInject (HQuote e)) => typeof_fn e
  | EEval  _(* :'a_expre sion expre sion*) =>
      (ERROR "typeof: eval(u) with u not a literal quotation: its sort is fixed by the context of u")
  | ELOS   _(* : Large_Obj_Expre sion*) =>
      (ERROR "typeof: ELOS (not implemented yet)")
  (* [WHY] e(|t/x|) and (let x = t in e) have the sort of their body e. *)
  | ESubst (e, _, _) => typeof_fn e
  | ELet (e, _, _) => typeof_fn e
  | EIf _ =>
      (ERROR "typeof: EIf (not implemented yet)")
);

typeof_ref := typeof_fn;



val flag_print_code_decode : bool ref = ref false;

(*
flag_print_code_decode := true;
*)


(*fun value_to_string (v:Large.Obj.Expression) Later!*)
fun make_err (dsz:dStr.state)(*(cur:Nat.t) bound*) sy v =
  ("The argument has type " ^ (Huge.Col.Expression.dStr (dsz:dStr.state) (typeof v)) ^ ", while it is expected to be " ^ sy)
;

(* USE METAPROGRAMMING HERE! *)
(*("^prefix^ty2)^" f)*)
(*(prefix^ty2) is actually a constructor name*)
fun entry ty1 prefix ty2 = (
let
val functna = ty1^"2"^prefix^ty2
val functargs = "(dsz:dStr.state)(*(cur:Nat.t) bound*) (sva:"^ty1^")"
in
"\
\fun "^functna^" "^functargs^" : "^ty2^".Expression"^" =\n\
\  case sva of\n\
\    "^(prefix^ty2)^" f => f\n\
\  | "^prefix^"Dec ((EInject (CpEnc ((*VSet*) sva))), T"^ty2^") => "^functna^" "^functargs^"\n\
\  | _ => raise(excErr (make_err (dsz:dStr.state) \""^ty2^"\" (VSet sva)) )\n\
\(**)\n\
\;\n"
(*\fun Value2VClass TODO*)
(*
(*(cur:Nat.t) bound*)
\ \n\
\fun Value2V"^ty2^" bound (va:Large.Obj.Expression) : "^ty2^" =\n\
\  \n\
\;
*)
end);


val smalltypes = [(*"Truth",*)(*"Class",*)
"Ctx","Theory","Prf","Restr","Stmt.Expression"(*,"Value","Huge.Col.Expression(*Type*)"*)];


val _ = (OS.FileSys.mkDir "tmp" handle _ => ());
val outstreamfilename = "tmp/generated_getters.ML";

	val out_stream = TextIO.openOut(outstreamfilename);
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");
	(*
	(** saving the stream via:  getOutstream: outstream -> StreamIO.outstream)**)
	val sast = TextIO.getOutstream(TextIO.stdOut);

	(*print_endl "To SCREEN";*)
	val _ = TextIO.setOutstream(TextIO.stdOut, TextIO.getOutstream(out_stream));
	(*print_endl "To FILE";*)
	*)
(*
        val _ = (List.map (fun s => TextIO.output(out_stream, (entry ty1 prefix s)) types);
*)
        val tmpl = (List.map (fn s => (entry "Small_Obj_Expression" "SE" s)) smalltypes);
        val tmps = (String.concatWith "\n" tmpl);

        val _ = TextIO.output(out_stream, tmps);

        (*
	val _ = TextIO.setOutstream(TextIO.stdOut, sast); (** recovering the stream **)
	*)
        val _ = TextIO.closeOut(out_stream);
(* global search: grep -rni "text" /path/to/folder/  *)
(*todo:
use "tmp/generated_getters.ML";
*)
(*PolyML.use "tmp/generated_getters.ML";*)

(*
fun get_Truth_Expression bound (v:Large.Obj.Expression) : Truth.Expression =
  case v of
    VTruth_Expression f => f
  | _ => raise(excErr (make_err bound "Truth.Expression" v) )
;
fun get_Class bound (v:Large.Obj.Expression) : Class.Expression =
  case v of
    VClass f => f
  | _ => raise(excErr (make_err bound "Class" v) )
;
fun get_Ctx bound (v:Large.Obj.Expression) : Ctx.Expression =
  case v of
    VCtx f => f
  | _ => raise(excErr (make_err bound "Ctx" v) )
;
fun get_Theory_Expression bound (v:Large.Obj.Expression) : Theory.Expression =
  case v of
    VTheory_Expression th => th
  | _ => raise(excErr (make_err bound "Theory" v) )
;
(* ------- *)
fun get_Large_Type bound (v:Large.Obj.Expression) : Huge.Col.Expression(*Type*) =
  case v of
    VLarge_Type f => f
  | _ => raise(excErr (make_err bound "Typ" v) )
;
*)
(* ======== *)

(**** DEPRECATED

fun Class2CEnc bound (t:Class.Expression) : Large.Obj.Expression =   (*Class2CEnc*)
  case t of
    CEInject (CHEnc va) => va
  | _ => raise(excErr ("Can't retrieve Value out of Class") )
;


fun FHoldsToStmt_Expression (cur:Nat.t) bound (eTh, eG, eF) : Stmt.Expression =
    let
      val th' = Value2VTheory_Expression (cur:Nat.t) bound (Class2CEnc bound eTh)
      val  g' = Value2VCtx    (cur:Nat.t) bound (Class2CEnc bound eG )
      val  f' = Value2VTruth_Expression(cur:Nat.t) bound (Class2CEnc bound eF )
    in
      ApStmt (th', g', f')
    end
;

DEPRECATED ****)

(* fun Stmt_ExpressionToFHolds (s:Stmt.Expression) : Truth.Expression = CMetaTruth_Expression (CEnc (VStmt_Expression s)); (* type mismatch! *) *)

(*
fun Stmt_ExpressionToFHolds (ApStmt (th', g', f')) : Truth.Expression =
    let
      val eTh = (CEnc (VTheory_Expression th'))
      val eG  = (CEnc (VCtx g'))
      val eF  = (CEnc (VTruth_Expression f'))
    in
      FHolds (eTh, eG, eF)
    end
;

*)

(* For encoding functions *)
(*************DEL
fun makestr (dsz:dStr.state) (*(cur:Nat.t) (bound:BoundVars)*) (v:Large.Obj.Expression) : string =
  let
    val ty = (typeof v) (*get_Theory*)
    val sty = Huge_Col_Expression_dStr (dsz:dStr.state) (*(cur:Nat.t) bound 0*) ty
  in
    (sty ^ "To" ^ sty ^ "Code")
  end
;
************)
fun optbegin (s:string) : string = (
  (if !flag_print_code_decode then (s ^ "(" ) else "" )
);

fun optend (s:string) : string = (
  (if !flag_print_code_decode then ( ")" ^ s ) else "" )
);


(*!!!!!!!!!
(* the difference is only in amount of "Term" *)
fun ExpressionTerm_dStr (ty:Huge.Col.Expression(*Type*)) (a_dStr:dStr.state -> 'a expression -> string)
(dsz:dStr.state) (at:'a ExpressionTerm) : string = (
let
  (*
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty))) (*MAYBE need attention*)
  val att_dStr = ExpressionTerm_dStr tty a_dStr
  *)
in
  case at of
    EEyVar       v   => TyVariableCond_toString dsz (TyVariable_id (v,ty))(*(VarOc_toString ty false) (dsz:dStr.state) v*)
  | EEQuote     a   => string_termquote (a_dStr (cntinc dsz) a )
(*
| EEAnti att => string_termantiq (TermTermTerm_dStr tty att_dStr (cntdec dsz) att )
*)
  | EELOS       va  => colfofx (ref Cyan) ("EELOS") (!Large_Obj_Expression_dStr_ref dsz va)
(*
    (Colorise (ref Cyan) ("EELOS"))
    ^"("^(!Large.Obj.Expression.dStr_ref dsz va)^")"
*)
end
);


fun Expression_dStr (ty:Huge.Col.Expression(*Type*)) (a_dStr:dStr.state -> 'a -> string)
(dsz:dStr.state) (at:'a expression) : string = (
let
  val tty = (OpSmallType (SYpLarge_TypeTerms (Fm_EQuote ty)))
  val att_dStr = Expression_dStr tty a_dStr
in
  case at of
    EVar       v   => TyVariableCond_toString dsz (TyVariable_id (v,ty)) (*(VarOc_toString ty false) (dsz:dStr.state) v*)
  | EInject (*todo!!!!   a*)   => string_termquote     (a_dStr (cntinc dsz) a )
  | EAnti att => string_termantiq (TermTerm_dStr tty att_dStr (cntdec dsz) att )
  | ELOS       va  =>
    (Colorise (ref Cyan) ("ELOS"))
     ^"("^(!Large.Obj.Expression.dStr_ref dsz va)^")"
end
);
*****)
(**
**)
(*DEL
val print_value_details : bool ref = ref false;
val print_value_details : bool ref = ref true;

fun print_details (details:string) (body:string) : string =
(
  if (! print_value_details) then
    (details ^ "(" ^ body ^ ")")
  else
    body
);
*)
fun print_constructor (constructor:string) (body:string) : string =
(
  (*(constructor ^ "(" ^ body ^ ")")*)
    ("(" ^ body ^ ":" ^ constructor ^ ")")    
);


(**

In texts in natural languages about programming, names of collections ("int", "char", "string", etc) are usually highlighted or separated from the rest of the text via something: boldness, evironments, parentheses, color, etc.


Moreover, if mixing of objects and collections is forbidden, then
it is natural to require some kind of symbol which takes a collection and produces a corresponding object with the meaning "".

t
So 

"n:int"
"0:int"
"<int>:Type"
"int:---"
"<Type>:Type"
.

Representation in memory:
(n@Int.Expression)
(<n>:Int.Expression)

a type int === 

"int" is a "type specifier", a piece of syntax
So certain strings are type specifiers. =Name?

=======================================================
Sometimes a type of a term is specified, sometimes not.
=======================================================

":int" is an example of "type specification".
specify : Term * Type -> ?....


Examples of use

1) "
===Main types===
The C language provides the four basic arithmetic type specifiers {{code|char}}, {{code|int}}, {{code|float}} and {{code|double}} (as well as the Boolean type {{code|bool}}), and the modifiers {{code|signed}}, {{code|unsigned}}, {{code|short}}, and {{code|long}}. The following table lists the permissible combinations in specifying a large set of storage size-specific declarations.
"

2) "
... results in: 
\226\128\156error: cannot convert \226\128\152std::string\226\128\153 to \226\128\152char\226\128\153 ...\226\128\157.
"

3)
"
std::vector<char> 
"

4)
"
int a[10][8];  // array of 10 elements, each of type 'array of 8 int elements'
"

5)
https://stackoverflow.com/a/26389105/4944714
https://stackoverflow.com/questions/1675351/typedef-struct-vs-struct-definitions
**)

(*
"
typedef (struct node_s {
    int data;
    ((struct node_s) * ) next; /* can't use just "node *next" here */
}) node_t;
"
*)
(**
Nasty:
"typedef : Type * Type_Name -> unit" (with side effect)
"struct : Structure_Name -> Structure_Decl -> Type" (with side effect)
"struct : Structure_Name -> Type" (s.e.)
"_:Type -> (Variable_Name -> Arg)" (s.e.)
(...)

6)

**)


(* Large.Obj.Expression.dStr *)
(**
         Small_Col_Expression === Small_Type
Type === Huge_Col_Expression === Large_Type

Types:

(:Small.Obj)
(:Small.Col)
(:Large.Obj)

(<Small.Obj>:Type)
(<Small.Obj>:Huge_Col_Expression)
"(Small.Obj:Huge_Col)" is problematic


  Char:Small.Col
<Char>:Small.Col.Expression
<Char>:Small.Col.Expression(*Type*)

"a type char"


Not a type:
":Huge.Col"
E.g. 
"(Huge.Col:?)" or "(<Huge.Col>:?.Expression)" are problematic.


Both types:
(:Large.Obj)
and
(:Class)
are modelled as
"(fun (_:Class) => true)"
predicate.

Both types:
(:Small.Obj)
and
(:Set)
are modelled as
"(fun (X:Class) => exists Y, (X in Y) )"
predicate.


(
(if b then 1 else 'a')
:
[|if b then <Nat> else <Char>|]
)

(
<(if b then 1 else 'a')>
:
[|(if b then <Nat> else <Char>)|].Expression
)


[|-|] is a functional symbol, not just a constant for a function, because it works also on the type Huge.Col.Expression, with the output that is in Huge.Col, which is not a type.

A phrase "the type bool" looks like "<bool>"


Question:
Small.Obj === Set
or
Small.Obj =/= Set
?

Answer:
incorrect?
<Small.Obj> =/= <Set>
.

Is functinal symbol "typ" needed?
(
typ 
@ 
(Huge.Col.Expression -> Huge.Col.Expression.Expression)
)

usually:
< > : A -> A.Expression

But a collection is not supposed to have type.
Different types may be modelled as the same collection.
(Many-to-one correspondence)

So "<nat>" seems to be problematic...?

(< > : (A            -> A.Expression           ))
(< > @ (A.Expression -> A.Expression.Expression))

((_+1):(Nat           ->Nat           ))
((_+1)@(Nat.Expression->Nat.Expression))



When e.g. "isFree" or "typeof" function goes inside "<Set>" or "<nat>", it, maybe, needs to treat insides differently? (e.g. like constants)
(because they don't have a displayed type!)
Probably no...


     V @     Class.Expression
 VC(V) @ Large.Obj.Expression
   Set @ Huge.Col.Expression

 Class @ Huge.Col.Expression
 
   V : Class
 Set : ?????
 
What if get rid of ":" completely what so ever?

"(x @ Class.Expression) in (y @ Class.Expression)"

"forall ((x @ Variable) : (Class @ Huge.Col.Expression), (x @ Class.Expression) in (V @ Class.Expression)"

"forall (x @ Class.Variable), (x @ Class.Expression) in (V @ Class.Expression)"

**)

fun Small_Term_Expre_dStr
  (dsz:dStr.state)
  ((HST sva):Small_Term_Expre)
  : string = (
(*
  (optbegin (makestr (dsz:dStr.state) (*(cur:Nat.t) bound*) (EInject (HLO (VSmall_Obj (EInject (HSO sva))))))) ^
*)
  (
  case sva of
  (*|  VVariable v => "(todo Large.Term.Expression.dStr)"*)
    SDpCtx      c => 
      (
        print_constructor
        "Ctx" (*"SDpCtx"*)
        (Ctx.Expression.Expression.dStr (dsz:dStr.state) c)
      )
  | SDpTheory  th =>
      (
        print_constructor
        "Theory" (*"SDpTheory"*)
        (Theory.Expression.Expression.dStr (dsz:dStr.state) th)
      )

  | SDpPrf      p =>(* Prf_dStr bound p *)
      (
        print_constructor
        "Prf" (*"SDpPrf"*)
        "(todo: Prf_dStr)"
      )
  | SDpRestr    r =>
      (
        print_constructor
        "Restr" (*"SDpRestr"*)
        (Restr.Expression.Expression.dStr (dsz:dStr.state) r)
      )

  | SDpStmt    s' =>
      (
        print_constructor
        "Stmt" (*"SDpStmt"*)
        (Stmt.Expression.Expression.dStr (dsz:dStr.state) s')
      )
  (*
  | SDpTruth     f => (   Truth_Expression_dStr (dsz:dStr.state) f  )
  *)
  | SDpExpression loe => 
      (
        print_constructor
        "Expression" (*"SDpExpression"*)
        (*  ""(*"<|"*) *)
        "wip:LTE.dStr"
        (*(Large.Term.Expression.dStr (dsz:dStr.state) loe)*)
        (*^ ""(*"|>"*) *)
      )
  | SDpDec (t,ty) => ( (**???**)
        (
          Colorise
          (ref ICyan) 
          ("MDec"^(Small_Type_Expression_pp (dsz:dStr.state) ty))
        )
      ^ "("
      ^ (Class.Expression.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
    )
  | _ => "(Small_Term)"
  )
(*  ^ (optend "")*)
);

val _ = (Small.Term.Expre.dStr_ref := Small_Term_Expre_dStr);
val _ : unit =
  (
  (Small.Term.Expression.dStr_ref : ((dStr.state) -> (Small.Term.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Small.Term.Expression.Expression.dStr(*_ref*) Small.Term.Expre.dStr)
  );

fun Small_Obj_Expre_dStr
  (dsz:dStr.state)
  ((HSO sva):Small_Obj_Expre)
  : string = (
(*
  (optbegin (makestr (dsz:dStr.state) (*(cur:Nat.t) bound*) (EInject (HLO (VSmall_Obj (EInject (HSO sva))))))) ^
*)
  (
  case sva of
  (*|  VVariable v => "(todo Large.Obj.Expression.dStr)"*)
    SDpCtx      c => 
      (
        (*print_constructor
        "SDpCtx"*)
        (Ctx.Expression.dStr (dsz:dStr.state) c)
      )
  | SDpTheory  th =>
      (
        (*print_constructor
        "SDpTheory"*)
        (Theory.Expression.dStr (dsz:dStr.state) th)
      )

  | SDpPrf      p =>(* Prf_dStr bound p *)
      (
        (*print_constructor
        "SDpPrf"*)
        "(todo: Prf_dStr)"
      )
  | SDpRestr    r =>
      (
        (*print_constructor
        "SDpRestr"*)
        (Restr.Expression.dStr (dsz:dStr.state) r)
      )

  | SDpStmt    s' =>
      (
        (*print_constructor
        "SDpStmt"*)
        (Stmt.Expression.dStr (dsz:dStr.state) s')
      )
  (*
  | SDpTruth     f => (   Truth_Expression_dStr (dsz:dStr.state) f  )
  *)
  | SDpExpression loe =>
      (
        (*print_constructor
        "SDpExpression"*)
        (*  ""(*"<|"*) *)
        (Large.Obj.Expression.dStr (dsz:dStr.state) loe)
        (*^ ""(*"|>"*) *)
      )
  | SDpDec (t,ty) => (
        ( (*???*)
          Colorise
          (ref ICyan) 
          ("Dec"^(Small_Type_pp(*???*) (dsz:dStr.state) ty))
        )
      ^ "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
    )
  | _ => "(Small_Obj)"
  )
(*  ^ (optend "")*)
);
val _ = (Small.Obj.Expre.dStr_ref := Small_Obj_Expre_dStr);

val _ : unit =
  (
  (Small.Obj.Expression.dStr_ref : ((dStr.state) -> (Small.Obj.Expre sion) -> string) ref)
  :=
  (sion_dStr false TSmall_Obj_Expression(*TWoInPr*) Small.Obj.Expression.Expression.dStr(*_ref*) Small.Obj.Expre.dStr)
  );
(***DEL
  val _ = A_Expression.Expression.dStr_ref :=
    (
    fn dsz =>
    sion_dStr A_Expression.Expression.Expression.dStr(*_ref*) A_Expression.Expre.dStr
    (set_stored_typ  (*TWoInPr*)(defatyp A_Expression.huge_type_opt) (*.prnt_typ*) dsz)
    );
***)


fun Large_Term_Expre_dStr (dsz:dStr.state) ((HLT va):Large_Term_Expre) : string = (
(*  (optbegin (makestr (dsz:dStr.state) va)) ^*)
  (
  case va of
    VTruth     f => (** Fm === Bool.Expression (Directive 16: FV/FFI apply to Fm, never Bool) **)
      (
        print_constructor
        (sco "Fm") (*"Bool"*) (*"VTruth"*)
        (Truth.Expression.Expression.dStr (dsz:dStr.state) f)
      )
  | VClass    c =>
      (
        print_constructor
        (*"???"*)
        ((hco "Class") ^ "." ^ (sco "Expression")) (*"Class"*)
        (*"VClass"*)
        (Class.Expression.Expression.dStr (dsz:dStr.state) c)
      )
  (* Deprecated VTyVa match arm retired in-place (Issue #1):
  | VTyVa (ve,hce) =>
      (
        print_constructor
        (*"???"*)
        (Huge.Col.Expression.dStr (dsz:dStr.state) hce)
        (*"VClass"*)
        (Variable.Expression.dStr (dsz:dStr.state) ve)
      )
  *)
(***)
  | VClass_Expression    ce =>
      (
        print_constructor
        ((hco "Class") ^ "." ^ (sco "Expression") ^ "." ^ (sco "Expression")) (*"VCE"*) (*"VClass_Expression"*)
        (Class.Expression.Expression.Expression.dStr (dsz:dStr.state) ce)
      )
(***)
(*todo*)
  | VSmall_Obj sva =>
      (
        (**
        print_constructor
        "" transparent **)
        (*"Small"*) (**OK, but better transparent**)
        (*"VSO"*) (*"Small_Obj"*)
        (*
        (Small.Obj.Expression.Expression.dStr (dsz:dStr.state) sva)
        *)
        (Small.Term.Expression.dStr (dsz:dStr.state) sva)
      )
(*
  | VSet ... => ...
*)
  | VDec (t,ty) =>
  (
      (* Use print_constructor too ? *)
      (Colorise (ref ICyan) ("MDec")) (*Deec*)
    ^ "("
    ^ (
        Huge.Col.Expression.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        ty
      )
    ^ ")"
    ^ "("
    ^ (
        Class.Expression.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        t
      )
    ^ ")"
  )
  (*(
  (Colorise (ref ICyan) ("Dec"^(Large_Type_pp (dsz:dStr.state) ty)))^"("^(Class.Expression.dStr (dsz:dStr.state) t)^")"
  )*)
  | VFamily _ => "(Family)"
  )
(*  ^ (optend "")*)
);

val _ = (Large.Term.Expre.dStr_ref := Large_Term_Expre_dStr);
val _ : unit =
  (
  (Large.Term.Expression.dStr_ref : ((dStr.state) -> (Large.Term.Expre sion) -> string) ref)
  :=
  (sion_dStr false TTerm_Expression(*TWoInPr*) Large.Term.Expression.Expression.dStr(*_ref*) Large.Term.Expre.dStr)
  );

fun lte_sort_prefix_and_body (dsz:dStr.state) (lme:Large.Term.Expre sion) : (string * string) =
  case lme of
      EInject (HLT va) =>
        (case va of
             VTruth f =>
               let
                 val phi_dsz = set_stored_typ (addexpr TTruth_Expression) dsz
               in
                 ("Fm", Truth.Expression.Expression.dStr (flagon phi_dsz) f)
               end
           | VClass c =>
               let
                 val k_dsz = set_stored_typ (addexpr TClass_Expression) dsz
               in
                 ("ClassTerm", Class.Expression.Expression.dStr (flagon k_dsz) c)
               end
           | VClass_Expression ce =>
               ("ClassTerm.Expression", Class.Expression.Expression.Expression.dStr (flagon dsz) ce)
           | VSmall_Obj (EInject (HST sva)) =>
               (case sva of
                    SDpCtx c => ("Ctx", Ctx.Expression.Expression.dStr (flagon dsz) c)
                  | SDpTheory th => ("Theory", Theory.Expression.Expression.dStr (flagon dsz) th)
                  | SDpPrf _ => ("Prf", "(todo: Prf_dStr)")
                  | SDpRestr r => ("Restr", Restr.Expression.Expression.dStr (flagon dsz) r)
                  | SDpStmt s' => ("Stmt", Stmt.Expression.Expression.dStr (flagon dsz) s')
                  | _ => ("", Large.Term.Expression.dStr (flagon dsz) lme))
           | _ => ("", Large.Term.Expression.dStr (flagon dsz) lme))
    | _ => ("", Large.Term.Expression.dStr (flagon dsz) lme);



fun Large_Obj_Expre_dStr (dsz:dStr.state) ((HLO va):Large.Obj.Expre) : string = (
(*  (optbegin (makestr (dsz:dStr.state) va)) ^*)
  (
  case va of
    VTruth     f => 
      (
        (*print_constructor
        "VP" (*"VTruth"*)*)
        (Truth.Expression.dStr (dsz:dStr.state) f)
      )
  | VClass    c =>
      (
        (*print_constructor
        "VC"
        (*"VClass"*)*)
        (Class.Expression.dStr (dsz:dStr.state) c)
      )
  (* Deprecated VTyVa match arm retired in-place (Issue #1):
  | VTyVa   (v,hce) =>
      (
        (*
        print_constructor
        "VC"
        (*"VClass"*)
        *)
        "???"
        (*Class.Expression.dStr (dsz:dStr.state) c*)
      )
  *)
(***)
  | VClass_Expression    ce =>
      (
        (*print_constructor
        "VCE" (*"VClass_Expression"*)*)
        (Class.Expression.Expression.dStr (dsz:dStr.state) ce)
      )
(***)
(*todo*)
  | VSmall_Obj sva =>
      (
        (*(*print_constructor
        "VSO" (*"Small_Obj"*)*)*)
        (Small.Obj.Expression.dStr (dsz:dStr.state) sva)
      )
(*
  | VSet ... => ...
*)
  | VDec (t,ty) => (*???*)
  (
      (* Use print_constructor too ? *)
      (Colorise (ref ICyan) ("Dec")) (*Deec*)
    ^ "("
    ^ (
        Huge.Col.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        ty
      )
    ^ ")"
    ^ "("
    ^ (
        Class.Expression.dStr
        ((*alqu*)(flagoff dsz):dStr.state)
        t
      )
    ^ ")"
  )
  (*(
  (Colorise (ref ICyan) ("Dec"^(Large_Type_pp (dsz:dStr.state) ty)))^"("^(Class.Expression.dStr (dsz:dStr.state) t)^")"
  )*)
  | VFamily _ => "(Family)"
  )
(*  ^ (optend "")*)
);

val _ = (Large.Obj.Expre.dStr_ref := Large_Obj_Expre_dStr);
val _ : unit =
  (
  (Large.Obj.Expression.dStr_ref : ((dStr.state) -> (Large.Obj.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Large.Obj.Expression.Expression.dStr(*_ref*) Large.Obj.Expre.dStr)
  );


val _ = (Large.Obj.Expre.dStr_ref := Large_Obj_Expre_dStr);
(*
fun Large_Obj_Expression_dStr
  (dsz:dStr.state) (va:Large.Obj.Ex
*)

fun Theory_Expre_dStr (dsz:dStr.state) (HI th:Theory.Expre) : string = (
  case th of
    IpFau => sFau
  | IpTau => sTau
  | IpEau => sEau
  | IpWau => sWau
);
Theory.Expre.dStr_ref := Theory_Expre_dStr;

fun Theory_Expression_dStr (dsz:dStr.state) (eth:Theory.Expression) : string = (
    sion_dStr false (addexpr TTheory) Theory.Expression.Expression.dStr(*_ref*) Theory.Expre.dStr dsz eth
);
Theory.Expression.dStr_ref := Theory_Expression_dStr;
(**
todo later:
fun get_typ_opt (dsz:dStr.state) = (#field_stored_typ dsz);
**)
(*****
A function that ".Expression" from the large type expression option.

(It is still a question whether it should be like this.)
*****)
(***
fun cutoffexpr (dsz:dStr.state) : dStr.state = (
  let
    val ty_opt     = (#field_stored_typ dsz)(*get_typ_opt dsz*)
    val ty_opt_new = ty_opt; (**TODO!**)
    
    val ty_opt_new = (
      case ty_opt of
        NONE    => NONE
      | SOME ty => (
      case ty of
        (EInject (HHI (OpConstructor (UExpression ty)))) =>
          (SOME ty)
      | _ => (
         (*(ERROR "failed to determine the type")*)
         NONE
         (*
           in case of any problems here, 
           change to just <NONE>
         *)
         )
      )
      );
  in
    (set_stored_typ  ty_opt_new dsz)
  end
);
***)

fun TyVariable_Expression_dStr (dsz:dStr.state) (eth:TyVariable.Expression) : string = (
    sion_dStr false ( TTyVariable_Expression) TyVariable.Expression.Expression.dStr(*_ref*) TyVariable.Expre.dStr 
    dsz
    (*((**cutoffexpr NO NEED**) dsz)*)
    (*(set_stored_typ  ( TWoInPr)
    (*(SOME TgenericTyVariable)*)(*TTyVariable*) dsz)*)
    eth
);
TyVariable.Expression.dStr_ref := TyVariable_Expression_dStr;

fun Variable_Expression_dStr (dsz:dStr.state) (eth:Variable.Expression) : string = (
    sion_dStr false (addexpr TVariable) Variable.Expression.Expression.dStr(*_ref*) Variable.Expre.dStr dsz eth
);
Variable.Expression.dStr_ref := Variable_Expression_dStr;


(*
fun Theory_Expression_dStr (dsz:dStr.state) (th:Theory.Expression) : string = (
  case th of
    Fau => sFau
  | Tau => sTau
  | Qau => sQau
);
*)

(*******************DEL?
fun
  Truth_Expression_TyBound_dStr
  (ty:Huge.Col.Expression(*Type*))
  (dsz:dStr.state)
  ((LBound_id bvf):Truth.Expression LBound)
  : string = (
  case bvf of
    ((**AnyBind**) (LVariable_id v, f)) =>
      (
        DisplayedTyVariable_dStr (dsz:dStr.state) (TyVariable_id (v,ty))
      )
    ^ ","
    ^ (
        Truth.Expression.dStr(*_hlp*)
        (aqreset (addbind (TyVariable_id (v,ty)) dsz))
        (*
        (cur:Nat.t)
        ((TyVariable_id (v,ty))::bound)
        (cnt:int)
        *)
        f
        (*true*)
      )
);

fun
 Truth_Expression_LBound_dStr dsz bvf = Truth_Expression_TyBound_dStr (EInject (HHI OpClass)) dsz bvf
;
val _ = (Truth.Expression.LBound.dStr_ref := Truth_Expression_LBound_dStr);

******************)


fun LPredicate_dStr
  (dsz:dStr.state)
  ((LPredicate_id p):LPredicate)
  : string =
  case p of
    LTpDef (bvf : Truth.Expression LBound) =>
        (Colorise (ref Cyan) ("Def"))
      ^ "("
      ^ (Truth.Expression.LBound.dStr dsz bvf)(* improvents are possible here*)
      ^ ")"
  | LTpEmb (ty : Huge.Col.Expression) =>
        (Colorise (ref Cyan) ("Emb"))
      ^ "("
      ^ (Huge.Col.Expression.dStr (dsz:dStr.state) ty)
      ^ ")"
  (* worse alternative: ( "is"^(Large_Type_pp dsz ty)) *)
;
LPredicate.dStr_ref := LPredicate_dStr;

(*
  val _ = A_Expression.Expre.dStr_ref := Expression_Expre_dStr A_Expression.dStr;
  val _ = A_Expression.Expression.dStr_ref := sion_dStr A_Expression.Expression.Expression.dStr(*_ref*) A_Expression.Expre.dStr;
*)
(*****BEGIN*)
(*
fun Colorise_Const s = (
  Colorise BOUND_OBJ_VAR_COLOR s
);
*)
fun Colorise_Pred_Const s = (
  Colorise PRED_CONST_COLOR s
);

fun Colorise_Func_Const s = (
  Colorise FUNC_CONST_COLOR s
);

fun Colorise_Pred_Symb s = (
  Colorise PRED_SYMB_COLOR s
);

fun Colorise_Func_Symb s = (
  Colorise FUNC_SYMB_COLOR s
);

(** simple & unoptimized **)
fun zipper_merge (sl1:'a list) (sl2:'a list) : 'a list = (
  case sl1 of
    []       => sl2
  | he :: ta => (
    he :: (zipper_merge sl2 ta)
  )
);

fun annotate surstr (sl:string list) : string = (
  (*
  let    
    val sl1    = (*(""::sl1)*) (* List.concat [sl,[""]] *)
  in
  *)
    (* ListPair.mapEq sl1 surstr*)
    if not
      (
        ((List.length sl) + 1) = (List.length surstr)
      ) 
    then
      ERROR "Notation error: string list length"
    else
    (
      "(" 
    ^ (
        String.concatWith " " (zipper_merge surstr sl)
      )
    ^ ")"
    )
  (*end*)
);

val mkstr_if = annotate ["if", "then", "else", "fi"];
val mkstr_IF = annotate ["IF", "THEN", "ELSE", "FI"];


(*
fun mkstr_IF (sl:string list) : string = (
  let
    val surstr = ["IF", "THEN", "ELSE", "FI"]
  in
    annotate surstr sl
  end
);
*)
(*
fun mkstr_IF (s1,s2,s3) = (
    "(" 
  ^ (
      String.concatWith " "
      ["IF", s1, "THEN", s2, "ELSE", s3, "FI"]
    )
  ^ ")" 
);
*)
(*
        "("
      ^ "IF "
      ^ 
      ^ " THEN "
      ^ 
      ^ " ELSE "
      ^ 
      ^ " FI"
      ^ ")"
;
(Truth.Expression.dStr (dsz:dStr.state) p)
(Class.Expression.dStr (dsz:dStr.state) t1)
(Class.Expression.dStr (dsz:dStr.state) t2)
*)
(***
fun Class_dStr_gen (Class_Expre_dStr) (dsz:dStr.state) ((HC X):Class.Expre) : string = (

);

fun Class_p_dStr_gen (Class_p_dStr) (dsz:dStr.state) ((HC X):Class.Expre) : string = (

);

***)
fun Class_Expre_dStr (dsz:dStr.state) ((HC X):Class.Expre) : string =
  case X of
    Cpc     => (Colorise_Func_Const "c") (* letter of default color(white) means constant *)
(*
  | CpEps (v,f) => string_paren(sEps^(Class.Expression.dStr (CVO (v,CBound)))^":"^(Truth_Expression_dStr f))
  | CpNone => Colorise_Const "None"
  | CpAny  => Colorise_Const "Any"
*)
  (* Control of the levels ? *)
  (*| CpKappa (LBind (v,f)) => "{"^(Class.Expression.dStr [(v,OpClass)] (CEVar v))^"|"^(Truth_Expression_dStr ((v,OpClass)::bound) f)^"}"*)
(**reminder

fun fntmp v f = LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f))))

fun fntmpinv q = case q of LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f)))) => (v,f)

*)
(**REJECTED
(** newer **)
  | CpKappa_new (
  (EInject (HLB (AnyBind
    (
      (EInject
        (LVariable_Expre_id
          (*(HName ... )*)
          (tmp_Name_EXPRESSION v)     
        )
      )
    , 
      f
    )
  )))
  )
 => "(todo: CpKappa_new)"
**)
(**REJECTED
(** older **)
  | CpKappa (EInject (HQuote (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))))) =>
**)
  | CpKappa (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))) =>
(*
  | CpKappa (LPredicate_id (LTpDef (LBound_id ((**AnyBind**) ((LVariable_id v),f))))) =>
*)
  let
    val  ty1  = (TClass)
    val  just4display_ty1 = (TSet)
    (*
    val  ty2 = (EInject (HHI (OpConstructor (Us_Variable TClass))))
    *)
    val  ty3 = (TClass_Expression)

    val vty1 = (TyVariable_id (v,ty1));
    val just4display_vty1 = (TyVariable_id (v,just4display_ty1));
    (*
    val vty2 = (TyVariable_id (v,ty2));
    *)
    val vty3 = (TyVariable_id (v,ty3));
    val new_dsz = (addbind vty3 dsz) (*vty3*)
(**
()   round parentheses
[]  square brackets
{}   curly braces
<>   angle chevrons
**)
    fun orp s = ((Colorise (ref Color_Off) "(") ^ s ^ (Colorise (ref Color_Off) ")"));

    fun rcb s = ((Colorise (ref IRed) "{") ^ s ^ (Colorise (ref IRed  ) "}"));
    fun gcb s = ((Colorise (ref IRed) "{") ^ s ^ (Colorise (ref IGreen) "}"));
  in
      (Colorise (ref IRed) "{")
(**
    ^ (
        DisplayedTyVariable_dStr
        true (** ~ i.e. mkbound **)
        (mkbound (dsz:dStr.state))
        just4display_vty1(**vty1**)
      )
***)
(***
    ^ (
        Truth.Expression.dStr (mkbound(*<- doesn't work here*) new_dsz)
        (EInject (HP (TpIn 
        (
          (EVar v)
        ,
          (EInject (HC (CpSets)))
        )
        ))) 
      )
***)
    ^ (
        Class.Expression.dStr (mkbound new_dsz) (EVar v)
      )
    ^ (Colorise (ref IRed) "|")
    ^ (
      (***
      (** THE FOLLOWING LINE IS A TEMPORARY FIX: **)
      string_termantiq (ref Color_Off(*IBlue*)(*Color_Off*))
      ***)
      (
        (*REJ4: Truth.Expression.Expression.dStr*)
        Truth.Expression.dStr
        (flagoff (innerflagoff new_dsz))
        (*
        (cur:Nat.t)
        ((v,OpClass)::bound)
        (cnt:int)
        *)
        f
      )
      )
    ^ (Colorise (ref IRed) "}")
  end
  | CpEps (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))) =>
  let
    val ty3 = (TClass_Expression)
    val vty3 = (TyVariable_id (v,ty3))
    val new_dsz = (addbind vty3 dsz)
  in
      (Colorise (ref IPurple) sEps)
    ^ (Class.Expression.dStr (mkbound new_dsz) (EVar v))
    ^ (Colorise (ref IRed) ".")
    ^ (Truth.Expression.dStr (flagoff (innerflagoff new_dsz)) f)
  end
  | CpIota (Fm_LBound_id (LBound_id ((**AnyBind**) (LVariable_id v,f)))) =>
  let
    val ty3 = (TClass_Expression)
    val vty3 = (TyVariable_id (v,ty3))
    val new_dsz = (addbind vty3 dsz)
  in
      (Colorise (ref IPurple) "iota ")
    ^ (Class.Expression.dStr (mkbound new_dsz) (EVar v))
    ^ (Colorise (ref IRed) ".")
    ^ (Truth.Expression.dStr (flagoff (innerflagoff new_dsz)) f)
  end
  | CpEmptySet    => Colorise_Func_Const sEmptySet
  | CpSets        => Colorise_Func_Const "V" (*"Sets"*)
  | CpOn          => Colorise_Func_Const "On"
  | CpOmega       => Colorise_Func_Const sOmega
  | CpSingleton t     =>
(**
        "{"
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ "}"
**)
        (Colorise (ref IGreen) "{")
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ (Colorise (ref IGreen) "}")
  | CpDom t     =>
        (Colorise_Func_Symb "Dom")
      ^ "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
  | CpPower t     =>
        (Colorise_Func_Symb sPow)
      ^ "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ ")"
  | CpBinUnion (t1,t2) => (
        "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ sBinUnion
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ ")"
    )
  | CpBinInter (t1,t2) => (
        "("
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ sBinInter
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ ")"
    )
  | CpUnion t     => (
        sUnion
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
    )
  | CpInter t     => (
        sInter
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
    )
(* [WHY] CpIf retired 2026-11-24 (typetheory.ML); EIf is printed by sion_dStr in 01_core_ast.ML.
  | CpIf (p,t1,t2) => (
      string_termantiq (SOME (ref Color_Off)) (
        "IF "
      ^ (Truth.Expression.dStr (dsz:dStr.state) p)
      ^ " THEN "
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ " ELSE "
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ " FI"
      )
      (*
        "("
      ^ "IF "     (*"if "*)
      ^ (Truth.Expression.dStr (dsz:dStr.state) p)
      ^ " THEN "  (*" then "*)
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ " ELSE "  (*" else "*)
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ " FI"     (*" fi"*)
      ^ ")"
      *)
    )
*)
  | CpImage (t1,t2) => (
        (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IPurple) "[")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IPurple) "]")
    )
  | CpUPair (t1,t2) => (
        (Colorise (ref IGreen) "{")
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IGreen) ",")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IGreen) "}")
    )
  | CpOPair (t1,t2) => (
        (Colorise (ref IGreen) "(")
      ^ (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IGreen) ",")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IGreen) ")")
    )
  | CpValOf (t1,t2) => (
        (Class.Expression.dStr (dsz:dStr.state) t1)
      ^ (Colorise (ref IPurple) "(")
      ^ (Class.Expression.dStr (dsz:dStr.state) t2)
      ^ (Colorise (ref IPurple) ")")
    )
  | CpCard t     =>
        "|"
      ^ (Class.Expression.dStr (dsz:dStr.state) t)
      ^ "|"
  | CpSymbol (s, isInfix, vals) =>
      let
        val argStrs = List.map (Large.Obj.Expression.dStr dsz) vals
      in
        case (isInfix, argStrs) of
            (true, [a1, a2]) => "(" ^ a1 ^ " " ^ s ^ " " ^ a2 ^ ")"
          | (true, [a1]) => "(" ^ a1 ^ " " ^ s ^ ")"
          | (_, []) => s
          | _ => s ^ "(" ^ String.concatWith "," argStrs ^ ")"
      end
  | CpFV 
      (lme : Large_Term_Expre sion)
       => (
      (** PREVIOUS:
        (Colorise_Func_Symb "FV")
      ^ ""
      (*
      ^ (Large.Obj.Expression.Expression.dStr (flagon dsz) loe)
      (** todo?: Make the hidden expression printing? **)
      *)
      ^ (Large.Term.Expression.dStr (flagon dsz) lme)

      ^ ""
      **)
      let
        val (pfx, body_str) = lte_sort_prefix_and_body dsz lme
        val sym_name = if pfx = "" then "FV" else (pfx ^ ".FV")
      in
        if pfx = "" then
          (Colorise_Func_Symb "FV") ^ body_str
        else
          (Colorise_Func_Symb sym_name) ^ "(" ^ body_str ^ ")"
      end
    )
  | CpCtxFV 
      (xe : Ctx_Expre sion)
       => (
        (Colorise_Func_Symb "Ctx.FV")
      ^ "("
      (*
      ^ (Large.Obj.Expression.Expression.dStr (flagon dsz) loe)
      (** todo?: Make the hidden expression printing? **)
      *)
      ^ (Ctx.Expression.dStr (flagon dsz) xe)

      ^ ")"
    )
(*
  | CpTruth_Expression => "Truth_ExpressionCode"
  | CpTheory_Expression => "TheoryCode"
  | CpKappa => "ClassCode"
*)
(*
  | CpEncClass t => "ClassToClassCode("^(Class.Expression.dStr bound t)^")"
  | CpEncTruth_Expression f => "Truth_ExpressionToTruth_ExpressionCode("^(Truth_Expression_dStr bound f)^")"
  | CpEncCtx G => "CtxToCtxCode("^(Ctx.dStr bound G)^")"
  | CpEncFau => "FauCode"
  | CpEncTau => "TauCode"
*)
  | CpEnc x => (
        (Colorise (ref ICyan) ("Enc"))
      ^ "("
      (** **)
      ^ (Large.Obj.Expression.dStr (flagon dsz) x)
      (** **)
      (*^ (Large.Term.dStr (flagon dsz) x) *)
(* TODO:
     "^ (Large.Obj.Term.dStr (flagon dsz) x)"
*)
      ^ ")"
    )
(**todo
  | CpEnc sva => (Colorise (ref ICyan) ("Enc"^(Small_Type_pp (dsz:dStr.state) (smalltypeof sva))) )
**)
(* DEPRECATED
  | CEmb ty => (Colorise (ref Cyan) sEmb) ^ "(" ^

  (*Colorise (
    (ref Green)
    (Large_Type_pp  (cur:Nat.t) bound ty)
  )*)
  (Huge_Col_Expression_dStr (dsz:dStr.state) ty)
  ^")"
*)
  (*^(Huge_Col_Expression_dStr bound (typeof va))*)
  (*^"("^(Large_Obj_Expression_dStr bound (TValue ty))^")"*)
(**?
  | CpVal va  => "CLOS("^(Large_Obj_Expression_dStr (dsz:dStr.state) va)^")"
**)
(*
  | CShift ts => Shift_dStr (Class.Expression.dStr) (dsz:dStr.state) ts
*)
;

val _ = (Class.Expre.dStr_ref := Class_Expre_dStr);
(*
val _ : unit =
  (
  (Class.Expression.dStr_ref : ((dStr.state) -> (Class.Expre sion) -> string) ref)
  :=
  (sion_dStr Class.Expression.Expression.dStr(*_ref*) Class.Expre.dStr)
  );
*)

fun Class_Expression_dStr (dsz:dStr.state) (eth:Class.Expression) : string = (
    sion_dStr false (addexpr TClass) Class.Expression.Expression.dStr(*_ref*) Class.Expre.dStr dsz eth
);
Class.Expression.dStr_ref := Class_Expression_dStr;


(****
no longer needed(see above)
fun     Class_Expression_dStr (dsz:dStr.state) (x:Class.Expression) : string =
  case x of
    CEVar v     => TyVariableCond_toString dsz (TyVariable_id (v,OpClass)) (*Class_ExpressionVarOc_toString false (dsz:dStr.state) v*)
  | CEAnti ctt =>
(* oudated:
  sLAntiquote (*"CEAnti("*)^

  (Class_Expression_Expression_dStr dsz ctt(*Term_dStr OpClass (Class.Expression.dStr) dsz ctt*))

  ^sRAntiquote(*")"*)
*)
   string_termantiq (Class_Expression_Expression_dStr dsz ctt)
  | CEInject xh =>
;
*)

fun (*  | CTRef (n,r) => (AU_GetVariable() n)*)
 Restr_dStr (dsz:dStr.state) (x:Restr) : string =
  case x of
    (*CNotIn v => "#field_"^(SetVar_toString v)
  |*) RSubst (v',(*t*)va) =>
  let val v = v' in
  let val ts = (Large.Obj.Expression.dStr (dsz:dStr.state) va) in
  let val vs = (Class.Expression.dStr (dsz:dStr.state) (CEVar v)) in
  (* (* UNDER CONSTRUCTION *)
  if opt_lift Variable_eq (Class_Expression_to_Variable (Value_to_Class va)) (SOME v) then ts else
  *) ts^"/"^vs(*^(lvl times of "'")*)
  end
  end
  end
;
val _ = (Restr.dStr_ref := Restr_dStr);

val _ : unit =
  (
  (Restr.Expression.dStr_ref : ((dStr.state) -> (Restr.Expre sion) -> string) ref)
  :=
  (sion_dStr false TWoInPr Restr.Expression.Expression.dStr(*_ref*) Restr.Expre.dStr)
  );
(**)
(**todo
fun Restr_Expression_dStr (dsz:dStr.state) (eth:Restr.Expression) : string = (
    sion_dStr Restr.Expression.Expression.dStr_ref Restr_Expre_dStr dsz eth
);
Restr.Expression.dStr_ref := Restr_Expression_dStr;
**)
fun asd (LBound_id vty) = vty;
val quacomma = ""(**","**)


fun Truth_Expre_dStr (dsz:dStr.state) ((HP x):Truth.Expre) : string = (
  let
    val flag = (#field_flag dsz);
    val innerflag = (#field_innerflag dsz);
    val old_dsz = dsz;
    val dsz = (innerflagon (flagon dsz));
    val Class_Expression_dStr_st     = Class.Expression.dStr     (dsz:dStr.state);
    val Restr_dStr_st  = Restr.dStr (dsz:dStr.state);
    fun Truth_Expression_dStr_st_hlp b =  Truth.Expression.dStr (((if b then id else flagon) dsz):dStr.state);

  in
    case x of
      TpBot => Colorise_Pred_Const sBot
    | TpTop => Colorise_Pred_Const sTop
      (*Truth_ExpressionVarOc_toString false (dsz:dStr.state) v*)
    | TpHolds s => (*(eTh, eG, eF)*)
        (* parenf (innerflag) ( *)
          (Stmt.Expression.dStr old_dsz s)
        (* ) *)
        (*(TpHoldsToStmt_Expression bound (eTh, eG, eF))*)


  (*
    let
      val th' = Val2VTheory_Expression (cur:Nat.t) bound (Class2CEnc bound eTh)
      val  g' = Val2VCtx    (cur:Nat.t) bound (Class2CEnc bound eG )
      val  f' = Val2VTruth_Expression(cur:Nat.t) bound (Class2CEnc bound eF )
    in
    (parenf flag (
      Stmt_Expression_dStr bound (ApStmt (th', g', f'))
    ))
    end
    *)
(*  ("Truth_ExpressionCodeToTruth_Expression("^(Class.Expression.dStr bound t)^")") (*Truth_Expression_decode, Truth_ExpressionCodeToTruth_Expression *) *)
    | TpNeg f => (
        parenf (flag andalso innerflag) (
          sNeg
        ^ ""
        ^ (Truth.Expression.dStr (flagon dsz) f)
        )
      )
    | TpImpl (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon  dsz) f1)
        ^ sImpl
        ^ (Truth.Expression.dStr (flagoff dsz) f2)
      )
    | TpIff  (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon dsz) f1)
        ^ sIff
        ^ (Truth.Expression.dStr (flagon dsz) f2)
      )
    | TpAnd  (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon  dsz) f1)
        ^ sAnd
        ^ (Truth.Expression.dStr (flagoff dsz) f2)
      )
    | TpOr   (f1, f2) =>
      parenf (innerflag) (
          (Truth.Expression.dStr (flagon  dsz) f1)
        ^ sOr
        ^ (Truth.Expression.dStr (flagoff dsz) f2)
      )
 (*Double check: control the levels! Otherwise it will be possible to bound a high level variable... Is it a bug or a feature? *)
 (* (Class.Expression.dStr [(TyVariable_id (v,ty))] (CEVar v)) *)
(****TODO*)
(*******DELETE LATER
    | TpFora (ty, LPredicate_id (LTpDef bvf)) =>
       parenf flag (sFora^""^(Truth_Expression_TyBound_dStr ty dsz bvf) )
(*
((addbound (TyVariable_id ((asd bvf),ty))


(LBind (v, f))
=
(LBound_id ((**AnyBind**)  ((LVariable_id v), f)))
*)
    | TpExis (ty, LPredicate_id (LTpDef (LBound_id ((**AnyBind**)  ((LVariable_id v), f))))) =>
  let
    val vty = (TyVariable_id (v,ty))
  in 
    parenf flag (
      sExis^
      ""^
      (TyVariable_toString (dsz:dStr.state) vty)^
      ","^
      (Truth.Expression.dStr(*.hlp*) (addbind vty dsz)(*(cur:Nat.t) ((TyVariable_id (v,ty))::bound) (cnt:int)*) f(*true*))
    )
  end
(*
 | TpYExis (
   TyPredicate_id (TyTpDef (
     TyBound_id ((**AnyBind**)  ((TyVariable_id (v,ty)), f))
   ))
 ) =>
  let
    (*val vty = (TyVariable_id (v,ty))*)
  in 
  end
*)
DELETE LATER*******)
    | TpFora (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (
         (TyVariable_id (v, ty))(*vty*), f))
       )
      ) =>
let
    (**
    val  vty_binder = (TyVariable_id (v,addvari ty))
    **)
    val  vty = (TyVariable_id (v, ty))
    val  vty3 = anotherexpr vty
    
(*
    val  ty1 = (TClass)
    val  ty2 = (EInject (HHI (OpConstructor (Us_Variable TClass))))
    val vty1 = (TyVariable_id (v,ty1));
    val vty2 = (TyVariable_id (v,ty2));
*)
    val new_dsz = (addbind vty3 dsz)
in
      parenf (flag andalso (innerflag)) (
          sFora
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty(*_binder*))
        ^ quacomma
        ^ (Truth.Expression.dStr (innerflagon (flagoff new_dsz)) f)
      )
end
    | TpExis (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf (flag andalso ((innerflag) )) (
          sExis
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr(*.hlp*) 
          (innerflagon (flagoff
          (addbind (anotherexpr vty) dsz)
          ))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          f
          (*true*)
          )
      )
    (** OLDCODE
    | TpUniq (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf flag (
          "!"
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr(*.hlp*) 
          (innerflagon (flagoff
          (addbind vty dsz)
          ))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          f
          (*true*)
          )
      )
    **)
    (**REJ
    (** NEW: **)
    | TpUniq (
       (EInject (H_Fm_TyBound (
       (EInject (HTyB (
       AnyBind
       (
         evty
       ,
         ef
       )
       )))     
       )))
      ) =>
      parenf flag (
          "!"
        ^ ""
        ^ (TyVariable.Expression.dStr (mkbound dsz:dStr.state) evty)
        (*^ (SemanticTyVariable_Expression_dStr (mkbound dsz:dStr.state) evty)*)
        ^ quacomma
        ^ (
          Truth.Expression.Expression.dStr(*.hlp*) 
          (flagoff ((**sic! addbind vty **) dsz))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          ef
          (*true*)
          )
      )
      (**)
    **)
    | TpUniq (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf (flag andalso ((innerflag) )) (
          "!"
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr
          (innerflagon (flagoff 
            (addbind (anotherexpr vty) dsz)
          ))
          f
          )
      )

    | TpExisUniq (
       Fm_TyBound_id (
         TyBound_id ((**AnyBind**) (vty, f))
       )
      ) =>
      parenf (flag andalso ((innerflag) )) (
          sExis
        ^ "!"
        ^ ""
        ^ (DisplayedTyVariable_dStr true (mkbound dsz:dStr.state) vty)
        ^ quacomma
        ^ (
          Truth.Expression.dStr(*.hlp*) 
          (innerflagon (flagoff
          (addbind (anotherexpr vty) dsz)
          ))
          (*
          (cur:Nat.t)
          ((TyVariable_id (v,ty))::bound)
          (cnt:int)
          *)
          f
          (*true*)
          )
      )

(*****)
    | TpEq (t1,t2) => (
        parenf ((innerflag) )
        (
        (Class.Expression.dStr dsz t1)
          ^ "=" ^
        (Class.Expression.dStr dsz t2)
        )
      )
(*
    | TpExists t => paren(Class.Expression.dStr dsz t)^sExists
    | TpUnique t => paren(Class.Expression.dStr dsz t)^sUnique
*)
    | TpIn (t1,t2) =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t1)
          ^ sIn ^
        (Class.Expression.dStr dsz t2)
      )
(*****
    | TpIs  (t,p) =>
      (
  if false then
        parenf true (
            (Class.Expression.dStr dsz t )
          ^ " "
          ^ (LPredicate.dStr dsz p)
        )
  else
    fofx (LPredicate.dStr dsz p) (Class.Expression.dStr dsz t)
      )
*****)
    | TpSet t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t )^" set"
      )
    | TpProper t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t )^" proper"
      )
    | TpUniverse t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t )^" universe"
      )
    | TpTrans t => (
        (Colorise_Pred_Symb "Tr") 
      ^ (parenf true (
        (Class.Expression.dStr dsz t )(*^" trans"*)
        ))
      )
    | TpHereditary t => (
        (Colorise_Pred_Symb "Hereditary")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpPowerful t => (
        (Colorise_Pred_Symb "Powerful")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpPairful t => (
        (Colorise_Pred_Symb "Pairful")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpTight t => (
        (Colorise_Pred_Symb "Tight")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpInd t => (
        (Colorise_Pred_Symb "Ind")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpOrd t => (
        (Colorise_Pred_Symb "Ord")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpCard t => (
        (Colorise_Pred_Symb "Card")
      ^ (parenf true (
        (Class.Expression.dStr dsz t )
        ))
      )
    | TpConcentrated t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" concentrated set values"
      )
    | TpSingleton t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" singleton"
      )
    | TpFlat t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" flat proper values"
      )
    | TpFamily t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" family"
      )
    | TpSetValued t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" set-valued"
      )
    | TpInjective t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" injective"
      )
    | TpClassFunc t =>
      parenf (innerflag) (
        (Class.Expression.dStr dsz t)
        ^" class-function"
      )
    | TpFunc t =>
      parenf (innerflag) (
          (Class.Expression.dStr dsz t)
        ^ " function"
      )
    | TpSub (t1,t2) =>
      parenf (innerflag) (*flag*) (
        (Class.Expression.dStr dsz t1)
          ^ sSub ^
        (Class.Expression.dStr dsz t2)
      )
    | TpLess (t1,t2) =>
      parenf (innerflag) (*flag*) (
        (Class.Expression.dStr dsz t1)
          ^ sLess ^
        (Class.Expression.dStr dsz t2)
      )
    | TpLessEq (t1,t2) =>
      parenf (innerflag) (*flag*) (
        (Class.Expression.dStr dsz t1)
          ^ sLessEq ^
        (Class.Expression.dStr dsz t2)
      )
    | TpCF n => n
    | TpClosure f =>
      (
          (Colorise_Pred_Symb "Closure")
        ^ "("
        ^ (Truth.Expression.dStr (flagon dsz) f)
        ^ ")"
      )
    (** OBSOLETE
    | TpSubst3 (bf,loe) => (*of 'K_Truth_Fn * 'Value*) (
      case bf of
        Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, pe))) => (
      case vty of
        TyVariable_id (v,ty) => (
          parenf flag (
            (Truth.Expression.dStr (addbind vty dsz) pe)
            ^"["^
            (Large.Obj.Expression.dStr dsz loe)
            ^"/"^
            (TyVariable.dStr (mkbound dsz) vty)
            ^"]"
          )
        )
        )
      )
    **)(**TODO!: Large.Obj.Expression.Expression.dStr**)
    (*'Truth_Expression * 'Variable * 'Value *)
    (*** SEE ESubst
    | TpSubst (fe,loee,ve) => (
        let
          (**
          val  ty = ?
          val vty = TyVariable_id (v,ty)
          **)
        in
          parenf flag (
            string_termantiq (  
                (Truth.Expression.Expression.dStr ((*addbind vty*)dsz) fe)
              ^ "["
              ^ (Large.Obj.Expression.dStr dsz loee)
              ^ "/"
              ^ (Variable.Expression.dStr (mkbound dsz) ve)
              ^ "]"
            )
          )
        end
      )
    ***)
    | TpFFI (lte_fe, uee, ve) => (
      let
        val phi_typ = TTruth_Expression(*(typeof fe)*);
        val phi_dsz = (set_stored_typ  ( (addexpr phi_typ)) dsz);
        
        val k_typ = TClass_Expression(*(typeof uee)*);
        val k_dsz = (set_stored_typ  ( (addexpr k_typ)) dsz);
        
        val v_typ = (EInject (HHI (OpConstructor (Us_Variable TClass))));
        val v_typ = (EInject (HHI (OpConstructor (UVariable))));
        val v_dsz = (set_stored_typ  ( (addexpr v_typ)) dsz);
        val (pfx, target_str) = lte_sort_prefix_and_body phi_dsz lte_fe;
        val sym_name = if pfx = "" then "FFI" else (pfx ^ ".FFI");
      in
        (** PREVIOUS:
        ((*Colorise_Func_Symb*)
          (Colorise_Pred_Symb 
            "FFI"
          )
        ^ "("
        (*DEL
        ^ (Large.Obj.Expression.dStr k_dsz uee)
        *)
        ^ (Large.Term.Expression.dStr k_dsz uee)
        (*^ "wip"*)
        (*^(Large.Term.Expression.dStr k_dsz uee)*)
        ^ ","
        ^ (Variable.Expression.dStr ((*mkbound?*) v_dsz) ve)
        ^ ","
        (** ^ (Truth.Expression.Expression.dStr phi_dsz fe) **)
        ^ (Large.Term.Expression.dStr phi_dsz lte_fe)

        ^ ")"
        )
        **)
        (
          (Colorise_Pred_Symb sym_name)
        ^ "("
        ^ (Large.Term.Expression.dStr k_dsz uee)
        ^ ","
        ^ (Variable.Expression.dStr v_dsz ve)
        ^ ","
        ^ target_str
        ^ ")"
        )
      end
      )
    | TpIFV (ve, lme) => (
      let
        val v_typ = (EInject (HHI (OpConstructor (UVariable))))
        val v_dsz = (set_stored_typ (addexpr v_typ) dsz)
        val (pfx, body_str) = lte_sort_prefix_and_body dsz lme
        val sym_name = if pfx = "" then "IFV" else (pfx ^ ".IFV")
      in
        (Colorise_Pred_Symb sym_name)
        ^ "("
        ^ (Variable.Expression.dStr v_dsz ve)
        ^ ","
        ^ body_str
        ^ ")"
      end
      )
    | TpCtxIFV (ve, loe) => (
      let
        val v_typ = (EInject (HHI (OpConstructor (UVariable))))
        val v_dsz = (set_stored_typ (addexpr v_typ) dsz)
        val c_dsz = (set_stored_typ (addexpr TCtx) dsz)
        val ctx_str =
          case loe of
              EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx xe))))) =>
                Ctx.Expression.dStr (flagon c_dsz) xe
            | _ =>
                Large.Obj.Expression.dStr (flagon c_dsz) loe
      in
        (Colorise_Pred_Symb "Ctx.IFV")
        ^ "("
        ^ (Variable.Expression.dStr v_dsz ve)
        ^ ","
        ^ ctx_str
        ^ ")"
      end
      )
    | TpSymbol (s, isInfix, vals) =>
      let
        val argStrs = List.map (Large.Obj.Expression.dStr dsz) vals
      in
        case (isInfix, argStrs) of
            (true, [a1, a2]) => "(" ^ a1 ^ " " ^ s ^ " " ^ a2 ^ ")"
          | (true, [a1]) => "(" ^ a1 ^ " " ^ s ^ ")"
          | (_, []) => s
          | _ => s ^ "(" ^ String.concatWith "," argStrs ^ ")"
      end
  end
);

val _ = (Truth.Expre.dStr_ref := Truth_Expre_dStr);

(*
val _ : unit =
  (
  (Truth.Expression.dStr_ref : ((dStr.state) -> (Truth.Expre sion) -> string) ref)
  :=
  (sion_dStr false Truth.Expression.Expression.dStr(*_ref*) Truth.Expre.dStr)
  );
*)

fun Truth_Expression_dStr (dsz:dStr.state) (eth:Truth.Expression) : string = (
    sion_dStr false
    TTruth_Expression
     Truth.Expression.Expression.dStr(*_ref*)
    Truth.Expre.dStr
    dsz
    eth
);

Truth.Expression.dStr_ref := Truth_Expression_dStr;

(*new*)
(*******
val Truth_Expression_Expre_dStr =
  Expression_Expre_dStr Truth.Expression.dStr;
(*transparent*)
 (*ae_dStr:(dStr.state) -> 'a_Expression -> string)
 (dsz:dStr.state) (aeh:'a_Expression expre) : string
 *)


Truth.Expression.Expre.dStr_ref := Truth_Expression_Expre_dStr;

fun Truth_Expression_Expression_dStr (dsz:dStr.state) (eth:Truth.Expression.Expression) : string = (
    sion_dStr false Truth.Expression.Expression.Expression.dStr(*_ref*) Truth.Expression.Expre.dStr dsz eth
);
Truth.Expression.Expression.dStr_ref := Truth_Expression_Expression_dStr;
*******)
(***2
Truth.Expression.Expre.dStr_ref := Expression_Expre_dStr Truth.Expression.dStr;
Truth.Expression.Expression.dStr_ref := sion_dStr false Truth.Expression.Expression.Expression.dStr(*_ref*) Truth.Expression.Expre.dStr;
***)

(** SIGNATURES AND FUNCTORS ARE HERE
    JUST FOR THE AUTOMATISATION;
    THERE IS NO THEORETIC MEANING OR INSIGHT HERE **)

signature Prnt =
sig
  type t
(*  type Expre*)
  val dStr_ref : (dStr_state -> t -> string) ref
  val dStr     : (dStr_state -> t -> string)
end;

signature Assign1Sig =
sig
  (**
  type A_Expression_t = t;
  **)
  include Prnt;
  structure Expre:Prnt
    where type t = (t expre);
  structure Expression:
  sig
    include Prnt;
    structure Expression:Prnt
      where type t = (t expre sion);
  end
    where type t = (Expre.t sion);
(*  type u =
  sharing type Expre.t = (A_Expression.t expre);
  *)
  (**val prnt_typ : Huge_Col_Expre sion;**)
  val  huge_type_opt : Huge_Col_Expre sion option;
  val storing_huge_type : Huge_Col_Expre sion;
end;

(** (no need anymore)
fun defatyp yo = (
  case yo of
    SOME x => x
  | NONE   => TWoInPr
);
**)

(** FOR EXPRESSIONS ONLY! *)
functor Assign1 (A_Expression:Assign1Sig) =
struct
  val _ = (
          A_Expression.Expre.dStr_ref      :=
    (
    Expression_Expre_dStr
    (*(EVar (*GlobVar.vB*) (name "QQQ"))*)
    A_Expression.storing_huge_type
    A_Expression.dStr
    )
    );
  val _ = A_Expression.Expression.dStr_ref :=
    (
    fn dsz =>
    sion_dStr false
      (
      (**NO addexpr! ?
      A_Expression is already a stored type?
      **)
      (****BUGG addexpr***) A_Expression.storing_huge_type)
      A_Expression.Expression.Expression.dStr(*_ref*) 
      A_Expression.Expre.dStr
      dsz
    );
end;
structure tmp = Assign1(Truth.Expression);
structure tmp = Assign1(Truth.Expression.Expression);
(****
TODO! 
OPTIMIZE
**)
structure tmp = Assign1( Huge.Col.Expression);
structure tmp = Assign1(Large.Obj.Expression);
structure tmp = Assign1(Class.Expression);
structure tmp = Assign1(Class.Expression.Expression);

structure tmp = Assign1(TyVariable.Expression); (*?*)
structure tmp = Assign1(TyVariable.Expression.Expression); (*?*)

structure tmp = Assign1(Name.Expression);
(**
It works, but isn't yet required:
"
structure tmp = Assign1(Small.Col.Expression);
structure tmp = Assign1(Small.Obj.Expression);
"
Todo: maybe make sth like
"structure tmp = Assign000(Small.Obj);"?
**)


(**
****)
(*
val _ = print_endl "hi2";
val _ = ERROR "STOP";
*)

fun FAntiquote x = EAnti x;
(***
fun
 Truth_Expression_dStr(*_hlp*) (dsz:dStr.state) (x:Truth.Expression) (*(flag:bool)*) : string =
  case PE of
    FVal va  => (*"Val2Truth_Expression("^*)(Large.Obj.Expression.dStr (dsz:dStr.state) va)(*^")"*) (* no need to print a technical thing *)
(*DEPRECATED
  | FShift fs => Shift_dStr (Truth_Expression_dStr) (dsz:dStr.state) fs
*)
  | FAntiquote ptt => (*sLAntiquote(*"FAntiquote("*)^(Term_dStr OpTruth (Truth_Expression_dStr) dsz ptt)^sRAntiquote(*")"*)*)
  string_termantiq (Term_dStr OpTruth (Truth.Expression.dStr) dsz ptt)

  | FVar v =>
      TyVariableCond_toString dsz (TyVariable_id (v,TTruth))

  end
;
val _ = (Truth.Expression.dStr_ref := Truth_Expression_dStr);
***)


(***
fun
 Truth_Expression_dStr (dsz:dStr.state) (x:Truth.Expression) = Truth_Expression_dStr_hlp (dsz:dStr.state) (x:Truth.Expression) true(*false*)
;
***)

fun
  Ctx_dStr (dsz:dStr.state) (xGamma : Ctx) =
    case xGamma of
      (XCtx gamma) =>
        ("["^ (String.concatWith ";" (List.map (Truth.Expression.dStr ((***!aqreset!***) (dsz:dStr.state))) gamma) )^"]")

fun
  Ctx_dStr2 (dsz:dStr.state) (xGamma : Ctx) =
    case xGamma of
      (XCtx gamma) =>
        (
    "["
  ^ (String.concatWith ";" 
      (List.map 
      (
        fn te =>
        (
        Truth.Expression.Expression.dStr 
        ((*aqreset*) (dsz:dStr.state))
          (EInject (HQuote        
            te
          ))
        )
      ) gamma) )
  ^ "]" 
         )



(*    | XVar v =>  ... (rn to Ctx.Expression, but mabe it is possible to make better 'a expression type?) *)
;
val _ = (Ctx.dStr_ref := Ctx_dStr);
val Ctx_dStr = ();

(**NEW**)
fun Truth_Expression_List_Expre_dStr 
  (dsz:dStr.state)
  (HL q : Truth.Expression.List.Expre)
  : string = (
    case q of
      LpNil => "[]"
    | LpCons (a,b) => (
         (Truth.Expression.Expression.dStr dsz a)
        ^"::"
        ^(Truth_Expression_List_Expression_dStr dsz b)
      )
)
and Truth_Expression_List_Expression_dStr dsz b = (
  sion_dStr false TWoInPr (fn _ => (fn _ => "todo it later")) Truth_Expression_List_Expre_dStr dsz b
);



(*"(todo: Ctx_Expre_dStr)"*)

fun Ctx_Expre_dStr
  (dsz:dStr.state)
  (hGamma : Ctx.Expre)
  = (
    case hGamma of
      Ctx_Expre_id (plh:Truth_Expre sion expre erpxE_List_Expre) =>
      (Truth_Expression_List_Expre_dStr dsz plh)  
    | Ctx_t2Expre_tmp xG => (
      (*TODO: get rid of it*)
      (*DO NOT: string_termquote (SOME (ref Color_Off)) *)
      (
        (Ctx_dStr2 dsz xG)
      )
      )
);
(***********************************************************)



Ctx.Expre.dStr_ref:=Ctx_Expre_dStr;
val Ctx_Expre_dStr = ();


structure tmp = Assign1(Ctx.Expression);

(*structure tmp = Assign1(Ctx.Expression.Expression);
  val _ = Truth.Expression.List.dStr_ref :=
  (fn x => (fn y => Ctx_dStr x (XCtx y)));

  val _ = Ctx.Expression.dStr_ref :=
  (fn x => (fn y => "tyu"));
*)
(****)
  val _ = Ctx.Expression.dStr_ref := sion_dStr false TCtx_Expression Ctx.Expression.Expression.dStr(*_ref*) Ctx.Expre.dStr;
(*** example
fun Stmt_Expression_dStr
  (dsz:dStr.state)
  (eth:Stmt.Expression)
  : string = (
(*print_endl "wqe";*)
    sion_dStr Stmt.Expression.Expression.dStr(*_ref*) Stmt.Expre.dStr ((*flagoff*)set_stored_typ (TStmt_Expression) dsz) eth
);
****)
(***
((*flagoff*)set_stored_typ (TStmt_Expression) dsz)
****)
(*
  sion_dStr Ctx.Expression.Expression.Expression.dStr(*_ref*) Ctx.Expression.Expre.dStr;
*)


fun
  Stmt_Expre_dStr (dsz:dStr.state) (HA A:Stmt.Expre) : string = ((* "("^( *)
  let
    val flag = (#field_flag dsz);
    val innerflag = (#field_innerflag dsz);
  in
    parenf (innerflag) ( 
  (
    case A of
      (ApStmt (th, tc, tf)) => (*=> Truth_ExpressionVarOc_toString false (dsz:dStr.state) v*)
      (Theory.Expression.dStr (dsz:dStr.state) th) 
    ^ ","
    ^ (Ctx.Expression.dStr (dsz:dStr.state) tc)
    ^ sDerives 
    ^ (Truth.Expression.Expression.dStr (dsz:dStr.state) tf)
  )
   )
(* )^")" *)
  end
);
val _ = (Stmt.Expre.dStr_ref := Stmt_Expre_dStr);

(***  let
  
    val ctxstri = (
  case tc of
    _ => (Ctx.Expression.dStr (dsz:dStr.state) tc)
  (*TODO
    EVar    v  => (Variable.dStr dsz v)
  | EInject qh => (Ctx.Expression.dStr (dsz:dStr.state) tc)
  (* if (Ctx_Expre_isEmpty qh) ... *)
  | _         => "NOT YET DEVELOPED"
  *)
  )
  in
    ("," ^ ctxstri)
    (*(
      if (Ctx_Expression_isEmpty tc) then
        sEnQuad
      else  (*""*)
        let
          val s = (Ctx.Expression.dStr (dsz:dStr.state) tc)
        in
          ("," ^ s)
        end
    )*)
  end
    )  ***)


fun Stmt_Expression_dStr
  (dsz:dStr.state)
  (eth:Stmt.Expression)
  : string = (
(*print_endl "wqe";*)
    sion_dStr false TStmt_Expression Stmt.Expression.Expression.dStr(*_ref*) Stmt.Expre.dStr ((*flagoff*) dsz) eth
);

Stmt.Expression.dStr_ref := Stmt_Expression_dStr;
(*
structure tmp = Assign1(Stmt.Expression);
*)
(*DEL
fun
  Stmt_Expression_dStr (dsz:dStr.state) (A:Stmt.Expression) : string = (
    case A of
      (ApStmt_Expression (th, tc, tf)) => (*=> Truth_ExpressionVarOc_toString false (dsz:dStr.state) v*)
(Theory.Expression.dStr (dsz:dStr.state) th) ^ (
   (if (Ctx.Expression.isEmpty tc) then sEnQuad else  (*""*)
     let
       val s = (Ctx.Expression.dStr (dsz:dStr.state) tc)
     in
       ("," ^ s)
     end
   )
    ) ^ sDerives ^ (Truth.Expression.Expression.dStr (dsz:dStr.state) tf)
 )
;
*)
(*
val _ = (Stmt.Expression.dStr_ref := Stmt_Expression_dStr);
*)
(***OLD CODE, DEL
fun   Ctx_Expression_dStr dsz t = Expression_dStr TCtx     Ctx_dStr dsz t;
val _ = (Ctx.Expression.dStr_ref := Ctx_Expression_dStr);


fun  Stmt_Expression_Expression_dStr dsz t = Expression_dStr TStmt_Expression   Stmt_Expression_dStr dsz t;

fun Restr_Expression_dStr dsz t = Expression_dStr TRestr Restr_dStr dsz t;
(* second order: *)

fun Class_Expression_Expression_dStr dsz ctt =
  Expression_dStr TClass (Class_Expression_dStr) dsz ctt;

fun  Truth_Expression_Expression_dStr dsz ptt =
  Expression_dStr TTruth  ( Truth_Expression_dStr) dsz ptt;

**)

(** old
(*(String.concatWith ";" (ctx_map (Truth_Expression_dStr []) C) )*)
fun Stmt_Expression_dStr (A:Stmt.Expression) : string =
  case A of
    (C,F) => "F" ^ (Ctx_dStr [] C) ^ sDerives ^ (Truth_Expression_dStr [] F)
;
*)

(** OLD CODE
val _ = (    Large.Obj.Expression.dStr_ref :=     Large_Obj_Expression_dStr);

val _ = (Class_Expression_dStr_ref := Class_Expression_dStr);

val _ = ( Huge_Col_Expression_dStr_ref :=  Huge_Col_Expression_dStr);

(** standard pretty printer **)
(*(addbind (TyVariable_id (v,ty)) dsz); dStr_init = Nat.zero [] 0*)

val Class_Expression_pp = ref (Class.Expression.dStr dStr_init);
val  Truth_Expression_pp = ref (  Truth_Expression_dStr dStr_init);
val  Truth_Expression_Expression_pp = ref (  Truth.Expression.Expression.dStr dStr_init);

val Stmt_Expression_pp = ref Stmt_Expression_dStr;
**)




(*fun CPROVED x = x;*)
fun Stmt_Expression   wau tc f   =  (ApStmt (wau, tc, f));
fun PROVED wau tc f p = ((ApStmt (wau, tc, f)),p);

(**OLDCODE
(* show class *)
fun Class_Expression_show (f:Class.Expression) = print_endl (!Class_Expression_pp f);
(* show formula *)

fun Truth_Expression_show (f:Truth.Expression) = print_endl (!Truth_Expression_pp f);

fun Truth_Expression_Expression_show (f:Truth.Expression.Expression) = print_endl (!Truth.Expression.Expression.pp f);

(* show statement *)
fun Stmt_Expression_show (dsz:Stmt.Expression) = print_endl (!Stmt_Expression_pp dStr_init dsz);

*)

val Goal_show = Stmt.Expression.show;

(** Definitions with tags for common functions **)
val tag_Variable : Variable Universal.tag = Universal.tag ();
val tag_Class : Class.Expression Universal.tag = Universal.tag ();
val tag_Truth_Expression : Truth.Expression Universal.tag = Universal.tag ();

val tvar  = Universal.tagInject tag_Variable;
val class = Universal.tagInject tag_Class    ; (*DEL!*)
val fm    = Universal.tagInject tag_Truth_Expression;

fun locf (ta:'a Universal.tag) (Ta_f:'a->'b) (u:Universal.universal) (els: 'b option): 'b option =
  if (Universal.tagIs ta u) then (SOME (Ta_f (Universal.tagProject ta u))) else els
;

fun proce
  (
    (Variable_f:Variable->'b),
    (Class_Expression_f:Class.Expression->'b),
    (Truth_Expression_f:Truth.Expression->'b)
  )
(f:'a->Universal.universal) (t:'a) : 'b option =
  let
    val u:Universal.universal = f t
  in
    (
      (locf tag_Variable Variable_f u) o
      (locf tag_Class       Class_Expression_f u) o
      (locf tag_Truth_Expression      Truth_Expression_f u) o
      (* (locf tag_Stmt_Expression     Stmt_Expression_f u) o *)
      (* (locf tag_Thm       Thm_f u) o *)
      (* (locf tag_Prf       Prf_f u) o *)
      (* (locf tag_Theory_Expression Theory_Expression_f u) o *)
      (fn x => x)
    )
    NONE
  end
;

fun show (f:'a->Universal.universal) (t:'a) : unit option =
  proce (Class.Expression.show o CEVar,Class.Expression.show,Truth.Expression.show) f t
;

