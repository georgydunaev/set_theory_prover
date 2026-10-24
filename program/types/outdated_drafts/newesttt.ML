PolyML.use "libs/000_use_all_libs.ML";

exception strexc of string;

fun ERROR s = (raise strexc s);


datatype Variable =
  VName of string
(** 
It seems like, there is no need in 
"
| VDef of string
". 
**)
;


(**
Names for small collections, which can be defined in StandardML.
Even Col itself?
It must not contain variables, so it is always clear what type of variable is being used.
**)
datatype Col = 
  TCm
| TFm
| TBool
| TString
| TTerm of Col
;



datatype 
  Cm =
  CVar   of Variable
| CKappa of Variable * Fm
| CEps   of Variable * Fm
| CIota  of Variable * Fm
| CDef   of string (*unit -> Cm*)
and
  Fm =
  FBot
(*| FTop*)
| FImpl of Fm * Fm
| FIn   of Cm * Cm
| FFora of Variable * Col * Fm
| FExis of Variable * Col * Fm
| FDef  of string (* unit -> Fm *)
;

(*structure Storage =*)

signature sigStorage = 
sig
 type AAA
 val save : string -> AAA -> AAA;
 val load : string -> AAA;
end;


functor mkStorage(type a val ADef : string -> a) : sigStorage =
struct
  (*type a = a*)
  type AAA = a
  val store_ref : (string * a) list ref = ref [];

  fun name_is nm = (fn (s,a) => (s = nm));
 
  fun save (nm:string) (obj:a) : a = (
    let
      val store = !store_ref;
      (* "add if not found" *)
      (* todo check *)
      val _ = (if (List.exists (name_is nm) store) then ERROR "such def name is already in use" else ());
      val _ = (store_ref := (nm,obj) :: store);
    in
      (ADef nm)
    end
  );
 
  fun load (nm:string) : a = (
    case (List.find (name_is nm) (!store_ref)) of
      NONE       => (ERROR "def not found")
    | SOME (s,x) => x
  );
end;

structure FmStorage = mkStorage(type a = Fm val ADef = FDef)
structure CmStorage = mkStorage(type a = Cm val ADef = CDef)




(** blank type functions **)

fun blank_unfold (t:'a) : 'a = t;(*(ERROR "unfold not yet defined");*)

fun blank_dStr (nm:string) : 'dStr_state -> 'a -> string =
  (fn _ => (fn _ => "(todo: assign dStr for "^nm^")"));

fun blank_isFree (_:'isFree_state) (e:'s) : bool =
  false;

fun blank_simSubst (_:'simSubst_state) (e:'s) : 's option =
  SOME e;


type dStr_state = unit;
val dStr_init = ();


functor AddBlanks
   (
     val sName : string
     eqtype t
   ) =
struct
  type t = t;

  val unfold_ref : (t -> t) ref =
    ref (blank_unfold);
  fun unfold ah = !unfold_ref ah;

  val dStr_ref : (dStr_state -> t -> string) ref =
    ref (blank_dStr sName);
  fun dStr dsz ah = !dStr_ref dsz ah;
(**
  val isFree_ref : (isFree_state -> t -> bool) ref =
    ref blank_isFree;
  fun isFree ifz ah = !isFree_ref ifz ah;

  val simSubst_ref : (simSubst_state -> t -> t option) ref =
    ref blank_simSubst;
  fun simSubst ssz ah = !simSubst_ref ssz ah;

  (*Truth_Expression_Expression_subst va Nat.zero x tA*)

  val eq_ref : ((*dStr_state ->*) t -> t -> bool) ref =
    ref (fn a1 => (fn a2 => (a1=a2)));
  fun eq (*dsz*) a1 a2 = !eq_ref (*dsz*) a1 a2;

  (*(A_simSubst : simSubst_state -> ''a -> ''a option)*)
**)
  fun show (*dszst*) x = print_endl (dStr dStr_init x); (*temp*)
end;


structure Variable =
  AddBlanks(
    val sName = ("Variable")
    type t = Variable
  );


structure Col =
  AddBlanks(
    val sName = ("Col")
    type t = Col
  );


structure Cm =
  AddBlanks(
    val sName = ("Cm")
    type t = Cm
  );

structure Fm =
  AddBlanks(
    val sName = ("Fm")
    type t = Fm
  );
  
  

  
val vx   : Variable = (VName "x");
val C0   : Cm       = (CmStorage.save sEmptySet   (CKappa (vx,FBot)));
val FTop : Fm       = (FmStorage.save sTop (FImpl  (FBot, FBot)));
val CV   : Cm       = (CmStorage.save "V"   (CKappa (vx,FTop)));

(**Colorise_Func_Const "V"**)


fun Variable_dStr () v : string = (
  case v of
    VName s => s
);
Variable.dStr_ref := Variable_dStr;


fun Col_dStr () t : string = (
  case t of
    TCm     => "Cm"
  | TFm     => "Fm"
  | TBool   => "Bool"
  | TString => "String"
  | TTerm (co:Col)
            => ((Col.dStr () co) ^ "." ^ "Term")
  (** 
  Later if needed:
  | TDef  nm      => (nm)
  **)
);
Col.dStr_ref := Col_dStr;

fun Cm_dStr () t : string = (
  case t of
    CVar v        => (Variable.dStr () v)
  | CKappa (v,f)  => ("{" ^ (Variable.dStr () v) ^ "|" ^ (Fm.dStr () f) ^ "}")
  | CDef  nm      => (nm)
  | _             => "(todo)"
);
Cm.dStr_ref := Cm_dStr;


fun Fm_dStr () f : string = (
  case f of
    FBot           => (sBot)
  | FImpl (f1,f2)  => ("(" ^ (Fm.dStr () f1) ^ sImpl ^ (Fm.dStr () f2) ^ ")")
  | FIn   (t1,t2)  => ("(" ^ (Cm.dStr () t1) ^ sIn   ^ (Cm.dStr () t2) ^ ")")
  | FFora (v,co,f) => ("(" ^ sFora ^ (Variable.dStr () v) ^ (Col.dStr () co) ^ "," ^ (Fm.dStr () f) ^ ")")
  | FExis (v,co,f) => ("(" ^ sExis ^ (Variable.dStr () v) ^ (Col.dStr () co) ^ "," ^ (Fm.dStr () f) ^ ")")
  | FDef  nm      => (nm)
);
Fm.dStr_ref := Fm_dStr;




fun Cm_unfold f = (
  case f of
    CDef nm => CmStorage.load nm
  | x => x
);
Cm.unfold_ref := Cm_unfold;

fun Fm_unfold f = (
  case f of
    FDef nm => FmStorage.load nm
  | x => x
);
Fm.unfold_ref := Fm_unfold;


val _ = Cm.show CV;

val _ = Cm.show (Cm.unfold CV);  

(***
structure Cm =
struct

  structure This =
    AddBlanks(
      val sName = (A.sName^".This")
      type t = A.t
    );
  open This;
end

***)


(***
val V : Cm       = CKappa (vx, FTop);
**)



(*
val FTop : Fm  = FDef (fn () => FImpl (FBot, FBot));
val CV : Class = CDef (fn () => CKappa FTop);
*)



