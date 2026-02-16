exception strexc of string;

fun ERROR s = (raise strexc s);


datatype Variable =
  VName of string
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
| FTop
| FImpl of Fm * Fm
| FIn   of Cm * Cm
| FDef  of string (* unit -> Fm *)
;

(*structure Storage =*)

signature sigStorage = 
sig
 type AAA
 val save : string -> AAA -> AAA;
 val load : string -> AAA;
end;


functor mkStorage(type a val ADef : string -> a) :> sigStorage =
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

val FTop : Fm = (FmStorage.save "FTop" (FImpl (FBot, FBot)));
val CV   : Cm = (CmStorage.save "CV"   (CKappa FTop);

(*
val FTop : Fm  = FDef (fn () => FImpl (FBot, FBot));
val CV : Class = CDef (fn () => CKappa FTop);
*)
val vx : Variable = VName "x";

val CV : Class    = CKappa (vx, FTop);
