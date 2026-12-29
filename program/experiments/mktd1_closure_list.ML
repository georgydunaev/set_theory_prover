(* DerivesClosure(D(l)) for one list l, GitHub #38 (plan 10, step 4.10).

   The closed formulas in the premise DerivesClosure are proved in T when the library loads (SyntaxClosedFormulaKit.proved). Here l is the list
   of the definitions and closed axioms in all these proofs, each formula is proved again from D(l) by the program of step 4.5, and the
   premises are put together. Result:
     thm_closure_of_the_list             DerivesClosure(ContextMembers(l)),
     thm_provable_is_provable_from_list  D3 for this l, without the premise DerivesClosure.
   The work is done in pieces: mktd1_closure_list_kit.ML.
   [WHY] Not a part of the library: it takes minutes, and l and the constants for codes are definitions that only this result needs. *)
use "experiments/mktd1_closure_list_kit.ML";

structure ClosureListExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit SyntaxProvabilityKit SyntaxContextCodeKit SyntaxProvabilityCodeKit ProofCodesKit ClosureListKit
  (* [WHY] Without the two closed formulas for Löb's theorem (GitHub #111): the one for D3 cites the whole proof of D3, and with it the list
     would have 2304 definitions and axioms instead of 663. *)
  fun isForLoeb code = case code of
      EInject (HC (CpSymbol (s,_,_))) => List.exists (fn t => s = t) ["DetachmentInsideStepCode","ReflectionStepCode"] | _ => false
  val steps = List.filter (fn (code,_) => not (isForLoeb code)) (List.rev (!SyntaxClosedFormulaKit.proved))
  (* [WHY] The list has the axioms for all these closed formulas, but those for the diagonal lemma are not proved from it here. *)
  val needed =
    let val codes = stepsIn (fn p => List.exists (fn (code,_) => code = p) steps) (derivesClosure emp)
    in List.filter (fn (code,_) => List.exists (fn c => c = code) codes) steps end
  val {D,list,asContext,advance,step} = work {name = "axioms_of_closure",steps = steps,needed = needed}
in
  val advance = advance
  fun assemble () =
    let
      val start = Time.now ()
      val th = proveFrom {given = fn _ => NONE,step = step} [] (derivesClosure D)
      val () = say ("the premises together: " ^ seconds start ^ " s")
      val closure = ThmWithPrf.name_theorem "thm_closure_of_the_list" (rw asContext (derivesClosure (contextMembers list)) th)
      val last = law3 "thm_provable_is_provable_from_list" (vari "k",vari "p",vari "t") (fn k => fn p => fn t =>
        use (freshAll thm_provable_is_provable [list,k,p,t]) closure)
      (* [WHY] InT last: a statement of T does not combine with one of F. It refuses Omnis, Credo, Enc and unchecked assumptions. *)
      val (closure,last) = (ThmWithPrf.InT closure,ThmWithPrf.InT last)
      val () = List.app (fn th => say (Truth.Expression.dStr dStr_init (concl th) ^ "\n#  open hypotheses: " ^ Int.toString (length (gl_of th)))) [closure,last]
    in say ("done: " ^ seconds start ^ " s, peak " ^ peak ()); (closure,last) end
end
end;
