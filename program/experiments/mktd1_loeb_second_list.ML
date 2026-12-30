(* The closed formulas in the premise of Loeb's theorem, provable from one list l, GitLab #8560 (plan 10, step 4.10), GitHub #111.

   These formulas are proved in T when the library loads (SyntaxClosedFormulaKit.proved). Here l is the list of the definitions and closed axioms in all
   these proofs and in the theorems of mktd1_closure_inside.ML, and each formula and each of these theorems is proved again from D(l) by the program of
   step 4.5. mktd1_loeb_premise.ML puts them together.
   The work is done in pieces: bash program/experiments/mktd1_loeb_second_list.sh. Each call proves some of the cited theorems and closed formulas in a few
   minutes and saves the state of Poly/ML; the next call goes on from there, so nothing is proved twice. The lines of the measurement begin with #.
   [WHY] Not a part of the library: it takes minutes, and l and the constants for codes are definitions that only this result needs. *)
use "experiments/mktd1_proof_codes_rules.ML";
use "experiments/mktd1_proof_codes_translation.ML";
use "experiments/mktd1_proof_codes_axioms.ML";
use "experiments/mktd1_closure_inside.ML";

structure ClosureListExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxMemberKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxAxiomStepKit SyntaxProvabilityCodeKit SyntaxProofKit ProofCodesKit
  fun say s = (print ("#" ^ s ^ "\n"); TextIO.flushOut TextIO.stdOut)
  val steps = List.rev (!SyntaxClosedFormulaKit.proved)
in
  val start = Time.now ()
  val inside = ClosureInsideExperiment.stepTheorems @ ClosureInsideExperiment.codeTheorems
  val (names,axioms,nodes) = cone (map (fn (_,th) => ThmWithPrf.prf th) steps @ map ThmWithPrf.prf inside)
  val () = say (Int.toString (length steps) ^ " closed formulas and " ^ Int.toString (length inside) ^ " theorems for the inside: " ^ Int.toString nodes ^ " nodes, " ^ Int.toString (length names)
                ^ " cited theorems, " ^ Int.toString (length axioms) ^ " definitions and axioms")
  (* The cited theorems, each one after those that it cites: then a piece of work is one theorem, and can be stored. *)
  val order =
    let
      val seen = Array.array (65536,[]) : string list Array.array and result = ref ([] : string list)
      fun place nm = CharVector.foldl (fn (c,h) => (h * 31 + ord c) mod 65536) 0 nm
      fun visit nm = let val i = place nm in if List.exists (fn m => m = nm) (Array.sub (seen,i)) then () else
        (Array.update (seen,i,nm :: Array.sub (seen,i)); visitAll (citedBy (ThmWithPrf.prf (ThmWithPrf.named_theorem nm))); result := nm :: !result) end
      and visitAll nms = List.app visit nms
    in List.app (fn (_,th) => visitAll (citedBy (ThmWithPrf.prf th))) steps; List.app (fn th => visitAll (citedBy (ThmWithPrf.prf th))) inside; List.rev (!result) end
  val {D,list,asContext,member} = axiomClass "axioms_of_closure" axioms
  val () = say ("the class of the axioms: " ^ seconds start ^ " s")
  (* th with the name nm. [WHY] Its proof is checked for T at once and released: the pedestal remembers the check, and all proofs together need 30 GB. *)
  fun finished nm th = let val th = ThmWithPrf.name_theorem nm th in ThmWithPrf.release_proof nm; th end
  val count = ref 0
  fun keep nm th = (count := !count + 1; finished ("derivable_in_list_" ^ Int.toString (!count)) th)
  val translation = translate {D = D,member = member,keep = keep}
  val table = ref ([] : (Class.Expression * Thm) list)
  (* the closed formula number i, with its code as in the premise *)
  fun derived (i,(code,th)) =
    let
      val v = provableAt (D,code) (provableByCode D (#proof translation ("step_" ^ Int.toString i) (ThmWithPrf.prf th)))
    in table := (code,finished ("lem_step_from_list_" ^ Int.toString i) v) :: !table end
  (* what is left to prove, with the names for the measurement *)
  val left = ref (map (fn nm => (nm,fn () => ignore (#named translation nm))) order
                  @ map (fn (i,step) => ("step_" ^ Int.toString i,fn () => derived (i,step))) (SyntaxStepShapeKit.indexed steps))
  (* work for about this many seconds; at least one piece *)
  fun advance budget =
    let
      val begun = Time.now ()
      fun late () = Time.>= (Time.- (Time.now (),begun),Time.fromSeconds budget)
      fun go () = case !left of
          [] => ()
        | (nm,prove) :: rest =>
            (prove (); #forget translation (); left := rest;
             if length rest mod 50 = 0 orelse late () then say ("  " ^ nm ^ ": " ^ seconds begun ^ " s, peak " ^ peak () ^ ", left " ^ Int.toString (length rest)) else ();
             if late () then () else go ())
    in go (); null (!left) end
end
end;
