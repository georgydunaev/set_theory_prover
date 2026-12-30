(* The size and the time of D1, GitLab #8555 (plan 10, step 4.5). For one theorem phi of T: the list l of the definitions and closed axioms in
   its proof and in the proofs of the theorems that it cites, the class D(l) of their codes, and the theorem Provable(D(l), code of phi).
   Run in program/, for one or more names of theorems:
     PROOF_CODES="thm_eq_refl thm_dunaev_pair_set" poly -q --error-exit --maxheap 3300 --use mktd1/main/all.ML --use experiments/mktd1_proof_codes.ML </dev/null
   or after a saved state (tools/heap_debug.sh gen experiments/mktd1_proof_codes.ML). The lines of the measurement begin with #.
   [WHY] Not a part of the library: the larger theorems take minutes, and the classes of axioms and the constants for codes are definitions
   that only the measurement needs. *)
use "experiments/mktd1_proof_codes_rules.ML";
use "experiments/mktd1_proof_codes_translation.ML";
use "experiments/mktd1_proof_codes_axioms.ML";

structure ProofCodesExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit SyntaxProvabilityKit SyntaxProofKit ProofCodesKit
in
  fun measure (name,root) =
    let
      val p = case ThmWithPrf.prf root of Prf_id (PThm_prf nm) => (name,proofOf nm) | p => (name,p)
      val (names,axioms,nodes) = cone [#2 p]
      val _ = print ("#" ^ #1 p ^ ": " ^ Int.toString nodes ^ " nodes, " ^ Int.toString (length names) ^ " cited theorems, "
                     ^ Int.toString (length axioms) ^ " definitions and axioms\n")
      val start = Time.now ()
      val {D,member,...} = axiomClass ("axioms_of_" ^ #1 p) axioms
      val _ = print ("#  the class of the axioms: " ^ seconds start ^ " s\n")
      val made = ref 0 and parts = ref 0
      fun keep nm th =
        let val n = size th
            val nm = if nm = "part" then (parts := !parts + 1; "part_" ^ Int.toString (!parts)) else nm
        in made := !made + n; print ("#    " ^ nm ^ ": " ^ seconds start ^ " s, result " ^ Int.toString n ^ " nodes, trees "
             ^ Int.toString (#trees (statistics ())) ^ "\n"); ThmWithPrf.name_theorem ("derivable_" ^ #1 p ^ "_" ^ nm) th end
      val v = #proof (translate {D = D,member = member,keep = keep}) (#1 p) (#2 p)
      val th = provableByCode D v
      val f = case ThmWithPrf.derive (#2 p) of EInject (HA (ApStmt (_,_,f))) => mk_anti f | _ => err "a statement"
      val (_,code) = dest_eq (concl (SyntaxEncodingKit.evaluate (SyntaxEncodingKit.encFormula f)))
      (* the statement with the code that the equations of Enc give for the formula *)
      val th = provableAt (D,code) th
      val th = ThmWithPrf.InT th
      val {nodes = opened,trees,names = ns,contexts,rules} = statistics ()
    in print ("#  done: " ^ seconds start ^ " s, results " ^ Int.toString (!made) ^ " nodes, opened nodes " ^ Int.toString opened ^ ", trees " ^ Int.toString trees
              ^ ", names " ^ Int.toString ns ^ ", contexts " ^ Int.toString contexts ^ ", peak memory of the process " ^ peak () ^ "\n#  "
              ^ String.concatWith ", " (map (fn (s,k) => s ^ " " ^ Int.toString k) rules) ^ "\n"); th end
end
end;

val _ = List.app (fn name =>
    let val roots = [("thm_eq_refl",thm_eq_refl),("thm_dunaev_pair_set",DunaevPair.pair_set)]
        val th = case List.find (fn (n,_) => n = name) roots of SOME (_,th) => th | NONE => ThmWithPrf.named_theorem name
    in ignore (ProofCodesExperiment.measure (name,th)) end)
  (String.tokens Char.isSpace (Option.getOpt (OS.Process.getEnv "PROOF_CODES","thm_eq_refl")));
