(* The size and the time of D1, GitLab #8555 (plan 10, step 4.5). For one theorem phi of T: the list l of the definitions and closed axioms in
   its proof and in the proofs of the theorems that it cites, the class D(l) of their codes, and the theorem Provable(D(l), code of phi).
   Run in program/, for one or more names of theorems:
     PROOF_CODES="thm_eq_refl thm_dunaev_pair_set" poly -q --error-exit --maxheap 3300 --use mktd1/main/all.ML --use experiments/mktd1_proof_codes.ML </dev/null
   or after a saved state (tools/heap_debug.sh gen experiments/mktd1_proof_codes.ML). The lines of the measurement begin with #.
   [WHY] Not a part of the library: the larger theorems take minutes, and the classes of axioms and the constants for codes are definitions
   that only the measurement needs. *)
use "experiments/mktd1_proof_codes_rules.ML";
use "experiments/mktd1_proof_codes_translation.ML";

structure ProofCodesExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxProvabilityKit SyntaxProofKit
  structure R = SyntaxProofRuleKit
  fun proofOf nm = ThmWithPrf.prf (ThmWithPrf.named_theorem nm)
  fun distinct p =
    let val seen = NodeMemo.new ThmWithPrf.node_hash : (Prf,unit) NodeMemo.table and nodes = ref ([] : Prf list)
        fun go q = NodeMemo.lookup seen q (fn () => (nodes := q :: !nodes; List.app go (ThmWithPrf.prev_proofs q)))
    in go p; !nodes end
  (* the cited theorems, and the definitions and closed axioms *)
  fun cone root =
    let
      val names = ref ([] : string list) and axioms = ref ([] : Truth.Expression list) and count = ref 0
      fun formula q = case ThmWithPrf.derive q of EInject (HA (ApStmt (_,_,f))) => mk_anti f | _ => err "a statement"
      fun add f = if List.exists (fn g => g = f) (!axioms) then () else axioms := f :: !axioms
      fun visit p =
        let val ns = distinct p in
          count := !count + length ns;
          List.app (fn q as Prf_id r => case r of
              PThm_prf nm => if List.exists (fn m => m = nm) (!names) then () else (names := nm :: !names; visit (proofOf nm))
            | PPedestalDef_prf _ => add (formula q) | PEqElemAx_prf => add (formula q) | PHeredityAx_prf => add (formula q)
            | PPairSetAx_prf => add (formula q) | PPowSetAx_prf => add (formula q) | POmegaSetAx_prf => add (formula q)
            | PTarskiAx_prf => add (formula q) | PSizeLimElimAx_prf => add (formula q) | PSizeLimIntroAx_prf => add (formula q)
            | _ => ()) ns end
    in visit root; (!names,!axioms,!count) end
  fun seconds t = Time.fmt 2 (Time.- (Time.now (),t))
in
  (* D(l) = {z | <z,l> in ContextMemberPairs} as a constant, and for each member of l the fact that its code is in it.
     [WHY] Constants for l and for each end of l: a list of n codes written out in the n facts would cost the square of n, and the class D(l)
     stands in every sequent. Rewriting with these definitions puts the list back. *)
  fun axiomClass name axioms =
    let
      fun constant s rhs = let val t = EInject (HC (CpSymbol (s,false,[]))) in
        (t,PedestalDefinitions.new_class_definition {name = "def_" ^ s,params = [],extra_bound = [vari "z"],lhs = fn _ => t,rhs = fn _ => fn _ => rhs}) end
      val members = conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])
      val sorts = map sortOfFormula axioms
      fun subject th = #1 (dest_in (concl th))
      (* for each end of l: its first formula, the definition of its constant, the fact that the rest and the end are contexts *)
      fun ends [] = ([],R.lem_translated_empty_context)
        | ends (f :: fs) =
            let val (later,g) = ends fs val code = pr (subject f,subject g)
                val (t,cert) = constant (name ^ "_list_" ^ Int.toString (length fs)) code
                val written = use (allE R.lem_translated_context [subject g,subject f]) (both g f)
                val whole = ThmWithPrf.name_theorem ("lem_" ^ name ^ "_context_" ^ Int.toString (length fs)) (rw (eqSym (unf cert [])) (In t contextCodes) written)
            in ((f,cert,g,t) :: later,whole) end
      val (all,_) = ends sorts
      val list = case all of (_,_,_,t) :: _ => t | [] => emp
      val (D,cert) = constant name (CKappa (ClassBound (vari "z") (In (pr (EVar (vari "z"),list)) contextMemberPairs)))
      val elemD = DefGen.elem_iff cert []
      (* the first member of g is a member of every list that includes <p,g>, and g is included in it too *)
      val laws = law3 ("lem_" ^ name ^ "_first") (vari "p",vari "g",vari "h") (fn p => fn g => fn h =>
        suppose [] (conjAll [In p formulaCodes,In g contextCodes,contextInclusion (pr (p,g),h)]) (fn a => case splitAnd 3 a of
          [pF,gF,i] =>
            let val here = apply members thm_context_member_pairs_closed contextMemberPairs 0 [p,g] [pF,gF]
            in andI (use (allE (fwd (unf def_context_inclusion_cert [pr (p,g),h]) i) [p]) (both pF here))
                 (use (freshAll thm_context_inclusion_transitive [g,pr (p,g),h]) (both (use (freshAll thm_context_inclusion_cons [p,g]) (both pF gF)) i)) end
        | _ => err "axiomClass"))
      fun go ((f,cert,g,_) :: rest,inclusion) =
            let val (p,tail) = (subject f,subject g)
                val both' = use (allE laws [p,tail,list]) (joinAnd [f,g,rw (unf cert []) (contextInclusion (pr (p,tail),list)) inclusion])
                val inD = bwd (elemD p) (andI (in_set f) (andE1 both'))
                fun named s th = ThmWithPrf.name_theorem ("lem_" ^ name ^ s ^ Int.toString (length rest)) th
            in (p,named "_member_" inD) :: go (rest,named "_included_" (andE2 both')) end
        | go _ = []
      val facts = go (all,allE thm_context_inclusion_reflexive [list])
    in {D = D,member = fn (_,code) => case List.find (fn (p,_) => p = code) facts of SOME (_,th) => th | NONE => err "an axiom that is not in the list"} end
  (* the largest size of the process, from Linux *)
  fun peak () =
    let val file = TextIO.openIn "/proc/self/status" val text = TextIO.inputAll file before TextIO.closeIn file
        val line = List.find (String.isPrefix "VmHWM") (String.fields (fn c => c = #"\n") text)
    in String.concatWith " " (tl (String.tokens Char.isSpace (Option.getOpt (line,"VmHWM: unknown")))) end handle IO.Io _ => "unknown"
  fun size th = length (distinct (ThmWithPrf.prf th))
  fun measure (name,root) =
    let
      val p = case ThmWithPrf.prf root of Prf_id (PThm_prf nm) => (name,proofOf nm) | p => (name,p)
      val (names,axioms,nodes) = cone (#2 p)
      val _ = print ("#" ^ #1 p ^ ": " ^ Int.toString nodes ^ " nodes, " ^ Int.toString (length names) ^ " cited theorems, "
                     ^ Int.toString (length axioms) ^ " definitions and axioms\n")
      val start = Time.now ()
      val {D,member} = axiomClass ("axioms_of_" ^ #1 p) axioms
      val _ = print ("#  the class of the axioms: " ^ seconds start ^ " s\n")
      val made = ref 0
      fun keep nm th =
        let val n = size th
        in made := !made + n; print ("#    " ^ nm ^ ": " ^ seconds start ^ " s, result " ^ Int.toString n ^ " nodes, trees "
             ^ Int.toString (#trees (statistics ())) ^ "\n"); ThmWithPrf.name_theorem ("derivable_" ^ #1 p ^ "_" ^ nm) th end
      val v = #proof (translate {D = D,member = member,keep = keep}) (#1 p) (#2 p)
      val th = provableByCode D v
      val f = case ThmWithPrf.derive (#2 p) of EInject (HA (ApStmt (_,_,f))) => mk_anti f | _ => err "a statement"
      val (_,code) = dest_eq (concl (SyntaxEncodingKit.evaluate (SyntaxEncodingKit.encFormula f)))
      (* the statement with the code written out, as the equations of Enc give it, for a small theorem *)
      val th = if nodes < 1000 then writtenAs (SyntaxProvabilityKit.provable (D,code)) th else th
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
