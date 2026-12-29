(* What the experiments about proofs on codes share: the definitions and axioms that proofs use, and the class D(l) of their codes.
   Used by mktd1_proof_codes.ML (#8555) and mktd1_closure_list.ML (#8560), after mktd1_proof_codes_translation.ML. *)
structure ProofCodesKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxProvabilityKit SyntaxProofKit
  structure R = SyntaxProofRuleKit
  fun proofOf nm = ThmWithPrf.prf (ThmWithPrf.named_theorem nm)
  fun distinct p =
    let val seen = NodeMemo.new ThmWithPrf.node_hash : (Prf,unit) NodeMemo.table and nodes = ref ([] : Prf list)
        fun go q = NodeMemo.lookup seen q (fn () => (nodes := q :: !nodes; List.app go (ThmWithPrf.prev_proofs q)))
    in go p; !nodes end
  fun citedBy p = List.mapPartial (fn Prf_id (PThm_prf nm) => SOME nm | _ => NONE) (distinct p)
  (* the cited theorems of these proofs, the definitions and closed axioms, and the number of nodes *)
  fun cone roots =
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
            | PEpsIndAx_prf => add (formula q)
            | _ => ()) ns end
    in List.app visit roots; (!names,!axioms,!count) end
  fun seconds t = Time.fmt 2 (Time.- (Time.now (),t))
in
  (* D(l) = {p | <p,l> in ContextMemberPairs} as a constant, and for each member of l the fact that its code is in it;
     asContext : |- the constant = ContextMembers(l).
     [WHY] Constants for l and for each end of l: a list of n codes written out in the n facts would cost the square of n, and the class D(l)
     stands in every sequent. Rewriting with these definitions puts the list back. *)
  fun axiomClass name axioms =
    let
      fun constant s rhs = let val t = EInject (HC (CpSymbol (s,false,[]))) in
        (t,PedestalDefinitions.new_class_definition {name = "def_" ^ s,params = [],extra_bound = [vari "p"],lhs = fn _ => t,rhs = fn _ => fn _ => rhs}) end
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
      val (D,cert) = constant name (CKappa (ClassBound (vari "p") (In (pr (EVar (vari "p"),list)) contextMemberPairs)))
      val elemD = DefGen.elem_iff cert []
      (* the first member of g is a member of every list that includes <p,g>, and g is included in it too *)
      val laws = law3 ("lem_" ^ name ^ "_first") (vari "p",vari "g",vari "h") (fn p => fn g => fn h =>
        suppose [] (conjAll [In p formulaCodes,In g contextCodes,contextInclusion (pr (p,g),h)]) (fn a => case splitAnd 3 a of
          [pF,gF,i] =>
            let val here = apply members thm_context_member_pairs_closed contextMemberPairs 0 [p,g] [pF,gF]
            in andI (use (allE (fwd (unf def_context_inclusion_cert [pr (p,g),h]) i) [p]) (both pF here))
                 (use (allE thm_context_inclusion_transitive [g,pr (p,g),h]) (both (use (allE thm_context_inclusion_cons [p,g]) (both pF gF)) i)) end
        | _ => err "axiomClass"))
      fun go ((f,cert,g,_) :: rest,inclusion) =
            let val (p,tail) = (subject f,subject g)
                val both' = use (allE laws [p,tail,list]) (joinAnd [f,g,rw (unf cert []) (contextInclusion (pr (p,tail),list)) inclusion])
                val inD = bwd (elemD p) (andI (in_set f) (andE1 both'))
                fun named s th = ThmWithPrf.name_theorem ("lem_" ^ name ^ s ^ Int.toString (length rest)) th
            in (p,named "_member_" inD) :: go (rest,named "_included_" (andE2 both')) end
        | go _ = []
      val facts = go (all,allE thm_context_inclusion_reflexive [list])
    in {D = D,list = list,asContext = eqTrans (unf cert []) (eqSym (unf def_context_members_cert [list])),member = fn (_,code) => case List.find (fn (p,_) => p = code) facts of SOME (_,th) => th | NONE => err "an axiom that is not in the list"} end
  (* the largest size of the process, from Linux *)
  fun peak () =
    let val file = TextIO.openIn "/proc/self/status" val text = TextIO.inputAll file before TextIO.closeIn file
        val line = List.find (String.isPrefix "VmHWM") (String.fields (fn c => c = #"\n") text)
    in String.concatWith " " (tl (String.tokens Char.isSpace (Option.getOpt (line,"VmHWM: unknown")))) end handle IO.Io _ => "unknown"
  fun size th = length (distinct (ThmWithPrf.prf th))
  val (proofOf,citedBy,cone,seconds) = (proofOf,citedBy,cone,seconds)
end
end;
