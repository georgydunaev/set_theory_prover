(**
  set_theory_prover/program/mktd3/library/verified_theorems.ML
  Verified Mathematical Theorems and Proof Programs in Obelisk Dependent Language
  (MKTD3-framework / MKTD3-system / MKTD3-prover / MKTD3-theory).

  FOUNDATIONAL TRUTH SOURCE (MKTD1A-system & MKTD3-system Alignment):
    - Primary Mathematical Definitions (MKTD1A-theory): program/mktd1/library/foundations.ML (Georgy Dunaev, Jul 28 2026)
    - Sequent Calculus & Inference Rules (MKTD1A-system): program/mktd1/main/all.ML (Georgy Dunaev, Mar 13 2026)
    - Dependent Type Pedestal (MKTD3-system): program/mktd3/pedestal/

  INVARIANT:
    "Every theorem should have at least a mock (or a plan) of proof which your
     new ai-developed checker will verify. It is not okay to say that something
     is verified, unless you have a program with such type."

    Every theorem in this MKTD3-theory index is paired with an explicit proof
    program (term) that strictly type-checks against its theorem type using
    DependentTypeChecker in MKTD3-system.

    EPISTEMIC NOTE: a record whose whole proof is one postulate (`Const "pst_*"` or `Const "axm_*"`,
    `Const "def_*"`) is not a derivation. `proofKind` classifies it as either
    Definitional (conservative definitions of Set, Proper, EmptySet, V, Ord, union, ...)
    or Axiomatic (the class-theory axioms of mktdAxiomTable: Extensionality, Heredity,
    Power, Regularity, Infinity, Tarski universes, Global Choice).
    `countProofKinds()` reports the three counts separately, and the module refuses
    to load an unclassified one or any `plan_` postulate (#8114).
**)

(* [WHY] PLAN 11 step 4 (#8422, decision mktd3/two-stages): the records are read from the .mktd3 files of
   program/mktd3/theories (library.mktd3 and the files it uses), which are their only source. library_base.ML
   stays SML: the term constructors, the types of the symbols and the search procedures of the prover. The loader works from the
   repository root and from program/. *)
fun mktd3Path (dir : string) (file : string) : string =
  case List.find (fn d => OS.FileSys.access (d ^ file, []))
         ["mktd3/" ^ dir ^ "/", "program/mktd3/" ^ dir ^ "/"] of
    SOME d => d ^ file
  | NONE => raise Fail ("file not found: mktd3/" ^ dir ^ "/" ^ file);
val _ = use (mktd3Path "../shared/libs" "discouraged_usage.ML");
val _ = use (mktd3Path "../shared/libs" "display_name.ML");
val _ = use (mktd3Path "library" "library_base.ML");
val _ = use (mktd3Path "theories" "theory_reader.ML");
val _ = use (mktd3Path "theories" "theory_source.ML");
val _ = use (mktd3Path "theories" "pedestal_term_reader.ML");

structure VerifiedTheorems =
struct
  open LibraryBase

  (* The entries of the library: sections and theorems, in the order of checking. *)
  val libraryEntries : PedestalTermReader.Entry list = PedestalTermReader.readEntries TheorySource.library
  (* the symbols of the pedestal, then the symbols and axioms of the library in the order of its files *)
  val globalTheoremContext : Context =
    LibraryBase.globalTheoremContext @
    List.mapPartial (fn PedestalTermReader.Definition { name, definition, ... } => SOME (name, DependentTypeChecker.definitionType definition)
                      | PedestalTermReader.Constant c => SOME c
                      | _ => NONE) libraryEntries
  (* every abbreviation of the library is of the kind it is declared (decision mktd3/no-repetition) *)
  val _ = PedestalTermReader.checkAbbreviations LibraryBase.globalTheoremContext libraryEntries

  (* [WHY] A record's number is its position (PLAN 11: positions are generated). *)
  val allTheorems : TheoremRecord list =
    let
      val theorems = List.mapPartial (fn PedestalTermReader.Theorem th => SOME th | _ => NONE) libraryEntries
    in
      ListPair.map (fn ({ name, statement, proof, ... }, i) =>
                      { id = i, name = name, statement = statement, proofProgram = proof })
        (theorems, List.tabulate (List.length theorems, fn i => i + 1))
    end

  fun theoremNamed (c : string) : TheoremRecord =
    case List.find (fn (r : TheoremRecord) => #name r = c) allTheorems of
      SOME r => r
    | NONE => raise Fail ("no MKTD3 record named " ^ c)

  (* Verification Result Datatype *)
  datatype VerificationResult =
      Verified of { id: int, name: string, statement: Term, program: Term }
    | VerificationFailed of { id: int, name: string, error: string }

  (* ----------------------------------------------------------------------- *)
  (* Epistemic classification of theorem records.                            *)
  (*                                                                         *)
  (* Records whose whole proof is one postulate are NOT derived proofs. They *)
  (* are either conservative definitions of the language (e.g. Set, Ord,     *)
  (* EmptySet, union, power) or class-theory axioms (mktdAxiomTable).                *)
  (* Keeping them in the index as a single undifferentiated "verified"     *)
  (* count would overstate the pedestal's actual derivations.                  *)
  (* ----------------------------------------------------------------------- *)
  datatype ProofKind = Derived | Definitional | Axiomatic

  val definitionalTheoremNames : string list = [
    "def_class_function", "def_identity_class_function", "def_indexed_union_closed",
    "def_family_equality_over", "def_family_membership_over", "def_family_equality", "def_family_membership",
    "def_relational_image",
    "def_class_preuniverse",
    "def_limit_ordinal",
    "def_nonempty_limit_ordinal_class",
    "def_class_universe",
    "def_universe",
    "def_set1",
    "def_set2",
    "def_tagged_element",
    "def_mark",
    "def_tagged_projection",
    "def_first_projection",
    "def_second_projection",
    "def_class_map",
    "def_at_most_one",
    "def_injective",
    "def_class_injection",
    "def_card_less_eq",
    "def_or", "def_complement", "def_difference", "def_rel_converse",
    "def_is_set",
    "def_is_proper",
    "def_empty_set",
    "def_universal_class",
    "def_subclass",
    "def_ord",
    "def_on",
    "def_inductive",
    "def_dunaev_opair",
    "def_relational_func",
    "def_omega",
    "def_is_card",
    "def_binary_union",
    "def_binary_inter",
    "def_unary_union",
    "def_unary_inter",
    "def_singleton",
    "def_upair"
  ]

  val definitionalWitnessNames : string list = [
    "def_dunaev_opair_witness"
  ]

  (* [WHY] #8114: the class-theory axioms postulated in MKTD3, written once. Each postulate has the
     name of the record that states it; the second column is the MKTD1A index entry with the
     same content; all belong to the core (MK with global choice and Tarski's axiom,
     docs/reference/extensions.txt). The laws of logic and of the type theory are in
     mktd3PostulateTable; the use of both is reported by the footprint report (docs/generated/MKTD3_AXIOM_FOOTPRINT.txt). *)
  val mktdAxiomTable : (string * string * string) list = [
    ("axm_extensionality", "thm_extensionality", (nameMKTD1A ^ " proves it; " ^ nameMKTD3 ^ " postulates it")),
    ("axm_heredity", "axm_heredity", "axiom in both"),
    ("axm_exponent", "axm_exponent", "axiom in both"),
    ("axm_regularity", "axm_regularity", "axiom in both"),
    ("axm_omega_set", "axm_omega_is_set", "axiom in both"),
    ("axm_pair_set", "axm_pair_set", "axiom in both"),
    ("axm_union_set", "thm_union", (nameMKTD3 ^ " postulates it; " ^ nameMKTD1A ^ " proves it from TarskiAx")),
    ("axm_tarski_universes", "axm_tarski_universes", "axiom in both"),
    ("axm_global_choice", "axm_global_choice", (nameMKTD1A ^ " states it for the binder epsilon, " ^ nameMKTD3 ^ " for the constant choice")),
    ("axm_size_limitation", "SizeLimIntroAx", "axiom in both")
  ]

  val axiomaticWitnessNames : string list = List.map #1 mktdAxiomTable

  (* [WHY] #8114: every primitive axiom rule of the MKTD1A pedestal (a row of mktd1/pedestal/axiom_table.ML whose rule
     ends in Ax, or a constructor of Thm.rule_principle in 07_theorems.ML that ends in Ax_prf) with its MKTD3 counterpart: an
     class-theory axiom of mktdAxiomTable, a definition, or "none" and the reason. Both directions are
     checked by tests/test_mktd_axiom_table.py (gate step 5e). *)
  val mktd1AxiomRules : (string * string) list = [
    ("ComprElimAx", "definition: In_Kappa of DependentEval.definitionTable (members of {x | phi} are the sets satisfying phi)"),
    ("ComprIntroAx", "definition: In_Kappa of DependentEval.definitionTable (members of {x | phi} are the sets satisfying phi)"),
    ("EpsIndAx", "axm_regularity"),
    ("PowSetAx", "axm_exponent"),
    ("HeredityAx", "axm_heredity"),
    ("OmegaSetAx", "axm_omega_set"),
    ("TarskiAx", "axm_tarski_universes"),
    ("EpsChoiceAx", "axm_global_choice"),
    ("EpsClassAx", "none: extension 'Class epsilon'"),
    ("EncAx", "none: extension 'Coding of syntax by classes'"),
    ("EqElemAx", "logic: the identity type Id and its transport"),
    ("SizeLimElimAx", "theorem: thm_set_cardinality_below_universal_class, from axm_tarski_universes"),
    ("SizeLimIntroAx", "axm_size_limitation"),
    ("PairSetAx", "axm_pair_set"),
    ("SigmaAx", "logic: substitution, carried out by the evaluator"),
    ("SigmaClassAx", "logic: substitution, carried out by the evaluator"),
    ("ZetaAx", "logic: the let term and its reduction"),
    ("ZetaClassAx", "logic: the let term and its reduction")
  ]

  fun nameIn (names: string list) (name: string) : bool =
    List.exists (fn n => n = name) names

  fun startsWithPlan (c: string) : bool =
    String.size c >= 5 andalso String.substring (c, 0, 5) = "plan_"

  fun startsWithDef (c: string) : bool =
    String.size c >= 4 andalso String.substring (c, 0, 4) = "def_"

  (* [WHY] A postulated constant is pst_<name> (context postulate) or
     axm_<name> (the postulate of an axiomatic record); until then ax_<name>. *)
  fun startsWithAx (c: string) : bool =
    String.isPrefix "pst_" c orelse String.isPrefix "axm_" c

  (* a record with a proof: its name in a term is a citation, not a postulate, also when it begins with def_ *)
  fun isProved (c: string) : bool =
    List.exists (fn (r: TheoremRecord) => #name r = c andalso (case #proofProgram r of Const d => d <> c | _ => true)) allTheorems

  fun axiomsUsedInTerm (tm: Term) (acc: string list) : string list =
    let
      fun addUnique s xs =
        if List.exists (fn x => x = s) xs then xs else xs @ [s]
    in
      case tm of
        Const c =>
          if (startsWithAx c orelse startsWithPlan c orelse startsWithDef c) andalso not (isProved c)
          then addUnique c acc
          else acc
      | Succ u => axiomsUsedInTerm u acc
      | Pi (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | Sigma (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | Id (ty, l, r) => axiomsUsedInTerm r (axiomsUsedInTerm l (axiomsUsedInTerm ty acc))
      | Lam (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | App (f, a) => axiomsUsedInTerm a (axiomsUsedInTerm f acc)
      | Pair (a, b) => axiomsUsedInTerm b (axiomsUsedInTerm a acc)
      | Fst p => axiomsUsedInTerm p acc
      | Snd p => axiomsUsedInTerm p acc
      | Transport (a, p, x, y, e, px) =>
          List.foldl (fn (t, used) => axiomsUsedInTerm t used) acc [a, p, x, y, e, px]
      | TSum (a, b) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b]
      | InL (a, b, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x]
      | InR (a, b, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x]
      | SumRec (a, b, p, l, r, v) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, p, l, r, v]
      | TW (a, b) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b]
      | Sup (a, b, x, s) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x, s]
      | WRec (a, b, p, e, t) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, p, e, t]
      | TTree a => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a]
      | Leaf (a, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, x]
      | Branch (a, l, r) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, l, r]
      | TreeRec (a, p, l, b, t) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, p, l, b, t]
      | TList a => axiomsUsedInTerm a acc
      | Nil a => axiomsUsedInTerm a acc
      | Cons (a, h, t) => List.foldl (fn (x, used) => axiomsUsedInTerm x used) acc [a, h, t]
      | ListRec (a, p, b, s, t) => List.foldl (fn (x, used) => axiomsUsedInTerm x used) acc [a, p, b, s, t]
      | Refl u => axiomsUsedInTerm u acc
      | NatRec (p, z, s, n) =>
          axiomsUsedInTerm n (axiomsUsedInTerm s (axiomsUsedInTerm z (axiomsUsedInTerm p acc)))
      | Let (_, ty, v, b) =>
          axiomsUsedInTerm b (axiomsUsedInTerm v (axiomsUsedInTerm ty acc))
      | _ => acc
    end

  fun recordNamed (c: string) : TheoremRecord option =
    List.find (fn (r: TheoremRecord) => #name r = c) allTheorems

  (* the records that a term cites, directly or through other records, each once *)
  fun recordsCitedIn (tm: Term) : TheoremRecord list =
    let
      fun close seen [] = List.rev seen
        | close seen (c :: rest) =
            if List.exists (fn (r: TheoremRecord) => #name r = c) seen then close seen rest
            else case recordNamed c of
                   SOME r => close (r :: seen) (DependentEval.constsOf (#proofProgram r) @ rest)
                 | NONE => close seen rest
    in close [] (DependentEval.constsOf tm) end

  (* the context of a record's check: the postulates, then the records before it, as constants *)
  fun citationContext (th: TheoremRecord) : Context =
    let
      fun earlier [] = []
        | earlier ((r: TheoremRecord) :: rest) =
            if #name r = #name th then [] else (#name r, #statement r) :: earlier rest
    in globalTheoremContext @ earlier allTheorems end

  (* the postulates in a proof and in the records it cites *)
  fun axiomsBehind (proof: Term) : string list =
    List.foldl (fn (r: TheoremRecord, acc) => axiomsUsedInTerm (#proofProgram r) acc)
      (axiomsUsedInTerm proof []) (recordsCitedIn proof)
  (* [WHY] The pages ask several times for each record, and every answer walks through all proofs that it cites.
     An answer is remembered with its proof, so a record of the same name with another proof gets its own. *)
  local val known = ref ([] : (string * Term * string list) list) in
    fun axiomsUsed (th: TheoremRecord) : string list =
      case List.find (fn (n, proof, _) => n = #name th andalso proof = #proofProgram th) (!known) of
          SOME (_, _, found) => found
        | NONE => let val found = axiomsBehind (#proofProgram th)
                  in known := (#name th, #proofProgram th, found) :: !known; found end
  end

  fun proofKind (th: TheoremRecord) : ProofKind =
    if nameIn definitionalTheoremNames (#name th) then Definitional
    else
      case #proofProgram th of
        Const c =>
          if nameIn definitionalWitnessNames c then Definitional
          else if nameIn axiomaticWitnessNames c then Axiomatic
          else Derived
      | _ => Derived

  fun proofKindName (k: ProofKind) : string =
    case k of
      Derived => "Derived"
    | Definitional => "Definitional"
    | Axiomatic => "Axiomatic"

  (* A record whose whole proof is one postulate (ax_..., def_...) must be classified explicitly;
     otherwise it would count as Derived. Adding one without classifying it is a build-time error. *)
  fun unclassifiedWitnesses () : (string * string) list =
    let
      val allWitnesses = definitionalWitnessNames @ axiomaticWitnessNames
      fun collect (th: TheoremRecord, acc: (string * string) list) =
        case #proofProgram th of
          Const c =>
            if (startsWithPlan c orelse startsWithDef c orelse startsWithAx c)
               andalso not (nameIn allWitnesses c)
            then (#name th, c) :: acc
            else acc
        | _ => acc
    in
      List.foldl collect [] allTheorems
    end

  val _ =
    case unclassifiedWitnesses () of
      [] => ()
    | missing =>
        raise Fail ("Unclassified postulate proof witnesses: " ^
                    String.concatWith ", "
                      (List.map (fn (n, c) => n ^ " (" ^ c ^ ")") missing))

  (* [WHY] #8114 step 3: placeholder names hid which class-theory axiom a postulate is. *)
  val _ =
    case List.filter (fn (n, _) => startsWithPlan n) globalTheoremContext of
      [] => ()
    | bad => raise Fail ("plan_ postulates are not allowed; name the axiom (mktdAxiomTable): " ^
                         String.concatWith ", " (List.map #1 bad))

  (* Counts are returned separately so callers cannot mistake axioms and     *)
  (* definitions for derived theorems.                                       *)
  fun countProofKinds () : { derived: int, definitional: int, axiomatic: int, total: int } =
    let
      val kinds = List.map proofKind allTheorems
      fun count k = List.length (List.filter (fn x => x = k) kinds)
    in
      {
        derived = count Derived,
        definitional = count Definitional,
        axiomatic = count Axiomatic,
        total = List.length kinds
      }
    end

  (* Check single theorem program against its statement type *)
  fun verifyTheorem (th: TheoremRecord) : VerificationResult =
    let
      (* [WHY] #8079: the statement must itself be a well-formed type (its sort is
         Universe i or Prop) before the proof is checked against it; previously an
         ill-formed statement (e.g. one using an undeclared constant) could pass. *)
      val _ = sortOf globalTheoremContext (#statement th)
      val _ = check (citationContext th) (#proofProgram th) (#statement th)
    in
      Verified {
        id = #id th,
        name = #name th,
        statement = #statement th,
        program = #proofProgram th
      }
    end
    handle TypeError msg =>
      VerificationFailed {
        id = #id th,
        name = #name th,
        error = msg
      }

  (* the definitions that the check of a record unfolds *)
  fun definitionsUnfolded (th: TheoremRecord) : string list =
    (DependentEval.definitionsUsed := [];
     ignore (verifyTheorem th);
     !DependentEval.definitionsUsed)

  (* The labels "usage discouraged" of the library (decision systems/discouraged-usage) *)
  val discouraged : (string * DiscouragedUsage.Advice) list =
    List.mapPartial (fn PedestalTermReader.Discouraged l => SOME l | _ => NONE) libraryEntries

  (* What a record uses itself, not through another record: the constants and records that its proof names, and the
     definitions that its check unfolds.
     [WHY] A proof about pairs names DOPair, but it depends on the construction of the pair only where DOPair is unfolded. *)
  fun citations (th: TheoremRecord) : string list =
    let val defined = List.map DependentEval.definitionName (DependentEval.definitionTable ())
    in List.filter (fn c => c <> #name th andalso not (nameIn defined c)) (DependentEval.constsOf (#proofProgram th))
       @ definitionsUnfolded th end

  (* Verify every MKTD3-theory theorem record against its declared type *)
  fun verifyAll () : VerificationResult list =
    List.map verifyTheorem allTheorems

  (* Summary statistics: (typecheckCount, totalCount).  Use countProofKinds()
     to distinguish derived proofs from definitional/axiomatic witnesses. *)
  fun countVerified () : int * int =
    let
      val results = verifyAll ()
      val passes = List.filter (fn (Verified _) => true | _ => false) results
    in
      (List.length passes, List.length results)
    end

  (* [WHY] #8114: the postulates of MKTD3 that are no axiom of class theory, classified once. Kinds:
       "logic"   - a law of classical logic (MKTD1A: the propositional axioms A0-A13);
       "type theory" - a principle of the type theory that holds in its set model (#8226);
       "theorem" - a theorem of MKTD1A, assumed in MKTD3 until it is derived there; the note names
                   the MKTD1A entry that proves it, or says why the MKTD3 form differs.
     Together with mktdAxiomTable this covers every pst_ and axm_ postulate of
     globalTheoremContext; the load-time checks below refuse an unclassified postulate and a row for
     an undeclared one. No row is of kind "theorem" now; the kind stays so that a new one is reported. *)
  val mktd3PostulateTable : (string * string * string) list = [
    ("pst_dneg_elim", "logic", ("double negation elimination (" ^ nameMKTD1A ^ " axm_prop_excluded_middle)")),
    ("pst_funext", "type theory", "function extensionality (" ^ DependentSyntax.largeTypeWord ^ "_0); holds in the set model, where a function is determined by its values"),
    ("pst_funext_small", "type theory", "function extensionality for a domain in " ^ DependentSyntax.smallTypeWord ^ "_0, the strict form of pst_funext used by " ^ nameMKTD2 ^ "; holds in the model of " ^ nameMKTD2 ^ ", where such a function is a class of pairs that is determined by its values"),
    ("pst_proof_irrelevance", "type theory", "any two proofs of a proposition are equal; holds in the set model, where Prop = {false, true}")
  ]

  fun postulateClass (c : string) : string option =
    if nameIn axiomaticWitnessNames c then SOME "class-theory axiom"
    else case List.find (fn (n, _, _) => n = c) mktd3PostulateTable of
           SOME (_, k, _) => SOME k
         | NONE => NONE

  val _ =
    case List.filter (fn (n, _) => startsWithAx n andalso postulateClass n = NONE) globalTheoremContext of
      [] => ()
    | bad => raise Fail (("Unclassified " ^ nameMKTD3 ^ " postulates (add them to mktdAxiomTable or mktd3PostulateTable): ") ^
                         String.concatWith ", " (List.map #1 bad))

  (* [WHY] A constant or axiom of a theory file is an assumption, whatever its name: it must be a row of one of the
     tables or a primitive symbol, so that no file can assume anything that the reports do not show. *)
  val _ =
    case List.filter (fn PedestalTermReader.Constant (n, _) =>
                             postulateClass n = NONE andalso not (List.exists (fn (m, _) => m = n) primitiveSymbols)
                       | _ => false) libraryEntries of
      [] => ()
    | bad => raise Fail ("The library declares constants that are in no table: " ^
                         String.concatWith ", " (List.mapPartial (fn PedestalTermReader.Constant (n, _) => SOME n | _ => NONE) bad))

  val _ =
    case List.filter (fn (n, _, _) => not (List.exists (fn (m, _) => m = n) globalTheoremContext)) mktd3PostulateTable of
      [] => ()
    | bad => raise Fail ("mktd3PostulateTable has rows for undeclared postulates: " ^
                         String.concatWith ", " (List.map #1 bad))

  (* Admissible postulates: each with the theorem that has the same statement and a proof from the other postulates.
     A table row is a claim that the check below confirms, so no row can hide an assumption.
     [WHY] They stay declared: pst_dneg_elim is used before the axioms that prove it, and pst_funext_small is all that
     MKTD2 has, whose strict rules refuse pst_funext. *)
  val admissiblePostulates : (string * string) list = [
    ("pst_dneg_elim", "thm_double_negation_by_choice"),
    ("pst_funext_small", "thm_small_function_extensionality")
  ]
  (* the rows that do not hold. A proof may use the postulates of the rows above its own, and no other admissible one, so there is no circle. *)
  fun admissibleFaults (rows : (string * string) list) : string list =
    let
      fun fault later (c, t) =
        case (List.find (fn (n, _) => n = c) globalTheoremContext, recordNamed t) of
            (SOME (_, statement), SOME th) =>
              if not (alphaEq statement (#statement th)) then SOME (t ^ " has not the statement of " ^ c)
              else (case List.filter (fn a => nameIn later a) (axiomsUsed th) of
                        [] => NONE
                      | bad => SOME (t ^ " uses " ^ String.concatWith ", " bad))
          | _ => SOME (c ^ " or " ^ t ^ " is not declared")
      fun go [] = []
        | go (rows as (row :: rest)) = (case fault (List.map #1 rows) row of NONE => go rest | SOME m => m :: go rest)
    in go rows end
  val _ = case admissibleFaults admissiblePostulates of
              [] => ()
            | bad => raise Fail ("admissiblePostulates: " ^ String.concatWith "; " bad)

  (* Equality lemmas are checked without declarations for their old axiom names. *)
  val _ = List.app (fn (name, body) =>
    case List.find (fn (n, _) => n = name) derivedEqualityTypes of
      SOME (_, ty) => check globalTheoremContext body ty
    | NONE => raise Fail ("Missing equality lemma type: " ^ name)) derivedEqualityProofs

  (* ------------------------------------------------------------------------ *)
  (* Selected checking (tools/check_selected.sh; hook in dependent_syntax.ML). *)
  (* [WHY] Checking a list of records loads and checks    *)
  (* only what the list uses: the selected records, the definitions whose     *)
  (* heads occur in them (closed under definition bodies). Conversion still sees the whole definitionTable, *)
  (* so a selected proof is checked exactly as in the full load. With the hook *)
  (* NONE (every other loader) everything below is checked as before.          *)
  (* ------------------------------------------------------------------------ *)
  val selectionActive : bool = Option.isSome (!mktd3CheckSelection)
  fun selectedName (n : string) : bool =
    case !mktd3CheckSelection of NONE => true | SOME w => w n
  val selectedRecords : TheoremRecord list =
    let
      val named = List.filter (fn (r : TheoremRecord) => selectedName (#name r)) allTheorems
      (* a proof that cites a record is no proof until that record is checked too *)
      val cited = if not selectionActive then []
                  else List.concat (List.map recordsCitedIn
                         (List.map (fn (r : TheoremRecord) => #proofProgram r) named))
      fun isIn l (r : TheoremRecord) = List.exists (fn (q : TheoremRecord) => #name q = #name r) l
    in
      List.filter (fn r => isIn named r orelse isIn cited r) allTheorems
    end
  val usedConstants : string list =
    let
      fun addU (x, acc) = if List.exists (fn y => y = x) acc then acc else x :: acc
      val direct =
        List.foldl (fn (r : TheoremRecord, acc) =>
            List.foldl addU acc (DependentEval.constsOf (#statement r) @
                                 DependentEval.constsOf (#proofProgram r)))
          [] selectedRecords
      fun bodyConsts c =
        List.concat (List.map (fn d => if DependentEval.definitionHead d = c
                                       then DependentEval.constsOf (DependentEval.definitionBody d)
                                       else []) (DependentEval.definitionTable ()))
      fun close seen [] = seen
        | close seen (c :: rest) =
            if List.exists (fn y => y = c) seen then close seen rest
            else close (c :: seen) (bodyConsts c @ rest)
    in
      close [] direct
    end
  fun usesConst (c : string) : bool =
    not selectionActive orelse List.exists (fn y => y = c) usedConstants
  val checkedDefinitions =
    List.filter (fn d => usesConst (DependentEval.definitionHead d) orelse
                         (selectionActive andalso selectedName (DependentEval.definitionName d)))
      (DependentEval.definitionTable ())
  val _ =
    if selectionActive then
      print (("[check-selection] " ^ nameMKTD3 ^ ": ") ^ Int.toString (List.length selectedRecords) ^
             " records, " ^ Int.toString (List.length checkedDefinitions) ^ " definitions\n")
    else ()

  (* Mandatory load-time well-formedness of the axiom/constant context (#8079) *)
  val _ =
    case illFormedContextEntries globalTheoremContext of
      [] => ()
    | bad =>
        raise Fail ("VerifiedTheorems: ill-formed context entries: " ^
                    String.concatWith "; " (List.map (fn (n, m) => n ^ ": " ^ m) bad))

  (* Mandatory load-time check of the definitions (#8096 step 2, #8193), those of the pedestal and those of the library. *)
  val _ = List.app (fn d => checkDefinition globalTheoremContext d handle TypeError m => raise Fail m) checkedDefinitions

  (* [WHY] M1 (ticket #8133): the definitions are declared constants with
     checked bodies.  Besides the typing above: each definition has its own name; a body uses no
     free variable except its template parameters; and no definition depends on itself, directly
     or through other definitions (the heads are partly ordered), so unfolding terminates and
     every definition is an abbreviation. *)
  val _ =
    let
      val defs = DependentEval.definitionTable ()
      val names = List.map DependentEval.definitionName defs
      fun dup [] = NONE
        | dup (n :: r) = if List.exists (fn m => m = n) r then SOME n else dup r
      val _ = case dup names of SOME n => raise Fail ("definition " ^ n ^ " is declared twice") | NONE => ()
      val _ =
        List.app (fn d =>
          case List.filter (fn x => not (List.exists (fn p => p = x) (DependentEval.definitionParams d)))
                 (DependentEval.freeVars (DependentEval.definitionBody d)) of
            [] => ()
          | x :: _ => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": free variable " ^ x)) defs
      val heads = List.map DependentEval.definitionHead defs
      fun uses h =
        List.concat (List.map (fn d => if DependentEval.definitionHead d = h
                                       then DependentEval.constsOf (DependentEval.definitionBody d) else []) defs)
      fun visit path h =
        if List.exists (fn p => p = h) path then
          raise Fail ("definitions are circular: " ^ String.concatWith " -> " (List.rev (h :: path)))
        else
          List.app (fn c => if List.exists (fn k => k = c) heads then visit (h :: path) c else ()) (uses h)
    in
      List.app (visit []) heads
    end

  (* #8193: also those outside the selection of a selected check *)
  val _ =
    List.app (fn d => case DependentEval.membershipGuardViolation d of
                        NONE => () | SOME reason => raise Fail reason)
      (DependentEval.definitionTable ())

  (* Mandatory load-time verification of all MKTD3-system theorems; in selected checking one
     PASS/FAIL line per selected record and no exception, so every selected record is reported. *)
  val _ =
    if selectionActive then
      (List.app (fn r =>
         case verifyTheorem r of
           Verified _ => print ("[check-selection] PASS record " ^ #name r ^ "\n")
         | VerificationFailed e => print ("[check-selection] FAIL record " ^ #name r ^ ": " ^ #error e ^ "\n"))
         selectedRecords;
       List.app (fn d => if selectedName (DependentEval.definitionName d)
                         then print ("[check-selection] PASS definition " ^ DependentEval.definitionName d ^ "\n")
                         else ())
         checkedDefinitions)
    else
    case List.filter (fn (VerificationFailed _) => true | _ => false) (verifyAll ()) of
      [] => ()
    | failures =>
        raise Fail ("VerifiedTheorems load-time check failed: " ^
                    String.concatWith "; "
                      (List.map (fn VerificationFailed r => #name r ^ ": " ^ #error r | _ => "") failures))

end;
