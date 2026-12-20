(**
  set_theory_prover/program/mktd3/library/verified_theorems.ML
  Verified Mathematical Theorems and Proof Programs in Obelisk Dependent Language
  (MKTD3-framework / MKTD3-system / MKTD3-prover / MKTD3-theory).

  FOUNDATIONAL TRUTH SOURCE (MKTD1-system & MKTD3-system Alignment):
    - Primary Mathematical Definitions (MKTD1-theory): program/mktd1/library/foundations.ML (Georgy Dunaev, Jul 28 2026)
    - Sequent Calculus & Inference Rules (MKTD1-system): program/mktd1/main/newchecker.ML (Georgy Dunaev, Mar 13 2026)
    - Dependent Type Kernel (MKTD3-system): program/mktd3/kernel/dependent_eval.ML, program/mktd3/kernel/dependent_typechecker.ML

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
   stays SML: the constants, postulates and search procedures of the prover. The loader works from the
   repository root and from program/. *)
fun mktd3Path (dir : string) (file : string) : string =
  case List.find (fn d => OS.FileSys.access (d ^ file, []))
         ["mktd3/" ^ dir ^ "/", "program/mktd3/" ^ dir ^ "/", "/botworkspace/set_theory_prover/program/mktd3/" ^ dir ^ "/"] of
    SOME d => d ^ file
  | NONE => raise Fail ("file not found: mktd3/" ^ dir ^ "/" ^ file);
val _ = use (mktd3Path "library" "library_base.ML");
val _ = use (mktd3Path "theories" "theory_reader.ML");
val _ = use (mktd3Path "theories" "theory_source.ML");
val _ = use (mktd3Path "theories" "nbg_term_layer.ML");

structure VerifiedTheorems =
struct
  open LibraryBase

  (* The entries of the library: sections and theorems, in the order of checking. *)
  val libraryEntries : NbgTermLayer.Entry list = NbgTermLayer.readEntries TheorySource.library
  (* every abbreviation of the library is of the kind it is declared (decision mktd3/no-repetition) *)
  val _ = NbgTermLayer.checkAbbreviations globalTheoremContext libraryEntries

  (* [WHY] A record's number is its position (PLAN 11: positions are generated). *)
  val allTheorems : TheoremRecord list =
    let
      val theorems = List.mapPartial (fn NbgTermLayer.Theorem th => SOME th | _ => NONE) libraryEntries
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
  (* count would overstate the kernel's actual derivations.                  *)
  (* ----------------------------------------------------------------------- *)
  datatype ProofKind = Derived | Definitional | Axiomatic

  val definitionalTheoremNames : string list = [
    "def_class_function", "def_identity_class_function", "def_indexed_union_closed",
    "def_family_equality_over", "def_family_membership_over", "def_family_equality", "def_family_membership",
    "def_pointwise_product", "def_relational_image",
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
     name of the record that states it; the second column is the MKTD1 index entry with the
     same content; all belong to the core (MK with global choice and Tarski's axiom,
     docs/reference/extensions.txt). The laws of logic (pst_dneg_elim, pst_peirce) and the
     facts about particular classes (pst_cardof_never_v, pst_on_*, pst_ind_*, ...) are not in this table;
     they are classified by the footprint report (docs/generated/MKTD3_AXIOM_FOOTPRINT.txt). *)
  val mktdAxiomTable : (string * string * string) list = [
    ("axm_extensionality", "thm_extensionality", (nameMKTD1 ^ " proves it; " ^ nameMKTD3 ^ " postulates it")),
    ("axm_heredity", "axm_heredity", "axiom in both"),
    ("axm_exponent", "axm_exponent", "axiom in both"),
    ("axm_regularity", "axm_regularity", "axiom in both"),
    ("axm_omega_set", "axm_omega_is_set", "axiom in both"),
    ("axm_pair_set", "axm_pair_set", "axiom in both"),
    ("axm_union_set", "thm_union", (nameMKTD3 ^ " postulates it; " ^ nameMKTD1 ^ " proves it from TarskiAx")),
    ("axm_tarski_universes", "axm_tarski_universes", "axiom in both"),
    ("axm_global_choice", "axm_global_choice", (nameMKTD1 ^ " states it for the binder epsilon, " ^ nameMKTD3 ^ " for the constant choice"))
  ]

  val axiomaticWitnessNames : string list = List.map #1 mktdAxiomTable

  (* [WHY] #8114: every primitive axiom rule of the MKTD1 kernel (a row of Thm.rule_principle in
     mktd1/kernel/07_theorems.ML whose constructor ends in Ax_prf) with its MKTD3 counterpart: an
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
    ("SizeLimElimAx", ("none: " ^ nameMKTD3 ^ " does not postulate limitation of size; no " ^ nameMKTD3 ^ " theorem needs it")),
    ("SizeLimIntroAx", ("none: " ^ nameMKTD3 ^ " does not postulate limitation of size; no " ^ nameMKTD3 ^ " theorem needs it")),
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
  fun axiomsUsed (th: TheoremRecord) : string list = axiomsBehind (#proofProgram th)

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

  (* ------------------------------------------------------------------------ *)
  (* Eliminable postulates (#8079 axiom footprint).                           *)
  (* [WHY] A postulate `c : T` in globalTheoremContext is eliminable when a    *)
  (* closed proof term of T exists that does not use c nor any other          *)
  (* eliminable postulate.  Every use of c can then be replaced by that term, *)
  (* so c adds no logical strength.  Each justification is re-checked at load *)
  (* time against the context with ALL eliminable postulates removed.         *)
  (* ------------------------------------------------------------------------ *)
  (* [WHY] #8114: each postulate here has a closed proof from the remaining context, so it adds
     no strength; the proofs use the definitions of DependentEval.definitionTable. *)
  local
    val emptyNoElements =
      Lam ("z", TClass, Lam ("h", In (Var "z") EmptySet,
        Let ("h2", And (IsSet (Var "z")) (Const "False"), Var "h", Snd (Var "h2"))))
    fun absurd z h p = App (App (Const "false_elim", p), App (App (emptyNoElements, z), h))
    fun fromEmpty p = Lam ("B", TClass, Lam ("h", In (Var "B") EmptySet, absurd (Var "B") (Var "h") (p (Var "B"))))
    val emptySubOmega = Lam ("z", TClass, Lam ("h", In (Var "z") EmptySet, absurd (Var "z") (Var "h") (In (Var "z") Omega)))
    val indBody = And (In EmptySet (Var "X"))
                      (Forall "y" TClass (Impl (In (Var "y") (Var "X")) (In (App (Const "SuccOrd", Var "y")) (Var "X"))))
    val emptySetProof = App (App (App (Const "axm_heredity", EmptySet), Omega), Pair (emptySubOmega, Const "axm_omega_set"))
    val transEmpty = fromEmpty (fn b => Subset b EmptySet)

    (* [WHY] #8114: the checker unfolds a definition when it checks a term against a type, but an
       eliminator (Fst, Snd, application) needs the unfolded shape syntactically; asT states it. *)
    fun asT ty t = Let ("asT", ty, t, Var "asT")
    fun so y = App (Const "SuccOrd", y)
    fun subTy x y = Pi ("z", TClass, Impl (In (Var "z") x) (In (Var "z") y))
    fun transTy x = Pi ("B", TClass, Impl (In (Var "B") x) (Subset (Var "B") x))
    fun orInl a b t = orIntro a b true t
    fun eqSym x y h = App (App (App (equalityProof "pst_eq_sym", x), y), h)
    (* pst_eq_subst P x y (h : x = y) (px : P x) : P y *)
    fun transport p x y h px = App (App (App (App (App (equalityProof "pst_eq_subst", p), x), y), h), px)
    fun mkSucc y = so y
    (* cases on hB : B in a u {a}: inA (B in a) or isA (B = a) *)
    fun succCases (b, a, hB, goal) inA isA =
      App (App (App (unfolded (Or (In b a) (In b (App (Const "Singleton", a)))) hB, goal), inA),
        Lam ("hsg%", In b (App (Const "Singleton", a)),
          App (isA, Snd (asT (And (IsSet a) (Eq b a)) (Var "hsg%")))))
    (* a subset of a u {a} *)
    fun subSucc a =
      Lam ("z", TClass, Lam ("hz%", In (Var "z") a,
        asT (In (Var "z") (mkSucc a))
          (asT (Or (In (Var "z") a) (In (Var "z") (App (Const "Singleton", a)))) (orInl (In (Var "z") a) (In (Var "z") (App (Const "Singleton", a))) (Var "hz%")))))
    fun compose x y w s1 s2 =
      Lam ("z", TClass, Lam ("hz%", In (Var "z") x,
        App (App (asT (subTy y w) s2, Var "z"), App (App (asT (subTy x y) s1, Var "z"), Var "hz%"))))
    (* Trans a  ==>  Trans (a u {a}) *)
    fun transSucc a ta =
      Lam ("B", TClass, Lam ("hB%", In (Var "B") (mkSucc a),
        succCases (Var "B", a, Var "hB%", Subset (Var "B") (mkSucc a))
          (Lam ("hBa%", In (Var "B") a,
             compose (Var "B") a (mkSucc a) (App (App (asT (transTy a) ta, Var "B"), Var "hBa%")) (subSucc a)))
          (Lam ("e%", Eq (Var "B") a,
             transport (Lam ("w", TClass, Subset (Var "w") (mkSucc a))) a (Var "B")
                       (eqSym (Var "B") a (Var "e%")) (subSucc a)))))
    val ordSuccOrd =
      Lam ("a", TClass, Lam ("h%", And (IsSet (Var "a")) (Ord (Var "a")),
        Let ("ho%", And (Trans (Var "a")) (Forall "B" TClass (Impl (In (Var "B") (Var "a")) (Trans (Var "B")))), Snd (Var "h%"),
          asT (Ord (mkSucc (Var "a")))
            (Pair (transSucc (Var "a") (Fst (Var "ho%")),
                   Lam ("C", TClass, Lam ("hC%", In (Var "C") (mkSucc (Var "a")),
                     succCases (Var "C", Var "a", Var "hC%", Trans (Var "C"))
                       (Lam ("hCa%", In (Var "C") (Var "a"), App (App (Snd (Var "ho%"), Var "C"), Var "hCa%")))
                       (Lam ("e%", Eq (Var "C") (Var "a"),
                          transport (Lam ("w", TClass, Trans (Var "w"))) (Var "a") (Var "C")
                                    (eqSym (Var "C") (Var "a") (Var "e%")) (Fst (Var "ho%")))))))))))
    (* Set(a) ==> Set(a u {a}): {a} is a subclass of the set {a, a}; a u {a} is a subclass of the
       set U{a, {a}} (pairing, union, heredity; MKTD1 PairSetAx, thm_union). *)
    val ordSuccSet =
      let
        val a = Var "a"
        val sg = App (Const "Singleton", a)
        val pr = UPair a sg
        fun her x y sub sety = App (App (App (Const "axm_heredity", x), y), Pair (sub, sety))
        fun pairSet x y hx hy = App (App (App (Const "axm_pair_set", x), y), Pair (hx, hy))
        fun inUPair z x y = And (IsSet z) (Or (Eq z x) (Eq z y))
        fun orInr a' b' t = orIntro a' b' false t
        val sgSubPair =
          Lam ("z", TClass, Lam ("hz%", In (Var "z") sg,
            Let ("hz2%", And (IsSet a) (Eq (Var "z") a), Var "hz%",
              asT (In (Var "z") (UPair a a)) (asT (inUPair (Var "z") a a)
                (Pair (transport (Lam ("w", TClass, IsSet (Var "w"))) a (Var "z")
                                 (eqSym (Var "z") a (Snd (Var "hz2%"))) (Var "hs%"),
                       orInl (Eq (Var "z") a) (Eq (Var "z") a) (Snd (Var "hz2%"))))))))
        val sgSet = her sg (UPair a a) sgSubPair (pairSet a a (Var "hs%") (Var "hs%"))
        val unionTy = fn z => Exists "y" TClass (And (In (Var "y") pr) (In z (Var "y")))
        val aInPr = asT (In a pr) (asT (inUPair a a sg) (Pair (Var "hs%", orInl (Eq a a) (Eq a sg) (Refl a))))
        val sgInPr = asT (In sg pr) (asT (inUPair sg a sg) (Pair (sgSet, orInr (Eq sg a) (Eq sg sg) (Refl sg))))
        val succSubUnion =
          Lam ("z", TClass, Lam ("hz%", In (Var "z") (mkSucc a),
            asT (In (Var "z") (App (Const "Union", pr))) (
              succCases (Var "z", a, Var "hz%", unionTy (Var "z"))
                (Lam ("hza%", In (Var "z") a,
                   ExIntro ("y", TClass, And (In (Var "y") pr) (In (Var "z") (Var "y"))) a (Pair (aInPr, Var "hza%"))))
                (Lam ("e%", Eq (Var "z") a,
                   ExIntro ("y", TClass, And (In (Var "y") pr) (In (Var "z") (Var "y"))) sg
                     (Pair (sgInPr, asT (In (Var "z") sg) (asT (And (IsSet a) (Eq (Var "z") a)) (Pair (Var "hs%", Var "e%"))))))))))
        val unionSet = App (App (Const "axm_union_set", pr), pairSet a sg (Var "hs%") sgSet)
      in
        Lam ("a", TClass, Lam ("hs%", IsSet a, her (mkSucc a) (App (Const "Union", pr)) succSubUnion unionSet))
      end
    (* |K| is never V: |K| is a subclass of On, but {{0}} is a set that is not an ordinal
       ({0} in {{0}} would give 0 in {{0}}, so 0 = {0}, so 0 in 0). *)
    val cardOfNeverV =
      let
        val e0 = EmptySet
        val s1 = UPair e0 e0
        val w = UPair s1 s1
        fun inUPair z x y = And (IsSet z) (Or (Eq z x) (Eq z y))
        fun pairSet x y hx hy = App (App (App (Const "axm_pair_set", x), y), Pair (hx, hy))
        val setS1 = pairSet e0 e0 emptySetProof emptySetProof
        val setW = pairSet s1 s1 setS1 setS1
        val wInV = asT (In w UnivV) (asT (And (IsSet w) (Const "True")) (Pair (setW, TrueIntro)))
        val s1InW = asT (inUPair s1 s1 s1) (Pair (setS1, orInl (Eq s1 s1) (Eq s1 s1) (Refl s1)))
        val e0InS1 = asT (In e0 s1) (asT (inUPair e0 e0 e0) (Pair (emptySetProof, orInl (Eq e0 e0) (Eq e0 e0) (Refl e0))))
        val card = App (Const "CardOf", Var "K")
        val interPart = App (Const "Inter", App (Const "Kappa", Lam ("a", TClass,
                          And (In (Var "a") (Const "On")) (App (App (Const "CardLessEq", Var "K"), Var "a")))))
        fun absurdFrom e = (* e : 0 = {0} *)
          App (App (emptyNoElements, e0),
            transport (Lam ("X", TClass, In e0 (Var "X"))) s1 e0 (eqSym e0 s1 e) e0InS1)
      in
        Lam ("K", TClass, Lam ("h%", Eq card UnivV,
          Let ("wc%", And (In w (Const "On")) (In w interPart),
            transport (Lam ("X", TClass, In w (Var "X"))) UnivV card (eqSym card UnivV (Var "h%")) wInV,
            Let ("ow%", And (Trans w) (Forall "B" TClass (Impl (In (Var "B") w) (Trans (Var "B")))),
              Snd (asT (And (IsSet w) (Ord w)) (Fst (Var "wc%"))),
              Let ("e0w%", inUPair e0 s1 s1,
                App (App (asT (subTy s1 w) (App (App (asT (transTy w) (Fst (Var "ow%")), s1), s1InW)), e0), e0InS1),
                App (App (App (unfolded (Or (Eq e0 s1) (Eq e0 s1)) (Snd (Var "e0w%")), Const "False"),
                          Lam ("e1%", Eq e0 s1, absurdFrom (Var "e1%"))),
                     Lam ("e2%", Eq e0 s1, absurdFrom (Var "e2%"))))))))
      end
    fun kappa x body = App (Const "Kappa", Lam (x, TClass, body))
    fun indTy q = And (In EmptySet q) (Forall "y" TClass (Impl (In (Var "y") q) (In (mkSucc (Var "y")) q)))
    fun omegaTy b = Pi ("Q", TClass, Impl (Ind (Var "Q")) (In b (Var "Q")))
    (* every element of omega is transitive: induction over {x | Trans x} *)
    val omegaElementsTrans =
      let
        val q = kappa "x" (Trans (Var "x"))
        val step =
          Lam ("y", TClass, Lam ("hy%", In (Var "y") q,
            Let ("hy2%", And (IsSet (Var "y")) (Trans (Var "y")), Var "hy%",
              asT (In (mkSucc (Var "y")) q)
                (asT (And (IsSet (mkSucc (Var "y"))) (Trans (mkSucc (Var "y"))))
                  (Pair (App (App (ordSuccSet, Var "y"), Fst (Var "hy2%")),
                         transSucc (Var "y") (Snd (Var "hy2%"))))))))
        val indQ = asT (Ind q) (asT (indTy q) (Pair (asT (In EmptySet q) (asT (And (IsSet EmptySet) (Trans EmptySet)) (Pair (emptySetProof, transEmpty))), step)))
      in
        Lam ("B", TClass, Lam ("hB%", In (Var "B") Omega,
          Snd (asT (And (IsSet (Var "B")) (Trans (Var "B")))
                 (App (App (asT (omegaTy (Var "B")) (Var "hB%"), q), indQ)))))
      end
    (* Ind omega ==> ... ==> Trans omega: induction over {x | x in omega and x subset omega} *)
    val omegaTransFromInd =
      let
        val q = kappa "x" (And (In (Var "x") Omega) (Subset (Var "x") Omega))
        fun qTy x = And (IsSet x) (And (In x Omega) (Subset x Omega))
        val io = asT (indTy Omega) (Var "hi%")
        val emptyIn = asT (In EmptySet q) (asT (qTy EmptySet)
                        (Pair (emptySetProof, Pair (Fst io, emptySubOmega))))
        val step =
          Lam ("y", TClass, Lam ("hy%", In (Var "y") q,
            Let ("hy2%", qTy (Var "y"), Var "hy%",
              let
                val yInO = Fst (Snd (Var "hy2%"))
                val ySubO = Snd (Snd (Var "hy2%"))
                val succSub =
                  Lam ("z", TClass, Lam ("hz%", In (Var "z") (mkSucc (Var "y")),
                    succCases (Var "z", Var "y", Var "hz%", In (Var "z") Omega)
                      (Lam ("hzy%", In (Var "z") (Var "y"), App (App (asT (subTy (Var "y") Omega) ySubO, Var "z"), Var "hzy%")))
                      (Lam ("e%", Eq (Var "z") (Var "y"),
                         transport (Lam ("w", TClass, In (Var "w") Omega)) (Var "y") (Var "z")
                                   (eqSym (Var "z") (Var "y") (Var "e%")) yInO))))
              in
                asT (In (mkSucc (Var "y")) q) (asT (qTy (mkSucc (Var "y")))
                  (Pair (App (App (ordSuccSet, Var "y"), Fst (Var "hy2%")),
                         Pair (App (App (Snd io, Var "y"), yInO), succSub))))
              end)))
        val indQ = asT (Ind q) (asT (indTy q) (Pair (emptyIn, step)))
      in
        Lam ("hi%", Ind Omega, Lam ("_", Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B"))),
          asT (Trans Omega) (Lam ("B", TClass, Lam ("hB%", In (Var "B") Omega,
            Snd (Snd (asT (qTy (Var "B")) (App (App (asT (omegaTy (Var "B")) (Var "hB%"), q), indQ)))))))))
      end
    (* [WHY] #8114: thm_dunaev_pr1_derived and thm_dunaev_pr2_derived derive pst_dunaev_pr1/pr2 but cite the eliminable postulates
       pst_empty_set / pst_empty_no_elements; a justification is checked without the eliminable
       postulates, so those constants are replaced by their (closed) justification terms. *)
    fun inlineConsts (binds : (string * Term) list) (t : Term) : Term =
      let
        val f = inlineConsts binds
      in
        case t of
          Const c => (case List.find (fn (n, _) => n = c) binds of SOME (_, r) => r | NONE => t)
        | Succ n => Succ (f n)
        | Pi (x, a, b) => Pi (x, f a, f b)
        | Sigma (x, a, b) => Sigma (x, f a, f b)
        | Id (a, u, w) => Id (f a, f u, f w)
        | Lam (x, a, b) => Lam (x, f a, f b)
        | App (e1, e2) => App (f e1, f e2)
        | Pair (e1, e2) => Pair (f e1, f e2)
        | Fst e => Fst (f e)
        | Snd e => Snd (f e)
        | Transport (a, q, x, y, e, px) => Transport (f a, f q, f x, f y, f e, f px)
        | Refl e => Refl (f e)
        | Let (x, ty, e1, e2) => Let (x, f ty, f e1, f e2)
        | _ => t
      end
    val inlineEmpty = inlineConsts [("pst_empty_set", emptySetProof),
                                    ("pst_empty_no_elements", emptyNoElements)]
  in
    val successorTransitivityProof = Lam ("a", TClass, Lam ("h", Trans (Var "a"),
      transSucc (Var "a") (Var "h")))

    (* [WHY] #8226: NatRec eliminates into Type, so IsZero and Pred are definable on the primitive
       Nat and the two Peano laws hold by computation (as for NatW). *)
    fun isZeroNat t = NatRec (Lam ("w_m", TNat, TProp), Const "True", Lam ("w_n", TNat, Lam ("w_ih", TProp, Const "False")), t)
    fun predNat t = NatRec (Lam ("w_m", TNat, TNat), NatLit 0, Lam ("w_n", TNat, Lam ("w_ih", TNat, Var "w_n")), t)
    val peanoZeroNotSucc =
      Lam ("n", TNat, Lam ("h", Id (TNat, Succ (Var "n"), NatLit 0),
        App (Transport (TNat, Lam ("w_q", TNat, Pi ("_", isZeroNat (Var "w_q"), isZeroNat (Succ (Var "n")))),
                        Succ (Var "n"), NatLit 0, Var "h", Lam ("w_z", isZeroNat (Succ (Var "n")), Var "w_z")),
             Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h")))))
    val peanoSuccInj =
      Lam ("n", TNat, Lam ("m", TNat, Lam ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
        Transport (TNat, Lam ("w_q", TNat, Id (TNat, Var "n", predNat (Var "w_q"))),
                   Succ (Var "n"), Succ (Var "m"), Var "h", Refl (Var "n")))))
    val eliminablePostulates : (string * Term) list = [
      ("pst_peano_zero_not_succ", peanoZeroNotSucc),
      ("pst_peano_succ_inj", peanoSuccInj),
      ("pst_empty_no_elements", emptyNoElements),
      ("pst_empty_set", emptySetProof),
      ("pst_empty_ord", Pair (transEmpty, fromEmpty Trans)),
      ("pst_on_intro", Lam ("x", TClass, Lam ("h", And (IsSet (Var "x")) (Ord (Var "x")), Var "h"))),
      ("pst_on_elim", Lam ("x", TClass, Lam ("h", In (Var "x") (Const "On"), Var "h"))),
      ("pst_ind_intro", Lam ("X", TClass, Lam ("h", indBody, Var "h"))),
      ("pst_ind_elim", Lam ("Q", TClass, Lam ("h", Ind (Var "Q"), Var "h"))),
      ("pst_ord_succ_set", ordSuccSet),
      ("pst_ord_succ_ord", ordSuccOrd),
      ("pst_cardof_never_v", cardOfNeverV),
      ("pst_omega_elements_trans", omegaElementsTrans),
      ("pst_omega_trans_from_ind", omegaTransFromInd),
      ("pst_dunaev_pr1", inlineEmpty (#proofProgram (theoremNamed "thm_dunaev_pr1_derived"))),
      ("pst_dunaev_pr2", inlineEmpty (#proofProgram (theoremNamed "thm_dunaev_pr2_derived")))
    ]
  end

  (* [WHY] #8114: every other postulate of MKTD3, classified once. Kinds:
       "logic"   - a law of classical logic (MKTD1: the propositional axioms A0-A13);
       "type theory" - a principle of the type theory that holds in its set model (#8226);
       "theorem" - a theorem of MKTD1, assumed in MKTD3 until it is derived there; the note names
                   the MKTD1 entry that proves it, or says why the MKTD3 form differs.
     Together with mktdAxiomTable and eliminablePostulates this covers every pst_ and axm_ postulate of
     globalTheoremContext; the load-time checks below refuse an unclassified postulate and a row for
     an undeclared one. No row is of kind "theorem" now; the kind stays so that a new one is reported. *)
  val mktd3PostulateTable : (string * string * string) list = [
    ("pst_dneg_elim", "logic", ("double negation elimination (" ^ nameMKTD1 ^ " axm_prop_excluded_middle)")),
    ("pst_peirce", "logic", "Peirce's law"),
    ("pst_funext", "type theory", "function extensionality (" ^ DependentSyntax.largeTypeWord ^ "_0); holds in the set model, where a function is its graph"),
    ("pst_funext_small", "type theory", "function extensionality for a domain in " ^ DependentSyntax.smallTypeWord ^ "_0, the strict form of pst_funext used by " ^ nameMKTD2 ^ "; holds in the model of " ^ nameMKTD2 ^ ", where such a function is a family with a set domain"),
    ("pst_proof_irrelevance", "type theory", "any two proofs of a proposition are equal; holds in the set model, where Prop = {false, true}")
  ]

  fun postulateClass (c : string) : string option =
    if nameIn axiomaticWitnessNames c then SOME "class-theory axiom"
    else if List.exists (fn (n, _) => n = c) eliminablePostulates then SOME "eliminable"
    else case List.find (fn (n, _, _) => n = c) mktd3PostulateTable of
           SOME (_, k, _) => SOME k
         | NONE => NONE

  val _ =
    case List.filter (fn (n, _) => startsWithAx n andalso postulateClass n = NONE) globalTheoremContext of
      [] => ()
    | bad => raise Fail (("Unclassified " ^ nameMKTD3 ^ " postulates (add them to mktdAxiomTable or mktd3PostulateTable): ") ^
                         String.concatWith ", " (List.map #1 bad))

  val _ =
    case List.filter (fn (n, _, _) => not (List.exists (fn (m, _) => m = n) globalTheoremContext)) mktd3PostulateTable of
      [] => ()
    | bad => raise Fail ("mktd3PostulateTable has rows for undeclared postulates: " ^
                         String.concatWith ", " (List.map #1 bad))

  (* Equality lemmas are checked without declarations for their old axiom names. *)
  val _ = List.app (fn (name, body) =>
    case List.find (fn (n, _) => n = name) derivedEqualityTypes of
      SOME (_, ty) => check globalTheoremContext body ty
    | NONE => raise Fail ("Missing equality lemma type: " ^ name)) derivedEqualityProofs

  (* ------------------------------------------------------------------------ *)
  (* Selected checking (tools/check_selected.sh; hook in dependent_syntax.ML). *)
  (* [WHY] Checking a list of records loads and checks    *)
  (* only what the list uses: the selected records, the definitions whose     *)
  (* heads occur in them (closed under definition bodies) and the eliminable   *)
  (* postulates they mention. Conversion still sees the whole definitionTable, *)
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
                         (List.map (fn (r : TheoremRecord) => #proofProgram r) named @ List.map #2 eliminablePostulates))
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
                                       else []) DependentEval.definitionTable)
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
      DependentEval.definitionTable
  val checkedEliminable : (string * Term) list =
    List.filter (fn (n, _) => usesConst n) eliminablePostulates
  val _ =
    if selectionActive then
      print (("[check-selection] " ^ nameMKTD3 ^ ": ") ^ Int.toString (List.length selectedRecords) ^
             " records, " ^ Int.toString (List.length checkedDefinitions) ^ " definitions, " ^
             Int.toString (List.length checkedEliminable) ^ " eliminable postulates\n")
    else ()

  val contextWithoutEliminable : Context =
    List.filter (fn (n, _) => not (List.exists (fn (m, _) => m = n) eliminablePostulates))
                globalTheoremContext

  (* The records a justification may cite. [WHY] Only those that rest on no eliminable postulate: so no
     justification depends on a postulate that it, or another justification, is to eliminate. *)
  val citableInJustification : Context =
    let
      fun isEliminable c = List.exists (fn (m, _) => m = c) eliminablePostulates
      val cited = List.concat (List.map (recordsCitedIn o #2) checkedEliminable)
    in List.mapPartial (fn r : TheoremRecord =>
         if List.exists isEliminable (axiomsUsed r) then NONE else SOME (#name r, #statement r)) cited end

  val _ =
    List.app
      (fn (name, prf) =>
         let
           val ty = case List.find (fn (n, _) => n = name) globalTheoremContext of
                      SOME (_, t) => t
                    | NONE => raise Fail ("eliminablePostulates: unknown postulate " ^ name)
         in
           check (contextWithoutEliminable @ citableInJustification) prf ty
           handle TypeError msg =>
             raise Fail ("eliminablePostulates: justification of " ^ name ^ " failed: " ^ msg)
         end)
      checkedEliminable

  (* Irreducible postulates a theorem rests on: its axiom footprint minus the
     eliminable ones (whose justifications use only irreducible postulates). *)
  fun irreducibleAxiomsUsed (th : TheoremRecord) : string list =
    let
      val direct = axiomsUsed th
      val viaElim =
        List.concat (List.map (fn (n, prf) =>
          if List.exists (fn d => d = n) direct
          then axiomsBehind prf else []) eliminablePostulates)
      fun isElim c = List.exists (fn (n, _) => n = c) eliminablePostulates
      fun addU (c, acc) = if List.exists (fn x => x = c) acc then acc else acc @ [c]
    in
      List.filter (not o isElim) (List.foldl addU [] (direct @ viaElim))
    end

  (* Mandatory load-time well-formedness of the axiom/constant context (#8079) *)
  val _ =
    case illFormedContextEntries globalTheoremContext of
      [] => ()
    | bad =>
        raise Fail ("VerifiedTheorems: ill-formed context entries: " ^
                    String.concatWith "; " (List.map (fn (n, m) => n ^ ": " ^ m) bad))

  (* Mandatory load-time check of the registered definitions (#8096 step 2): with every
     parameter (and the member) a class, or of its listed type (DefMemberTyped, DefType), each
     body must be a proposition. *)
  val _ =
    List.app (fn d =>
      let
        fun classes ps = List.map (fn p => (p, TClass)) ps
        fun params n = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
        val (body, pctx) =
          case d of
            DependentEval.DefPred (_, n, b) => (b, classes (params n))
          | DependentEval.DefMember (_, n, b) => (b, classes ("%0" :: params n))
          | DependentEval.DefPairMember (_, n, b) => (b, classes (["%x", "%y"] @ params n))
          | DependentEval.DefMemberTyped (_, tys, b) =>
              (b, ("%0", TClass) :: ListPair.zip (params (List.length tys), tys))
          | DependentEval.DefClass (_, b) => (b, [])
          | DependentEval.DefOperator (_, n, b) => (b, classes (params n))
          | DependentEval.DefType (_, tys, b) => (b, ListPair.zip (params (List.length tys), tys))
          | DependentEval.DefTerm (_, _, b) => (b, [])
        val ctx = pctx @ globalTheoremContext
      in
        (case d of
           DependentEval.DefClass (_, b) =>
             (check ctx b TClass handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | DependentEval.DefTerm (_, ty, b) =>
             (check ctx b ty handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | DependentEval.DefOperator (_, _, b) =>
             (check ctx b TClass handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | _ =>
             case (sortOf ctx body handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m)) of
               TProp => ()
             | _ => raise Fail ("definition " ^ DependentEval.definitionName d ^ " is not a proposition"))
      end) checkedDefinitions

  (* [WHY] M1 (ticket #8133): the definitions are declared constants with
     checked bodies.  Besides the typing above: each definition has its own name; a body uses no
     free variable except its template parameters; and no definition depends on itself, directly
     or through other definitions (the heads are partly ordered), so unfolding terminates and
     every definition is an abbreviation. *)
  val _ =
    let
      val defs = DependentEval.definitionTable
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

  (* #8193: every membership definition is false for a proper-class member (see
     DependentEval.properClassFalse and the MKTD3 model article). *)
  val _ =
    List.app (fn d => case DependentEval.membershipGuardViolation d of
                        NONE => () | SOME reason => raise Fail reason)
      DependentEval.definitionTable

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
