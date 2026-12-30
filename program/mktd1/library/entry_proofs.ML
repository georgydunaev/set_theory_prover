(**
  program/mktd1/library/entry_proofs.ML -- the proof term of every index entry, as a typed value.

  [WHY] Until 2026-11-28 the "Proof Term" column of the generated pages was a hand-written
  string per entry (prf_constructor_table in MKTD1A_html_generator.ML). A string is not type-checked:
  about forty rows named the formula or class constructor being defined instead of a proof
  (def_is_proper_class showed "TpProper (X)", the predicate itself) or proof constructors the pedestal had
  retired (PTransDef_prf, PUniverseDef_prf, ...). Here every proof is a value of type Thm, so a
  formula constructor in its place is a compile-time type error, and check_all (run when this
  file is loaded) compares every statement with the entry formula. The generators only print
  these values.

  Loaded by mktd1/library/demo.ML right after mktd1/library/entries.ML.
**)

structure EntryProofs =
struct
  (* Why an entry has no proof term. A fixed list, so that no free text can stand in for a
     proof. *)
  datatype no_proof_reason =
      Metatheorem        (* a statement (prefix Stm): holds by the definition of F, not a pedestal rule *)
    | NotLinked          (* no pedestal proof is linked; check_all refuses it, except for a quarantined entry *)
    | WitnessDiffers     (* the linked pedestal proof states something else (GitLab #8101) *)

  datatype entry_proof =
      Proved of Thm      (* a pedestal proof whose statement is exactly (F, [] |- entry formula) *)
    | Rule of Thm        (* an inference rule: a checked instance; its root is the rule's node *)
    | NoProof of no_proof_reason

  local
    open GlobVar
    val c0 = Ctx_EQuote (XCtx [])
    (* the formula metavariables 𝛂, 𝛃, 𝛄 of the propositional axiom entries (mktd1/library/propositional_formulas.ML) *)
    val A = EAnti (EVar valpha)
    val B = EAnti (EVar vbeta)
    val C = EAnti (EVar vgamma)
    val top = EInject (HP TpTop)
    fun lv v = v
    fun fimp (a, b) = EInject (HP (TpImpl (a, b)))
    fun fand (a, b) = EInject (HP (TpConj [a, b]))
    fun fiff (a, b) = EInject (HP (TpIff (a, b)))
    fun fin (a, b) = EInject (HP (TpIn (a, b)))
    val vz_lower = zero_name "z"

    (* thm_iff_conjunction states (a <-> b) <-> ((a -> b) /\ (b -> a)). iff_elim2 and iff_elim1
       (mktd1/main/09_entries.ML, from the axioms IffFwd, IffBwd, IffIntro) give the two
       implications, and IffIntro joins them. *)
    fun iff_def_derived () : Thm =
      let
        val I = fiff (A, B)
        val R = fand (fimp (A, B), fimp (B, A))
      in
        SeqKit.mp (SeqKit.mp (IffIntro I R) (iff_elim2 A B)) (iff_elim1 A B)
      end

    (* Extensionality, forall X Y ((forall z (z in X <-> z in Y)) -> X = Y): the pedestal has no
       extensionality axiom; it follows from def_class_eq and def_subclass. *)
    fun extensionality_derived () : Thm =
      let
        val X = EVar vX
        val Y = EVar vY
        val z = EVar vz_lower
        val H = SeqKit.Fa vz_lower (fiff (fin (z, X), fin (z, Y)))
        val gl = [H]
        fun half (P, Q, dir) =
          let
            val g2 = fin (z, P) :: gl
            val iffz = SeqKit.allE (SeqKit.hyp g2 H) [z]
          in
            SeqKit.subI P Q vz_lower (dir iffz (SeqKit.hyp g2 (fin (z, P))))
          end
      in
        SeqKit.allI vX (SeqKit.allI vY
          (SeqKit.impI (SeqKit.eqI (half (X, Y, SeqKit.fwd)) (half (Y, X, SeqKit.bwd)))))
      end
  in
    (* Theorems whose library proof has another name than the entry; named_witness finds the others. *)
    fun theorem_witness (ename: string) : Thm option =
      case ename of
      "thm_empty_set_is_subclass"        => SOME (Mktd1Reader.theorem "thm_empty_set_is_subclass")
    | "axm_tarski_universes"           => SOME (Thm.TarskiAx ())
    | "thm_union"                     => SOME (Mktd1Reader.theorem "lem_union_set_from_tarski")
    | "thm_intensionality"            => SOME (Mktd1Reader.theorem "thm_intensionality")
    | "thm_ordinals_is_ordinal"         => SOME (Mktd1Reader.theorem "thm_ordinals_is_ordinal")
    | "thm_family_evaluation"          => SOME (Mktd1Reader.theorem "thm_family_evaluation")
    | "thm_sigma_model"                => SOME (Mktd1Reader.theorem "lem_sigma_model")
    | "thm_projections_of_pair"        => SOME (Mktd1Reader.theorem "lem_projections_of_pair")
    | "thm_m_root"                     => SOME (Mktd1Reader.theorem "lem_m_root")
    | "thm_m_branch"                   => SOME (Mktd1Reader.theorem "lem_m_branch")
    | "thm_dependent_sum_pairs"         => SOME (Mktd1Reader.theorem "lem_sigma_pair")
    | "thm_dependent_sum_projections"   => SOME (Mktd1Reader.theorem "lem_sigma_proj")
    | "thm_evaluation_at_unique_pair"    => SOME (Mktd1Reader.theorem "lem_eval_unique_pair")
    | "thm_dependent_product_application" => SOME (Mktd1Reader.theorem "lem_pi_app")
    | "thm_dependent_product_lambda"    => SOME (Mktd1Reader.theorem "lem_pi_lambda")
    | "thm_w_type_introduction"         => SOME (Mktd1Reader.theorem "lem_w_intro")
    | "thm_w_type_induction"            => SOME (Mktd1Reader.theorem "lem_w_induction")
    | "thm_w_type_inversion"            => SOME (Mktd1Reader.theorem "lem_w_inversion")
    | "thm_universal_class_inductive"   => SOME (Mktd1Reader.theorem "thm_universal_class_inductive")
    | "thm_omega_inductive"            => SOME (Mktd1Reader.theorem "thm_omega_inductive")
    | "thm_ordinals_inductive"         => SOME (Mktd1Reader.theorem "thm_ordinals_inductive")
    | "thm_omega_transitive"           => SOME (Mktd1Reader.theorem "thm_omega_transitive")
    | "thm_omega_ordinal"              => SOME (Mktd1Reader.theorem "thm_omega_ordinal")
    | "thm_omega_in_ordinals"           => SOME (Mktd1Reader.theorem "thm_omega_in_ordinals")
    | "thm_omega_cardinal"             => SOME (Mktd1Reader.theorem "thm_omega_cardinal")
    | "thm_card_le_implies_cardinal_le" => SOME (Mktd1Reader.theorem "lem_card_le_implies_cardinal_le")
    | "thm_universal_class_not_cardinal" => SOME (Mktd1Reader.theorem "thm_universal_class_not_cardinal")
    | "thm_transitive_class_induction"  => SOME (Mktd1Reader.theorem "thm_transitive_class_induction")
    | "thm_universe_inter_on_is_ordinal"  => SOME (Mktd1Reader.theorem "thm_universe_inter_on_is_ordinal")
    | "thm_universe_inter_on_is_limit_ordinal" => SOME (Mktd1Reader.theorem "thm_universe_inter_on_is_limit_ordinal")
    | "thm_von_neumann_stage_sub_universe" => SOME (Mktd1Reader.theorem "thm_von_neumann_stage_sub_universe")
    | "thm_universe_sub_von_neumann_stage" => SOME (Mktd1Reader.theorem "thm_universe_sub_von_neumann_stage")
    | "thm_universe_eq_von_neumann_stage_inter_on" => SOME (Mktd1Reader.theorem "thm_universe_eq_von_neumann_stage_inter_on")
    | "thm_von_neumann_hierarchy_by_transfinite_recursion" => SOME (Mktd1Reader.theorem "thm_von_neumann_hierarchy_by_transfinite_recursion")
      | _ => NONE

    (* Axioms: the pedestal axiom constructor, closed by generalisation where the entry states the
       closed formula; and the derivations above. *)
    fun axiom_witness (ename: string) : Thm option =
      case ename of
          "axm_prop_weakening"      => SOME Thm.A1_closed
        | "axm_prop_frege"          => SOME Thm.A2_closed
        | "axm_prop_conj_left"       => SOME Thm.A3_closed
        | "axm_prop_conj_right"      => SOME Thm.A4_closed
        | "axm_prop_conj_intro"      => SOME Thm.A5_closed
        | "axm_prop_disj_left"       => SOME Thm.A6_closed
        | "axm_prop_disj_right"      => SOME Thm.A7_closed
        | "axm_prop_disj_elim"       => SOME Thm.A8_closed
        | "axm_prop_neg_elim"        => SOME Thm.A9_closed
        | "axm_prop_neg_intro"       => SOME Thm.A10_closed
        | "axm_prop_ex_falso"        => SOME Thm.A11_closed
        | "axm_prop_excluded_middle" => SOME Thm.A12_closed
        | "axm_prop_verum"          => SOME Thm.A13_closed
        | "axm_prop_iff_forward"   => SOME Thm.IffFwd_closed
        | "axm_prop_iff_backward"  => SOME Thm.IffBwd_closed
        | "axm_prop_iff_intro"     => SOME Thm.IffIntro_closed
        | "thm_iff_conjunction"    => SOME (iff_def_derived ())
        | "axm_discourse_non_empty"  => SOME Thm.A0_closed
        | "axm_equal_elements"       => SOME Thm.EqElemAx_closed
        | "axm_size_limitation_elim"  => SOME Thm.SizeLimElimAx_closed
        | "axm_size_limitation_intro" => SOME Thm.SizeLimIntroAx_closed
        | "axm_comprehension_elim"   => SOME (Thm.ComprElimAx_closed vx)
        | "axm_comprehension_intro"  => SOME (Thm.ComprIntroAx_closed vx)
        | "thm_class_comprehension"  => SOME (ComprIff_derived vx)
        | "thm_left_in_sound"        => SOME LeftInSound_closed
        | "thm_right_in_sound"       => SOME RightInSound_closed
        | "thm_extensionality"     => SOME (extensionality_derived ())
        | "axm_heredity"           => SOME Thm.HeredityAx_closed
        | "axm_exponent"           => SOME Thm.PowSetAx_closed
        | "axm_regularity"         => SOME Thm.EpsIndAx_closed
        | "thm_size_limitation"     => SOME SizeLimIff_closed
        | "axm_omega_is_set"         => SOME (Thm.OmegaSetAx ())
        | "axm_pair_set"             => SOME Thm.PairSetAx_closed
        | "axm_tarski_universes"    => SOME (Thm.TarskiAx ())
        | _ => NONE

    (* Inference rules: a small checked application of the pedestal rule. Only its root node is
       shown; the premises are an arbitrary example. *)
    fun rule_instance (ename: string) : Thm option =
      case ename of
          "rul_modus_ponens"         => SOME (Thm.MP (A13 c0) (A1 c0 top top))
        | "rul_forall_instantiation" => SOME (Thm.ForaL (Fm_EQuote top) (SeqKit.lo (EVar vY)) vX (SeqKit.hyp [top] top))
        | "rul_exists_instantiation" => SOME (SeqKit.exI (SeqKit.Ex vX top) (EVar vY) (A13 c0))
        | "rul_forall_abstraction"   => SOME (SeqKit.allI vX (PowSetAx (EVar vX)))
        | "rul_exists_abstraction"   => SOME (Thm.ExisL (Fm_EQuote top) vX vX TClass (SeqKit.hyp [top] top))
        | "rul_generalisation"      => SOME (SeqKit.allI vX (PowSetAx (EVar vX)))
        | "rul_soundness_of_full_theory"    => SOME (Thm.Credo (Thm.Omnis (A13 c0)))
        | "rul_omnis"                    => SOME (Thm.Omnis (A13 c0))
        | "axm_global_choice"             => SOME (Thm.EpsChoiceAx_closed vx)
        | "axm_class_epsilon"             => SOME (Thm.EpsClassAx_closed vx)
        | "axm_sigma"                     => SOME LetSubst.thm_sigma_example
        | "axm_sigma_class"               => SOME LetSubst.thm_sigma_class_example
        | "axm_zeta"                      => SOME (Thm.ZetaAx_closed vx vt)
        | "axm_zeta_class"                => SOME LetSubst.thm_zeta_class_example
        | "axm_enc_bot" => SOME (Thm.EncAx "bot" "" [])
        | "axm_enc_top" => SOME (Thm.EncAx "top" "" [])
        | "axm_enc_neg" => SOME (Thm.EncAx "neg" "" [])
        | "axm_enc_impl" => SOME (Thm.EncAx "impl" "" [])
        | "axm_enc_and" => SOME (Thm.EncAx "and" "2" [])
        | "axm_enc_and_empty" => SOME (Thm.EncAx "and_empty" "" [])
        | "axm_enc_or" => SOME (Thm.EncAx "or" "2" [])
        | "axm_enc_or_empty" => SOME (Thm.EncAx "or_empty" "" [])
        | "axm_enc_iff" => SOME (Thm.EncAx "iff" "" [])
        | "axm_enc_in" => SOME (Thm.EncAx "in" "" [])
        | "axm_enc_variable" => SOME (Thm.EncAx "variable" "" [vx])
        | "axm_enc_formula_variable" => SOME (Thm.EncAx "formula_variable" "" [vx])
        | "axm_enc_forall" => SOME (Thm.EncAx "forall" "" [vx])
        | "axm_enc_exists" => SOME (Thm.EncAx "exists" "" [vx])
        | "axm_enc_comprehension" => SOME (Thm.EncAx "comprehension" "" [vx])
        | "axm_enc_set_epsilon" => SOME (Thm.EncAx "set_epsilon" "" [vx])
        | "axm_enc_class_epsilon" => SOME (Thm.EncAx "class_epsilon" "" [vx])
        | "axm_enc_operator" => SOME (Thm.EncAx "operator" "def_power_class" [])
        | "axm_enc_predicate" => SOME (Thm.EncAx "predicate" "def_subclass" [])
        | "axm_enc_class_binder" => SOME (Thm.EncAx "class_binder" "def_description_binder" [vx])
        | "axm_enc_formula_binder" => SOME (Thm.EncAx "formula_binder" "def_exists_unique_binder" [vx])
        | "axm_enc_class_conditional" => SOME (Thm.EncAx "class_conditional" "" [])
        | "axm_enc_formula_conditional" => SOME (Thm.EncAx "formula_conditional" "" [])
        | "axm_enc_class_substitution" => SOME (Thm.EncAx "class_substitution" "class" [vx])
        | "axm_enc_formula_substitution" => SOME (Thm.EncAx "formula_substitution" "class" [vx])
        | "axm_enc_class_let" => SOME (Thm.EncAx "class_let" "class" [vx])
        | "axm_enc_formula_let" => SOME (Thm.EncAx "formula_let" "class" [vx])
        | "rul_in_t"                      => SOME (Thm.InT (A13 c0))
        | "def_at_most_one_binder"        => SOME (Thm.BinderDef "def_at_most_one_binder" vx top [vy])
        | "def_exists_unique_binder"      => SOME (Thm.BinderDef "def_exists_unique_binder" vx top [])
        | "def_description_binder"        => SOME (Thm.BinderDef "def_description_binder" vx top [vz])
        | _ => NONE
  end

  fun entry_of (ename: string) : Entry option =
    case List.find (fn (n, _) => n = ename) entry_registry of
        SOME (_, mk) => SOME (mk ())
      | NONE => NONE

  (* [WHY] decided by the kind of the entry, not by a list of names *)
  fun no_proof_reason (ename: string) : no_proof_reason =
    case entry_of ename of
        SOME e => (case #field_yty e of YEmp => Metatheorem | _ => NotLinked)
      | NONE => NotLinked

  (* Definitions: every definition registered in the pedestal under the entry's own name. *)
  fun definition_witness (ename: string) : Thm option =
    if PedestalDefinitions.is_registered ename
    then SOME (Thm.PedestalDefByName ename (PedestalDefinitions.lookup_vars ename))
    else NONE

  (* The library theorem of the entry's own name, from the pedestal's table of named theorems. *)
  fun named_witness (ename: string) : Thm option =
    if List.exists (fn n => n = ename) (Thm.named_theorems ())
    then SOME (Thm.named_theorem ename)
    else NONE

  (* [WHY] #8220: a witness checked by DefGen.verify is the citation PThm_prf of its name; the
     entry shows the theorem with its own proof (the same statement). *)
  fun own_proof (th: Thm) : Thm =
    case Thm.prf th of
        Prf_id (PThm_prf nm) => Thm.named_theorem nm
      | _ => th

  (* the names that the proof of a theorem cites itself, each once: theorems, definitions and axioms *)
  fun cited (th: Thm) : string list =
    let
      val seen = NodeMemo.new Thm.node_hash : (Prf, unit) NodeMemo.table
      val names = ref ([] : string list)
      fun add name = if List.exists (fn n => n = name) (!names) then () else names := name :: !names
      fun go (q as Prf_id p) = NodeMemo.lookup seen q (fn () =>
        case (p, Thm.prev_proofs q) of
            (PThm_prf name, _) => add name
          | (_, []) => List.app add (Thm.axioms_used q @ Thm.defs_used q)
          | (_, parts) => List.app go parts)
    in go (Thm.prf th); !names end

  fun raw_witness (ename: string) : Thm option =
    case theorem_witness ename of
        SOME th => SOME (own_proof th)
      | NONE =>
          (case axiom_witness ename of
               SOME th => SOME (own_proof th)
             | NONE =>
                 (case definition_witness ename of
                      SOME th => SOME th
                    | NONE => named_witness ename))

  fun entry_formula (ename: string) : Truth.Expression option =
    case entry_of ename of
        SOME e => (case #field_data e of DFm f => SOME (f ()) | _ => NONE)
      | NONE => NONE

  fun entry_stmt (f: Truth.Expression) : Stmt.Expression =
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (f)

  datatype witness_check = WitnessProves | WitnessStatesOther | NoWitness

  (* [WHY] An entry without a formula (it is shown by other means) can only be matched by the
     pedestal definition registered under its own name. *)
  fun check_witness (ename: string) : witness_check =
    case (raw_witness ename, entry_formula ename) of
        (SOME th, SOME f) =>
          if Thm.Stmt_Expression th = entry_stmt f then WitnessProves else WitnessStatesOther
      | (SOME _, NONE) =>
          if PedestalDefinitions.is_registered ename then WitnessProves else WitnessStatesOther
      | (NONE, _) => NoWitness

  fun witness (ename: string) : Thm option =
    case check_witness ename of
        WitnessProves => raw_witness ename
      | _ => NONE

  fun proof_of (ename: string) : entry_proof =
    case check_witness ename of
        WitnessProves => Proved (valOf (raw_witness ename))
      | WitnessStatesOther => NoProof WitnessDiffers
      | NoWitness =>
          (case rule_instance ename of
               SOME th => Rule th
             | NONE => NoProof (no_proof_reason ename))

  (* [WHY] A rule without premises is an axiom schema. The witness of a
     rule-like entry is an instance of a pedestal rule; it has premises exactly when its root node
     has subproofs. *)
  fun premise_free (th: Thm) : bool = List.null (Thm.prev_proofs (Thm.prf th))

  fun reason_text (r: no_proof_reason) : string =
    case r of
        Metatheorem => "(no proof term: a metatheorem that holds by the definition of F, not a pedestal rule)"
      | NotLinked => "(no pedestal proof term linked yet)"
      | WitnessDiffers => "(the linked pedestal proof has a different statement; see GitLab #8101)"

  (* The root of a proof term, e.g. "PMP_prf (..., ...)" or "PPedestalDef_prf (\"def_is_proper_class\")". *)
  fun root_text (th: Thm) : string =
    let
      val s = Thm.prf_tree_summary 0 (Thm.prf th)
      val lines = String.fields (fn c => c = #"\n") s
    in
      String.concatWith "\n" (List.filter (fn l => not (String.isPrefix "(*" l)) lines)
    end

  (* One-line summary for tables and JSON: the root of the proof term and its size.
     [WHY] #8212: the export asks for it on several pages per entry, and counting the nodes walks
     the whole derivation tree; the result is a function of the entry, so it is computed once. *)
  val summary_cache : (string * string) list ref = ref []
  fun summary_uncached (ename: string) : string =
    case proof_of ename of
        Proved th =>
          let val n = Thm.prf_node_count (Thm.prf th)
          in root_text th ^ "  (" ^ Int.toString n ^ (if n = 1 then " pedestal proof node)" else " pedestal proof nodes)") end
      | Rule th =>
          (if premise_free th then "schema (pedestal rule without premises); pedestal proof node: "
           else "inference rule; pedestal proof node: ") ^ root_text th
      | NoProof r => reason_text r
  fun summary (ename: string) : string =
    case List.find (fn (n, _) => n = ename) (!summary_cache) of
        SOME (_, r) => r
      | NONE => let val r = summary_uncached ename in summary_cache := (ename, r) :: !summary_cache; r end

  (* The unchecked statements an entry depends on: the pedestal's flag Thm.unchecked_assumptions of
     its proof, so a dependency is visible on every entry that uses one, however indirectly. *)
  fun unchecked (ename: string) : string list =
    case proof_of ename of
        Proved th => Thm.unchecked_assumptions (Thm.prf th)
      | Rule th => Thm.unchecked_assumptions (Thm.prf th)
      | NoProof _ => []

  (* [WHY] (by #8195) A quarantined entry is kept in the index, but the pedestal
     refuses its rule until its statement is settled, so it has no proof term. Only the entries
     listed here are exempt from checks 3 and 7 below; remove a name when its ticket is resolved. *)
  val quarantined_entries : string list = []   (* rul_in_t released 2026-12-05, #8195 *)
  fun is_quarantined (n: string) : bool = List.exists (fn q => q = n) quarantined_entries;

  fun kind_prefix (s: Entry_Sort) : string =
    case s of YAxm => "axm_" | YDef => "def_" | YThm => "thm_" | YRul => "rul_" | YEmp => "stm_"

  (* [WHY] One rule for every entry: the status follows from the kind of the entry and from its
     proof term. No entry has a status of its own (until 2026-11-28 the generator special-cased
     entry names and searched titles for "admissible"). *)
  fun status (ename: string) : string =
    if is_quarantined ename then "Quarantined (WIP, #8195: the pedestal refuses this rule)" else
    case proof_of ename of
        NoProof Metatheorem => "Metatheorem (Holds by the Definition of F, Not a Pedestal Rule)"
      | NoProof NotLinked => "Stated (No Pedestal Proof Linked)"
      | NoProof WitnessDiffers => "Stated (Linked Pedestal Proof Has a Different Statement)"
      | Rule th =>
          if not (premise_free th) then "Primitive / Derived Rule (Pedestal)"
          else (case Option.map #field_yty (entry_of ename) of
                    SOME YDef => "Definition Schema (Pedestal Rule Without Premises)"
                  | _ => "Axiom Schema (Pedestal Rule Without Premises)")
      | Proved th =>
          let
            val u = Thm.unchecked_assumptions (Thm.prf th)
            val others = List.filter (fn n => n <> ename) u
            val base =
              if List.exists (fn n => n = ename) u
              then "Postulated (Unchecked Pedestal Schema, Not Derived)"
              else
                case Option.map #field_yty (entry_of ename) of
                    SOME YAxm => "Postulated (Pedestal Axiom)"
                  | SOME YDef => "Definitional (Pedestal AST)"
                  | SOME YThm => "Verified"
                  | SOME YRul => "Primitive / Derived Rule (Pedestal)"
                  | _ => "Formalized Statement (Pedestal AST)"
          in
            if null others then base
            else base ^ " (Depends on Unchecked: " ^ String.concatWith ", " others ^ ")"
          end

  (* Load-time check of every entry:
     1. every proof term (Proved or Rule) is accepted by the pedestal: derive (prf th) is its
        statement;
     2. a Proved statement is exactly the entry formula (by construction of proof_of);
     3. every axiom, definition and inference rule has a proof term;
     4. every name in the tables above is an index entry (no misspelt row);
     5. the registry and the displayed sections (order_sec1.txt to order_sec5.txt) list the same entries;
     6. a name starts with the prefix of its kind (Axm, Def, Thm, Rul, Stm);
     7. the kind agrees with the proof: a rule entry has a rule proof with at least one premise;
        an axiom or definition entry has either a proof that uses that entry alone or a rule proof
        without premises (an axiom or definition schema); a theorem has no
        rule proof; a statement (stm) has no pedestal proof;
     8. every former name points to a current entry and is not itself a current name.
     Entries in quarantined_entries are exempt from 3 and 7 (and only from them). *)
  fun check_all () : unit =
    let
      fun derives th = Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
      fun problem (n, e : Entry) =
        (case proof_of n of
             Proved th => if derives th then NONE else SOME (n ^ ": proof term not accepted by derive")
           | Rule th => if derives th then NONE else SOME (n ^ ": rule instance not accepted by derive")
           | NoProof WitnessDiffers => SOME (n ^ ": linked pedestal proof states something else")
           | NoProof NotLinked =>
               if is_quarantined n then NONE
               else SOME (n ^ ": no pedestal proof is linked (named_witness finds one only under the entry's own name)")
           | NoProof _ => NONE)
        handle ex => SOME (n ^ ": " ^ exnMessage ex)
      val entries = List.map (fn (n, mk) => (n, mk ())) entry_registry
      val problems = List.mapPartial problem entries
      val names = List.map #1 entries
      val table_names =
        ["axm_comprehension_elim", "axm_comprehension_intro", "axm_equal_elements",
         "axm_size_limitation_elim", "axm_size_limitation_intro",
         "axm_prop_weakening", "axm_prop_frege", "axm_prop_conj_left", "axm_prop_conj_right",
         "axm_prop_conj_intro", "axm_prop_disj_left", "axm_prop_disj_right", "axm_prop_disj_elim",
         "axm_prop_neg_elim", "axm_prop_neg_intro", "axm_prop_ex_falso", "axm_prop_excluded_middle",
         "axm_prop_verum", "axm_prop_iff_forward", "axm_prop_iff_backward", "axm_prop_iff_intro",
         "thm_iff_conjunction", "axm_discourse_non_empty", "thm_left_in_sound", "thm_right_in_sound",
         "thm_extensionality", "axm_heredity", "axm_exponent", "axm_regularity", "thm_size_limitation",
         "axm_omega_is_set", "axm_tarski_universes",
         "rul_modus_ponens", "rul_forall_instantiation", "rul_exists_instantiation",
         "rul_forall_abstraction", "rul_exists_abstraction", "rul_generalisation",
         "thm_class_comprehension", "axm_pair_set", "rul_soundness_of_full_theory", "rul_omnis"]
      val unknown =
        List.map (fn n => n ^ ": table row for an unknown entry")
          (List.filter (fn n => not (List.exists (fn m => m = n) names)) table_names)
      val shown =
        List.map #1 (allPropNamedEntriesU () @ allPredNamedEntriesU () @ allClassNamedEntriesU ()
                     @ allMetaNamedEntriesU () @ allIncompletenessNamedEntriesU ())
      fun mem x l = List.exists (fn y => y = x) l
      val registry_vs_shown =
        List.map (fn n => n ^ ": in the registry but in no section list")
          (List.filter (fn n => not (mem n shown)) names)
        @ List.map (fn n => n ^ ": in a section list but not in the registry")
            (List.filter (fn n => not (mem n names)) shown)
      fun kind_problems (n, e : Entry) =
        let
          val k = #field_yty e
          val p = proof_of n
          val prefix_ok = String.isPrefix (kind_prefix k) n
          fun uses th = Thm.axioms_used (Thm.prf th) @ Thm.defs_used (Thm.prf th)
          val kind_ok =
            is_quarantined n orelse
            case (k, p) of
                (YRul, Rule th) => not (premise_free th)
              | (YRul, _) => false
              | (YAxm, Rule th) => premise_free th
              | (YDef, Rule th) => premise_free th
              | (_, Rule _) => false
              | (YAxm, Proved th) => uses th = [n]
              | (YDef, Proved th) => uses th = [n]
              | (YEmp, Proved _) => false
              | _ => true
        in
          (if prefix_ok then [] else [n ^ ": name does not start with " ^ kind_prefix k])
          @ (if kind_ok then [] else [n ^ ": kind " ^ kind_prefix k ^ " does not match its proof"])
        end handle ex => [n ^ ": " ^ exnMessage ex]
      val kinds = List.concat (List.map kind_problems entries)
      val all_problems = problems @ unknown @ registry_vs_shown @ kinds
      fun count p = List.length (List.filter p entries)
      fun is_proved (n, _) = case proof_of n of Proved _ => true | _ => false
      fun is_rule (n, _) = case proof_of n of Rule _ => true | _ => false
    in
      if null all_problems then
        print ("[EntryProofs] " ^ Int.toString (count is_proved) ^ " entries with a pedestal proof term, "
               ^ Int.toString (count is_rule) ^ " inference rules, "
               ^ Int.toString (List.length entries - count is_proved - count is_rule)
               ^ " without a proof term (reason stated); all checked.\n")
      else
        raise Fail ("EntryProofs.check_all:\n  " ^ String.concatWith "\n  " all_problems)
    end

  (* Selected checking (shared/libs/check_selection.ML): the proof term of each selected entry, by the
     same test as check_all; the registry-wide tables are checked only by check_all. *)
  fun check_selected () : unit =
    List.app (fn (n, _) =>
      if CheckSelection.wants n then
        let
          fun derives th = Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
          val problem =
            (case proof_of n of
                 Proved th => if derives th then NONE else SOME "proof term not accepted by derive"
               | Rule th => if derives th then NONE else SOME "rule instance not accepted by derive"
               | NoProof WitnessDiffers => SOME "linked pedestal proof states something else"
               | NoProof NotLinked => if is_quarantined n then NONE else SOME "no pedestal proof is linked"
               | NoProof Metatheorem => NONE)
            handle ex => SOME (exnMessage ex)
        in
          CheckSelection.report "entry" n (not (Option.isSome problem)) (getOpt (problem, ""))
        end
      else ())
      entry_registry
end;

val _ = if CheckSelection.active then EntryProofs.check_selected () else EntryProofs.check_all ();
