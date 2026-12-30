(**
  set_theory_prover/tests/sml_slices/slice_k_proof_terms.ML
  Proof terms are proof terms (2026-11-28).

  The site once showed "TpProper (X)", the formula constructor of def_is_proper_class, as the proof term of the
  definition "Is a proper class". A formula is not a proof. This slice
    1. binds pedestal proof terms with an explicit type annotation (val _ : Prf = ...), so a
       formula, class or other non-proof value in their place does not compile;
    2. checks that the pedestal accepts each one: derive p is exactly the expected statement;
    3. checks def_is_proper_class in particular: its proof is PPedestalDef_prf ("def_is_proper_class", [K]) and it
       proves (F, [] |- forall K ((K proper) <-> ~(K set)));
    4. checks every definition registered in the pedestal: PedestalDefByName name (lookup_vars name)
       proves exactly lookup_formula name (this is how the generator obtains definition proofs);
    5. checks the pedestal flag Thm.unchecked_assumptions: it marks every theorem that depends on an
       unchecked statement, directly or through other theorems.
  The full index (every entry) is checked by mktd1/library/entry_proofs.ML when the library loads;
  tools/verify_pedestals.sh also checks that "val _ : Prf = <formula>" is a compile error.

  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_k_proof_terms.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "mktd1/pedestal/00_preamble.ML";
val _ = PolyML.use "mktd1/pedestal/01_core_ast.ML";
val _ = PolyML.use "mktd1/pedestal/02_globvars.ML";
val _ = PolyML.use "mktd1/pedestal/03_printers.ML";
val _ = PolyML.use "mktd1/pedestal/04_subst.ML";
val _ = PolyML.use "mktd1/pedestal/05_rules.ML";
val _ = PolyML.use "mktd1/pedestal/06_definitions.ML";
val _ = PolyML.use "mktd1/pedestal/07_theorems.ML";
val _ = PolyML.use "mktd1/tactics/08_tactics.ML";
val _ = OS.FileSys.chDir "..";

structure SliceK_ProofTerms =
struct
  open GlobVar
  val c0 = Ctx_EQuote (XCtx [])
  (* the formula metavariables 𝛂, 𝛃, 𝛄 of the propositional axiom entries (mktd1/library/propositional_formulas.ML) *)
  val A = EAnti (EVar valpha)
  val B = EAnti (EVar vbeta)
  val C = EAnti (EVar vgamma)
  val top = EInject (HP TpTop)
  fun lv v = v
  (* (F, [] |- f), built directly: after layer 07 the name Stmt_Expression is Thm's projection *)
  fun fm_stmt f = EInject (HA (ApStmt (Fau, Ctx_EQuote (XCtx []), Fm_EQuote f)))

  (* 1. Typed bindings: each right-hand side must have type Prf. *)
  val p_3_03 : Prf = Thm.prf (Thm.ProperClassDef (lv vK))
  val p_set_def : Prf = Thm.prf (Thm.SetDef (lv vB) (lv vx))
  val p_sub_def : Prf = Thm.prf (Thm.SubDef (lv vA) (lv vB) (lv vx))
  val p_a1 : Prf = Thm.prf (A1 c0 A B)
  val p_a13 : Prf = Thm.prf (A13 c0)
  val p_mp : Prf = Thm.prf (Thm.MP (A13 c0) (A1 c0 top top))
  val p_left_in_sound : Prf = Thm.prf (LeftInSound (lv vX) (lv vY) (lv vZ))
  val p_tarski : Prf = Thm.prf (Thm.TarskiAx ())
  val p_omnis : Prf = Thm.prf (Thm.Omnis (A13 c0))

  (* 2. The pedestal accepts each one and states what the theorem function says. *)
  val typed_cases : (string * Prf * Stmt.Expression) list = [
    ("def_is_proper_class ProperClassDef", p_3_03, Thm.Stmt_Expression (Thm.ProperClassDef (lv vK))),
    ("SetDef", p_set_def, Thm.Stmt_Expression (Thm.SetDef (lv vB) (lv vx))),
    ("SubDef", p_sub_def, Thm.Stmt_Expression (Thm.SubDef (lv vA) (lv vB) (lv vx))),
    ("A1", p_a1, Thm.Stmt_Expression (A1 c0 A B)),
    ("A13", p_a13, Thm.Stmt_Expression (A13 c0)),
    ("MP", p_mp, Thm.Stmt_Expression (Thm.MP (A13 c0) (A1 c0 top top))),
    ("LeftInSound", p_left_in_sound, Thm.Stmt_Expression (LeftInSound (lv vX) (lv vY) (lv vZ))),
    ("TarskiAx", p_tarski, Thm.Stmt_Expression (Thm.TarskiAx ())),
    ("Omnis", p_omnis, Thm.Stmt_Expression (Thm.Omnis (A13 c0)))
  ]

  fun derives (p, st) = (Thm.derive p = st) handle _ => false

  (* 3. Entry def_is_proper_class *)
  val proper_def_formula =
    Fora (TyVariable_id (vK, TClass))
      (EInject (HP (TpIff (EInject (HPProper (EVar vK)),
                           EInject (HP (TpNeg (EInject (HPSet (EVar vK)))))))))
  fun is_proper_def_node (Prf_id (PPedestalDef_prf ("def_is_proper_class", [_]))) = true
    | is_proper_def_node _ = false

  (* 5. The unchecked flag: a theorem derived from an unchecked (allowlisted) statement carries it,
        and nothing outside the pedestal can remove it; a fully checked proof has none. *)
  val _ = PedestalDefinitions.new_general_definition
            {name = "axm_meta_conecessitation", bound_vars = [], body = fn _ => top}
  val th_unchecked = Thm.PedestalDefByName "axm_meta_conecessitation" []
  val th_derived = Thm.MP th_unchecked (A1 c0 top top)
  val flag_cases = [
    ("unchecked statement flags itself", Thm.unchecked_assumptions (Thm.prf th_unchecked) = ["axm_meta_conecessitation"]),
    ("a theorem derived from it carries the flag", Thm.unchecked_assumptions (Thm.prf th_derived) = ["axm_meta_conecessitation"]),
    ("a fully checked proof has no flag", Thm.unchecked_assumptions p_mp = []),
    ("a conservative definition is not flagged", Thm.unchecked_assumptions p_3_03 = [])
  ]

  (* 4. Every registered pedestal definition *)
  fun registered_ok n =
    let val th = Thm.PedestalDefByName n (PedestalDefinitions.lookup_vars n)
    in Thm.Stmt_Expression th = fm_stmt (PedestalDefinitions.lookup_formula n)
       andalso derives (Thm.prf th, Thm.Stmt_Expression th)
    end handle _ => false

  fun run () =
    let
      fun check (name, ok) =
        (if ok then () else print ("[FAIL] " ^ name ^ "\n"); ok)
      val rs =
        List.map (fn (n, p, st) => check (n ^ ": derive gives the stated statement", derives (p, st))) typed_cases
        @ [check ("def_is_proper_class: proof term is PPedestalDef_prf (\"def_is_proper_class\", [K])", is_proper_def_node p_3_03),
           check ("def_is_proper_class: it proves (F, [] |- forall K ((K proper) <-> ~(K set)))",
                  derives (p_3_03, fm_stmt proper_def_formula))]
        @ List.map (fn (n, ok) => check ("unchecked flag: " ^ n, ok)) flag_cases
        @ List.map (fn n => check ("registered definition " ^ n, registered_ok n))
            (PedestalDefinitions.list_registered_names ())
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_k: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceK_ProofTerms.run () then ()
        else raise Fail "slice_k_proof_terms: assertion failure";
