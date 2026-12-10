(**
  set_theory_prover/tests/sml_slices/slice_k_proof_terms.ML
  Proof terms are proof terms (2026-11-28).

  The site once showed "TpProper (X)", the formula constructor of 3.03 def_is_proper_class, as the proof term of the
  definition "Is a proper class". A formula is not a proof. This slice
    1. binds kernel proof terms with an explicit type annotation (val _ : Prf = ...), so a
       formula, class or other non-proof value in their place does not compile;
    2. checks that the kernel accepts each one: derive p is exactly the expected statement;
    3. checks 3.03 def_is_proper_class in particular: its proof is PKernelDef_prf ("def_is_proper_class", [K]) and it
       proves (F, [] |- forall K ((K proper) <-> ~(K set)));
    4. checks every definition registered in the kernel: KernelDefByName name (lookup_vars name)
       proves exactly lookup_formula name (this is how the generator obtains definition proofs);
    5. checks the kernel flag Thm.unchecked_assumptions: it marks every theorem that depends on an
       unchecked statement, directly or through other theorems.
  The full index (every entry) is checked by types/entry_proofs.ML when the library loads;
  tools/verify_kernels.sh also checks that "val _ : Prf = <formula>" is a compile error.

  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_k_proof_terms.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "newchecker/00_preamble.ML";
val _ = PolyML.use "newchecker/01_core_ast.ML";
val _ = PolyML.use "newchecker/02_globvars.ML";
val _ = PolyML.use "newchecker/03_printers.ML";
val _ = PolyML.use "newchecker/04_subst.ML";
val _ = PolyML.use "newchecker/05_rules.ML";
val _ = PolyML.use "newchecker/06_definitions.ML";
val _ = PolyML.use "newchecker/07_theorems.ML";
val _ = OS.FileSys.chDir "..";

structure SliceK_ProofTerms =
struct
  open GlobVar
  val c0 = Ctx_EQuote (XCtx [])
  (* the formula metavariables 𝛂, 𝛃, 𝛄 of the propositional axiom entries (types/foundations.ML) *)
  val A = EAnti (EVar valpha)
  val B = EAnti (EVar vbeta)
  val C = EAnti (EVar vgamma)
  val top = EInject (HP TpTop)
  fun lv v = LVariable_id v
  (* (F, [] |- f), built directly: after layer 07 the name Stmt_Expression is Thm's projection *)
  fun fm_stmt f = EInject (HA (ApStmt (Fau, Ctx_EQuote (XCtx []), Fm_EQuote f)))

  (* 1. Typed bindings: each right-hand side must have type Prf. *)
  val p_3_03 : Prf = Thm.prf (Thm.ProperClassDef (lv vK))
  val p_set_def : Prf = Thm.prf (Thm.SetDef (lv vB) (lv vx))
  val p_sub_def : Prf = Thm.prf (Thm.SubDef (lv vA) (lv vB) (lv vx))
  val p_a1 : Prf = Thm.prf (Thm.A1 c0 A B)
  val p_a13 : Prf = Thm.prf (Thm.A13 c0)
  val p_mp : Prf = Thm.prf (Thm.MP (Thm.A13 c0) (Thm.A1 c0 top top))
  val p_left_in_sound : Prf = Thm.prf (Thm.LeftInSoundAx (lv vX) (lv vY) (lv vZ))
  val p_tarski : Prf = Thm.prf (Thm.TarskiAx ())
  val p_omnis : Prf = Thm.prf (Thm.Omnis (Thm.A13 c0))

  (* 2. The kernel accepts each one and states what the theorem function says. *)
  val typed_cases : (string * Prf * Stmt.Expression) list = [
    ("3.03 def_is_proper_class ProperClassDef", p_3_03, Thm.Stmt_Expression (Thm.ProperClassDef (lv vK))),
    ("SetDef", p_set_def, Thm.Stmt_Expression (Thm.SetDef (lv vB) (lv vx))),
    ("SubDef", p_sub_def, Thm.Stmt_Expression (Thm.SubDef (lv vA) (lv vB) (lv vx))),
    ("A1", p_a1, Thm.Stmt_Expression (Thm.A1 c0 A B)),
    ("A13", p_a13, Thm.Stmt_Expression (Thm.A13 c0)),
    ("MP", p_mp, Thm.Stmt_Expression (Thm.MP (Thm.A13 c0) (Thm.A1 c0 top top))),
    ("LeftInSoundAx", p_left_in_sound, Thm.Stmt_Expression (Thm.LeftInSoundAx (lv vX) (lv vY) (lv vZ))),
    ("TarskiAx", p_tarski, Thm.Stmt_Expression (Thm.TarskiAx ())),
    ("Omnis", p_omnis, Thm.Stmt_Expression (Thm.Omnis (Thm.A13 c0)))
  ]

  fun derives (p, st) = (Thm.derive p = st) handle _ => false

  (* 3. Entry 3.03 def_is_proper_class *)
  val proper_def_formula =
    Fora (TyVariable_id (vK, TClass))
      (EInject (HP (TpIff (EInject (HPProper (EVar vK)),
                           EInject (HP (TpNeg (EInject (HPSet (EVar vK)))))))))
  fun is_proper_def_node (Prf_id (PKernelDef_prf ("def_is_proper_class", [_]))) = true
    | is_proper_def_node _ = false

  (* 5. The unchecked flag: a theorem derived from an unchecked (allowlisted) statement carries it,
        and nothing outside the kernel can remove it; a fully checked proof has none. *)
  val _ = KernelDefinitions.new_general_definition
            {name = "thm_loeb", bound_vars = [], body = fn _ => top}
  val th_unchecked = Thm.KernelDefByName "thm_loeb" []
  val th_derived = Thm.MP th_unchecked (Thm.A1 c0 top top)
  val flag_cases = [
    ("unchecked statement flags itself", Thm.unchecked_assumptions (Thm.prf th_unchecked) = ["thm_loeb"]),
    ("a theorem derived from it carries the flag", Thm.unchecked_assumptions (Thm.prf th_derived) = ["thm_loeb"]),
    ("a fully checked proof has no flag", Thm.unchecked_assumptions p_mp = []),
    ("a conservative definition is not flagged", Thm.unchecked_assumptions p_3_03 = [])
  ]

  (* 4. Every registered kernel definition *)
  fun registered_ok n =
    let val th = Thm.KernelDefByName n (KernelDefinitions.lookup_vars n)
    in Thm.Stmt_Expression th = fm_stmt (KernelDefinitions.lookup_formula n)
       andalso derives (Thm.prf th, Thm.Stmt_Expression th)
    end handle _ => false

  fun run () =
    let
      fun check (name, ok) =
        (if ok then () else print ("[FAIL] " ^ name ^ "\n"); ok)
      val rs =
        List.map (fn (n, p, st) => check (n ^ ": derive gives the stated statement", derives (p, st))) typed_cases
        @ [check ("3.03 def_is_proper_class: proof term is PKernelDef_prf (\"def_is_proper_class\", [K])", is_proper_def_node p_3_03),
           check ("3.03 def_is_proper_class: it proves (F, [] |- forall K ((K proper) <-> ~(K set)))",
                  derives (p_3_03, fm_stmt proper_def_formula))]
        @ List.map (fn (n, ok) => check ("unchecked flag: " ^ n, ok)) flag_cases
        @ List.map (fn n => check ("registered definition " ^ n, registered_ok n))
            (KernelDefinitions.list_registered_names ())
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_k: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceK_ProofTerms.run () then ()
        else raise Fail "slice_k_proof_terms: assertion failure";
