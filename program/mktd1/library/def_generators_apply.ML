(**
  program/mktd1/library/def_generators_apply.ML

  Applies DefGen (mktd1/library/def_generators.ML) to every registered comprehension-shaped
  class definition F(X) = { w : Class | phi(w, X) } and verifies each generated
  membership theorem through Thm.checkPipeline and Thm.slow_check at load time.

  Regression link: where a hand-written lemma with the same content already exists,
  the generated theorem (closed over the hand lemma's own variable names) must be
  syntactically identical to it.  The hand proofs are kept (history preservation);
  this check ties them to the generator.

  Loaded by mktd1/library/foundations.ML right after mktd1/library/universe_definitions.ML.
**)

(* [WHY] Wrapped in a structure: a top-level val of Thm values makes Poly/ML print every
   proof term (observed: +260k log lines, 11 s -> 85 s load). *)
structure DefGenApplied =
struct
val elem_iff_theorems : (string * Thm) list =
  List.mapPartial
    (fn nm =>
       let
         val c = PedestalDefinitions.lookup_cert nm
       in
         if DefGen.is_comprehension_def c
         then SOME (nm, DefGen.verify (DefGen.lemma_name nm "membership") (DefGen.elem_iff_thm c))
         else NONE
       end)
    (List.filter (fn nm => CheckSelection.wants nm andalso not (PedestalDefinitions.is_alias nm))
                 (PedestalDefinitions.list_registered_names ()));

(* Definitional congruence  (X1 = Y1) --> ... --> (Xn = Yn) --> (F(X) = F(Y))  /  P(X) <-> P(Y)
   for every plain class-operator and predicate definition, via EqSubst (mktd1/library/eq_subst.ML).
   [WHY] A definition whose congruence cannot be derived is reported as blocked, not
   worked around.  Since #8094 none is: the conditional is handled by the laws derived from IfDef (conditional_from_comprehension.ML),
   nested defined heads such as F(a) by the cached congruence lemmas, and ! / exists! by
   their binder definitions (rule BinderDef). *)
(* [WHY] Only the names are kept: the verified congruence Thm values (nested F(a)/CIF
   proofs, e.g. def_ord_mul_laws) are large, and retaining all of them pushed the export
   (export_MKTD1A.ML = pedestal + MKTD1A HTML generator) over the 4 GiB container limit:
   stopped for lack of memory, EXIT 137, 2026-11-23.  Each theorem is still fully verified at load time. *)
(* [WHY] Congruence lemmas are produced only when a proof needs them
   (EqSubst.cong_lemma registers them on first use). This exhaustive pass, which shows that
   every plain definition has a derivable congruence, is a check, not library content: it runs
   when OBELISK_ALL_CONGRUENCE=1 (set by tools/verify_pedestals.sh). *)
val all_congruence_wanted = OS.Process.getEnv "OBELISK_ALL_CONGRUENCE" = SOME "1"
fun already_registered label = List.exists (fn (l, _) => l = label) (DefGen.lemmas ())
val (congruence_theorems, congruence_blocked) =
  if not all_congruence_wanted then ([], []) else
  List.foldr
    (fn (nm, (ok, blocked)) =>
       let
         val c = PedestalDefinitions.lookup_cert nm
       in
         if EqSubst.is_congruence_candidate c then
           (let val label = DefGen.lemma_name nm "congruence"
                val th = EqSubst.congruence_thm c
            in (if already_registered label then () else ignore (DefGen.verify label th); (nm :: ok, blocked)) end)
           handle EqSubst.EqSubstError m => (ok, (nm, m) :: blocked)
         else (ok, blocked)
       end)
    ([], [])
    (List.filter (fn nm => CheckSelection.wants nm andalso not (PedestalDefinitions.is_alias nm))
                 (PedestalDefinitions.list_registered_names ()));
end;

val _ =
  let
    open GlobVar
    fun same_as (label: string) (generated: Thm) (hand: Thm) : unit =
      if Thm.Stmt_Expression generated = Thm.Stmt_Expression hand then ()
      else raise DefGen.DefGenError ("def_generators_apply: generated " ^ label ^ " differs from the hand-written lemma")
  in
    same_as "def_power_class" (DefGen.elem_iff_thm def_power_class_cert) thm_in_power_iff;
    same_as "def_unary_union" (DefGen.elem_iff_closed def_unary_union_cert [vK, vw]) thm_in_unary_union_iff;
    same_as "def_class_of_ordinals"
      (DefGen.elem_iff_closed (PedestalDefinitions.lookup_cert "def_class_of_ordinals") [vx]) thm_in_on_iff;
    same_as "def_power_class congruence"
      (EqSubst.congruence_closed def_power_class_cert [vP] [vQ]) thm_power_cong;
    if not DefGenApplied.all_congruence_wanted then
      print ("EqSubst: congruence lemmas are built on demand (OBELISK_ALL_CONGRUENCE=1 checks all definitions).\n")
    else
    print ("EqSubst: " ^ Int.toString (List.length DefGenApplied.congruence_theorems)
           ^ " definitional congruence theorems generated and verified (checkPipeline + slow_check);"
           ^ " thm_power_cong reproduced exactly; "
           ^ Int.toString (List.length DefGenApplied.congruence_blocked)
           ^ " blocked (no unfolding for a head, or congruence step budget exhausted): "
           ^ String.concatWith ", " (List.map #1 DefGenApplied.congruence_blocked) ^ ".\n");
    print ("DefGen: " ^ Int.toString (List.length DefGenApplied.elem_iff_theorems)
           ^ " membership theorems generated from PedestalDefinitions certificates and verified"
           ^ " (checkPipeline + slow_check); 3 hand-written lemmas reproduced exactly.\n")
end;

(* [WHY] Selected checking: the two loops above run only over the selected definitions
   (CheckSelection.wants is true for every name when nothing is selected). A selected
   definition that reached this point was registered and passed both generators. *)
val _ =
  if CheckSelection.active then
    List.app (fn nm => if CheckSelection.wants nm
                       then CheckSelection.report "definition" nm true "" else ())
      (PedestalDefinitions.list_registered_names ())
  else ()
