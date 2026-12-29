(* Definition-head identity and unchecked-postulate provenance regressions.
   Run from the repository root with Poly/ML. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";

structure SliceO =
struct
  open GlobVar
  fun lv v = v
  fun rejected f = (f (); false) handle PedestalDefinitions.PedestalDefinitionError _ => true
  val eq_redefinition_rejected = rejected (fn () => ignore (
    PedestalDefinitions.new_pred_definition {
      name = "RefusedEqRenamed", params = [lv vx, lv vy], extra_bound = [],
      lhs = fn [x,y] => Eq x y | _ => raise Fail "arity",
      rhs = fn _ => fn _ => Bot}))
  (* The same proof with swapped original parameters must also be refused. *)
  val eq_swapped_rejected = rejected (fn () => ignore (
    PedestalDefinitions.new_pred_definition {
      name = "RefusedEqSwapped", params = [lv vB, lv vA], extra_bound = [],
      lhs = fn [x,y] => Eq x y | _ => raise Fail "arity",
      rhs = fn _ => fn _ => Top}))
  (* A harmless body isolates provenance from the mathematical postulate itself.
     axm_meta_conecessitation is allowlisted but not yet registered by the core-only loader. *)
  val postulate = PedestalDefinitions.new_general_definition {
    name = "axm_meta_conecessitation", bound_vars = [], body = fn _ => Top}
  val alias1 = PedestalDefinitions.register_alias "UncheckedAlias" postulate
  val alias2 = PedestalDefinitions.register_alias "UncheckedAliasTwice" alias1
  val checked_alias = PedestalDefinitions.register_alias "CheckedAlias" def_set_cert
  fun proof name vars = Thm.prf (Thm.PedestalDefByName name vars)
  val p1 = Thm.PedestalDefByName "UncheckedAlias" []
  val p2 = Thm.PedestalDefByName "UncheckedAliasTwice" []
  fun refused f = (f (); false) handle excErr msg =>
    msg = "InT: this proof cites unchecked postulate axm_meta_conecessitation"
  fun refusesTransfer th =
    refused (fn () => ignore (Thm.InT th)) andalso
    refused (fn () => ignore (Thm.slow_check (InT_prf (Thm.prf th))))
  val results = [
    ("renamed equality redefinition", eq_redefinition_rejected),
    ("swapped equality redefinition", eq_swapped_rejected),
    ("InT rejects direct, aliased and nested uses by canonical name",
      List.all refusesTransfer [Thm.PedestalDefByName "axm_meta_conecessitation" [], p2, Thm.AndR p1 p2]),
    ("direct postulate provenance", Thm.unchecked_assumptions (proof "axm_meta_conecessitation" []) = ["axm_meta_conecessitation"]),
    ("alias provenance", Thm.unchecked_assumptions (Thm.prf p1) = ["axm_meta_conecessitation"]),
    ("nested alias provenance", Thm.unchecked_assumptions (Thm.prf p2) = ["axm_meta_conecessitation"]),
    ("composed provenance is canonical and deduplicated",
      Thm.unchecked_assumptions (Thm.prf (Thm.AndR p1 p2)) = ["axm_meta_conecessitation"]),
    ("checked alias is not a postulate",
      List.null (Thm.unchecked_assumptions (proof "CheckedAlias" (PedestalDefinitions.def_vars checked_alias)))),
    ("alias preserves formula", PedestalDefinitions.def_formula alias2 = PedestalDefinitions.def_formula postulate),
    ("an alias is reported by its canonical name", Thm.defs_used (Thm.prf (Thm.AndR p1 p2)) = ["axm_meta_conecessitation"]),
    ("IfDef uses the definition, not the unchecked schema",
      let val p = Thm.prf (Thm.IfDef Top (EVar vA) (EVar vB) vz)
      in Thm.defs_used p = ["def_class_conditional"] andalso null (Thm.unchecked_assumptions p) andalso null (Thm.principles_used p) end),
    ("an axiom about a defined symbol uses no definition",
      List.all (fn th => null (Thm.defs_used (Thm.prf th))) [Thm.PairSetAx_closed, Thm.OmegaSetAx ()])
  ]
  val _ = List.app (fn (label, ok) => if ok then () else print ("[FAIL] " ^ label ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_o: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "definition identity regressions"
end;
