(* Definition-head identity and alias regressions.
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
  val alias1 = PedestalDefinitions.register_alias "SecondName" def_set_cert
  val alias2 = PedestalDefinitions.register_alias "ThirdName" alias1
  fun by_name name = Thm.PedestalDefByName name (PedestalDefinitions.def_vars def_set_cert)
  val results = [
    ("renamed equality redefinition", eq_redefinition_rejected),
    ("swapped equality redefinition", eq_swapped_rejected),
    ("alias preserves formula", PedestalDefinitions.def_formula alias2 = PedestalDefinitions.def_formula def_set_cert),
    ("an alias is reported by its canonical name",
      Thm.defs_used (Thm.prf (Thm.AndR (by_name "SecondName") (by_name "ThirdName"))) = ["def_is_set"]),
    ("IfDef uses the definition of the conditional and no principle beyond the core",
      let val p = Thm.prf (Thm.IfDef Top (EVar vA) (EVar vB) vz)
      in Thm.defs_used p = ["def_class_conditional"] andalso null (Thm.principles_used p) end),
    ("an axiom about a defined symbol uses no definition",
      List.all (fn th => null (Thm.defs_used (Thm.prf th))) [Thm.PairSetAx_closed, Thm.OmegaSetAx ()])
  ]
  val _ = List.app (fn (label, ok) => if ok then () else print ("[FAIL] " ^ label ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_o: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "definition identity regressions"
end;
