(* User membership definitions must not turn proper classes into members. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceU =
struct
  open GlobVar
  fun set c = EInject (HPSet c)
  fun head name = EInject (HC (CpSymbol (name, false, [])))
  (* GitHub #350: isSet with another display flag is printed like isSet, but no definition describes it *)
  fun otherSet c = EInject (HP (TpSymbol ("isSet", false, [EInject (HLO (VClass c))])))
  fun rejected action = (action (); false) handle PedestalDefinitions.PedestalDefinitionError _ => true
  fun define name body = PedestalDefinitions.new_membership_class_definition {
    name = name, params = [], elem_var = vx, extra_bound = [],
    lhs_class = fn _ => head name, rhs = fn _ => body}
  val good = define "GuardedMembership" (fn x => fn _ => And (set x) Top)
  val right_guard = define "RightGuardedMembership"
    (fn x => fn _ => And (set (EInject (CHEmptySet))) (set x))
  val results = [
    ("either conjunct can guard the member", PedestalDefinitions.is_registered
      (PedestalDefinitions.def_name right_guard)),
    ("unrestricted universal membership is rejected", rejected (fn () => ignore
      (define "AllClassesMember" (fn _ => fn _ => Top)))),
    ("unrelated sethood does not guard the member", rejected (fn () => ignore
      (define "WrongMemberGuard" (fn _ => fn _ => And (set (EInject (CHEmptySet))) Top)))),
    ("a disjunctive guard is insufficient", rejected (fn () => ignore
      (define "OrMemberGuard" (fn x => fn _ => Or (set x) Top)))),
    ("isSet with the other display flag guards nothing", rejected (fn () => ignore
      (define "OtherSetGuard" (fn x => fn _ => And (otherSet x) Top)))),
    ("isSet with the other display flag has no definition", rejected (fn () => ignore
      (define "OtherSetUsed" (fn x => fn _ => And (set x) (otherSet x))))),
    ("isSet without an argument has no definition", rejected (fn () => ignore
      (define "NoArgumentUsed" (fn x => fn _ => And (set x) (EInject (HP (TpSymbol ("isSet", true, [])))))))),
    ("guarded membership keeps its exact definition", PedestalDefinitions.def_formula good =
      Fora (TyVariable_id (vx,TClass)) (Iff (In (EVar vx) (head "GuardedMembership")) (And (set (EVar vx)) Top))),
    ("guarded definition proof reconstructs", Thm.derive (Thm.prf (Thm.PedestalDef good [vx])) =
      PedestalDefinitions.def_stmt good [vx]),
    ("failed definition did not reserve the name", not (PedestalDefinitions.is_registered "AllClassesMember")),
    ("core omega is still registered", PedestalDefinitions.is_registered "def_omega")
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_u: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "membership definition regressions"
end;
