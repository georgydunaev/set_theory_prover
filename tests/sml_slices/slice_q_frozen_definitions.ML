(* Ordinary certificates must not retain executable caller callbacks. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
use "tests/two_threads.ML";
structure SliceQ =
struct
  open GlobVar
  fun lv v = v
  fun lo c = EInject (HLO (VClass c))
  fun cls name args = EInject (HC (CpSymbol (name, false, List.map lo args)))
  fun pred name args = EInject (HP (TpSymbol (name, false, List.map lo args)))
  fun all v p = Fora (TyVariable_id (v, TClass)) p
  fun kap v p = EInject (HC (CpKappa (ClassBound v p)))
  fun rejected action = (action (); false) handle PedestalDefinitions.PedestalDefinitionError _ => true
  val changed = ref false
  val calls = ref 0
  val c = PedestalDefinitions.new_class_definition {
    name = "FrozenClass", params = [], extra_bound = [],
    lhs = fn _ => cls (if !changed then "ChangedHead" else "FrozenClass") [],
    rhs = fn _ => fn _ => (calls := !calls + 1; if !changed then EInject (CHSets) else EInject (CHEmptySet))}
  val p = PedestalDefinitions.new_pred_definition {
    name = "FrozenPred", params = [lv vx], extra_bound = [],
    lhs = pred "FrozenPred",
    rhs = fn [x] => (fn _ => (calls := !calls + 1;
      if !changed orelse x <> EVar vx then Bot else EInject (HPSet x)))
      | _ => raise Fail "arity"}
  val m = PedestalDefinitions.new_membership_class_definition {
    name = "FrozenMember", params = [lv vx], elem_var = lv vy, extra_bound = [],
    lhs_class = cls "FrozenMember",
    rhs = fn [x] => (fn y => fn _ => (calls := !calls + 1;
      if !changed then Bot else And (EInject (HPSet y)) (In y x)))
      | _ => raise Fail "arity"}
  val c0 = PedestalDefinitions.def_formula c
  val p0 = PedestalDefinitions.def_formula p
  val m0 = PedestalDefinitions.def_formula m
  val _ = changed := true
  val alias = PedestalDefinitions.register_alias "FrozenAlias" c
  val hidden = PedestalDefinitions.new_pred_definition {
    name = "HiddenBinder", params = [lv vx], extra_bound = [], lhs = pred "HiddenBinder",
    rhs = fn [x] => (fn _ => Exis (TyVariable_id (vz, TClass)) (Eq x (EVar vz)))
      | _ => raise Fail "arity"}
  val swap = PedestalDefinitions.new_pred_definition {
    name = "SwapParams", params = [lv vx, lv vy], extra_bound = [], lhs = pred "SwapParams",
    rhs = fn [x,y] => (fn _ => In x y) | _ => raise Fail "arity"}
  val comp = PedestalDefinitions.new_class_definition {
    name = "FrozenCompr", params = [lv vx], extra_bound = [lv vy], lhs = cls "FrozenCompr",
    rhs = fn [x] => (fn [y] => kap y (In (EVar y) x)
      | _ => raise Fail "extra") | _ => raise Fail "arity"}
  fun formulaAt cert vars =
    case PedestalDefinitions.def_stmt cert vars of
      EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
    | _ => raise Fail "statement"
  val reentryRejected = rejected (fn () => ignore (
    PedestalDefinitions.new_class_definition {
      name = "OuterReentry", params = [], extra_bound = [], lhs = cls "Reentry",
      rhs = fn _ => fn _ =>
        (ignore (PedestalDefinitions.new_class_definition {
          name = "InnerReentry", params = [], extra_bound = [], lhs = cls "Reentry",
          rhs = fn _ => fn _ => EInject (CHEmptySet)});
         EInject (CHSets))}))
  (* GitHub #317: two threads give one symbol, or one name, two meanings *)
  fun race kind pair = TwoThreads.exclude 2000 (fn i => pair (kind ^ Int.toString i))
  fun class_as name sym t () = PedestalDefinitions.new_class_definition {
    name = name, params = [], extra_bound = [], lhs = fn _ => cls sym [], rhs = fn _ => fn _ => t}
  fun pred_as name sym f () = PedestalDefinitions.new_pred_definition {
    name = name, params = [], extra_bound = [], lhs = fn _ => pred sym [], rhs = fn _ => fn _ => f}
  fun member_as name sym f () = PedestalDefinitions.new_membership_class_definition {
    name = name, params = [], elem_var = lv vy, extra_bound = [], lhs_class = fn _ => cls sym [],
    rhs = fn _ => fn y => fn _ => And (EInject (HPSet y)) f}
  fun binder_as name sym f () = PedestalDefinitions.new_formula_binder_definition {
    name = name, symbol = sym, var = vx, body_var = GlobVar.valpha, aux_bound = [], rhs = f}
  val body = EVar GlobVar.valpha
  val identity = Thm.A0_closed
  val another = Thm.A1_closed
  val results = [
    ("two threads: a predicate as true and as false", race "RacePred" (fn s => (pred_as (s ^ "_a") s Top, pred_as (s ^ "_b") s Bot))),
    ("two threads: a class with two values",
      race "RaceClass" (fn s => (class_as (s ^ "_a") s (EInject (CHSets)), class_as (s ^ "_b") s (EInject (CHEmptySet))))),
    ("two threads: a class with two conditions", race "RaceMember" (fn s => (member_as (s ^ "_a") s Top, member_as (s ^ "_b") s Bot))),
    ("two threads: a class by its value and by its members",
      race "RaceMixed" (fn s => (class_as (s ^ "_a") s (EInject (CHSets)), member_as (s ^ "_b") s Bot))),
    ("two threads: a binder with two meanings",
      race "RaceBinder" (fn s => (binder_as (s ^ "_a") s (all vx body), binder_as (s ^ "_b") s (Exis (TyVariable_id (vx, TClass)) body)))),
    ("two threads: one name for two definitions", race "RaceName" (fn s => (pred_as s (s ^ "_a") Top, pred_as s (s ^ "_b") Bot))),
    ("two threads: one name for two theorems",
      race "RaceTheorem" (fn s => (fn () => Thm.name_theorem s identity, fn () => Thm.name_theorem s another))),
    ("one thread: the second definition of a symbol", 
      TwoThreads.succeeds (pred_as "OnceA" "Once" Top) andalso not (TwoThreads.succeeds (pred_as "OnceB" "Once" Bot))),
    ("class callback cannot change certificate", PedestalDefinitions.def_formula c = c0),
    ("predicate callback cannot change certificate", PedestalDefinitions.def_formula p = p0),
    ("membership callback cannot change certificate", PedestalDefinitions.def_formula m = m0),
    ("aliases retain frozen syntax", PedestalDefinitions.def_formula alias = c0),
    ("callbacks evaluated only once", !calls = 3),
    ("mutable head cannot disappear from registry", rejected (fn () => ignore (
      PedestalDefinitions.new_class_definition {name = "ReplaceFrozen", params = [], extra_bound = [],
        lhs = cls "FrozenClass", rhs = fn _ => fn _ => EInject (CHSets)}))),
    ("name-sensitive predicate callback cannot inject false",
      formulaAt p [lv vy] = all vy (Iff (pred "FrozenPred" [EVar vy]) (EInject (HPSet (EVar vy))))),
    ("membership parameters and element rename simultaneously",
      formulaAt m [lv vy, lv vx] = all vy (all vx
        (Iff (In (EVar vx) (cls "FrozenMember" [EVar vy]))
             (And (EInject (HPSet (EVar vx))) (In (EVar vx) (EVar vy)))))),
    ("parameter permutation does not cascade",
      formulaAt swap [lv vy, lv vx] = all vy (all vx
        (Iff (pred "SwapParams" [EVar vy, EVar vx]) (In (EVar vy) (EVar vx))))),
    ("comprehension binder renames with its occurrences",
      formulaAt comp [lv vy, lv vx] = all vy
        (Eq (cls "FrozenCompr" [EVar vy]) (kap vx (In (EVar vx) (EVar vy))))),
    ("capture of an unlisted internal binder rejected",
      rejected (fn () => ignore (formulaAt hidden [lv vz]))),
    ("reentrant callback cannot register the same head twice", reentryRejected),
    ("proof reconstruction uses the frozen certificate",
      Thm.Stmt_Expression (Thm.PedestalDefByName "FrozenClass" []) = PedestalDefinitions.def_stmt c [])
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_q: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "frozen definition regressions"
end;
